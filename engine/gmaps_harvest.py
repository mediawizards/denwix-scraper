#!/usr/bin/env python3
"""Google Maps -> leads.db bridge  (PRIMARY lead source; OSM is secondary).

Rotating queue so leads NEVER run out:
  * reads the big query pool in gmaps_scraper/queries.txt (keywords x cities),
  * remembers which queries it already scraped (gmaps_queries table in leads.db),
  * each run takes the NEXT un-scraped batch, scrapes it with the exe (-email),
  * writes every business + its public email into leads.db as a 'ready' lead,
  * when the whole pool is finished it recycles (all queries un-done again).

It keeps scraping batch after batch until leads.db holds `target_ready` ready
leads (default 20000) OR it has scraped `max_queries_per_run` queries this run
(so one daily run stays bounded).  Every ready email is also appended to
scraped_emails.csv as a permanent backup that is never pruned.

Reuses outreach.py's domain parsing, email picking/ranking, skip_tlds, dedup and
do-not-contact list, so a Google-Maps lead is filtered exactly like an OSM lead.

  python gmaps_harvest.py                 daily run (loops batches toward target)
  python gmaps_harvest.py --once          just one batch, then stop
  python gmaps_harvest.py --ingest-only   re-ingest the last results.csv only
  python gmaps_harvest.py --queries FILE   use a different pool file
"""
import argparse
import csv
import ctypes
import datetime as dt
try:
    import msvcrt  # Windows only; the cloud runner only uses ingest()
except ImportError:
    msvcrt = None
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

import outreach  # same folder; import-safe (its real work is under __main__)

HERE = Path(__file__).resolve().parent
LOG = HERE / "gmaps_harvest.log"
EMAIL_BACKUP = HERE / "scraped_emails.csv"
LOCK = HERE / "gmaps.lock"


def single_instance():
    """Only one scrape at a time (autopilot + a manual start must not overlap)."""
    f = open(LOCK, "a+")
    try:
        msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
    except OSError:
        f.close()
        return None
    return f


def log(msg):
    line = f"{dt.datetime.now():%Y-%m-%d %H:%M:%S}  {msg}"
    print(line, flush=True)
    try:
        with open(LOG, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass


def gmaps_cfg(cfg):
    g = dict(cfg.get("gmaps", {}))
    g.setdefault("exe", "gmaps_scraper/google-maps-scraper.exe")
    g.setdefault("results", "gmaps_scraper/data/results.csv")
    g.setdefault("queries_file", "gmaps_scraper/queries.txt")
    g.setdefault("target_ready", 20000)        # keep this many ready leads in the bank
    g.setdefault("batch", 30)                  # queries per scraper launch
    g.setdefault("max_queries_per_run", 0)     # 0 = no cap: keep going until target is hit
    g.setdefault("backoff_seconds", 180)       # wait this x N after the Nth empty (throttled) batch
    g.setdefault("max_empty_batches", 6)       # give up this run after this many empty batches in a row
    g.setdefault("exit_on_inactivity", "3m")
    g.setdefault("depth", 8)
    g.setdefault("concurrency", 6)
    g.setdefault("lang", "en")
    return g


# ---------- rotating query queue ----------

def ensure_queue(db, queries_file):
    db.execute("CREATE TABLE IF NOT EXISTS gmaps_queries("
               "query TEXT PRIMARY KEY, done INTEGER DEFAULT 0, last_at TEXT)")
    added = 0
    if queries_file.exists():
        for line in queries_file.read_text(encoding="utf-8").splitlines():
            q = line.strip()
            if q and not q.startswith("#"):
                cur = db.execute("INSERT OR IGNORE INTO gmaps_queries(query,done) VALUES(?,0)", (q,))
                added += cur.rowcount
    db.commit()
    total = db.execute("SELECT COUNT(*) FROM gmaps_queries").fetchone()[0]
    todo = db.execute("SELECT COUNT(*) FROM gmaps_queries WHERE done=0").fetchone()[0]
    if added:
        log(f"queue: +{added} new queries ({total} total, {todo} to scrape)")
    return total, todo


def next_batch(db, n):
    # RANDOM so each batch mixes cities/niches -> one throttled city can't stall the whole run.
    rows = db.execute("SELECT query FROM gmaps_queries WHERE done=0 ORDER BY RANDOM() LIMIT ?", (n,)).fetchall()
    if not rows:                               # whole pool scraped -> recycle so leads never run out
        db.execute("UPDATE gmaps_queries SET done=0")
        db.commit()
        log("queue: whole pool scraped -> recycling (all queries un-done)")
        rows = db.execute("SELECT query FROM gmaps_queries WHERE done=0 ORDER BY RANDOM() LIMIT ?", (n,)).fetchall()
    return [r[0] for r in rows]


def mark_done(db, queries):
    now = dt.datetime.now().isoformat(timespec="seconds")
    db.executemany("UPDATE gmaps_queries SET done=1, last_at=? WHERE query=?",
                   [(now, q) for q in queries])
    db.commit()


# ---------- scrape + ingest ----------

BATCH_TIMEOUT_S = 2 * 3600
# PC has 8 GB RAM; headless chrome + everything else open once filled it and froze the PC.
MIN_FREE_MB_START = 1000    # don't start a batch below this much free RAM (wait instead)
MIN_FREE_MB_KILL = 350      # free RAM this low during a batch -> kill the scraper at once
BELOW_NORMAL = 0x00004000   # scraper + its chrome children yield CPU to the user's apps


class _MemStatus(ctypes.Structure):
    _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]


def free_ram_mb():
    m = _MemStatus()
    m.dwLength = ctypes.sizeof(m)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(m)):
        return 99999
    return m.ullAvailPhys // (1024 * 1024)


def clean_browser_temp(max_age_h=2):
    """Each batch launches a fresh headless chrome with a throwaway profile (cookies, cache).
    A killed batch leaves that profile behind in %TEMP%; delete the stale ones."""
    tmp = Path(os.environ.get("TEMP", ""))
    cutoff = time.time() - max_age_h * 3600
    removed = 0
    for pat in ("playwright-artifacts-*", "playwright_chromiumdev_profile-*"):
        for d in tmp.glob(pat):
            try:
                if d.is_dir() and d.stat().st_mtime < cutoff:
                    shutil.rmtree(d, ignore_errors=True)
                    removed += 1
            except OSError:
                pass
    if removed:
        log(f"cleanup: removed {removed} stale browser temp folders")


def wait_for_ram():
    waited = 0
    while free_ram_mb() < MIN_FREE_MB_START and waited < 3600:
        if waited == 0:
            log(f"low RAM ({free_ram_mb()} MB free) -> waiting before next batch")
        time.sleep(60)
        waited += 60


def run_scraper(g, batch_file, results):
    exe = HERE / g["exe"]
    if not exe.exists():
        log(f"scraper exe not found at {exe}")
        return False
    results.parent.mkdir(parents=True, exist_ok=True)
    cmd = [str(exe),
           "-input", str(batch_file),
           "-results", str(results),
           "-email",
           "-depth", str(g["depth"]),
           "-c", str(g["concurrency"]),
           "-lang", str(g["lang"]),
           "-exit-on-inactivity", str(g["exit_on_inactivity"])]
    # CREATE_NO_WINDOW (0x08000000): run the scraper silently in the background - no console
    # window pops up, so it does not disturb the desktop.
    # A batch normally takes ~40 min; the scraper once hung for 2 days (headless chrome stuck),
    # so cap each batch and kill the whole tree (scraper -> node driver -> chrome) on timeout.
    clean_browser_temp()
    wait_for_ram()
    proc = subprocess.Popen(cmd, cwd=str(exe.parent), creationflags=0x08000000 | BELOW_NORMAL)
    start = time.time()
    rc = None
    while rc is None:
        try:
            rc = proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            why = None
            if time.time() - start > BATCH_TIMEOUT_S:
                why = f"batch hung > {BATCH_TIMEOUT_S // 60} min"
            elif free_ram_mb() < MIN_FREE_MB_KILL:
                why = f"RAM almost full ({free_ram_mb()} MB free) - protecting the PC"
            if why:
                subprocess.run(["taskkill", "/PID", str(proc.pid), "/T", "/F"],
                               capture_output=True, creationflags=0x08000000)
                log(f"scraper: {why} -> killed, keeping partial results")
                return True
    if rc != 0:
        log(f"scraper: exit {rc}")
    return True


def backup_emails(new_rows):
    """Append every new ready lead to a permanent CSV that is never pruned."""
    if not new_rows:
        return
    header = not EMAIL_BACKUP.exists()
    with open(EMAIL_BACKUP, "a", encoding="utf-8", newline="") as f:
        w = csv.writer(f)
        if header:
            w.writerow(["email", "name", "domain", "source", "found_at"])
        w.writerows(new_rows)


def ingest(cfg, db, results):
    """Read a scraper CSV into leads.db with the same statuses the OSM harvest uses."""
    if not Path(results).exists():
        return {}
    skip = tuple("." + t.lower().lstrip(".") for t in cfg.get("skip_tlds", []))
    outreach.load_dnc(cfg)
    blocked = outreach.old_contacts()
    counts, new_rows = {}, []
    total = pending = 0
    now = dt.datetime.now().isoformat(timespec="seconds")

    def bump(k):
        counts[k] = counts.get(k, 0) + 1

    with open(results, encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            total += 1
            website = (row.get("website") or "").strip()
            if not website:
                bump("no_site"); continue
            domain = outreach.site_domain(website)
            if not domain or outreach.NOT_A_SITE.search(domain):
                bump("no_site"); continue
            if skip and domain.endswith(skip):
                bump("skipped_region"); continue

            addr = outreach.pick_email(row.get("emails") or "", domain)
            if addr and skip and addr.endswith(skip):
                addr = None
            name = (row.get("title") or "").strip()
            address = (row.get("complete_address") or row.get("address") or "").strip()
            query = (row.get("input_id") or row.get("category") or "google-maps").strip()

            existing = db.execute("SELECT status FROM leads WHERE domain=?", (domain,)).fetchone()
            if existing:
                # Domain already in the DB. If it was a dead end (no email found before) and
                # Google Maps now has a usable, un-used, un-blocked email -> revive it to 'ready'.
                revivable = existing[0] in ("no_email", "no_site", "skipped_region")
                usable = addr and addr not in blocked and not db.execute(
                    "SELECT 1 FROM leads WHERE email=? AND domain<>?", (addr, domain)).fetchone()
                if revivable and usable:
                    db.execute(
                        "UPDATE leads SET email=?, status='ready', "
                        "name=COALESCE(NULLIF(?,''),name), address=COALESCE(NULLIF(?,''),address), "
                        "query=?, found_at=? WHERE domain=?",
                        (addr, name, address, query, now, domain))
                    bump("revived")
                    new_rows.append([addr, name, domain, "googlemaps", now])
                else:
                    bump("dup_domain")
                continue

            if not addr:
                status = "no_email"
            elif addr in blocked or db.execute(
                    "SELECT 1 FROM leads WHERE email=?", (addr,)).fetchone():
                status = "duplicate"
            else:
                status = "ready"
            db.execute(
                "INSERT OR IGNORE INTO leads(domain,name,website,address,query,email,status,found_at) "
                "VALUES(?,?,?,?,?,?,?,?)",
                (domain, name, website, address, query, addr, status, now))
            bump(status)
            if status == "ready":
                new_rows.append([addr, name, domain, "googlemaps", now])
            pending += 1
            if pending % 200 == 0:
                db.commit()
    db.commit()
    backup_emails(new_rows)
    summary = ", ".join(f"{k}={v}" for k, v in sorted(counts.items())) or "nothing"
    log(f"ingest: {total} rows -> {summary}")
    return counts


def count_ready(db):
    return db.execute("SELECT COUNT(*) FROM leads WHERE status='ready'").fetchone()[0]


def main():
    ap = argparse.ArgumentParser(description="Google Maps -> leads.db (feeds the Gmail outreach).")
    ap.add_argument("--once", action="store_true", help="scrape a single batch then stop")
    ap.add_argument("--ingest-only", action="store_true", help="skip scraping; load last results.csv")
    ap.add_argument("--queries", help="path to a different query pool (one per line)")
    args = ap.parse_args()

    cfg = outreach.load_config(HERE / "config.json")
    g = gmaps_cfg(cfg)
    db = outreach.open_db(str(HERE / cfg.get("database", "leads.db")))
    results = HERE / g["results"]
    batch_file = results.parent / "_batch.txt"

    if args.ingest_only:
        ingest(cfg, db, results)
        log(f"done (ingest-only). ready in leads.db = {count_ready(db)}")
        return

    lock = single_instance()
    if lock is None:
        log("another scrape is already running - exiting")
        return

    queries_file = Path(args.queries) if args.queries else (HERE / g["queries_file"])
    ensure_queue(db, queries_file)

    target = int(g["target_ready"])
    max_q = int(g["max_queries_per_run"])            # 0 = no cap: run until target
    batch = int(g["batch"])
    backoff = int(g["backoff_seconds"])
    max_empty = int(g["max_empty_batches"])
    scraped = empty = 0

    ready = count_ready(db)
    log(f"start: {ready} ready in leads.db; target {target}; batch={batch}; "
        f"cap={'none' if not max_q else max_q}/run")

    while True:
        ready = count_ready(db)
        if not args.once and ready >= target:
            log(f"TARGET REACHED: {ready} ready >= {target} - scrape paused (autopilot "
                f"restarts it when ready drops below {target})")
            break
        if max_q and scraped >= max_q:
            log(f"run cap reached: scraped {scraped} queries this run - stopping")
            break
        qs = next_batch(db, batch)
        if not qs:
            log("queue empty - nothing to scrape")
            break
        log(f"batch: scraping {len(qs)} queries  (ready={ready}/{target}, e.g. '{qs[0]}')")
        batch_file.write_text("\n".join(qs) + "\n", encoding="utf-8")
        if not run_scraper(g, batch_file, results):
            break
        counts = ingest(cfg, db, results)
        if sum(counts.values()) == 0:
            # Empty batch almost always means Google rate-limited / showed a consent wall.
            # Do NOT mark these queries done; wait (longer each time) and retry, so the scrape
            # does not stop short of the target but also does not hammer Google.
            empty += 1
            if empty >= max_empty:
                log(f"{empty} empty batches in a row (Google blocking) -> pausing this run; "
                    f"autopilot will resume it later")
                break
            wait = backoff * empty
            log(f"empty batch (throttle/consent?) #{empty} -> waiting {wait}s then retrying")
            time.sleep(wait)
            continue
        empty = 0
        mark_done(db, qs)
        scraped += len(qs)
        if args.once:
            break

    log(f"done. scraped {scraped} queries this run; ready in leads.db = {count_ready(db)}")


if __name__ == "__main__":
    main()
