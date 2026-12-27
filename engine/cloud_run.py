#!/usr/bin/env python3
"""Denwix outreach - cloud runner (GitHub Actions). Replaces the PC tasks (2026-12-12).

The PC is retired. Every Gmail mailbox sends its own planned emails through the Apps Script
hub (cloud_backup/Code.js) every day from 1 PM PKT. This script, run twice a day by
.github/workflows/outreach.yml, keeps leads.db up to date and feeds the hub:

  1. pull what the cloud sent -> mark sent in leads.db
  2. replies on hello@denwix.com (Hostinger IMAP), sender health / warm-up
  3. load finished Google Maps scrape runs (scrape.yml artifacts) into leads.db
  4. dedupe / bounce / role-address clean-up (pipeline.py)
  5. OSM top-up when ready leads run low
  6. verify new leads (domain + MX; port 25 is closed on GitHub like on the PC)
  7. upload the next 7 days of per-mailbox plans to the hub
  8. health checks -> STATUS.txt, alert emails to admin@denwix.com, Monday report

State lives in the encrypted data bundle (branch data-outreach), unpacked next to this file.
"""
import os
import time

os.environ["TZ"] = "Asia/Karachi"     # hub, leads.db and warm-up dates are all Pakistan time
if hasattr(time, "tzset"):
    time.tzset()

import datetime as dt
import json
import shutil
import smtplib
import ssl
import subprocess
import sys
import traceback
from email.message import EmailMessage
from pathlib import Path

HERE = Path(__file__).resolve().parent
os.chdir(HERE)
sys.path.insert(0, str(HERE))

import outreach as o          # noqa: E402
import cloud_backup           # noqa: E402
import pipeline               # noqa: E402

STATE = HERE / "cloud_run_state.json"
STATUS = HERE / "STATUS.txt"
OSM_TARGET = 3000          # OSM top-up only when the bank is this low (Google Maps is the main source)
VERIFY_DAYS = 14           # domain checks are redone after this many days
VERIFY_MAX = 4000          # per run, to keep the job short
VERIFY_MINUTES = 15        # then stop: what is checked is saved, the rest continues next run
VERIFY_BATCH = 120
LOW_READY = 2000
MAILBOX_SILENT_H = 36      # a mailbox trigger that has not checked in for this long is dead
REMIND_DAYS = 7
REPO = os.environ.get("GITHUB_REPOSITORY", "mediawizards/denwix-scraper")


def log(msg):
    o.log(msg)


def load_state():
    try:
        return json.loads(STATE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def save_state(s):
    STATE.write_text(json.dumps(s, indent=1), encoding="utf-8")


def step(name, fn, issues, *a):
    started = time.time()
    # steps.txt is printed in the public log: step names and seconds only, never details
    with open(HERE.parent / "steps.txt", "a", encoding="utf-8") as f:
        f.write(f"{dt.datetime.now():%H:%M:%S} {name} started\n")
    try:
        return fn(*a)
    except Exception as e:  # one broken step never stops the rest
        log(f"cloud_run {name}: FAILED {type(e).__name__}: {e}")
        traceback.print_exc()
        issues.append(("err_" + name, f"{name} step fail hua: {type(e).__name__}: {str(e)[:200]}"))
        return None
    finally:
        with open(HERE.parent / "steps.txt", "a", encoding="utf-8") as f:
            f.write(f"{dt.datetime.now():%H:%M:%S} {name} took {time.time() - started:.0f}s\n")


# ------------------------------------------------------------------ steps
def sync_dnc(cfg):
    """Drive do-not-contact lists via the hub (only if the hub's Drive has the 'emails' folder)."""
    out = cloud_backup.call("dnc", sent=[]) or {}
    if out.get("found") and out.get("emails"):
        cache = HERE / "do_not_contact_cache.txt"
        old = set(cache.read_text(encoding="utf-8").split()) if cache.exists() else set()
        new = old | {e.lower() for e in out["emails"]}
        cache.write_text("\n".join(sorted(new)), encoding="utf-8")
        log(f"dnc: {len(new) - len(old)} new addresses from Drive ({len(new)} total)")


def cloud_sync(cfg, db):
    cloud_backup.flush(o.log)
    cloud_backup.sync_back(o, cfg, db)


def bounce_sync(cfg, db):
    """Bounces the Gmail mailboxes caught themselves (bounce-scanner Apps Script) -> leads.db."""
    s = load_state()
    after = int(s.get("bseq", 0))
    out = cloud_backup.call("bouncelog", after=after) or {}
    recs = out.get("records", [])
    marked = 0
    for r in recs:
        row = db.execute("SELECT domain FROM leads WHERE lower(email)=?", (r["to"].lower(),)).fetchone()
        if row:
            marked += db.execute("UPDATE leads SET status='bounced' WHERE domain=? AND status='sent'",
                                 (row["domain"],)).rowcount
    db.commit()
    s = load_state()
    s["bseq"] = max(int(out.get("bseq", after) or after), after)
    save_state(s)
    log(f"bounces: {len(recs)} reported by the Gmail mailboxes, {marked} leads marked bounced")


def mail_sync(cfg, db):
    accts = o.accounts(cfg)
    main = accts[0]
    o.sync_mailbox(cfg, db, main)        # replies come to hello@denwix.com (Hostinger)
    if cfg.get("cloud", {}).get("gmail_imap"):
        # Off by default: Gmail may lock mailboxes that log in from GitHub (US) IPs.
        for a in accts[1:]:
            if a.get("imap") and "gmail" in a["imap"].get("host", ""):
                try:
                    o.sync_mailbox(cfg, db, a)
                except Exception as e:
                    db.rollback()
                    log(f"sync {a['email']}: failed: {e}")
    o.check_sender_health(cfg, db)


def gh(*args, timeout=600):
    r = subprocess.run(["gh", *args], capture_output=True, text=True, timeout=timeout)
    if r.returncode != 0:
        raise RuntimeError((r.stderr or r.stdout).strip()[:300])
    return r.stdout


def ingest_scrapes(cfg, db):
    import gmaps_harvest
    path = HERE / "gh_runs.json"
    try:
        s = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        s = {}
    s.setdefault("loaded", {})
    runs = json.loads(gh("run", "list", "-R", REPO, "--workflow", "scrape.yml", "-L", "40",
                         "--json", "databaseId,status,conclusion,createdAt", timeout=120))
    added = 0
    tmp = HERE / "gh_tmp"
    for r in runs:
        rid = str(r["databaseId"])
        if r["status"] != "completed" or rid in s["loaded"]:
            continue
        out = tmp / rid
        rows = ready = 0
        try:
            gh("run", "download", rid, "-R", REPO, "-n", "results", "-D", str(out))
        except Exception as e:
            m = str(e).lower()
            if "artifact" not in m and "not found" not in m and "expired" not in m:
                log(f"scrape run {rid}: download failed, next run: {e}")
                continue
        csvf = out / "results.csv"
        binf = out / "results.bin"
        if binf.exists():        # encrypted by scrape.yml (the repo is public)
            p = subprocess.run(["openssl", "enc", "-d", "-aes-256-cbc", "-pbkdf2", "-iter", "200000",
                                "-pass", "env:DATA_KEY", "-in", str(binf), "-out", str(csvf)],
                               capture_output=True, text=True, timeout=300)
            if p.returncode != 0:
                csvf.unlink(missing_ok=True)
                log(f"scrape run {rid}: could not decrypt results, next run")
                continue
        if csvf.exists():
            counts = gmaps_harvest.ingest(cfg, db, csvf)
            rows = sum(counts.values())
            ready = counts.get("ready", 0) + counts.get("revived", 0)
            added += ready
        s["loaded"][rid] = {"at": dt.datetime.now().isoformat(timespec="seconds"),
                            "result": r.get("conclusion"), "rows": rows, "ready": ready}
        log(f"scrape run {rid} ({r.get('conclusion')}): {rows} businesses -> {ready} new ready leads")
    if len(s["loaded"]) > 400:
        s["loaded"] = dict(list(s["loaded"].items())[-300:])
    ok = [x for x in runs if x.get("conclusion") == "success"]
    s["last_success"] = ok[0]["createdAt"] if ok else s.get("last_success")
    path.write_text(json.dumps(s, indent=1), encoding="utf-8")
    shutil.rmtree(tmp, ignore_errors=True)
    return added


def cleanup():
    pipeline.dedupe()
    pipeline.bounce_check()
    pipeline.scan()


def osm_topup(cfg, db):
    ready = o.count_ready(db)
    if ready >= OSM_TARGET:
        return
    log(f"osm: only {ready} ready leads, harvesting up to {OSM_TARGET} (max 20 min)")
    try:
        subprocess.run([sys.executable, str(HERE / "outreach.py"), "harvest", "--target", str(OSM_TARGET)],
                       cwd=str(HERE), timeout=20 * 60)
    except subprocess.TimeoutExpired:
        log("osm: stopped after 20 min, continues next run")


def verify(cfg, db):
    if not cfg.get("verify", {}).get("enabled", True):
        return
    cut = (dt.datetime.now() - dt.timedelta(days=VERIFY_DAYS)).isoformat(timespec="seconds")
    leads = db.execute("SELECT * FROM leads WHERE status='ready' AND (verified_at IS NULL OR verified_at < ?) "
                       "ORDER BY found_at LIMIT ?", (cut, VERIFY_MAX)).fetchall()
    log(f"verify: checking up to {len(leads)} new/old leads (max {VERIFY_MINUTES} min)")
    stop = time.time() + VERIFY_MINUTES * 60
    done = 0
    # Small batches, each saved at once: a slow DNS day costs time, never the whole run or its results.
    for i in range(0, len(leads), VERIFY_BATCH):
        if time.time() > stop:
            log(f"verify: time is up after {done} leads, the rest continues next run")
            break
        batch, todo = leads[i:i + VERIFY_BATCH], []
        for lead in batch:
            pre = o.verify_precheck(cfg, db, lead)
            if pre:
                o.verify_apply(cfg, db, lead, pre, quiet=True)
            else:
                todo.append(lead)
        if todo:
            for lead, res in zip(todo, o.verifier(cfg).check_many([l["email"] for l in todo])):
                o.verify_apply(cfg, db, lead, res, quiet=True)
        done += len(batch)


def plans(cfg, db):
    if os.environ.get("FULL_PLANS") == "1":      # manual run option: re-send every plan to the hub
        st = cloud_backup.load_state()
        st["full_upload"] = 0
        cloud_backup.save_state(st)
    cloud_backup.upload_plans(o, cfg, db)


# ------------------------------------------------------------------ health / alerts
def health(cfg, db, issues):
    gmails = [a["email"].lower() for a in cloud_backup.gmail_accounts(o, cfg)]
    st = cloud_backup.call("status") or {}
    boxes = st.get("mailboxes", {})
    now = dt.datetime.now(dt.timezone.utc)
    dead = []
    for em in gmails:
        seen = boxes.get(em)
        age = (now - dt.datetime.fromisoformat(seen.replace("Z", "+00:00"))).total_seconds() / 3600 if seen else 1e9
        if age > MAILBOX_SILENT_H:
            dead.append(em)
    for em in dead:
        issues.append(("box_" + em, f"{em} cloud sender band hai (Google ne session/password expire kiya?). "
                                    f"Fix: is mailbox se login karke setup link incognito me kholein + Allow."))
    y = (dt.date.today() - dt.timedelta(days=1)).isoformat()
    yd = st.get("days", {}).get(y, {})
    ysent = sum(yd.get("cloud", {}).values()) + sum(yd.get("pc", {}).values())
    if y >= "2026-12-13" and ysent == 0:
        issues.append(("nosend_" + y, f"Kal ({y}) cloud se ek bhi email nahi gayi. Hub status check karein."))
    ready = o.count_ready(db)
    if ready < LOW_READY:
        issues.append(("lowleads", f"Ready leads sirf {ready} hain - scraper check karein."))
    return {"ready": ready, "dead": dead, "yesterday": ysent, "ydetail": yd, "boxes": boxes, "gmails": gmails}


def smtp_send(cfg, subject, body):
    to = cfg.get("alert_email")
    if not to:
        return False
    s = cfg["smtp"]
    msg = EmailMessage()
    msg["From"] = f"Denwix Autopilot <{s['user']}>"
    msg["To"] = to
    msg["Subject"] = subject
    msg.set_content(body)
    with smtplib.SMTP_SSL(s["host"], int(s.get("port", 465)), context=ssl.create_default_context(), timeout=60) as c:
        c.login(s["user"], o.secret(s["pass_file"]))
        c.send_message(msg)
    return True


def write_status(cfg, db, h, issues):
    today = dt.date.today().isoformat()
    lines = [f"DENWIX OUTREACH - CLOUD STATUS  ({dt.datetime.now():%d %b %Y %I:%M %p} PKT)", "",
             "PC band hai - sab GitHub Actions + Google Apps Script par chalta hai.", ""]
    if issues:
        lines.append("DHYAN DEIN:")
        lines += [f"  - {t}" for _, t in issues]
    else:
        lines.append("SAB THEEK HAI - kuch karne ki zarurat nahi.")
    lines += ["", f"Kal bheji: {h.get('yesterday', '?')}   |   Ready leads: {h.get('ready', '?')}", "",
              f"{'Mailbox':<32}{'aaj limit':>10}  cloud check-in"]
    for a in cloud_backup.gmail_accounts(o, cfg):
        em = a["email"].lower()
        lines.append(f"{em:<32}{o.account_limit(cfg, db, a):>10}  {(h.get('boxes', {}).get(em) or 'kabhi nahi')[:16]}")
    replied = db.execute("SELECT COUNT(*) FROM leads WHERE status='replied'").fetchone()[0]
    lines += ["", f"Kul replies: {replied}  (hello@denwix.com inbox)"]
    STATUS.write_text("\n".join(lines) + "\n", encoding="utf-8")
    (HERE.parent / "ready.txt").write_text(str(h.get("ready", 0)), encoding="utf-8")
    return "\n".join(lines)


def alerts(cfg, status_text, issues):
    if os.environ.get("DENWIX_NO_ALERT"):
        return
    s = load_state()
    sent = s.setdefault("emailed", {})
    now = time.time()
    fresh = [(k, t) for k, t in issues if now - sent.get(k, 0) > REMIND_DAYS * 86400]
    if fresh:
        body = "Ye masle hain (cloud runner ne khud fix nahi kar sake):\n\n" + \
               "\n".join(f"- {t}" for _, t in fresh) + "\n\n" + status_text
        try:
            smtp_send(cfg, "Denwix outreach: dhyan dein", body)
            for k, _ in fresh:
                sent[k] = now
            log(f"alert email sent ({len(fresh)} issues)")
        except Exception as e:
            log(f"alert email failed: {e}")
    week = dt.date.today().strftime("%G-W%V")
    if dt.date.today().weekday() == 0 and s.get("report_week") != week:
        try:
            smtp_send(cfg, "Denwix outreach: haftawar report", status_text)
            s["report_week"] = week
        except Exception as e:
            log(f"weekly report failed: {e}")
    s["emailed"] = {k: v for k, v in sent.items() if now - v < 30 * 86400}
    save_state(s)


def trim_logs():
    for name in ("cloud.log", "pipeline.log", "gmaps_harvest.log"):
        p = HERE / name
        if p.exists() and p.stat().st_size > 3_000_000:
            data = p.read_bytes()[-2_000_000:]
            p.write_bytes(data[data.find(b"\n") + 1:])


def main():
    cfg = o.load_config(HERE / "config.json")
    cfg["network_guard"] = {"enabled": False}     # GitHub runs in the US; no Gmail login happens here
    cfg["sent_list_file"] = None                  # no Google Drive mount in the cloud
    db = o.open_db(HERE / cfg.get("database", "leads.db"))
    issues = []
    log("=" * 50 + " cloud run start")
    step("dnc", sync_dnc, issues, cfg)
    step("cloud_sync", cloud_sync, issues, cfg, db)
    step("bounce_sync", bounce_sync, issues, cfg, db)
    step("mail_sync", mail_sync, issues, cfg, db)
    step("scrape_ingest", ingest_scrapes, issues, cfg, db)
    step("cleanup", cleanup, issues)
    step("osm", osm_topup, issues, cfg, db)
    step("verify", verify, issues, cfg, db)
    step("plans", plans, issues, cfg, db)
    h = step("health", health, issues, cfg, db, issues) or {}
    text = write_status(cfg, db, h, issues)
    print(text)
    alerts(cfg, text, issues)
    trim_logs()
    db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    db.close()
    log("cloud run end")
    # a failed plan upload is the one thing that must show up as a red run on GitHub
    if any(k == "err_plans" for k, _ in issues):
        sys.exit(1)


if __name__ == "__main__":
    main()
