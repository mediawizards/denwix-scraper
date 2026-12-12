#!/usr/bin/env python3
"""Find businesses via the Google Places API, read the public email on their
own website, and send each domain ONE plain-text email. Standard library only.

  python outreach.py run       sync + find + send (what the daily task calls)
  python outreach.py find      only collect leads
  python outreach.py send      only send (--dry-run prints without sending)
  python outreach.py retry     hourly task: send what today's run couldn't (quiet if nothing is due)
  python outreach.py sync      read inbox for replies and bounces
  python outreach.py status    counts
  python outreach.py outlook-login --email X --client-id Y   one-time Outlook.com sign-in
"""
import argparse
import datetime as dt
import email
import email.message
import email.utils
import html
import imaplib
import json
import random
import re
import smtplib
import sqlite3
import ssl
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import urllib.robotparser
from pathlib import Path

import email_verifier
import cloud_backup

HERE = Path(__file__).resolve().parent
PLACES_URL = "https://places.googleapis.com/v1/places:searchText"
OVERPASS_URLS = ["https://overpass.kumi.systems/api/interpreter",
                 "https://overpass-api.de/api/interpreter",
                 "https://maps.mail.ru/osm/tools/overpass/api/interpreter"]
FIELD_MASK ="places.id,places.displayName,places.websiteUri,places.formattedAddress,nextPageToken"
USER_AGENT = "Mozilla/5.0 (compatible; LeadFinder/1.0)"
CONTACT_PATHS = ["", "contact", "contact-us", "about", "about-us"]
MAX_PAGE_BYTES = 1_000_000

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}")
FREE_MAIL = {"gmail.com", "yahoo.com", "outlook.com", "hotmail.com", "aol.com", "icloud.com"}
ROLE_FIRST = ("info", "contact", "hello", "office", "sales", "admin", "enquiries", "inquiries")
BAD_LOCAL = re.compile(r"^(no-?reply|do-?not-?reply|abuse|privacy|legal|dpo|gdpr|careers?|jobs?|hr|"
                       r"recruit\w*|webmaster|postmaster|hostmaster|support|billing|example|test|your\w*|name|email)$")
BAD_DOMAIN = re.compile(r"(sentry|wixpress|example\.|domain\.|email\.com$|godaddy|squarespace|cloudflare)")
BAD_SUFFIX = (".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".css", ".js", ".ico")
NOT_A_SITE = re.compile(r"(^|\.)(facebook|instagram|linkedin|twitter|x|yelp|youtube|tiktok|linktr|google|wa)\.\w+$")


def log(msg):
    print(f"{dt.datetime.now():%H:%M:%S} {msg}", flush=True)


def load_config(path):
    cfg = json.loads(Path(path).read_text(encoding="utf-8"))
    return cfg


def secret(file_path):
    # Last non-empty line, so a file may hold the login above the password.
    lines = (HERE / file_path).read_text(encoding="utf-8-sig").splitlines()
    return [line.strip() for line in lines if line.strip()][-1]


def open_db(path):
    # The daily pipeline and a background harvest may write at the same time: wait, don't fail.
    db = sqlite3.connect(path, timeout=300)
    db.row_factory = sqlite3.Row
    # WAL: readers never block the writer, so harvest/verify/send/sync can overlap.
    try:
        db.execute("PRAGMA journal_mode=WAL")
    except sqlite3.OperationalError:
        pass
    db.executescript("""
    CREATE TABLE IF NOT EXISTS leads(
      domain TEXT PRIMARY KEY, name TEXT, website TEXT, address TEXT, query TEXT,
      email TEXT, status TEXT NOT NULL, found_at TEXT, sent_at TEXT, subject TEXT, sender TEXT);
    CREATE TABLE IF NOT EXISTS searches(
      query TEXT PRIMARY KEY, page_token TEXT, done INTEGER DEFAULT 0);
    """)
    cols = [c["name"] for c in db.execute("PRAGMA table_info(leads)")]
    for col in ("sender", "verify_status", "verify_reason", "verified_at"):
        if col not in cols:
            db.execute(f"ALTER TABLE leads ADD COLUMN {col} TEXT")
    return db


def site_domain(url):
    host = (urllib.parse.urlparse(url).hostname or "").lower()
    return host[4:] if host.startswith("www.") else host


def fetch(url, timeout=15):
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as res:
        if "html" not in res.headers.get("Content-Type", "html"):
            return ""
        raw = res.read(MAX_PAGE_BYTES)
        return raw.decode(res.headers.get_content_charset() or "utf-8", "replace")


def robots_for(base):
    rp = urllib.robotparser.RobotFileParser()
    try:
        req = urllib.request.Request(urllib.parse.urljoin(base, "/robots.txt"),
                                     headers={"User-Agent": USER_AGENT})
        with urllib.request.urlopen(req, timeout=10) as res:
            rp.parse(res.read(200_000).decode("utf-8", "replace").splitlines())
    except (OSError, ValueError):
        rp.parse([])
    return rp


def pick_email(page_text, domain):
    """Best business address in the text, or None. Own-domain role inbox wins."""
    found = set()
    for raw in EMAIL_RE.findall(html.unescape(urllib.parse.unquote(page_text))):
        addr = raw.lower().strip(".")
        local, _, host = addr.partition("@")
        if addr.endswith(BAD_SUFFIX) or BAD_LOCAL.match(local) or BAD_DOMAIN.search(host):
            continue
        own = host == domain or host.endswith("." + domain) or domain.endswith("." + host)
        if own or host in FREE_MAIL:
            found.add((addr, own, local))
    if not found:
        return None
    def rank(item):
        addr, own, local = item
        # A booking alias (reservations@, bookings@) is used only when nothing else is on the site.
        return (not own, local in email_verifier.RISKY_LOCALS, local not in ROLE_FIRST, addr)
    return sorted(found, key=rank)[0][0]


def find_email_on_site(website, domain):
    base = website.split("#")[0]
    base = base if base.endswith("/") else urllib.parse.urljoin(base, "./")
    robots = robots_for(base)
    for path in CONTACT_PATHS:
        url = urllib.parse.urljoin(base, path)
        if not robots.can_fetch(USER_AGENT, url):
            continue
        try:
            addr = pick_email(fetch(url), domain)
        except (OSError, ValueError, urllib.error.HTTPError):
            continue
        if addr:
            return addr
        time.sleep(0.5)
    return None


def search_places(api_key, query, page_token=None):
    body = {"textQuery": query, "pageSize": 20}
    if page_token:
        body["pageToken"] = page_token
    req = urllib.request.Request(PLACES_URL, data=json.dumps(body).encode(), headers={
        "Content-Type": "application/json",
        "X-Goog-Api-Key": api_key,
        "X-Goog-FieldMask": FIELD_MASK,
    })
    with urllib.request.urlopen(req, timeout=30) as res:
        return json.load(res)


def search_osm(query):
    """query is "key=value|Country", e.g. "amenity=restaurant|France". Free, no key."""
    tag, country = query.split("|")
    key, value = tag.split("=")
    # A whole country is a heavy query, so one download is reused for 30 days.
    cache = HERE / "osm_cache" / (re.sub(r"\W+", "_", query) + ".json")
    if cache.exists() and time.time() - cache.stat().st_mtime < 30 * 86400:
        elements = json.loads(cache.read_text(encoding="utf-8"))
    else:
        ql = (f'[out:json][timeout:280];area["name:en"="{country}"]["admin_level"="2"]->.c;'
              f'nwr["{key}"="{value}"][~"^(contact:)?website$"~"."](area.c);out tags;')
        for i, url in enumerate(OVERPASS_URLS):
            req = urllib.request.Request(url, data=urllib.parse.urlencode({"data": ql}).encode(),
                                         headers={"User-Agent": "DenwixOutreach/1.0 (hello@denwix.com)",
                                                  "Accept": "application/json"})
            try:
                with urllib.request.urlopen(req, timeout=300) as res:
                    elements = json.load(res).get("elements", [])
                break
            except (OSError, ValueError):
                if i == len(OVERPASS_URLS) - 1:
                    raise
        cache.parent.mkdir(exist_ok=True)
        cache.write_text(json.dumps(elements), encoding="utf-8")
    places = []
    for el in elements:
        tags = el.get("tags", {})
        website = tags.get("website") or tags.get("contact:website")
        if website and website.startswith("http"):
            places.append({"websiteUri": website, "displayName": {"text": tags.get("name", "")},
                           "formattedAddress": tags.get("addr:city", "")})
    return places


def find_osm(cfg, db, target, skip_tlds):
    for query in cfg["queries"]:
        if "CHANGE_ME" in query or count_ready(db) >= target:
            continue
        row = db.execute("SELECT done FROM searches WHERE query=?", (query,)).fetchone()
        if row and row["done"]:
            continue
        try:
            places = search_osm(query)
        except OSError as e:
            log(f"find: {query} failed, will retry next run: {e}")
            continue
        for place in places:
            if count_ready(db) >= target:
                break
            add_lead(db, place, query, skip_tlds)
        else:
            db.execute("INSERT OR REPLACE INTO searches(query,page_token,done) VALUES(?,NULL,1)", (query,))
            db.commit()
    log(f"find: {count_ready(db)} leads ready to send")
    if count_ready(db) < daily_limit(cfg, db):
        log("find: NOT ENOUGH LEADS - add more cities/niches to config.json")


def count_ready(db):
    return db.execute("SELECT COUNT(*) FROM leads WHERE status='ready'").fetchone()[0]


def cmd_find(cfg, db):
    load_dnc(cfg)
    target = daily_limit(cfg, db) * 2
    pages_left = int(cfg.get("max_search_pages_per_run", 5))
    skip_tlds = tuple("." + t.lower() for t in cfg.get("skip_tlds", []))
    if cfg.get("source") == "osm":
        find_osm(cfg, db, target, skip_tlds)
        return
    api_key = secret(cfg["places_key_file"])
    for query in cfg["queries"]:
        if "CHANGE_ME" in query:
            continue
        row = db.execute("SELECT * FROM searches WHERE query=?", (query,)).fetchone()
        if row and row["done"]:
            continue
        token = row["page_token"] if row else None
        while pages_left > 0 and count_ready(db) < target:
            pages_left -= 1
            data = search_places(api_key, query, token)
            for place in data.get("places", []):
                add_lead(db, place, query, skip_tlds)
            token = data.get("nextPageToken")
            db.execute("INSERT OR REPLACE INTO searches(query,page_token,done) VALUES(?,?,?)",
                       (query, token, 0 if token else 1))
            db.commit()
            if not token:
                break
    log(f"find: {count_ready(db)} leads ready to send")
    if count_ready(db) < daily_limit(cfg, db):
        unfinished = db.execute("SELECT COUNT(*) FROM searches WHERE done=0").fetchone()[0]
        started = db.execute("SELECT COUNT(*) FROM searches").fetchone()[0]
        if not unfinished and started >= len(cfg["queries"]):
            log("find: ALL QUERIES USED UP - add more cities/niches to config.json")


DNC = set()


def old_contacts():
    """Addresses never to mail: blocklist.txt plus the Drive lists loaded by load_dnc."""
    path = HERE / "blocklist.txt"
    base = set(path.read_text(encoding="utf-8").lower().split()) if path.exists() else set()
    return base | DNC


def load_dnc(cfg):
    """Every address in any .txt file in do_not_contact_dir (the Google Drive notepad
    of sent emails included) is skipped. If Drive is not mounted, the last copy is used."""
    cache = HERE / "do_not_contact_cache.txt"
    folder = cfg.get("do_not_contact_dir")
    DNC.clear()
    if folder and Path(folder).is_dir():
        flush_pending(cfg)
        for f in Path(folder).glob("*.txt"):
            DNC.update(m.lower() for m in EMAIL_RE.findall(f.read_text(encoding="utf-8-sig", errors="replace")))
        cache.write_text("\n".join(sorted(DNC)), encoding="utf-8")
    elif folder:
        log(f"do-not-contact: {folder} not found (is Google Drive running?), using last saved copy")
        if cache.exists():
            DNC.update(cache.read_text(encoding="utf-8").split())
    pending = HERE / "sent_pending.txt"
    if pending.exists():
        DNC.update(pending.read_text(encoding="utf-8").lower().split())
    DNC.update(old_contacts())
    return DNC


def record_sent(cfg, addr):
    """Adds a mailed address to the Drive notepad; kept locally until Drive is back."""
    DNC.add(addr.lower())
    target = cfg.get("sent_list_file")
    if not target:
        return
    try:
        with open(target, "a", encoding="utf-8") as f:
            f.write(addr.lower() + "\n")
    except OSError:
        with open(HERE / "sent_pending.txt", "a", encoding="utf-8") as f:
            f.write(addr.lower() + "\n")


def flush_pending(cfg):
    pending = HERE / "sent_pending.txt"
    if not (pending.exists() and cfg.get("sent_list_file")):
        return
    try:
        with open(cfg["sent_list_file"], "a", encoding="utf-8") as f:
            f.write(pending.read_text(encoding="utf-8"))
        pending.unlink()
    except OSError:
        pass


def scrape_place(place, skip_tlds=()):
    """(status, email) for one place. Network only, no database, so it can run in a thread."""
    website = place["websiteUri"]
    domain = site_domain(website)
    if NOT_A_SITE.search(domain):
        return "no_site", None
    if skip_tlds and domain.endswith(skip_tlds):
        return "skipped_region", None
    try:
        addr = find_email_on_site(website, domain)
    except Exception:  # one broken site (bad HTTP, odd URL) must not stop a long harvest
        addr = None
    if not addr:
        return "no_email", None
    if addr.endswith(skip_tlds or ("\0",)):
        return "skipped_region", addr
    return "ready", addr


def save_lead(db, place, query, status, addr):
    domain = site_domain(place["websiteUri"])
    if status == "ready" and (addr in old_contacts() or
                              db.execute("SELECT 1 FROM leads WHERE email=?", (addr,)).fetchone()):
        status = "duplicate"
    db.execute("INSERT OR IGNORE INTO leads(domain,name,website,address,query,email,status,found_at) "
               "VALUES(?,?,?,?,?,?,?,?)",
               (domain, place.get("displayName", {}).get("text", ""), place["websiteUri"],
                place.get("formattedAddress", ""), query, addr, status,
                dt.datetime.now().isoformat(timespec="seconds")))
    db.commit()
    log(f"  {status:<14} {domain}")
    return status


def add_lead(db, place, query, skip_tlds=()):
    website = place.get("websiteUri")
    if not website:
        return
    domain = site_domain(website)
    if not domain or db.execute("SELECT 1 FROM leads WHERE domain=?", (domain,)).fetchone():
        return
    status, addr = scrape_place(place, skip_tlds)
    save_lead(db, place, query, status, addr)


def cmd_harvest(cfg, db, target, workers=8):
    """Collects fresh leads until `target` verified addresses are ready to send.
    Sites are read several at a time; every new address is verified at once."""
    import concurrent.futures
    if cfg.get("source") != "osm":
        log("harvest: only works with source=osm, running a normal find instead")
        return cmd_find(cfg, db)
    load_dnc(cfg)
    skip_tlds = tuple("." + t.lower() for t in cfg.get("skip_tlds", []))
    log(f"harvest: {count_ready(db)} ready now, target {target}")
    # Query pool: config "queries" + osm_queries.txt (tag x country). Finished ones are
    # skipped; random order so one slow/huge country can't stall a run. When the whole
    # pool is done it starts over (30-day cache + known-domain filter keep that cheap).
    import random
    pool = list(cfg["queries"])
    extra = HERE / "osm_queries.txt"
    if extra.exists():
        pool += [l.strip() for l in extra.read_text(encoding="utf-8").splitlines() if "|" in l]
    pool = list(dict.fromkeys(pool))
    done = {r[0] for r in db.execute("SELECT query FROM searches WHERE done=1")}
    todo_q = [q for q in pool if q not in done]
    if not todo_q:
        log("harvest: whole OSM pool done -> starting over")
        db.execute("DELETE FROM searches WHERE query LIKE '%|%'")
        db.commit()
        todo_q = pool
    random.shuffle(todo_q)
    for query in todo_q:
        if count_ready(db) >= target:
            break
        if "CHANGE_ME" in query:
            continue
        try:
            places = search_osm(query)
        except OSError as e:
            log(f"harvest: {query} failed, skipping: {e}")
            continue
        known = {r[0] for r in db.execute("SELECT domain FROM leads")}
        todo, seen = [], set()
        for p in places:
            d = site_domain(p["websiteUri"])
            if d and d not in known and d not in seen:
                seen.add(d)
                todo.append(p)
        log(f"harvest: {query} - {len(todo)} new sites to read")
        for start in range(0, len(todo), 80):
            if count_ready(db) >= target:
                break
            batch = todo[start:start + 80]
            with concurrent.futures.ThreadPoolExecutor(workers) as pool:
                scraped = list(pool.map(lambda p: scrape_place(p, skip_tlds), batch))
            fresh = []
            for place, (status, addr) in zip(batch, scraped):
                if save_lead(db, place, query, status, addr) == "ready":
                    fresh.append(site_domain(place["websiteUri"]))
            leads = [db.execute("SELECT * FROM leads WHERE domain=?", (d,)).fetchone() for d in fresh]
            if cfg.get("verify", {}).get("enabled", True) and leads:
                for lead, res in zip(leads, verifier(cfg).check_many([l["email"] for l in leads])):
                    verify_apply(cfg, db, lead, res, quiet=True)
            log(f"harvest: {min(start + 80, len(todo))}/{len(todo)} sites read in {query}, "
                f"{count_ready(db)}/{target} verified leads ready")
        else:
            db.execute("INSERT OR REPLACE INTO searches(query,page_token,done) VALUES(?,NULL,1)", (query,))
            db.commit()
    log(f"harvest: finished, {count_ready(db)} verified leads ready to send")
    if count_ready(db) < target:
        log("harvest: ran out of sites - add more countries/niches to config.json queries")


def accounts(cfg):
    """Every mailbox that sends: the main sender first, then extra_senders."""
    main = {"email": cfg["sender"]["email"], "smtp": cfg["smtp"], "imap": cfg.get("imap"),
            "daily_limit": cfg.get("daily_limit", 50), "weekly_ramp": cfg.get("weekly_ramp", [10, 20, 35])}
    listed = cfg.get("extra_senders", [])
    autos = auto_gmails(cfg, listed)
    assign_services(cfg, [main] + listed, autos)
    every = [main] + listed + autos
    # config.json "sender_overrides": {"<email or id>": {...}} changes one mailbox's
    # limits (e.g. a fresh warm-up after Gmail limited it) without touching the rest.
    # auto_overrides.json is written by restart_warmup(); the newer ramp_start wins.
    overrides = {}
    for source in (cfg.get("sender_overrides", {}), load_auto_overrides()):
        for k, v in source.items():
            old = overrides.get(k.lower())
            if not old or str(v.get("ramp_start", "")) >= str(old.get("ramp_start", "")):
                overrides[k.lower()] = v
    for a in every:
        o = overrides.get(sender_id(a).lower()) or overrides.get(a["email"].lower())
        if o:
            a.update({k: v for k, v in o.items() if not k.startswith("_")})
    return every


AUTO_OVERRIDES = HERE / "auto_overrides.json"
WARMUP_DEFAULTS = {"bounce_rate": 0.15, "window_days": 7, "min_sent": 15,
                   "daily_ramp": [5, 5, 5, 5, 5, 5, 5], "weekly_ramp": [10, 20, 35], "final_limit": 50}
LIMIT_ERRORS = ("sending limit", "5.4.5", "limit exceeded", "too many messages")


SENDER_STATE = HERE / "sender_state.json"
# Errors that won't fix themselves within the day: skip that mailbox until tomorrow
# (one try per day, so it comes back by itself once the problem is fixed).
HARD_ERRORS = ("not yet activated", "permission_denied", "username and password not accepted",
               "application-specific password", "535", "534", "account disabled", "suspended",
               "sending limit", "5.4.5", "limit exceeded")


def load_sender_state():
    try:
        return json.loads(SENDER_STATE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def note_sender_result(acct, error=None):
    """sender_state.json: last error per mailbox and for how many days in a row it failed.
    autopilot.py reads it to tell the owner what only a human can fix."""
    state = load_sender_state()
    sid, today = sender_id(acct), dt.date.today().isoformat()
    if error is None:
        if sid not in state:
            return
        state.pop(sid)
    else:
        text = str(error)[:300]
        old = state.get(sid, {})
        yesterday = (dt.date.today() - dt.timedelta(days=1)).isoformat()
        days = old.get("days", 0) if old.get("date") == today else (old.get("days", 0) + 1 if old.get("date") == yesterday else 1)
        state[sid] = {"date": today, "days": max(days, 1), "error": text,
                      "hard": any(x in text.lower() for x in HARD_ERRORS)}
    SENDER_STATE.write_text(json.dumps(state, indent=2), encoding="utf-8")


def hard_failed_today(acct):
    s = load_sender_state().get(sender_id(acct))
    return bool(s and s.get("hard") and s.get("date") == dt.date.today().isoformat())


def load_auto_overrides():
    try:
        return json.loads(AUTO_OVERRIDES.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def warmup_settings(cfg):
    return {**WARMUP_DEFAULTS, **cfg.get("warmup_restart", {})}


def restart_warmup(cfg, acct, reason):
    """A mailbox Gmail is limiting (or that bounces a lot) goes back to 5/day for a week
    and then climbs again by itself. Never twice inside the same 5/day week."""
    if acct.get("brevo_key_file") or not acct.get("smtp"):
        return False
    w = warmup_settings(cfg)
    today = dt.date.today()
    if acct.get("ramp_start"):
        started = dt.date.fromisoformat(acct["ramp_start"])
        if (today - started).days < len(w["daily_ramp"]):
            return False
    start = today + dt.timedelta(days=1)
    data = load_auto_overrides()
    data[sender_id(acct)] = {
        "_note": f"auto warm-up restart {today.isoformat()}: {reason}",
        "ramp_start": start.isoformat(), "daily_ramp": w["daily_ramp"],
        "weekly_ramp": w["weekly_ramp"], "daily_limit": w["final_limit"]}
    AUTO_OVERRIDES.write_text(json.dumps(data, indent=2), encoding="utf-8")
    acct.update({k: v for k, v in data[sender_id(acct)].items() if not k.startswith("_")})
    log(f"WARM-UP RESTART {sender_id(acct)}: {reason} -> {w['daily_ramp'][0]}/day from {start}, then climbs again")
    return True


def check_sender_health(cfg, db):
    """Bounce rate per mailbox over the last few days; too high -> restart its warm-up."""
    w = warmup_settings(cfg)
    since = (dt.datetime.now() - dt.timedelta(days=w["window_days"])).isoformat(timespec="seconds")
    for acct in accounts(cfg):
        if acct.get("ramp_start"):
            # Only judge mail sent since the last restart.
            since_a = max(since, acct["ramp_start"])
        else:
            since_a = since
        total, bounced = db.execute(
            "SELECT COUNT(*), COALESCE(SUM(status='bounced'),0) FROM leads WHERE sent_at>=? AND sender=?",
            (since_a, sender_id(acct))).fetchone()
        if total >= w["min_sent"] and bounced / total >= w["bounce_rate"]:
            restart_warmup(cfg, acct, f"{bounced}/{total} bounced in the last {w['window_days']} days")


def auto_gmails(cfg, listed):
    """A new secrets/gmail5.txt (Gmail address on line 1, app password below) joins
    the rotation by itself with the usual warm-up; no config.json edit needed."""
    folder = HERE / cfg.get("auto_gmail_dir", "secrets")
    if not folder.is_dir():
        return []
    known = {a["email"].lower() for a in listed} | {cfg["sender"]["email"].lower()}
    known |= {(HERE / a["smtp"]["pass_file"]).resolve() for a in listed if a.get("smtp", {}).get("pass_file")}
    found = []
    for f in sorted(folder.glob("gmail*")):
        if not f.is_file() or f.resolve() in known:
            continue
        lines = [l.strip() for l in f.read_text(encoding="utf-8-sig").splitlines() if l.strip()]
        addr = next((l for l in lines if "@" in l), "").lower()
        if len(lines) < 2 or "@" in lines[-1] or not addr or addr in known:
            if not addr or addr not in known:
                log(f"auto gmail: skipped {f.name} (needs the Gmail address on line 1 and app password below)")
            continue
        known.add(addr)
        pass_file = str(f)
        found.append({
            "email": addr,
            "daily_limit": cfg.get("auto_gmail_daily_limit", 50),
            "weekly_ramp": cfg.get("auto_gmail_weekly_ramp", [10, 20, 35]),
            "smtp": {"host": "smtp.gmail.com", "port": 465, "user": addr, "pass_file": pass_file},
            "imap": {"host": "imap.gmail.com", "port": 993, "user": addr, "pass_file": pass_file},
        })
    return found


def assign_services(cfg, fixed, autos):
    """One service per mailbox. Mailboxes in config.json keep what they pitch; each new
    Gmail gets the next service in services.json no other mailbox has, and keeps it."""
    path = HERE / cfg.get("services_file", "services.json")
    if not path.exists():
        return
    services = json.loads(path.read_text(encoding="utf-8"))["services"]
    by_key = {s["key"]: s for s in services}
    for a in fixed:
        if a.get("service") in by_key and not a.get("templates"):
            a["templates"] = by_key[a["service"]]["templates"]
    store = HERE / cfg.get("assignments_file", "service_assignments.json")
    saved = json.loads(store.read_text(encoding="utf-8")) if store.exists() else {}
    taken = set(saved.values())
    for a in fixed:
        bodies = " ".join(t["body"] for t in (a.get("templates") or cfg["templates"]))
        taken.update(s["key"] for s in services if s["url"] in bodies)
    changed = False
    for a in autos:
        key = saved.get(a["email"])
        if key not in by_key:
            key = next((s["key"] for s in services if s["templates"] and s["key"] not in taken), None)
            if not key:
                log(f"services: no unused service left for {a['email']}, it will not send")
                a["daily_limit"] = 0
                continue
            saved[a["email"]] = key
            taken.add(key)
            changed = True
            log(f"services: {a['email']} now pitches {key}")
        a["service"] = key
        a["templates"] = by_key[key]["templates"]
    if changed:
        store.write_text(json.dumps(saved, indent=2), encoding="utf-8")


def sender_id(acct):
    # Brevo sends From hello@denwix.com too, so it is counted under its own id.
    return acct.get("id", acct["email"])


def account_limit(cfg, db, acct):
    """Warm-up: new mailboxes that jump straight to 50 land in spam."""
    limit = int(acct.get("daily_limit", 50))
    main = cfg["sender"]["email"]
    first = db.execute("SELECT MIN(sent_at) FROM leads WHERE sent_at IS NOT NULL AND COALESCE(sender,?)=?",
                       (main, sender_id(acct))).fetchone()[0]
    ramp = acct.get("weekly_ramp", [])
    if acct.get("ramp_start"):
        # Restarted warm-up: daily_ramp[day] for the first days, then weekly_ramp, then daily_limit.
        days = (dt.date.today() - dt.date.fromisoformat(acct["ramp_start"])).days
        daily = acct.get("daily_ramp", [])
        if days < 0:
            return min(limit, daily[0] if daily else (ramp[0] if ramp else limit))
        if days < len(daily):
            return min(limit, daily[days])
        week = (days - len(daily)) // 7
        return min(limit, ramp[week]) if week < len(ramp) else limit
    if not first:
        return min(limit, ramp[0]) if ramp else limit
    week = (dt.datetime.now() - dt.datetime.fromisoformat(first)).days // 7
    return min(limit, ramp[week]) if week < len(ramp) else limit


def account_sent_today(cfg, db, acct):
    today = dt.date.today().isoformat()
    return db.execute("SELECT COUNT(*) FROM leads WHERE sent_at LIKE ? AND COALESCE(sender,?)=?",
                      (today + "%", cfg["sender"]["email"], sender_id(acct))).fetchone()[0]


def daily_limit(cfg, db):
    return sum(account_limit(cfg, db, a) for a in accounts(cfg))


def sent_today(db):
    today = dt.date.today().isoformat()
    return db.execute("SELECT COUNT(*) FROM leads WHERE sent_at LIKE ?", (today + "%",)).fetchone()[0]


def bounce_rate_too_high(cfg, db):
    rows = db.execute("SELECT status FROM leads WHERE sent_at IS NOT NULL ORDER BY sent_at DESC LIMIT 200").fetchall()
    bounced = sum(r["status"] == "bounced" for r in rows)
    return len(rows) >= 20 and bounced / len(rows) > float(cfg.get("max_bounce_rate", 0.05))


def build_message(cfg, lead, acct):
    # A mailbox may pitch its own service with its own templates.
    tpl = random.choice(acct.get("templates") or cfg["templates"])
    clean = lambda s: " ".join((s or "").split())
    values = {"name": clean(lead["name"]), "domain": lead["domain"], "website": lead["website"]}
    fill = lambda text: re.sub(r"\{(\w+)\}", lambda m: values.get(m.group(1), m.group(0)), text)
    sender = cfg["sender"]
    msg = email.message.EmailMessage()
    msg["From"] = email.utils.formataddr((sender["name"], acct["email"]))
    if acct["email"] != sender["email"]:
        msg["Reply-To"] = sender["email"]
    msg["To"] = lead["email"]
    msg["Subject"] = fill(tpl["subject"])
    msg["Date"] = email.utils.formatdate(localtime=True)
    msg["Message-ID"] = email.utils.make_msgid(domain=acct["email"].split("@")[1])
    msg["List-Unsubscribe"] = f"<mailto:{sender['email']}?subject=unsubscribe>"
    # The footer is added here, not in the template, so it can't be edited away.
    contact = "".join(line + "\n" for line in sender.get("contact", []))
    footer = (f"\n\n--\n{sender['name']} | {sender['company']}\n{contact}{sender['postal_address']}\n\n"
              "Please do not reply to this email. To reach us, use only the email or WhatsApp above.\n"
              "You will not get another email from us. To have your address removed from our records, "
              "email the address above with the word \"unsubscribe\".\n")
    msg.set_content(fill(tpl["body"]).rstrip() + footer)
    return msg


def check_ready_to_send(cfg):
    problems = []
    if "CHANGE_ME" in json.dumps(cfg):
        problems.append("config.json still has CHANGE_ME values")
    if not cfg.get("send_enabled"):
        problems.append("send_enabled is false in config.json")
    vpn = vpn_problem(cfg)
    if vpn:
        problems.append(vpn)
    return problems


def vpn_problem(cfg):
    """None when we're on the home internet, else why not. Over a VPN Gmail sees logins
    from another country and locks the mailboxes, and many VPNs block the SMTP ports."""
    guard = cfg.get("network_guard", {})
    if not guard.get("enabled", True):
        return None
    countries = [c.upper() for c in guard.get("allowed_countries", ["PK"])]
    orgs = guard.get("allowed_orgs", [])
    for url in ("https://ipinfo.io/json", "https://ipapi.co/json/"):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=15) as res:
                info = json.load(res)
        except (OSError, ValueError):
            continue
        country = (info.get("country") or "").upper()
        org = f"{info.get('asn', '')} {info.get('org', '')}".strip()
        if country not in countries:
            return f"VPN on lagta hai (IP {info.get('ip')} {country} {org}), local internet par hi bhejte hain"
        if orgs and not any(o.lower() in org.lower() for o in orgs):
            return f"internet provider alag hai (IP {info.get('ip')} {org}), VPN to on nahi?"
        return None
    return "public IP check nahi ho saka (internet band?)"


MS_AUTH = "https://login.microsoftonline.com/consumers/oauth2/v2.0/"
MS_SCOPE = ("https://outlook.office.com/SMTP.Send https://outlook.office.com/IMAP.AccessAsUser.All "
            "offline_access")
_tokens = {}


def ms_post(endpoint, fields):
    req = urllib.request.Request(MS_AUTH + endpoint, data=urllib.parse.urlencode(fields).encode())
    try:
        with urllib.request.urlopen(req, timeout=30) as res:
            return json.load(res)
    except urllib.error.HTTPError as e:
        return json.loads(e.read() or b"{}")


def oauth_token(oauth_file):
    """Outlook.com refuses passwords, so it gets an access token from the saved refresh token."""
    if oauth_file in _tokens and _tokens[oauth_file][1] > time.time() + 120:
        return _tokens[oauth_file][0]
    path = HERE / oauth_file
    saved = json.loads(path.read_text(encoding="utf-8"))
    data = ms_post("token", {"client_id": saved["client_id"], "grant_type": "refresh_token",
                             "refresh_token": saved["refresh_token"], "scope": MS_SCOPE})
    if "access_token" not in data:
        raise smtplib.SMTPAuthenticationError(401, data.get("error_description", "token refresh failed"))
    if data.get("refresh_token"):
        saved["refresh_token"] = data["refresh_token"]
        path.write_text(json.dumps(saved), encoding="utf-8")
    _tokens[oauth_file] = (data["access_token"], time.time() + int(data.get("expires_in", 3600)))
    return data["access_token"]


def xoauth2(user, oauth_file):
    return f"user={user}auth=Bearer {oauth_token(oauth_file)}"


def cmd_outlook_login(email_addr, client_id, out_file):
    """One-time sign-in: prints a code, the owner enters it in a browser, the refresh token is saved."""
    code = ms_post("devicecode", {"client_id": client_id, "scope": MS_SCOPE})
    if "device_code" not in code:
        sys.exit("outlook-login: " + code.get("error_description", str(code)))
    print(code["message"], flush=True)
    deadline = time.time() + int(code.get("expires_in", 900))
    while time.time() < deadline:
        time.sleep(int(code.get("interval", 5)))
        data = ms_post("token", {"client_id": client_id, "device_code": code["device_code"],
                                 "grant_type": "urn:ietf:params:oauth:grant-type:device_code"})
        if "refresh_token" in data:
            (HERE / out_file).write_text(json.dumps({"email": email_addr, "client_id": client_id,
                                                     "refresh_token": data["refresh_token"]}), encoding="utf-8")
            print(f"outlook-login: saved {out_file}", flush=True)
            return
        if data.get("error") not in ("authorization_pending", "slow_down"):
            sys.exit("outlook-login: " + data.get("error_description", str(data)))
    sys.exit("outlook-login: code expired, run it again")


def smtp_connect(s):
    ctx = ssl.create_default_context()
    if int(s["port"]) == 465:
        server = smtplib.SMTP_SSL(s["host"], 465, timeout=60, context=ctx)
    else:
        server = smtplib.SMTP(s["host"], int(s["port"]), timeout=60)
        server.starttls(context=ctx)
    if s.get("oauth_file"):
        auth = xoauth2(s["user"], s["oauth_file"])
        server.ehlo()
        server.auth("XOAUTH2", lambda challenge=None: auth, initial_response_ok=True)
    else:
        server.login(s["user"], secret(s["pass_file"]))
    return server


def brevo_send(acct, msg):
    """Brevo's HTTP API with the key in brevo_key_file. A refused address raises
    SMTPRecipientsRefused like SMTP does; anything else stops Brevo for the day."""
    name, addr = email.utils.parseaddr(msg["From"])
    body = {"sender": {"name": name, "email": addr}, "to": [{"email": msg["To"]}],
            "subject": msg["Subject"], "textContent": msg.get_content(),
            "headers": {"List-Unsubscribe": msg["List-Unsubscribe"]}}
    if msg["Reply-To"]:
        body["replyTo"] = {"email": msg["Reply-To"]}
    # Cloudflare in front of Brevo refuses Python's default user agent.
    req = urllib.request.Request("https://api.brevo.com/v3/smtp/email", data=json.dumps(body).encode(),
                                 headers={"api-key": secret(acct["brevo_key_file"]), "accept": "application/json",
                                          "content-type": "application/json", "user-agent": USER_AGENT})
    try:
        urllib.request.urlopen(req, timeout=60).close()
    except urllib.error.HTTPError as e:
        detail = e.read().decode("utf-8", "replace")[:300]
        if e.code == 400 and "email is not valid in to" in detail.lower():
            raise smtplib.SMTPRecipientsRefused({msg["To"]: (e.code, detail)})
        raise OSError(f"Brevo HTTP {e.code}: {detail}")


def deliver(acct, msg):
    if acct.get("brevo_key_file"):
        brevo_send(acct, msg)
        return
    server = smtp_connect(acct["smtp"])
    try:
        server.send_message(msg)
    finally:
        # Gmail hangs up right after refusing a message; that must not hide its real reason.
        try:
            server.quit()
        except (smtplib.SMTPException, OSError):
            pass


def block_domain(domain):
    # Don't block major providers
    if any(p in domain for p in ["gmail.com", "yahoo.com", "outlook.com", "hotmail.com", "icloud.com"]):
        return
    path = HERE / "blocklist.txt"
    with open(path, "a", encoding="utf-8") as f:
        f.write(domain + "\n")
    log(f"send: BLOCKED {domain}")

_verifier = None
VERIFY_DEFAULT_SEND = ["valid", "catch_all", "unverified"]


def verifier(cfg):
    global _verifier
    if _verifier is None:
        _verifier = email_verifier.Verifier.from_config(cfg, HERE)
    return _verifier


def verify_precheck(cfg, db, lead):
    """A result that needs no network: a saved recent check, or a domain that bounced before."""
    addr = lead["email"].lower()
    host = addr.rpartition("@")[2]
    if host not in email_verifier.FREE_PROVIDERS and db.execute(
            "SELECT 1 FROM leads WHERE status='bounced' AND (domain=? OR email LIKE ?)",
            (host, "%@" + host)).fetchone():
        return {"email": addr, "status": "invalid", "reason": "domain_bounced_before"}
    if lead["verified_at"] and lead["verify_status"] not in (None, "unknown", "unverified"):
        age = dt.datetime.now() - dt.datetime.fromisoformat(lead["verified_at"])
        if age.days < int(cfg.get("verify", {}).get("recheck_days", 14)):
            return {"email": addr, "status": lead["verify_status"], "reason": lead["verify_reason"]}
    return None


def verify_apply(cfg, db, lead, res, quiet=False):
    """Saves the check and returns True if the lead may be mailed now. Dead addresses
    become 'invalid', ones the policy doesn't allow become 'risky'; 'unknown'
    (greylisting, DNS timeout) stays ready and is checked again next run."""
    allowed = set(cfg.get("verify", {}).get("send_statuses", VERIFY_DEFAULT_SEND))
    status = res["status"]
    new = lead["status"]
    if status == "invalid":
        new = "invalid"
    elif status != "unknown" and status not in allowed:
        new = "risky"
    db.execute("UPDATE leads SET status=?, verify_status=?, verify_reason=?, verified_at=? WHERE domain=?",
               (new, status, res.get("reason", ""), dt.datetime.now().isoformat(timespec="seconds"), lead["domain"]))
    db.commit()
    if not quiet or new != "ready":
        detail = f" | {res['detail'][:120]}" if res.get("detail") and status in ("invalid", "unknown") else ""
        log(f"  verify {status:<10} {lead['email']}  ({res.get('reason', '')}){detail}")
    return new == "ready" and status != "unknown"


def verify_lead(cfg, db, lead):
    if not cfg.get("verify", {}).get("enabled", True):
        return True
    res = verify_precheck(cfg, db, lead) or verifier(cfg).check(lead["email"])
    return verify_apply(cfg, db, lead, res, quiet=True)


def cmd_verify(cfg, db, recheck=False):
    """Checks every ready lead ahead of the send, several at a time."""
    if not cfg.get("verify", {}).get("enabled", True):
        log("verify: disabled in config.json")
        return
    if recheck:
        n = db.execute("UPDATE leads SET status='ready', verified_at=NULL WHERE status='risky'").rowcount
        db.commit()
        log(f"verify: {n} risky leads put back to be checked again")
    leads = db.execute("SELECT * FROM leads WHERE status='ready' ORDER BY found_at").fetchall()
    todo = []
    for lead in leads:
        pre = verify_precheck(cfg, db, lead)
        if pre:
            verify_apply(cfg, db, lead, pre, quiet=True)
        else:
            todo.append(lead)
    v = verifier(cfg)
    if v.smtp and not v.remote_url and not email_verifier.port25_open():
        log("verify: port 25 is blocked on this PC - mailboxes can't be checked, only domains. "
            "Set verify.remote_url to a VPS running email_verifier.py serve")
    log(f"verify: checking {len(todo)} of {len(leads)} ready leads")
    for lead, res in zip(todo, v.check_many([l["email"] for l in todo])):
        verify_apply(cfg, db, lead, res, quiet=True)
    counts = db.execute("SELECT verify_status, COUNT(*) c FROM leads WHERE status IN ('ready','invalid','risky') "
                        "AND verified_at IS NOT NULL GROUP BY verify_status").fetchall()
    log("verify: " + ", ".join(f"{r['verify_status']}={r['c']}" for r in counts)
        + f" | ready to send: {count_ready(db)}")


def send_lock():
    """Only one send at a time: the 1 PM pipeline, the 2 PM run and the hourly retry
    would otherwise pick the same 'ready' leads and mail them twice. Windows drops the
    lock by itself if the process dies."""
    f = open(HERE / "send.lock", "a+")
    try:
        import msvcrt
        f.seek(0)
        msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
    except ImportError:
        pass
    except OSError:
        f.close()
        return None
    return f


def locked_send(cfg, db, dry_run=False):
    lock = send_lock()
    if lock is None:
        log("send: another send is still running, skipping this one")
        return
    try:
        cmd_send(cfg, db, dry_run)
    finally:
        lock.close()


def cmd_retry(cfg, db):
    """Run every hour after the daily run: if some mailboxes couldn't send (SMTP port
    blocked, internet down, password problem), try the rest of today's emails again."""
    if not cfg.get("send_enabled") or cloud_backup.cloud_only_today():
        return
    due = sum(max(account_limit(cfg, db, a) - account_sent_today(cfg, db, a), 0)
              for a in accounts(cfg) if not hard_failed_today(a))
    if not due or not count_ready(db):
        return
    log(f"retry: {due} emails still due today, trying again")
    locked_send(cfg, db)


def cmd_send(cfg, db, dry_run=False):
    if not dry_run:
        problems = check_ready_to_send(cfg)
        if problems:
            log("send: NOT sending - " + "; ".join(problems))
            return
        if bounce_rate_too_high(cfg, db):
            log("send: STOPPED - bounce rate is too high, check the list before continuing")
            return
    if not dry_run and cloud_backup.cloud_only_today():
        log("send: cloud-only day - the PC doesn't send today, the Gmail mailboxes send from 5 PM")
        return
    if not dry_run and cloud_backup.claim(log) == "cloud":
        log("send: the cloud backup has already taken over today's emails (PC was off) - not sending")
        return
    if not dry_run:
        try:
            check_sender_health(cfg, db)
        except Exception as e:
            log(f"health check failed, continuing: {e}")
    load_dnc(cfg)
    rooms = [(a, 0 if hard_failed_today(a) else max(account_limit(cfg, db, a) - account_sent_today(cfg, db, a), 0))
             for a in accounts(cfg)]
    # Take turns between mailboxes so each one's mail is spread over the run;
    # "send_last" senders (Brevo) start only after the others are done.
    first = [(a, r) for a, r in rooms if not a.get("send_last")]
    last = [(a, r) for a, r in rooms if a.get("send_last")]
    queue = [a for group in (first, last) for i in range(max([r for _, r in group], default=0))
             for a, r in group if i < r]
    if dry_run:
        queue = queue[:3]
    if not queue:
        log("send: today's limit already reached")
        return
    leads = []
    for lead in db.execute("SELECT * FROM leads WHERE status='ready' ORDER BY found_at").fetchall():
        if len(leads) == len(queue):
            break
        if lead["email"].lower() in DNC:
            # Already mailed before (Drive list or blocklist): never mail it again.
            db.execute("UPDATE leads SET status='duplicate' WHERE domain=?", (lead["domain"],))
            db.commit()
            continue
        # Never send to an address that hasn't passed the verifier: bounces get mailboxes blocked.
        if not verify_lead(cfg, db, lead):
            continue
        leads.append(lead)
    if dry_run:
        for lead, acct in zip(leads, queue):
            print("-" * 60 + "\n" + build_message(cfg, lead, acct).as_string())
        log(f"dry run: {len(leads)} shown, nothing sent")
        return
    if not leads:
        log("send: no leads ready")
        return
    delay = cfg.get("delay_seconds", [60, 240])
    sent = 0
    failed = set()
    checked = time.time()
    for n, (lead, acct) in enumerate(zip(leads, queue)):
        if sender_id(acct) in failed:
            continue
        # A VPN can be switched on halfway through the run, so look again every few minutes.
        if time.time() - checked > 300:
            vpn = vpn_problem(cfg)
            if vpn:
                log(f"send: stopping - {vpn}; the hourly retry sends the rest")
                break
            checked = time.time()
        msg = build_message(cfg, lead, acct)
        try:
            deliver(acct, msg)
        except smtplib.SMTPRecipientsRefused:
            db.execute("UPDATE leads SET status='bounced', sent_at=?, sender=? WHERE domain=?",
                       (dt.datetime.now().isoformat(timespec="seconds"), sender_id(acct), lead["domain"]))
            db.commit()
            record_sent(cfg, lead["email"])
            block_domain(lead["domain"])
            cloud_backup.note_sent(log, lead["email"], acct["email"])
            continue
        except (smtplib.SMTPException, OSError) as e:
            log(f"send: {sender_id(acct)} problem, stopping it for today: {e}")
            failed.add(sender_id(acct))
            note_sender_result(acct, e)
            if any(x in str(e).lower() for x in LIMIT_ERRORS):
                restart_warmup(cfg, acct, f"provider limit: {str(e)[:120]}")
            time.sleep(30) # Wait and retry logic
            continue
        db.execute("UPDATE leads SET status='sent', sent_at=?, subject=?, sender=? WHERE domain=?",
                   (dt.datetime.now().isoformat(timespec="seconds"), msg["Subject"], sender_id(acct), lead["domain"]))
        db.commit()
        record_sent(cfg, lead["email"])
        if sender_id(acct) in load_sender_state():
            note_sender_result(acct)
        sent += 1
        log(f"  sent {sent}/{len(leads)}  {lead['email']}  via {sender_id(acct)}")
        if cloud_backup.note_sent(log, lead["email"], acct["email"]) == "cloud":
            log("send: stopping - the cloud backup took over today (the PC was silent too long)")
            break
        if cloud_backup.offline_too_long():
            log("send: stopping - cloud hub unreachable for 90 min; retry continues later")
            break
        # delay_seconds is the gap per mailbox; with turns taken, the run-wide gap is shorter.
        active = max(len({sender_id(a) for a in queue[n + 1:len(leads)]} - failed), 1)
        time.sleep(random.uniform(delay[0], delay[1]) / active)
    log(f"send: {sent} sent in this run")


def is_outbound_block(text):
    """Gmail blocked our own mailbox from sending; the recipient address may be fine."""
    return "message blocked" in text and "support.google.com/mail/answer/69585" in text


def message_text(msg):
    parts = msg.walk() if msg.is_multipart() else [msg]
    out = []
    for part in parts:
        if part.get_content_maintype() in ("text", "message") and not part.is_multipart():
            payload = part.get_payload(decode=True) or b""
            out.append(payload.decode("utf-8", "replace"))
    return "\n".join(out)


def cmd_sync(cfg, db):
    vpn = vpn_problem(cfg)
    if vpn:
        log(f"sync: skipped - {vpn}")
        return
    for acct in accounts(cfg):
        if acct.get("imap"):
            try:
                sync_mailbox(cfg, db, acct)
            except Exception as e:
                db.rollback()
                log(f"sync {acct['email']}: failed, will try next run: {e}")
    check_sender_health(cfg, db)


def sync_mailbox(cfg, db, acct):
    """Marks replies and bounces. Read-only: nothing is flagged as read."""
    i = acct["imap"]
    # Replies go to the main mailbox; an extra mailbox only receives its own bounces.
    only_bounces = () if acct["email"] == cfg["sender"]["email"] else ("FROM", "mailer-daemon")
    since = (dt.date.today() - dt.timedelta(days=30)).strftime("%d-%b-%Y")
    conn = imaplib.IMAP4_SSL(i["host"], int(i.get("port", 993)), timeout=60)
    try:
        if i.get("oauth_file"):
            auth = xoauth2(i["user"], i["oauth_file"]).encode()
            conn.authenticate("XOAUTH2", lambda _: auth)
        else:
            conn.login(i["user"], secret(i["pass_file"]))
        conn.select("INBOX", readonly=True)
        _, data = conn.search(None, "SINCE", since, *only_bounces)
        ids = data[0].split()
        contacted = {r["email"]: r["domain"] for r in db.execute(
            "SELECT email,domain FROM leads WHERE status IN ('sent','replied','bounced') AND email IS NOT NULL")}
        replies = bounces = 0
        bounced_domains, replied_domains = set(), set()
        for mid in ids:
            _, parts = conn.fetch(mid, "(BODY.PEEK[])")
            if not parts or not isinstance(parts[0], tuple):
                continue
            msg = email.message_from_bytes(parts[0][1])
            sender = email.utils.parseaddr(msg.get("From", ""))[1].lower()
            if re.match(r"(mailer-daemon|postmaster)@", sender):
                text = message_text(msg).lower()
                # Gmail refusing to send from our mailbox ("Message blocked") is not a bad address.
                if is_outbound_block(text):
                    continue
                for addr, domain in contacted.items():
                    if addr in text:
                        bounced_domains.add(domain)
            elif sender in contacted:
                replied_domains.add(contacted[sender])
        # Write only after the slow IMAP reading, so the database is locked for a moment, not minutes.
        for domain in bounced_domains:
            bounces += db.execute("UPDATE leads SET status='bounced' WHERE domain=? AND status='sent'",
                                  (domain,)).rowcount
        for domain in replied_domains:
            replies += db.execute("UPDATE leads SET status='replied' WHERE domain=? AND status='sent'",
                                  (domain,)).rowcount
        db.commit()
    finally:
        conn.logout()
    log(f"sync {acct['email']}: {replies} new replies, {bounces} new bounces")


def cmd_status(cfg, db):
    for row in db.execute("SELECT status, COUNT(*) c FROM leads GROUP BY status ORDER BY c DESC"):
        print(f"{row['status']:<16}{row['c']}")
    for a in accounts(cfg):
        print(f"{a['email']}: {account_sent_today(cfg, db, a)} / {account_limit(cfg, db, a)} today")


def main():
    # pythonw (hidden daily task) has no console, so everything goes to the log.
    if sys.stdout is None:
        sys.stdout = sys.stderr = open(HERE / "outreach.log", "a", encoding="utf-8", buffering=1)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["run", "find", "harvest", "verify", "send", "retry", "sync", "status",
                                       "outlook-login", "cloud"])
    ap.add_argument("--target", type=int, default=2000, help="harvest: stop at this many verified ready leads")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--recheck", action="store_true", help="verify: check 'risky' leads again")
    ap.add_argument("--email")
    ap.add_argument("--client-id")
    ap.add_argument("--out", default="secrets/outlook1.json")
    ap.add_argument("--config", default=str(HERE / "config.json"))
    args = ap.parse_args()
    if args.command == "outlook-login":
        if not (args.email and args.client_id):
            sys.exit("outlook-login needs --email and --client-id")
        cmd_outlook_login(args.email, args.client_id, args.out)
        return
    cfg = load_config(args.config)
    db = open_db(HERE / cfg.get("database", "leads.db"))
    if args.command == "run":
        for step in (cmd_sync, cmd_find):
            try:
                step(cfg, db)
            except (OSError, imaplib.IMAP4.error, urllib.error.HTTPError) as e:
                log(f"{step.__name__}: failed, continuing: {e}")
        locked_send(cfg, db)
    elif args.command == "send":
        locked_send(cfg, db, args.dry_run)
    elif args.command == "cloud":
        cloud_backup.cmd_cloud(sys.modules[__name__], cfg, db)
    elif args.command == "retry":
        cmd_retry(cfg, db)
    elif args.command == "verify":
        cmd_verify(cfg, db, args.recheck)
    elif args.command == "harvest":
        cmd_harvest(cfg, db, args.target)
    else:
        {"find": cmd_find, "sync": cmd_sync, "status": cmd_status}[args.command](cfg, db)


if __name__ == "__main__":
    main()
