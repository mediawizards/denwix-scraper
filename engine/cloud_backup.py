"""Cloud backup sender (Google Apps Script) - PC side.

When the PC is on it:
  - uploads the next days' planned emails per Gmail mailbox to the hub (plan),
  - claims the day before sending and reports every email it sends (claim / pcsent),
  - pulls the emails the cloud sent while the PC was off and marks them sent (cloudlog).
If the PC never claims a day, or goes silent for 2 hours, the hub lets each Gmail
mailbox's Apps Script send its own planned emails from 5 PM (see cloud_backup/Code.js).

Everything here is best effort: if secrets/cloud_hub.json is missing or the hub can't be
reached, the PC sends exactly as before.
"""
import datetime as dt
import hashlib
import json
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
HUB_FILE = HERE / "secrets" / "cloud_hub.json"
STATE_FILE = HERE / "cloud_state.json"
PLAN_DAYS = 7
OFFLINE_STOP_SECONDS = 90 * 60   # hub takes over after 2 h of silence; stop well before that


def hub():
    try:
        h = json.loads(HUB_FILE.read_text(encoding="utf-8"))
        return h if h.get("url") and h.get("key") else None
    except (OSError, ValueError):
        return None


def load_state():
    try:
        return json.loads(STATE_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def save_state(s):
    STATE_FILE.write_text(json.dumps(s, indent=1), encoding="utf-8")


def call(action, timeout=120, tries=3, **payload):
    h = hub()
    if not h:
        return None
    payload.update(action=action, key=h["key"])
    data = json.dumps(payload).encode("utf-8")
    last = None
    for attempt in range(tries):
        try:
            req = urllib.request.Request(h["url"], data=data, headers={"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=timeout) as r:
                out = json.loads(r.read().decode("utf-8"))
            if not out.get("ok"):
                raise RuntimeError(out.get("error"))
            s = load_state()
            s["last_ok"] = time.time()
            save_state(s)
            return out
        except Exception as e:  # network, Google hiccup, "busy"
            last = e
            if attempt < tries - 1:
                time.sleep(5 * (attempt + 1))
    raise RuntimeError(f"cloud hub {action} failed: {last}")


def today():
    return dt.date.today().isoformat()


def cloud_only_today():
    """secrets/cloud_hub.json "cloud_only": ["YYYY-MM-DD"] - days the PC doesn't send and the
    cloud sends everything (from 5 PM, same as when the PC is off)."""
    h = hub()
    return bool(h) and today() in h.get("cloud_only", [])


# ------------------------------------------------------------------ during a PC send
def claim(log):
    """Returns 'pc', 'cloud', or None (hub not set up / unreachable -> send as before)."""
    if not hub():
        return None
    flush(log)
    try:
        owner = call("claim", date=today())["owner"]
        s = load_state()
        s["claimed"] = today()
        save_state(s)
        return owner
    except Exception as e:
        log(f"cloud: claim failed, sending anyway: {e}")
        return None


def note_sent(log, to, sender):
    """Report one email the PC sent. Returns 'cloud' if the cloud took the day over."""
    if not hub():
        return None
    s = load_state()
    q = s.setdefault("queue", [])
    q.append({"date": today(), "to": to.lower(), "sender": sender.lower()})
    save_state(s)
    return flush(log)


def flush(log):
    s = load_state()
    q = s.get("queue", [])
    if not q:
        return None
    owner = None
    for date in sorted({i["date"] for i in q}):
        items = [{"to": i["to"], "sender": i["sender"]} for i in q if i["date"] == date]
        try:
            owner = call("pcsent", timeout=60, tries=1, date=date, items=items)["owner"]
        except Exception as e:
            log(f"cloud: report failed, will retry: {e}")
            return None
        s = load_state()
        s["queue"] = [i for i in s.get("queue", []) if i["date"] != date]
        save_state(s)
    return owner


def offline_too_long():
    """True if the PC hasn't reached the hub for 90 min: the cloud may take over soon."""
    if not hub():
        return False
    s = load_state()
    # Only after the PC claimed today: then the hub is known to work, and the cloud could take over.
    if s.get("claimed") != today():
        return False
    return time.time() - s.get("last_ok", 0) > OFFLINE_STOP_SECONDS


# ------------------------------------------------------------------ hourly (autopilot)
def sync_back(o, cfg, db):
    """Marks the emails the cloud sent as sent in leads.db (and the Drive sent list)."""
    s = load_state()
    after = s.get("seq", 0)
    if "cloud_sent" not in s:
        # first run with this list: rebuild it from everything the hub still remembers
        old = call("cloudlog", after=0).get("records", [])
        s["cloud_sent"] = {r["to"].lower(): [r["date"], r["sender"]] for r in old if r["i"] <= after}
        save_state(s)
    out = call("cloudlog", after=after)
    recs = out.get("records", [])
    marked = 0
    cut = (dt.date.today() - dt.timedelta(days=10)).isoformat()
    s = load_state()
    cs = {k: v for k, v in s["cloud_sent"].items() if v[0] >= cut}
    for r in recs:
        cs[r["to"].lower()] = [r["date"], r["sender"]]
    s["cloud_sent"] = cs
    save_state(s)
    for r in recs:
        row = db.execute("SELECT domain FROM leads WHERE lower(email)=?", (r["to"].lower(),)).fetchone()
        if row:
            marked += db.execute(
                "UPDATE leads SET status='sent', sent_at=?, subject=?, sender=? "
                "WHERE domain=? AND status NOT IN ('sent','replied','bounced')",
                (r["ts"], r.get("subject"), r["sender"], row["domain"])).rowcount
        o.record_sent(cfg, r["to"])
    db.commit()
    s = load_state()
    s["seq"] = max(out.get("seq", after), after)
    save_state(s)
    if recs:
        o.log(f"cloud: {len(recs)} emails sent by the cloud backup, {marked} marked sent in leads.db")
    return len(recs)


def gmail_accounts(o, cfg):
    return [a for a in o.accounts(cfg)
            if "gmail.com" in a.get("smtp", {}).get("host", "") and int(a.get("daily_limit", 0) or 0) > 0]


def build_plans(o, cfg, db):
    o.load_dnc(cfg)
    allowed = set(cfg.get("verify", {}).get("send_statuses", o.VERIFY_DEFAULT_SEND))
    accts = gmail_accounts(o, cfg)
    # Same rules as the send loop, without one database search per lead.
    bounced = {r[0] for r in db.execute("SELECT domain FROM leads WHERE status='bounced'")}
    bounced |= {r[0].lower().rpartition("@")[2] for r in db.execute(
        "SELECT email FROM leads WHERE status='bounced' AND email IS NOT NULL")}
    check = cfg.get("verify", {}).get("enabled", True)
    leads, seen = [], set()
    for lead in db.execute("SELECT * FROM leads WHERE status='ready' ORDER BY found_at"):
        addr = lead["email"].lower()
        host = addr.rpartition("@")[2]
        if addr in o.DNC or addr in seen:
            continue
        if check and ((host not in o.email_verifier.FREE_PROVIDERS and host in bounced)
                      or lead["verify_status"] not in allowed):
            continue
        seen.add(addr)
        leads.append(lead)
    cloud_today = {}
    for to, (date, sender) in load_state().get("cloud_sent", {}).items():
        if date == today():
            cloud_today[sender] = cloud_today.get(sender, 0) + 1
    plans, pos, start = [], 0, dt.date.today()
    for n in range(PLAN_DAYS):
        date = (start + dt.timedelta(days=n)).isoformat()
        rooms = []
        for a in accts:
            limit = o.account_limit(cfg, db, a)
            # emails the cloud sent are counted by the hub itself; leave them out here
            already = (o.account_sent_today(cfg, db, a) - cloud_today.get(a["email"].lower(), 0)) if n == 0 else 0
            rooms.append((a, limit, already, max(limit - already, 0)))
        queue = [a for i in range(max([r for *_, r in rooms], default=0)) for a, _, _, r in rooms if i < r]
        items = {a["email"].lower(): [] for a in accts}
        for a in queue:
            if pos >= len(leads):
                break
            lead = leads[pos]
            pos += 1
            msg = o.build_message(cfg, lead, a)
            items[a["email"].lower()].append(
                {"to": lead["email"].lower(), "subject": str(msg["Subject"]), "body": msg.get_content()})
        for a, limit, already, _ in rooms:
            plans.append({"date": date, "sender": a["email"].lower(), "limit": limit, "already": already,
                          "name": cfg["sender"]["name"], "replyTo": cfg["sender"]["email"],
                          "items": items[a["email"].lower()]})
    return plans


def upload_plans(o, cfg, db):
    plans = build_plans(o, cfg, db)
    s = load_state()
    old = s.get("hashes", {})
    full = time.time() - s.get("full_upload", 0) > 20 * 3600
    new, todo = {}, []
    for p in plans:
        key = f"{p['date']}|{p['sender']}"
        # the body text of a template is random per build, so hash only what matters
        h = hashlib.sha1(json.dumps([p["limit"], p["already"], [i["to"] for i in p["items"]]]).encode()).hexdigest()
        new[key] = h
        if full or old.get(key) != h:
            todo.append(p)
    for date in sorted({p["date"] for p in todo}):
        call("plan", timeout=300, plans=[p for p in todo if p["date"] == date])
    s = load_state()
    s["hashes"] = new
    if full:
        s["full_upload"] = time.time()
    save_state(s)
    total = sum(len(p["items"]) for p in plans if p["date"] == today())
    if todo:
        o.log(f"cloud: uploaded {len(todo)} mailbox plans ({total} emails planned for today)")
    return len(todo)


def cmd_cloud(o, cfg, db):
    if not hub():
        o.log("cloud: not set up (secrets/cloud_hub.json missing)")
        return
    flush(o.log)
    sync_back(o, cfg, db)
    upload_plans(o, cfg, db)
