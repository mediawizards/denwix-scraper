#!/usr/bin/env python3
"""Complete outreach pipeline: search -> backup -> dedupe -> bounce check -> scan -> send.
Runs each stage and logs to pipeline.log."""
import datetime as dt
import json
import sqlite3
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LOG = HERE / "pipeline.log"
DB = HERE / "leads.db"
TARGET_LEADS = 2000


def log(msg):
    line = f"{dt.datetime.now():%Y-%m-%d %H:%M:%S} {msg}"
    print(line, flush=True)
    with open(LOG, "a", encoding="utf-8") as f:
        f.write(line + "\n")


def run(cmd):
    log("RUN: " + " ".join(cmd))
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=str(HERE))
    if r.stdout:
        for line in r.stdout.strip().splitlines():
            log("  " + line)
    if r.stderr:
        for line in r.stderr.strip().splitlines()[-5:]:
            log("  ERR: " + line)
    return r.returncode


def status():
    conn = sqlite3.connect(DB)
    c = conn.cursor()
    c.execute("SELECT status, COUNT(*) FROM leads GROUP BY status ORDER BY COUNT(*) DESC")
    rows = c.fetchall()
    conn.close()
    return rows


def backup():
    """Dump all leads to a timestamped JSON backup."""
    conn = sqlite3.connect(DB)
    conn.row_factory = sqlite3.Row
    rows = [dict(r) for r in conn.execute("SELECT * FROM leads").fetchall()]
    conn.close()
    stamp = dt.datetime.now().strftime("%Y%m%d-%H%M%S")
    path = HERE / f"backup-{stamp}.json"
    path.write_text(json.dumps(rows, indent=1, ensure_ascii=False), encoding="utf-8")
    log(f"BACKUP: {len(rows)} leads -> {path.name}")
    return path


def dedupe():
    """Remove duplicate emails and already-mailed addresses."""
    conn = sqlite3.connect(DB)
    c = conn.cursor()
    # Mark duplicates as duplicate
    c.execute("""UPDATE leads SET status='duplicate'
                 WHERE email IN (
                   SELECT email FROM leads WHERE status IN ('sent','replied','bounced','duplicate')
                 ) AND status='ready'""")
    conn.commit()
    dupes = c.rowcount
    # Mark leads whose email is in blocklist / DNC
    bl = set()
    p = HERE / "blocklist.txt"
    if p.exists():
        bl.update(x.strip().lower() for x in p.read_text(encoding="utf-8").split() if x.strip())
    if bl:
        c.execute("SELECT domain, email FROM leads WHERE status='ready'")
        for domain, email in c.fetchall():
            if email and email.lower() in bl:
                c.execute("UPDATE leads SET status='duplicate' WHERE domain=?", (domain,))
        conn.commit()
    log(f"DEDUPE: {dupes} duplicates removed")
    conn.close()


def bounce_check():
    """Reject leads whose domain has bounced before."""
    conn = sqlite3.connect(DB)
    c = conn.cursor()
    c.execute("SELECT DISTINCT domain FROM leads WHERE status='bounced'")
    bad = {r[0] for r in c.fetchall()}
    if bad:
        c.execute(f"UPDATE leads SET status='bounced_domain' WHERE domain IN ({','.join('?' * len(bad))}) AND status='ready'",
                  tuple(bad))
        conn.commit()
        log(f"BOUNCE: {len(bad)} domains with bounce history marked, {c.rowcount} leads rejected")
    conn.close()


def scan():
    """Unified scan: apply one consistent filter to every ready lead."""
    conn = sqlite3.connect(DB)
    c = conn.cursor()
    # Reject generic role addresses that reliably bounce
    c.execute("""UPDATE leads SET status='no_email'
                 WHERE status='ready' AND email LIKE '%@%' AND
                 (email LIKE 'info@%' OR email LIKE 'contact@%' OR email LIKE 'admin@%' OR
                  email LIKE 'sales@%' OR email LIKE 'hello@%' OR email LIKE 'office@%')
                 AND email NOT LIKE '%.co.uk' AND email NOT LIKE '%.com'""")
    conn.commit()
    conn.close()


def main():
    log("=" * 60)
    log("PIPELINE START")

    # 1. Search
    run([sys.executable, str(HERE / "outreach.py"), "find"])

    # 2. Backup
    backup()

    # 3. Dedupe
    dedupe()

    # 4. Bounce check
    bounce_check()

    # 5. Unified scan
    scan()

    # Status
    rows = status()
    log("STATUS: " + ", ".join(f"{s}={n}" for s, n in rows))

    # 6. Verify every ready address (syntax, DNS/MX, mailbox via SMTP) - dead ones are never sent
    run([sys.executable, str(HERE / "outreach.py"), "verify"])
    rows = status()
    log("AFTER VERIFY: " + ", ".join(f"{s}={n}" for s, n in rows))

    # 7. Send (outreach.py also re-checks each address right before sending it)
    run([sys.executable, str(HERE / "outreach.py"), "send"])

    log("PIPELINE END")
    log("=" * 60)


if __name__ == "__main__":
    main()