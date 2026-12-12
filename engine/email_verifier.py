#!/usr/bin/env python3
"""Self-hosted email verifier. Standard library only, no API, no monthly fee.

Checks, in order, stopping at the first one that decides:
  1. syntax          RFC 5321 lengths, allowed characters, real-looking TLD
  2. typo            gmial.com, hotmal.com ... (suggests the right domain)
  3. disposable      mailinator, yopmail ... (+ your own disposable_domains.txt)
  4. DNS             domain exists, has MX, MX is not a null MX (RFC 7505),
                     MX hosts resolve to public IPs
  5. SMTP mailbox    connects to the MX on port 25 and asks RCPT TO for the address,
                     then for a random address on the same domain (catch-all test).
                     Nothing is ever sent: the session ends before DATA.

Results (status):
  valid       mailbox exists
  catch_all   the domain accepts every address, mailbox can't be proven
  unverified  domain is fine but the SMTP step could not run (port 25 blocked here
              and no remote verifier set)
  risky       domain has no MX record (mail would go to its web server)
  invalid     will bounce: bad syntax, typo, disposable, dead domain, no mailbox
  unknown     temporary (greylisting, DNS timeout, our IP refused) - try again later

Most home internet connections block port 25. Then run this same file on any VPS
that allows port 25 and point the local copy at it (config.json "verify.remote_url"):

  python email_verifier.py serve --port 8025 --token-file token.txt \
      --mail-from verify@yourdomain.com --helo vps-hostname.yourdomain.com

Command line:
  python email_verifier.py check a@b.com c@d.com      verify addresses
  python email_verifier.py file list.txt --out r.csv   verify every address in a file
  python email_verifier.py probe                       is port 25 open from here?
  python email_verifier.py serve ...                   remote verifier (see above)
"""
import argparse
import concurrent.futures
import csv
import hmac
import http.server
import ipaddress
import json
import os
import random
import re
import smtplib
import socket
import ssl
import string
import struct
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent

FREE_PROVIDERS = {
    "gmail.com", "googlemail.com", "yahoo.com", "yahoo.co.uk", "yahoo.fr", "ymail.com",
    "outlook.com", "hotmail.com", "hotmail.co.uk", "hotmail.fr", "live.com", "live.co.uk",
    "msn.com", "aol.com", "icloud.com", "me.com", "mac.com", "gmx.com", "gmx.de", "gmx.net",
    "web.de", "mail.com", "proton.me", "protonmail.com", "zoho.com", "yandex.com",
    "orange.fr", "free.fr", "sfr.fr", "laposte.net", "wanadoo.fr", "btinternet.com",
    "sky.com", "virginmedia.com", "talktalk.net", "ziggo.nl", "telenet.be", "skynet.be",
}

TYPOS = {
    "gmial.com": "gmail.com", "gmai.com": "gmail.com", "gmal.com": "gmail.com",
    "gamil.com": "gmail.com", "gnail.com": "gmail.com", "gmaill.com": "gmail.com",
    "gmail.co": "gmail.com", "gmail.con": "gmail.com", "gmail.cm": "gmail.com",
    "gmail.om": "gmail.com", "gmali.com": "gmail.com", "gmaik.com": "gmail.com",
    "hotmial.com": "hotmail.com", "hotmai.com": "hotmail.com", "hotmal.com": "hotmail.com",
    "hotmil.com": "hotmail.com", "hotmail.con": "hotmail.com", "hotmail.co": "hotmail.com",
    "hotamil.com": "hotmail.com", "yahooo.com": "yahoo.com", "yaho.com": "yahoo.com",
    "yahoo.con": "yahoo.com", "yhoo.com": "yahoo.com", "outlok.com": "outlook.com",
    "outllook.com": "outlook.com", "outlook.con": "outlook.com", "otlook.com": "outlook.com",
    "iclod.com": "icloud.com", "icloud.co": "icloud.com", "icoud.com": "icloud.com",
}
BAD_TLDS = {"con", "cmo", "comm", "cpm", "vom", "xom", "ocm", "coom", "co.ukk", "couk"}

DISPOSABLE = {
    "mailinator.com", "guerrillamail.com", "guerrillamail.net", "sharklasers.com",
    "10minutemail.com", "10minutemail.net", "tempmail.com", "temp-mail.org", "temp-mail.io",
    "yopmail.com", "yopmail.fr", "trashmail.com", "trashmail.de", "getnada.com", "nada.email",
    "dispostable.com", "maildrop.cc", "throwawaymail.com", "fakeinbox.com", "mintemail.com",
    "mohmal.com", "emailondeck.com", "mailnesia.com", "mytemp.email", "tempail.com",
    "tempr.email", "discard.email", "spamgourmet.com", "mailcatch.com", "inboxkitten.com",
    "burnermail.io", "33mail.com", "getairmail.com", "mailpoof.com", "moakt.com",
    "tmpmail.org", "tmpmail.net", "emailfake.com", "crazymailing.com", "spambox.us",
}

# Booking-system aliases (OpenTable, ResDiary ...) die with the subscription. In our own
# send history reservations@ bounced 20% and bookings@ 11%, against 4% for info@.
RISKY_LOCALS = {
    "reservations", "reservation", "reserve", "reservas", "reserva", "reservierung",
    "reserveringen", "reservering", "reservaties", "bookings", "booking", "book", "bookatable",
    "tablebookings", "tables", "booktable",
}

LOCAL_RE = re.compile(r"^[A-Za-z0-9!#$%&'*+/=?^_`{|}~-]+(\.[A-Za-z0-9!#$%&'*+/=?^_`{|}~-]+)*$")
LABEL_RE = re.compile(r"^[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?$")
TLD_RE = re.compile(r"^([a-z]{2,63}|xn--[a-z0-9-]{1,59})$")

# A 5xx reply that names the mailbox means it does not exist ...
NO_MAILBOX = re.compile(r"5\.1\.[0-6]|5\.4\.1|5\.2\.1|user unknown|unknown user|no such user|"
                        r"does not exist|doesn't exist|not exist|no mailbox|mailbox unavailable|"
                        r"mailbox not found|recipient not found|invalid recipient|unknown recipient|"
                        r"recipient rejected|address rejected|user not found|no such recipient|"
                        r"account (is )?disabled|account has been disabled|inactive|unrouteable|"
                        r"not a valid mailbox|invalid mailbox|undeliverable", re.I)
MAILBOX_FULL = re.compile(r"5\.2\.2|quota|mailbox (is )?full|over ?quota|insufficient storage", re.I)
# ... while one that talks about our IP or policy says nothing about the mailbox.
WE_ARE_BLOCKED = re.compile(r"spamhaus|blocklist|blacklist|block ?list|black ?list|\blisted\b|\brbl\b|"
                            r"reputation|banned|\bblocked\b|client host|not allowed|"
                            r"dynamic|residential|ptr|reverse dns|rdns|helo|too many|rate limit|"
                            r"try again later|spf|5\.7\.\d", re.I)

DNS_SERVERS = ["1.1.1.1", "8.8.8.8", "9.9.9.9", "1.0.0.1"]
DOH_SERVERS = ["https://cloudflare-dns.com/dns-query", "https://dns.google/resolve"]
T_A, T_CNAME, T_MX, T_AAAA = 1, 5, 15, 28


class DNSError(Exception):
    pass


# ----------------------------------------------------------------- DNS (stdlib)

def _encode_name(name):
    out = b""
    for label in name.rstrip(".").split("."):
        raw = label.encode("ascii")
        if not raw or len(raw) > 63:
            raise DNSError(f"bad label in {name}")
        out += bytes([len(raw)]) + raw
    return out + b"\0"


def _read_name(data, pos):
    labels, end, hops = [], None, 0
    while True:
        n = data[pos]
        if n & 0xC0 == 0xC0:
            if end is None:
                end = pos + 2
            pos = ((n & 0x3F) << 8) | data[pos + 1]
            hops += 1
            if hops > 30:
                raise DNSError("compression loop")
            continue
        if n == 0:
            pos += 1
            break
        labels.append(data[pos + 1:pos + 1 + n].decode("ascii", "replace"))
        pos += 1 + n
    return ".".join(labels).lower(), (end if end is not None else pos)


def _recv_exact(sock, n):
    buf = b""
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise DNSError("short TCP reply")
        buf += chunk
    return buf


def _ask(name, qtype, server, tcp, timeout=4):
    qid = random.randint(0, 0xFFFF)
    query = struct.pack(">HHHHHH", qid, 0x0100, 1, 0, 0, 0) + _encode_name(name) + struct.pack(">HH", qtype, 1)
    if tcp:
        with socket.create_connection((server, 53), timeout) as s:
            s.sendall(struct.pack(">H", len(query)) + query)
            data = _recv_exact(s, struct.unpack(">H", _recv_exact(s, 2))[0])
    else:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.settimeout(timeout)
            s.sendto(query, (server, 53))
            deadline = time.time() + timeout
            while True:
                data, _ = s.recvfrom(4096)
                if data[:2] == query[:2]:
                    break
                if time.time() > deadline:
                    raise socket.timeout()
    flags, qd, an = struct.unpack(">HHH", data[2:8])
    rcode, truncated = flags & 0xF, bool(flags & 0x0200)
    if truncated and not tcp:
        return _ask(name, qtype, server, True, timeout)
    pos = 12
    for _ in range(qd):
        _, pos = _read_name(data, pos)
        pos += 4
    answers = []
    for _ in range(an):
        _, pos = _read_name(data, pos)
        rtype, _, _, rdlen = struct.unpack(">HHIH", data[pos:pos + 10])
        pos += 10
        rd = data[pos:pos + rdlen]
        if rtype == T_MX:
            answers.append((T_MX, (struct.unpack(">H", rd[:2])[0], _read_name(data, pos + 2)[0])))
        elif rtype == T_A and rdlen == 4:
            answers.append((T_A, socket.inet_ntoa(rd)))
        elif rtype == T_AAAA and rdlen == 16:
            answers.append((T_AAAA, socket.inet_ntop(socket.AF_INET6, rd)))
        elif rtype == T_CNAME:
            answers.append((T_CNAME, _read_name(data, pos)[0]))
        pos += rdlen
    return rcode, answers


_dns_cache = {}
_dns_lock = threading.Lock()
_plain_dns_off_until = 0


def resolve(name, qtype):
    """(exists, [records of qtype]). exists is False only for NXDOMAIN.
    Raises DNSError when no resolver gives a usable answer."""
    key = (name.lower(), qtype)
    with _dns_lock:
        hit = _dns_cache.get(key)
        if hit and hit[0] > time.time():
            return hit[1]
    global _plain_dns_off_until
    last = None
    plain = DNS_SERVERS if time.time() > _plain_dns_off_until else []
    for server in plain:
        try:
            rcode, answers = _ask(name, qtype, server, False)
        except (OSError, DNSError, struct.error, IndexError) as e:
            last = e
            if server == plain[-1] and isinstance(e, OSError):
                # Every server timed out: port 53 is blocked, don't wait on it for every lookup.
                _plain_dns_off_until = time.time() + 600
            continue
        if rcode in (0, 3):
            result = (rcode == 0, [v for t, v in answers if t == qtype])
            with _dns_lock:
                _dns_cache[key] = (time.time() + 1800, result)
            return result
        last = DNSError(f"rcode {rcode}")
    # VPNs with DNS leak protection block port 53 even for split-tunnelled apps;
    # DNS over HTTPS goes out on 443 like any web page.
    for url in DOH_SERVERS:
        try:
            req = urllib.request.Request(f"{url}?name={urllib.parse.quote(name)}&type={qtype}",
                                         headers={"accept": "application/dns-json"})
            with urllib.request.urlopen(req, timeout=10) as res:
                data = json.load(res)
        except (OSError, ValueError) as e:
            last = e
            continue
        if data.get("Status") in (0, 3):
            answers = []
            for a in data.get("Answer", []):
                if a.get("type") != qtype:
                    continue
                v = a.get("data", "")
                if qtype == T_MX:
                    pref, _, host = v.partition(" ")
                    answers.append((int(pref), host.rstrip(".").lower()))
                else:
                    answers.append(v.rstrip(".").lower() if qtype == T_CNAME else v)
            result = (data["Status"] == 0, answers)
            with _dns_lock:
                _dns_cache[key] = (time.time() + 1800, result)
            return result
        last = DNSError(f"DoH status {data.get('Status')}")
    raise DNSError(f"DNS lookup failed for {name}: {last}")


def host_ips(host):
    _, v4 = resolve(host, T_A)
    if v4:
        return v4
    return resolve(host, T_AAAA)[1]


def public_ip(ip):
    try:
        return ipaddress.ip_address(ip).is_global
    except ValueError:
        return False


# ----------------------------------------------------------------- checks

def result(email, status, reason, detail="", **extra):
    out = {"email": email, "status": status, "reason": reason, "detail": detail[:300]}
    out.update(extra)
    return out


def check_syntax(email):
    """(local, ascii_domain) or a reason string."""
    if not email or len(email) > 254 or email.count("@") != 1:
        return "bad_syntax"
    local, domain = email.rsplit("@", 1)
    if not local or len(local) > 64 or not LOCAL_RE.match(local):
        return "bad_syntax"
    domain = domain.strip().rstrip(".").lower()
    try:
        domain = domain.encode("idna").decode("ascii")
    except UnicodeError:
        return "bad_domain"
    labels = domain.split(".")
    if len(labels) < 2 or not all(LABEL_RE.match(l) for l in labels) or not TLD_RE.match(labels[-1]):
        return "bad_domain"
    return local, domain


def load_disposable(folder=HERE):
    extra = set()
    path = Path(folder) / "disposable_domains.txt"
    if path.exists():
        extra = {l.strip().lower() for l in path.read_text(encoding="utf-8", errors="replace").splitlines()
                 if l.strip() and not l.startswith("#")}
    return DISPOSABLE | extra


def find_mx(domain):
    """(status_or_None, reason, [mx hosts]). None means the domain can receive mail."""
    try:
        exists, mx = resolve(domain, T_MX)
    except DNSError as e:
        return "unknown", "dns_timeout", [], str(e)
    if not exists:
        return "invalid", "domain_not_found", [], ""
    mx = sorted(mx)
    if mx and all(host in ("", ".") for _, host in mx):
        return "invalid", "null_mx_no_mail_accepted", [], ""
    hosts = [h for _, h in mx if h not in ("", ".")]
    if not hosts:
        # RFC 5321 "implicit MX": mail goes to the domain's own A record, which for a
        # restaurant site is a web server that refuses mail. Not safe to send.
        try:
            ips = host_ips(domain)
        except DNSError as e:
            return "unknown", "dns_timeout", [], str(e)
        if not ips:
            return "invalid", "no_mail_server", [], ""
        return "risky", "no_mx_record", [domain], ""
    good, bogus = [], 0
    for host in hosts[:5]:
        try:
            ips = host_ips(host)
        except DNSError:
            continue
        if ips and any(public_ip(ip) for ip in ips):
            good.append(host)
        elif ips:
            bogus += 1
    if good:
        return None, "", good, ""
    if bogus:
        return "invalid", "mx_points_to_private_ip", hosts, ""
    return "invalid", "mx_does_not_resolve", hosts, ""


# ----------------------------------------------------------------- SMTP

_p25 = None
_p25_lock = threading.Lock()


def port25_open():
    global _p25
    with _p25_lock:
        if _p25 is None:
            _p25 = False
            for host in ("gmail-smtp-in.l.google.com", "mx1.hostinger.com", "mx.zoho.com"):
                try:
                    socket.create_connection((host, 25), 8).close()
                    _p25 = True
                    break
                except OSError:
                    pass
        return _p25


_gate_lock = threading.Lock()
_gate_next = {}


def wait_turn(host, gap=2.0):
    """At most one connection per mail provider every `gap` seconds, so a list full of
    gmail.com addresses doesn't look like a dictionary attack."""
    key = ".".join(host.split(".")[-2:])
    with _gate_lock:
        now = time.time()
        start = max(now, _gate_next.get(key, 0))
        _gate_next[key] = start + gap
    if start > now:
        time.sleep(start - now)


def _session(host, helo, tls):
    s = smtplib.SMTP(timeout=20)
    code, msg = s.connect(host, 25)
    s._host = host  # connect() doesn't set it, and starttls needs it as server_hostname
    if code != 220:
        s.close()
        raise smtplib.SMTPConnectError(code, msg)
    s.ehlo(helo)
    if tls and s.has_extn("starttls"):
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        s.starttls(context=ctx)
        s.ehlo(helo)
    return s


def smtp_check(email, domain, hosts, mail_from, helo):
    last = ("unknown", "smtp_unreachable", "")
    for host in hosts[:3]:
        wait_turn(host)
        s = None
        try:
            try:
                s = _session(host, helo, True)
            except (ssl.SSLError, smtplib.SMTPException, ConnectionResetError, ValueError):
                s = _session(host, helo, False)
            code, msg = s.mail(mail_from)
            if code != 250:
                text = msg.decode("utf-8", "replace")
                return "unknown", "smtp_refused_sender", f"{code} {text}"
            code, msg = s.rcpt(email)
            text = f"{code} {msg.decode('utf-8', 'replace')}"
            if code in (250, 251):
                probe = "".join(random.choices(string.ascii_lowercase + string.digits, k=16))
                code2, _ = s.rcpt(f"{probe}@{domain}")
                if code2 in (250, 251):
                    return "catch_all", "accepts_all_addresses", text
                return "valid", "mailbox_exists", text
            if code >= 500:
                if MAILBOX_FULL.search(text):
                    return "invalid", "mailbox_full", text
                if NO_MAILBOX.search(text):
                    return "invalid", "mailbox_not_found", text
                if WE_ARE_BLOCKED.search(text):
                    return "unknown", "smtp_blocked_our_ip", text
                return "invalid", "mailbox_rejected", text
            return "unknown", "smtp_temporary_greylisted", text
        except (OSError, smtplib.SMTPException) as e:
            last = ("unknown", "smtp_unreachable", f"{host}: {type(e).__name__} {e}")
        finally:
            if s is not None:
                try:
                    s.quit()
                except (OSError, smtplib.SMTPException):
                    s.close()
    return last


# ----------------------------------------------------------------- verifier

def default_helo(mail_from):
    fqdn = socket.getfqdn()
    if "." in fqdn and not fqdn.endswith((".local", ".localdomain", ".lan", ".home")):
        return fqdn
    return mail_from.split("@")[-1]


class Verifier:
    def __init__(self, mail_from, helo=None, remote_url="", remote_token="", smtp=True, folder=HERE,
                 risky_locals=None):
        self.risky_locals = {l.lower() for l in (RISKY_LOCALS if risky_locals is None else risky_locals)}
        self.mail_from = mail_from
        self.helo = helo or default_helo(mail_from)
        self.remote_url = remote_url.rstrip("/")
        self.remote_token = remote_token
        self.smtp = smtp
        self.disposable = load_disposable(folder)

    @classmethod
    def from_config(cls, cfg, folder=HERE):
        v = cfg.get("verify", {})
        token = ""
        if v.get("remote_url") and v.get("remote_token_file"):
            lines = (Path(folder) / v["remote_token_file"]).read_text(encoding="utf-8-sig").split()
            token = lines[-1] if lines else ""
        return cls(mail_from=v.get("mail_from") or cfg["sender"]["email"], helo=v.get("helo"),
                   remote_url=v.get("remote_url", ""), remote_token=token,
                   smtp=v.get("smtp_check", True), folder=folder, risky_locals=v.get("risky_locals"))

    def check(self, email):
        email = (email or "").strip().strip("<>").strip()
        parsed = check_syntax(email)
        if isinstance(parsed, str):
            return result(email, "invalid", parsed)
        local, domain = parsed
        email = f"{local}@{domain}"
        if domain in TYPOS:
            return result(email, "invalid", "domain_typo", suggestion=f"{local}@{TYPOS[domain]}")
        tld = domain.split(".", 1)[-1] if domain.count(".") >= 2 else domain.rsplit(".", 1)[-1]
        if domain.rsplit(".", 1)[-1] in BAD_TLDS or tld in BAD_TLDS:
            return result(email, "invalid", "tld_typo")
        if domain in self.disposable or any(domain.endswith("." + d) for d in self.disposable):
            return result(email, "invalid", "disposable_domain")
        if local.lower() in self.risky_locals:
            return result(email, "risky", "booking_alias_often_dead")
        status, reason, hosts, detail = find_mx(domain)
        if status == "risky" and self.smtp and (self.remote_url or port25_open()):
            status = None  # no MX: let the SMTP step test the implicit A host
        if status:
            return result(email, status, reason, detail, mx=hosts)
        if not self.smtp:
            return result(email, "unverified", "smtp_check_disabled", mx=hosts)
        if self.remote_url:
            return self.remote_check(email, hosts)
        if not port25_open():
            return result(email, "unverified", "port25_blocked_here", mx=hosts)
        status, reason, detail = smtp_check(email, domain, hosts, self.mail_from, self.helo)
        return result(email, status, reason, detail, mx=hosts, smtp_checked=True)

    def remote_check(self, email, hosts):
        req = urllib.request.Request(self.remote_url + "/verify", data=json.dumps({"emails": [email]}).encode(),
                                     headers={"Content-Type": "application/json",
                                              "Authorization": f"Bearer {self.remote_token}"})
        try:
            with urllib.request.urlopen(req, timeout=120) as res:
                return json.load(res)["results"][0]
        except (OSError, ValueError, KeyError, IndexError) as e:
            return result(email, "unknown", "remote_verifier_unreachable", str(e), mx=hosts)

    def check_many(self, emails, workers=6):
        with concurrent.futures.ThreadPoolExecutor(workers) as pool:
            return list(pool.map(self.check, emails))


# ----------------------------------------------------------------- server

def serve(verifier, host, port, token):
    class Handler(http.server.BaseHTTPRequestHandler):
        def _send(self, code, body):
            data = json.dumps(body).encode()
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def _authorized(self):
            given = self.headers.get("Authorization", "").removeprefix("Bearer ").strip()
            return hmac.compare_digest(given.encode(), token.encode())

        def do_GET(self):
            if self.path != "/health":
                return self._send(404, {"error": "not found"})
            if not self._authorized():
                return self._send(401, {"error": "bad token"})
            self._send(200, {"ok": True, "port25": port25_open(), "helo": verifier.helo})

        def do_POST(self):
            if self.path != "/verify":
                return self._send(404, {"error": "not found"})
            if not self._authorized():
                return self._send(401, {"error": "bad token"})
            try:
                length = min(int(self.headers.get("Content-Length", 0)), 200_000)
                emails = json.loads(self.rfile.read(length))["emails"][:100]
            except (ValueError, KeyError, TypeError):
                return self._send(400, {"error": "send {\"emails\": [...]}"})
            self._send(200, {"results": verifier.check_many([str(e) for e in emails])})

        def log_message(self, fmt, *args):
            print(f"{time.strftime('%H:%M:%S')} {self.client_address[0]} {fmt % args}", flush=True)

    server = http.server.ThreadingHTTPServer((host, port), Handler)
    print(f"verifier listening on {host}:{port}  port25={'open' if port25_open() else 'BLOCKED'}  "
          f"helo={verifier.helo}  mail_from={verifier.mail_from}", flush=True)
    if not port25_open():
        print("WARNING: port 25 is blocked on this machine too, mailbox checks will not run", flush=True)
    server.serve_forever()


# ----------------------------------------------------------------- CLI

EMAIL_IN_TEXT = re.compile(r"[A-Za-z0-9._%+'-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}")


def print_results(results):
    for r in results:
        extra = f"  -> did you mean {r['suggestion']}" if r.get("suggestion") else ""
        print(f"{r['status']:<11} {r['email']:<45} {r['reason']}{extra}", flush=True)
        if r.get("detail") and r["status"] in ("invalid", "unknown"):
            print(f"{'':<11} {r['detail']}", flush=True)


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["check", "file", "probe", "serve"])
    ap.add_argument("items", nargs="*", help="addresses (check) or a file path (file)")
    ap.add_argument("--out", help="file: write results to this CSV")
    ap.add_argument("--config", default=str(HERE / "config.json"))
    ap.add_argument("--mail-from", help="MAIL FROM used in the SMTP check")
    ap.add_argument("--helo", help="EHLO name; on a VPS use its reverse-DNS hostname")
    ap.add_argument("--no-smtp", action="store_true", help="skip the mailbox step")
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=8025)
    ap.add_argument("--token-file", help="serve: file holding the shared secret")
    args = ap.parse_args()

    if args.command == "probe":
        print("port 25:", "OPEN - mailbox checks run from here" if port25_open()
              else "BLOCKED - use a VPS with 'serve' and set verify.remote_url")
        return

    cfg_path = Path(args.config)
    if args.command != "serve" and cfg_path.exists() and not args.mail_from:
        v = Verifier.from_config(json.loads(cfg_path.read_text(encoding="utf-8")), cfg_path.parent)
    else:
        v = Verifier(mail_from=args.mail_from or "verify@example.org", helo=args.helo)
    if args.helo:
        v.helo = args.helo
    if args.no_smtp:
        v.smtp = False

    if args.command == "serve":
        v.remote_url = ""  # the server always checks by itself
        token = os.environ.get("VERIFIER_TOKEN", "")
        if args.token_file:
            token = Path(args.token_file).read_text(encoding="utf-8").strip()
        if len(token) < 16:
            sys.exit("serve needs a token of 16+ characters (--token-file or VERIFIER_TOKEN), "
                     "otherwise anyone could use your server")
        if not args.mail_from:
            sys.exit("serve needs --mail-from (an address on a domain you own)")
        serve(v, args.host, args.port, token)
        return

    if args.command == "check":
        emails = args.items
    else:
        if len(args.items) != 1:
            sys.exit("file needs one file path")
        text = Path(args.items[0]).read_text(encoding="utf-8-sig", errors="replace")
        emails = list(dict.fromkeys(m.lower() for m in EMAIL_IN_TEXT.findall(text)))
        print(f"{len(emails)} unique addresses found", flush=True)
    if not emails:
        sys.exit("no addresses given")
    if v.smtp and not v.remote_url and not port25_open():
        print("note: port 25 is blocked here, so mailboxes can't be checked (status 'unverified'). "
              "Set verify.remote_url to a VPS running 'serve' for full checks.\n", flush=True)
    results = v.check_many(emails)
    print_results(results)
    counts = {}
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    print("\n" + ", ".join(f"{k}={n}" for k, n in sorted(counts.items())))
    if args.out:
        with open(args.out, "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, ["email", "status", "reason", "detail", "suggestion"], extrasaction="ignore")
            w.writeheader()
            w.writerows(results)
        print(f"saved {args.out}")


if __name__ == "__main__":
    main()
