#!/usr/bin/env python3
"""Denwix backlink autopilot.

Every run: read replies/bounces -> take in new prospect lists -> find more prospects by itself ->
check each page (real page? links to a tool like ours? dead link? contact email?) ->
ChatGPT writes one short personal email -> send from admin@denwix.com (slow, daily cap) ->
one follow-up -> re-check pages for a won link -> write STATUS.txt.

Commands:  run | status | add <url> | preview | testmail
Stdlib only. Runs with the bundled ..\\python\\pythonw.exe.
"""
import concurrent.futures as cf
import csv
import datetime as dt
import email
import email.errors
import email.header
import email.message
import base64
import email.utils
import hashlib
import html
import http.server
import imaplib
import json
import math
import os
import random
import re
import secrets as pysecrets
import smtplib
import sqlite3
import ssl
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import urllib.robotparser
import webbrowser
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0 Safari/537.36"
MAX_BYTES = 1_500_000
EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}")
A_RE = re.compile(r"<a\s[^>]*?href\s*=\s*[\"']([^\"'#][^\"']*)[\"'][^>]*>(.*?)</a>", re.I | re.S)
FREE_MAIL = {"gmail.com", "yahoo.com", "outlook.com", "hotmail.com", "aol.com", "icloud.com", "proton.me",
             "protonmail.com", "gmx.de", "gmx.net", "web.de", "yandex.com", "mail.com", "live.com"}
ROLE_FIRST = ("editor", "info", "contact", "hello", "admin", "office", "team", "mail", "webmaster")
BAD_LOCAL = re.compile(r"^(no-?reply|do-?not-?reply|abuse|privacy|legal|dpo|gdpr|careers?|jobs?|hr|recruit\w*|"
                       r"postmaster|hostmaster|billing|example|test|your\w*|name|email|user|username|sales|press)$")
BAD_HOST = re.compile(r"(sentry|wixpress|example\.|domain\.|email\.com$|godaddy|squarespace|cloudflare|"
                      r"schema\.org|w3\.org|gravatar|wordpress\.org)")
BAD_SUFFIX = (".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".css", ".js", ".ico")
HOSTED = ("blogspot.com", "wordpress.com", "medium.com", "weebly.com", "github.io", "wixsite.com",
          "substack.com", "tumblr.com", "netlify.app", "vercel.app", "pages.dev", "google.com")
SPAM_RE = re.compile(r"/dir/|website-list|domain-list|domain[- /](report|research|part)|/stats/\d|backlink|"
                     r"seo-boost|link-?legion|casino|gambl|betting|baccarat|porn|payday|aged domains|"
                     r"related domains|/keyword/|webview|/u/[\w@.]+$|showthread|viewtopic|/forums?/|thread[-/]", re.I)
CONTACT_PATHS = ["contact", "contact-us", "about", "about-us", "kontakt", "contacto", "impressum"]
STOP_RE = re.compile(r"\b(unsubscribe|remove me|stop (emailing|contacting)|do not (email|contact)|not interested|"
                     r"spam|abmelden|darse de baja)\b", re.I)
LEGAL_SLUGS = ("privacy", "terms", "disclaimer", "refund", "contact", "about", "cookie", "sitemap", "checkout",
               "cart", "thank", "login", "account")
STOP_TOKENS = {"free", "tool", "tools", "online", "best", "generator", "maker", "checker", "converter", "the", "and",
               "for", "with", "your", "how", "what"}
FILE_RE = re.compile(r"\.(png|jpe?g|gif|webp|svg|pdf|zip|mp4|mp3|css|js|ico)(\?|$)", re.I)


def log(msg):
    line = f"{dt.datetime.now():%Y-%m-%d %H:%M:%S} {msg}"
    try:
        with open(HERE / "backlinks.log", "a", encoding="utf-8") as fh:
            fh.write(line + "\n")
    except OSError:
        pass
    try:
        print(line.encode("ascii", "replace").decode(), flush=True)
    except (OSError, ValueError, AttributeError):
        pass  # pythonw has no console


def load_cfg():
    cfg = json.loads((HERE / "config.json").read_text(encoding="utf-8"))
    if os.environ.get("DENWIX_CLOUD"):
        # GitHub Actions minutes are counted while we wait between emails: short sessions.
        cfg["session_minutes"] = int(os.environ.get("BL_SESSION_MIN", "15"))
        cfg["gap_seconds"] = [45, 90]
    return cfg


def secret(rel):
    lines = (HERE / rel).read_text(encoding="utf-8-sig").splitlines()
    return [x.strip() for x in lines if x.strip()][-1]


def load_state():
    try:
        return json.loads((HERE / "state.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def save_state(st):
    (HERE / "state.json").write_text(json.dumps(st, indent=1), encoding="utf-8")


def open_db():
    db = sqlite3.connect(HERE / "prospects.db", timeout=30)
    db.row_factory = sqlite3.Row
    db.execute("""CREATE TABLE IF NOT EXISTS p(
        id INTEGER PRIMARY KEY, url TEXT UNIQUE, domain TEXT, source TEXT, competitor_url TEXT, anchor TEXT,
        title TEXT, lang TEXT, context TEXT, dead_link TEXT, email TEXT, status TEXT DEFAULT 'new', reason TEXT,
        tool_url TEXT, subject TEXT, body TEXT, followup TEXT, msgid TEXT, sent_at TEXT, followup_at TEXT,
        reply TEXT, checked_at TEXT, won_at TEXT, created TEXT)""")
    db.commit()
    return db


def now():
    return dt.datetime.now().isoformat(timespec="seconds")


def host_of(url):
    return (urllib.parse.urlsplit(url).hostname or "").lower().removeprefix("www.")


def site_key(url):
    """One email per site: whole host on shared platforms, last two/three labels otherwise."""
    h = host_of(url)
    if any(h == x or h.endswith("." + x) for x in HOSTED):
        return h
    parts = h.split(".")
    if len(parts) >= 3 and len(parts[-1]) == 2 and parts[-2] in ("co", "com", "org", "net", "ac", "edu", "gov"):
        return ".".join(parts[-3:])
    return ".".join(parts[-2:])


def in_list(host, names):
    return any(host == n or host.endswith("." + n) for n in names)


def clean_url(url):
    return urllib.parse.quote(url.strip(), safe=":/?#[]@!$&'()*+,;=%~")


def fetch(url, timeout=20, want_html=True):
    req = urllib.request.Request(clean_url(url), headers={"User-Agent": UA, "Accept-Language": "en;q=0.9,*;q=0.5",
                                               "Accept": "text/html,application/xhtml+xml,*/*;q=0.8"})
    with urllib.request.urlopen(req, timeout=timeout) as res:
        if want_html and "html" not in res.headers.get("Content-Type", "html"):
            return ""
        raw = res.read(MAX_BYTES)
        return raw.decode(res.headers.get_content_charset() or "utf-8", "replace")


def curl(url, data=None, timeout=30):
    exe = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "curl.exe") if os.name == "nt" else "curl"
    cmd = [exe, "-sL", "-m", str(timeout), "-A", UA, "-H", "Accept-Language: en-US,en;q=0.9",
           "--max-filesize", str(MAX_BYTES * 3), "-w", "\n%{http_code}"]
    if data:
        cmd += ["--data", data]
    out = subprocess.run(cmd + [clean_url(url)], capture_output=True, timeout=timeout + 10,
                         creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)).stdout.decode("utf-8", "replace")
    body, _, code = out.rpartition("\n")
    if not code.strip().startswith("2"):
        raise OSError(f"HTTP {code.strip() or 'no answer'}")
    return body[:MAX_BYTES]


def fetch_page(url, timeout=20):
    """Python first; a 403/TLS refusal gets one more try through curl."""
    try:
        return fetch(url, timeout)
    except (OSError, ValueError):
        return curl(url, timeout=timeout)


def text_of(fragment):
    t = re.sub(r"<(script|style|noscript)\b.*?</\1>", " ", fragment, flags=re.I | re.S)
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", t))).strip()


def robots_ok(url):
    rp = urllib.robotparser.RobotFileParser()
    try:
        rp.parse(fetch(urllib.parse.urljoin(url, "/robots.txt"), 10, want_html=False).splitlines())
    except (OSError, ValueError):
        return True
    return rp.can_fetch("*", url)


# ---------------------------------------------------------------- our own pages (from the live sitemap)
def our_pages(cfg):
    cache = HERE / "pages_cache.json"
    try:
        data = json.loads(cache.read_text(encoding="utf-8"))
        if time.time() - data["at"] < 7 * 86400 and data["urls"]:
            return data["urls"]
    except (OSError, ValueError, KeyError):
        data = {"urls": []}
    urls = []
    try:
        index = fetch(cfg["site"].rstrip("/") + "/wp-sitemap.xml", want_html=False)
        for sm in re.findall(r"<loc>([^<]+)</loc>", index):
            if "users" in sm or "taxonom" in sm:
                continue
            urls += re.findall(r"<loc>([^<]+)</loc>", fetch(html.unescape(sm), want_html=False))
        urls = sorted({html.unescape(u) for u in urls})
        cache.write_text(json.dumps({"at": time.time(), "urls": urls}), encoding="utf-8")
    except (OSError, ValueError) as exc:
        log(f"sitemap: {exc} - using the last saved list")
        urls = data.get("urls", [])
    return urls


def candidates(cfg, row, limit=25):
    lang = (row["lang"] or "en")[:2].lower()
    words = set(re.findall(r"[a-z]{3,}", " ".join(filter(None, [(row["anchor"] or "") * 2, re.sub(
        r"(word|character|letter|json|qr|code|case|color|colour|image|link|regex|text|title)", r"  ",
        host_of(row["competitor_url"] or "")),
        row["anchor"], row["title"], row["context"], urllib.parse.urlsplit(row["competitor_url"] or "").path,
        host_of(row["competitor_url"] or "")])).lower()))
    scored = []
    for u in our_pages(cfg):
        path = urllib.parse.urlsplit(u).path.strip("/")
        segs = path.split("/") if path else []
        plang = segs[0] if segs and re.fullmatch(r"[a-z]{2}", segs[0]) else "en"
        slug = segs[-1] if segs else ""
        if not slug or any(x in slug for x in LEGAL_SLUGS) or plang not in (lang, "en"):
            continue
        toks = set(slug.split("-")) - STOP_TOKENS
        score = len(toks & words) * 2 + (1 if plang == lang else 0) - (1 if "blog" in segs or "services" in segs else 0)
        scored.append((score, u))
    scored.sort(key=lambda x: (-x[0], len(x[1])))
    best = [u for s, u in scored[:limit] if s > 0]
    return best or [cfg["site"].rstrip("/") + cfg.get("fallback_path", "/")]


# ---------------------------------------------------------------- taking prospects in
def add_prospect(db, url, source, competitor_url="", anchor="", title=""):
    url = url.strip()
    if not url.startswith("http"):
        url = "https://" + url
    if not host_of(url) or "." not in host_of(url):
        return 0
    try:
        return db.execute("INSERT INTO p(url,domain,source,competitor_url,anchor,title,created) VALUES(?,?,?,?,?,?,?)",
                          (url, site_key(url), source, competitor_url, anchor, title, now())).rowcount
    except sqlite3.IntegrityError:
        return 0


def ingest(db):
    """Any .csv/.txt dropped in inbox\\ (Ubersuggest/Ahrefs/Semrush export or a plain list of URLs)."""
    inbox, done = HERE / "inbox", HERE / "inbox" / "done"
    done.mkdir(parents=True, exist_ok=True)
    for f in sorted(inbox.glob("*.*")):
        if f.suffix.lower() not in (".csv", ".txt", ".tsv"):
            continue
        added = 0
        try:
            raw = f.read_bytes()
            text = raw.decode("utf-16") if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else raw.decode("utf-8-sig", "replace")
            delim = "\t" if text.count("\t") > text.count(",") else ","
            rows = list(csv.reader(text.splitlines(), delimiter=delim))
            head = [c.strip().lower() for c in rows[0]] if rows else []
            has_head = any(not c.startswith("http") and "." not in c for c in head) and len(rows) > 1

            def col(*names):
                return next((i for i, c in enumerate(head) if any(n in c for n in names)), None)
            src = col("source url", "url_from", "referring page", "source page", "backlink", "url") if has_head else 0
            tgt = col("target url", "url_to", "target", "competitor") if has_head else None
            anc = col("anchor") if has_head else None
            ttl = col("title") if has_head else None
            for r in rows[1 if has_head else 0:]:
                cells = [c.strip() for c in r]
                u = cells[src] if src is not None and src < len(cells) else next(
                    (c for c in cells if c.startswith("http") or re.fullmatch(r"[\w.-]+\.[a-z]{2,}(/\S*)?", c)), "")
                if not u:
                    continue
                pick = lambda i: cells[i] if i is not None and i < len(cells) and i != src else ""
                added += add_prospect(db, u, "list:" + f.name, pick(tgt), pick(anc), pick(ttl))
            db.commit()
            f.replace(done / f"{dt.date.today():%Y%m%d}-{f.name}")
            log(f"ingest {f.name}: {added} new prospects")
        except (OSError, ValueError, IndexError) as exc:
            log(f"ingest {f.name}: FAILED {exc}")


def discover(cfg, db, st):
    """Finds pages that list tools like ours with a plain web search. Best effort: a blocked search is skipped."""
    queries = list(cfg.get("queries") or [])
    names = sorted({slug_name(u) for u in our_pages(cfg)
                    if urllib.parse.urlsplit(u).path.strip("/").count("/") == 0 and slug_name(u)
                    and not any(x in u for x in LEGAL_SLUGS)})
    for pattern in cfg.get("query_patterns", []):
        queries += [pattern.format(tool=n) for n in names]
    if not queries:
        return
    for _ in range(int(cfg.get("queries_per_run", 2))):
        i = st.get("query_pos", 0) % len(queries)
        st["query_pos"] = i + 1
        q, added = queries[i], 0
        try:
            found = []
            try:
                page = curl("https://html.duckduckgo.com/html/", urllib.parse.urlencode({"q": q, "kl": "wt-wt"}))
                for href in re.findall(r'class="result__a"[^>]*href="([^"]+)"', page):
                    m = re.search(r"[?&]uddg=([^&]+)", html.unescape(href))
                    found.append(urllib.parse.unquote(m.group(1)) if m else html.unescape(href))
            except (OSError, subprocess.SubprocessError):
                pass
            if len(found) < 5:  # DuckDuckGo blocked or thin: Yahoo
                page = curl("https://search.yahoo.com/search?" + urllib.parse.urlencode({"p": q, "n": 30}))
                found += [urllib.parse.unquote(x) for x in re.findall(r"RU=(http[^/]+)/RK", page)]
            for url in dict.fromkeys(found):
                if url.startswith("http") and not in_list(host_of(url), ["duckduckgo.com", "yahoo.com", "bing.com"]):
                    added += add_prospect(db, url, "search:" + q[:60])
            db.commit()
            log(f"discover [{q}]: {added} new")
        except (OSError, ValueError, subprocess.SubprocessError) as exc:
            log(f"discover [{q}]: skipped ({exc})")
        time.sleep(random.uniform(4, 9))
    save_state(st)


# ---------------------------------------------------------------- checking one page
def pick_email(text, key):
    found = set()
    for raw in EMAIL_RE.findall(html.unescape(urllib.parse.unquote(text))):
        addr = raw.lower().strip(".")
        local, _, host = addr.partition("@")
        if addr.endswith(BAD_SUFFIX) or BAD_LOCAL.match(local) or BAD_HOST.search(host) or len(local) > 40:
            continue
        own = host == key or host.endswith("." + key) or key.endswith("." + host)
        if own or host in FREE_MAIL:
            found.add((not own, local not in ROLE_FIRST, addr))
    return sorted(found)[0][2] if found else None


def is_dead(url):
    try:
        return _is_dead(clean_url(url))
    except Exception:
        return False


def _is_dead(url):
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=10) as res:
            return False
    except urllib.error.HTTPError as exc:
        if exc.code not in (404, 410):
            return False
        time.sleep(2)  # ask twice: one 404 can be a hiccup
        try:
            urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": UA}), timeout=10).close()
            return False
        except urllib.error.HTTPError as exc2:
            return exc2.code in (404, 410)
        except (OSError, ValueError):
            return False
    except urllib.error.URLError as exc:
        return "getaddrinfo" in str(exc.reason) or "Name or service" in str(exc.reason)
    except (OSError, ValueError):
        return False


def mx_ok(addr):
    try:
        sys.path.insert(0, str(PARENT))
        import email_verifier
        return email_verifier.find_mx(addr.rsplit("@", 1)[1])[0] != "invalid"
    except Exception:  # verifier missing or DNS trouble: do not block the send on it
        return True


def dnc_set(cfg):
    out = set()
    for f in [HERE / "dnc.txt", PARENT / "do_not_contact_cache.txt", PARENT / "blocklist.txt"]:
        try:
            out |= {x.strip().lower() for x in f.read_text(encoding="utf-8", errors="replace").splitlines() if x.strip()}
        except OSError:
            pass
    return out


def qualify(cfg, db, row, dnc):
    def done(status, reason="", **kw):
        kw.update(status=status, reason=reason, checked_at=now())
        db.execute(f"UPDATE p SET {','.join(k + '=?' for k in kw)} WHERE id=?", (*kw.values(), row["id"]))
        db.commit()
        return status

    url, key, host = row["url"], row["domain"], host_of(row["url"])
    if in_list(host, cfg["skip_domains"]) or host.endswith((".gov", ".mil")) or in_list(host, [host_of(cfg["site"])]):
        return done("rejected", "big/unsuitable site")
    if in_list(host, cfg["competitors"]):
        return done("rejected", "competitor itself")
    if SPAM_RE.search(url) or SPAM_RE.search(row["title"] or ""):
        return done("rejected", "spam/directory/forum pattern")
    if db.execute("SELECT 1 FROM p WHERE domain=? AND id<>? AND status IN ('qualified','sent','followed','replied',"
                  "'won','bounced','dnc')", (key, row["id"])).fetchone():
        return done("rejected", "site already contacted/queued")
    try:
        if not robots_ok(url):
            return done("rejected", "robots.txt disallows")
        page = fetch_page(url)
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        return done("rejected", f"page not reachable: {str(exc)[:80]}")
    if len(page) < 2000:
        return done("rejected", "empty/blocked page")
    title = text_of((re.search(r"<title[^>]*>(.*?)</title>", page, re.I | re.S) or [None, row["title"] or ""])[1])[:200]
    lang = ((re.search(r"<html[^>]*\blang=[\"']?([a-zA-Z]{2})", page) or [None, "en"])[1]).lower()
    if SPAM_RE.search(title) or lang not in cfg.get("languages", ["en"]):
        return done("rejected", f"spam title or language {lang}", title=title, lang=lang)
    links = []
    for href, inner in A_RE.findall(page):
        full = urllib.parse.urljoin(url, html.unescape(href.strip()))
        if full.startswith("http"):
            links.append((full, text_of(inner)[:120]))
    own_host = host_of(cfg["site"])
    if any(in_list(host_of(u), [own_host]) for u, _ in links):
        return done("rejected", "already links to us", title=title, lang=lang)
    outbound = [(u, a) for u, a in links if site_key(u) != key]
    if len({site_key(u) for u, _ in outbound}) > int(cfg.get("max_outbound_sites", 250)):
        return done("rejected", "link farm (too many outbound sites)", title=title, lang=lang)
    comp = [(u, a) for u, a in outbound if in_list(host_of(u), cfg["competitors"])]
    if not comp:
        return done("rejected", "no link to a similar tool on the page", title=title, lang=lang)
    # Prefer the competitor link the list gave us, else the first one with a real anchor.
    want = (row["competitor_url"] or "").rstrip("/")
    comp.sort(key=lambda x: (x[0].rstrip("/") != want, not x[1]))
    comp_url, anchor = comp[0]
    plain = text_of(page)
    pos = plain.find(anchor) if anchor else -1
    context = plain[max(0, pos - 220): pos + 260] if pos >= 0 else plain[:400]
    outbound = [(u, a) for u, a in outbound if not FILE_RE.search(u) and "wp.com" not in host_of(u)]
    check = [u for u, _ in comp][:8] + [u for u, a in outbound if re.search(r"tool|generator|checker|convert|counter|"
                                                                         r"format|valid|calculat", u + a, re.I)][:14]
    dead = ""
    with cf.ThreadPoolExecutor(8) as ex:
        for u, bad in zip(dict.fromkeys(check), ex.map(is_dead, dict.fromkeys(check))):
            if bad:
                dead = u
                break
    addr = pick_email(page, key)
    if not addr and not in_list(host, HOSTED):
        base = f"{urllib.parse.urlsplit(url).scheme}://{urllib.parse.urlsplit(url).netloc}/"
        for path in [""] + CONTACT_PATHS:
            try:
                addr = pick_email(fetch_page(base + path, 12), key)
            except (OSError, ValueError, subprocess.SubprocessError):
                addr = None
            if addr:
                break
            time.sleep(0.4)
    common = dict(title=title, lang=lang, competitor_url=comp_url, anchor=anchor, context=context, dead_link=dead)
    if not addr:
        return done("no_email", "no public email - use their contact form by hand", **common)
    if addr in dnc or addr.rsplit("@", 1)[1] in dnc:
        return done("rejected", "on do-not-contact list", **common)
    if not mx_ok(addr):
        return done("rejected", "email domain has no mail server", email=addr, **common)
    return done("qualified", "", email=addr, **common)


# ---------------------------------------------------------------- writing the email (ChatGPT, template if it fails)
def chatgpt(cfg, system, user):
    key = re.search(r"sk-[\w-]{20,}", (HERE / cfg["openai_key_file"]).read_text(encoding="utf-8-sig"))
    if not key:
        raise ValueError("no OpenAI key in " + cfg["openai_key_file"])
    last = None
    for model in [cfg.get("openai_model", "gpt-4o-mini")] + cfg.get("openai_fallback_models", []):
        body = json.dumps({"model": model, "response_format": {"type": "json_object"},
                           "messages": [{"role": "system", "content": system}, {"role": "user", "content": user}]})
        req = urllib.request.Request("https://api.openai.com/v1/chat/completions", data=body.encode(),
                                     headers={"Authorization": "Bearer " + key.group(0), "Content-Type": "application/json"})
        try:
            with urllib.request.urlopen(req, timeout=90) as res:
                return json.loads(json.loads(res.read())["choices"][0]["message"]["content"])
        except urllib.error.HTTPError as exc:
            last = f"{model}: HTTP {exc.code} {exc.read()[:160].decode('utf-8', 'replace')}"
            if exc.code in (401, 429):
                break
        except (OSError, ValueError, KeyError) as exc:
            last = f"{model}: {exc}"
    raise RuntimeError(last)


def gemini(cfg, system, user):
    key = secret(cfg["gemini_key_file"])
    body = json.dumps({"systemInstruction": {"parts": [{"text": system}]}, "contents": [{"parts": [{"text": user}]}],
                       "generationConfig": {"responseMimeType": "application/json"}})
    last = "no model"
    for model in [cfg.get("gemini_model", "gemini-flash-latest")] + cfg.get("gemini_fallback_models", []):
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
        for attempt in range(2):
            req = urllib.request.Request(url, data=body.encode(),
                                         headers={"Content-Type": "application/json", "x-goog-api-key": key})
            try:
                with urllib.request.urlopen(req, timeout=45) as res:
                    return json.loads(json.loads(res.read())["candidates"][0]["content"]["parts"][0]["text"])
            except urllib.error.HTTPError as exc:
                last = f"{model} HTTP {exc.code}"
                if exc.code not in (429, 500, 503):
                    break
            except (OSError, ValueError, KeyError, IndexError) as exc:
                last = f"{model} {type(exc).__name__}"
                break  # a timeout: go to the next model instead of waiting again
            time.sleep(6)
    raise RuntimeError("gemini " + last)


def freellm(cfg, system, user):
    """The FreeLLMAPI desktop app on this PC (OpenAI-style). Its key is read live from the app's own database."""
    f = cfg["freellm"]
    db_path = os.path.expandvars(f["db"]).replace("\\", "/")
    con = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True, timeout=10)
    try:
        key = con.execute("SELECT value FROM settings WHERE key='unified_api_key'").fetchone()[0]
    finally:
        con.close()
    body = json.dumps({"model": f.get("model", "auto"), "response_format": {"type": "json_object"},
                       "messages": [{"role": "system", "content": system}, {"role": "user", "content": user}]})
    req = urllib.request.Request(f["base_url"].rstrip("/") + "/chat/completions", data=body.encode(),
                                 headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=120) as res:
            text = json.loads(res.read())["choices"][0]["message"]["content"]
    except urllib.error.HTTPError as exc:
        raise RuntimeError(f"HTTP {exc.code} {exc.read()[:120].decode('utf-8', 'replace')}") from None
    text = re.sub(r"^```(?:json)?|```$", "", text.strip()).strip()
    return json.loads(text[text.find("{"): text.rfind("}") + 1])


def ai_write(cfg, system, user):
    errors = []
    for name, fn in (("freellm", freellm), ("chatgpt", chatgpt), ("gemini", gemini)):
        if name in cfg.get("ai_order", ["freellm", "chatgpt", "gemini"]):
            try:
                return fn(cfg, system, user)
            except Exception as exc:
                errors.append(f"{name}: {str(exc)[:90]}")
    raise RuntimeError(" | ".join(errors) or "no AI configured")


def slug_name(u):
    name = urllib.parse.urlsplit(u).path.strip("/").split("/")[-1].replace("-", " ")
    return re.sub(r"^free ", "", name) or "online tools collection"


def signature(cfg):
    s = cfg["sender"]
    return f"{s['name']}\n{s['role']}\n{cfg['site']}"


def template(cfg, row, cands):
    tool = cands[0]
    name = slug_name(tool)
    page = re.split(r" [|–—-] ", row["title"] or "")[0].strip() or row["url"]
    if row["dead_link"]:
        why = (f"While reading it I noticed one link no longer opens: {row['dead_link']}\n\n"
               f"If you want a working replacement, we run a free {name} here: {tool}")
    else:
        why = (f"You mention {host_of(row['competitor_url'])} there. We built a free {name} as well: {tool}\n\n"
               f"{cfg['facts']} If it looks useful to your readers, would you consider adding it as another option?")
    body = (f"Hi,\n\nI found your page \"{page}\" ({row['url']}).\n\n{why}\n\n"
            f"Either way, thanks for putting the page together.\n\n{signature(cfg)}\n\n{cfg['optout']}")
    follow = (f"Hi,\n\nJust one quick follow-up on my note about your page \"{page}\" and our free {name} ({tool}). "
              f"If it is not a fit, no problem at all and I will not write again.\n\n{signature(cfg)}")
    return {"tool_url": tool, "subject": f"A small suggestion for your page on {host_of(row['url'])}",
            "body": body, "followup": follow}


def write_email(cfg, db, row):
    cands = candidates(cfg, row)
    system = (
        "You write one short, honest outreach email asking a website owner to add a link to a free online tool. "
        "You are " + cfg["sender"]["name"] + ", " + cfg["sender"]["role"] + " (" + cfg["site"] + "). Facts you may use about "
        "our tools, and nothing beyond them: " + cfg["facts"] + "\n"
        "Rules: write in the language of the page (code given). Plain text, no markdown, no emoji, no exclamation marks. "
        "Sound like a real person writing by hand: simple words, short sentences, contractions are fine, no corporate tone. "
        "Start with a greeting line such as 'Hi,' (in the page language) and a blank line. "
        "Body 60-110 words before the signature. Open by naming their exact page and what it is about, in one sentence, using "
        "only the details given. Never claim to be a reader, fan or customer, never invent praise, statistics or features. "
        "If a dead link is given, lead with it as a helpful heads-up and offer our tool as a working replacement. "
        "Otherwise say which tool they already list and offer ours as one more free option for their readers. "
        "Pick tool_url ONLY from the candidate list: the one that does the same job as the tool they link to. "
        "Include that URL exactly once, on its own line. Ask one soft question. No pressure, no offers of money or link swaps. "
        "End the body with this signature and opt-out line exactly:\n" + signature(cfg) + "\n\n" + cfg["optout"] + "\n"
        "Subject: under 60 characters, specific to their page, no clickbait, no 'Re:'. "
        "Also write followup: a 35-55 word polite reminder for 6 days later (same language, same signature, says it is the "
        "last note). Return JSON with keys tool_url, subject, body, followup.")
    user = json.dumps({"page_url": row["url"], "page_title": row["title"], "page_language": row["lang"],
                       "tool_they_link_to": row["competitor_url"], "their_anchor_text": row["anchor"],
                       "text_around_that_link": row["context"], "dead_link_on_their_page": row["dead_link"] or None,
                       "candidate_tool_urls": cands}, ensure_ascii=False)
    try:
        out = ai_write(cfg, system, user)
        ok = (out.get("tool_url") in cands and 150 < len(out.get("body", "")) < 1600 and out["tool_url"] in out["body"]
              and 5 < len(out.get("subject", "")) < 90 and len(out.get("followup", "")) > 60)
        if not ok:
            raise ValueError("answer failed the checks")
    except Exception as exc:
        log(f"AI #{row['id']}: {str(exc)[:200]} -> built-in template")
        out = dict(template(cfg, row, cands), _tpl=1)
    db.execute("UPDATE p SET tool_url=?,subject=?,body=?,followup=?,reason=? WHERE id=?",
               (out["tool_url"], out["subject"].strip(), out["body"].strip(), out["followup"].strip(),
                "template" if out.get("_tpl") else "", row["id"]))
    db.commit()


# ---------------------------------------------------------------- sending
def daily_limit(cfg, st):
    first = st.get("first_send")
    weeks = (dt.date.today() - dt.date.fromisoformat(first)).days // 7 if first else 0
    return min(int(cfg["max_daily"]), int(cfg["daily_limit"]) + weeks * int(cfg["weekly_ramp"]))


def sent_today(db):
    d = dt.date.today().isoformat()
    return db.execute("SELECT (SELECT COUNT(*) FROM p WHERE substr(sent_at,1,10)=?)+"
                      "(SELECT COUNT(*) FROM p WHERE substr(followup_at,1,10)=?)", (d, d)).fetchone()[0]


def bounce_problem(db):
    since = (dt.datetime.now() - dt.timedelta(days=14)).isoformat()
    sent, bad = db.execute("SELECT COUNT(*), SUM(status='bounced') FROM p WHERE sent_at>=?", (since,)).fetchone()
    return sent >= 10 and (bad or 0) / sent >= 0.10


def build_msg(cfg, to, subject, body, reply_to_id=None):
    s = cfg["sender"]
    msg = email.message.EmailMessage()
    msg["From"] = email.utils.formataddr((s["name"], s["email"]))
    msg["To"] = to
    msg["Subject"] = subject
    msg["Date"] = email.utils.formatdate(localtime=True)
    msg["Message-ID"] = email.utils.make_msgid(domain=s["email"].split("@")[1])
    msg["List-Unsubscribe"] = f"<mailto:{s['email']}?subject=unsubscribe>"
    if reply_to_id:
        msg["In-Reply-To"] = reply_to_id
        msg["References"] = reply_to_id
    msg.set_content(body)
    return msg


def smtp_send(cfg, msg):
    s = cfg["smtp"]
    with smtplib.SMTP_SSL(s["host"], int(s["port"]), timeout=60, context=ssl.create_default_context()) as server:
        server.login(s["user"], secret(s["pass_file"]))
        server.send_message(msg)
    try:  # copy into the Sent folder so the owner sees every email in webmail
        conn = imap_login(cfg)
        _, boxes = conn.list()
        lines = [b.decode("utf-8", "replace") for b in boxes or []]
        pick = lambda ln: next(x for x in re.search(r'(?:"([^"]+)"|(\S+))\s*$', ln).groups() if x)
        sent = next((pick(ln) for ln in lines if r"\Sent" in ln), None) or next(
            (pick(ln) for ln in lines if pick(ln).lower().endswith("sent")), None)
        if sent:
            conn.append('"' + sent + '"', "\\Seen", imaplib.Time2Internaldate(time.time()), msg.as_bytes())
        conn.logout()
    except Exception as exc:
        log(f"sent-folder copy skipped: {str(exc)[:100]}")


def ready_count(db):
    return db.execute("SELECT COUNT(*) FROM p WHERE status='qualified' AND body IS NOT NULL").fetchone()[0]


def replenish(cfg, db, dnc, want):
    """Keep written, ready-to-send emails in stock: qualify fresh prospects and write their
    emails until `want` are ready, or there is nothing left to prepare. This lets one PC-on
    session keep sending toward the daily target without running out of prepared emails."""
    if dnc is None or ready_count(db) >= want:
        return ready_count(db)
    for row in db.execute("SELECT * FROM p WHERE status='new' ORDER BY (source LIKE 'list:%') DESC, id LIMIT ?",
                          (int(cfg.get("qualify_per_run", 25)),)).fetchall():
        if ready_count(db) >= want:
            break
        try:
            res = qualify(cfg, db, row, dnc)
        except Exception as exc:  # one odd page must never stop the session
            res = "rejected"
            db.execute("UPDATE p SET status='rejected',reason=?,checked_at=? WHERE id=?",
                       (f"check error: {type(exc).__name__} {str(exc)[:80]}", now(), row["id"]))
            db.commit()
        log(f"check {res}: {row['url'][:110]}")
    for row in db.execute("SELECT * FROM p WHERE status='qualified' AND (body IS NULL OR reason='template') "
                          "ORDER BY (body IS NULL) DESC, id LIMIT ?", (max(8, want),)).fetchall():
        if ready_count(db) >= want:
            break
        write_email(cfg, db, row)
    return ready_count(db)


def send_due(cfg, db, st, dnc=None, followups=True):
    """Send toward today's limit in one sitting. Keeps going, with a human-like gap between
    emails, until the daily limit is reached, the time budget (session_minutes) runs out, or
    nothing is left to send - so one PC-on window covers the day. Whatever is left is picked up
    automatically the next time the PC is on, because sent_today() counts what already went today."""
    if not cfg.get("send_enabled"):
        return "sending is OFF (config.json send_enabled)"
    limit = daily_limit(cfg, st)
    slow = bounce_problem(db)
    if slow:  # protects admin@denwix.com: crawl at 3/day until the 14-day bounce rate is back under 10%
        limit = min(limit, 3)
    budget_end = time.time() + int(cfg.get("session_minutes", 170)) * 60
    lo, hi = cfg["gap_seconds"]
    cutoff = (dt.datetime.now() - dt.timedelta(days=int(cfg["followup_days"]))).isoformat()
    count = 0
    while sent_today(db) < limit and time.time() < budget_end:
        left = limit - sent_today(db)
        replenish(cfg, db, dnc, min(left, 15))  # keep prepared emails ahead of sending
        jobs = [("follow", r) for r in db.execute(
            "SELECT * FROM p WHERE status='sent' AND sent_at<? AND followup<>'' ORDER BY sent_at LIMIT ?",
            (cutoff, max(1, left // 3)))] if followups else []
        jobs += [("first", r) for r in db.execute(
            "SELECT * FROM p WHERE status='qualified' AND body IS NOT NULL ORDER BY (dead_link<>'') DESC, id LIMIT ?", (left,))]
        if not jobs:
            if count == 0:
                return f"nothing ready to send yet (sent {sent_today(db)}/{limit} today)"
            break
        progressed = False
        for kind, r in jobs:
            if sent_today(db) >= limit or time.time() >= budget_end:
                break
            try:
                if kind == "first":
                    msg = build_msg(cfg, r["email"], r["subject"], r["body"])
                    smtp_send(cfg, msg)
                    db.execute("UPDATE p SET status='sent',sent_at=?,msgid=? WHERE id=?", (now(), msg["Message-ID"], r["id"]))
                    st.setdefault("first_send", dt.date.today().isoformat())
                else:
                    msg = build_msg(cfg, r["email"], "Re: " + r["subject"], r["followup"], r["msgid"])
                    smtp_send(cfg, msg)
                    db.execute("UPDATE p SET status='followed',followup_at=? WHERE id=?", (now(), r["id"]))
                db.commit()
                save_state(st)
                count += 1
                progressed = True
                log(f"SENT {kind} -> {r['email']} | {r['url']}")
            except smtplib.SMTPRecipientsRefused:
                db.execute("UPDATE p SET status='bounced',reason='refused at send' WHERE id=?", (r["id"],))
                db.commit()
                progressed = True
                continue
            except (OSError, smtplib.SMTPException) as exc:
                log(f"send failed, will retry next time the PC is on: {str(exc)[:160]}")
                return f"sent {count} this session, then SMTP problem: {str(exc)[:100]}"
            if sent_today(db) < limit and time.time() < budget_end:
                time.sleep(random.uniform(lo, hi))
        if not progressed:
            break
    done = sent_today(db)
    tail = ", SLOW MODE: bounces high" if slow else ""
    if done >= limit:
        return f"sent {count} this session - today's limit reached ({limit}/day{tail})"
    return f"sent {count} this session ({done}/{limit} today{tail}); rest goes next time the PC is on"


# ---------------------------------------------------------------- replies, bounces, won links
def imap_login(cfg):
    i = cfg["imap"]
    conn = imaplib.IMAP4_SSL(i["host"], int(i.get("port", 993)), timeout=60)
    conn.login(i["user"], secret(i["pass_file"]))
    return conn


def msg_text(msg):
    for part in msg.walk():
        if part.get_content_type() == "text/plain":
            try:
                return part.get_payload(decode=True).decode(part.get_content_charset() or "utf-8", "replace")
            except (LookupError, AttributeError):
                pass
    return str(msg.get_payload())[:5000]


MSGID_RE = re.compile(r"<[^<>\s]+>")
RE_PREFIX = re.compile(r"^\s*((re|aw|sv|antw|rv|res|ref|rif)\s*(\[\d+\])?\s*:\s*)+", re.I)


def plain_subject(value):
    """Decoded subject without line folds; the second value tells whether it had a reply prefix."""
    try:
        text = str(email.header.make_header(email.header.decode_header(str(value or ""))))
    except (LookupError, UnicodeError, ValueError, email.errors.HeaderParseError):
        text = str(value or "")
    text = " ".join(text.split())
    bare = RE_PREFIX.sub("", text)
    return bare.lower(), bare != text


def reply_folders(conn):
    """Every folder a reply can sit in. Replies also land in Spam, or are moved to Trash or a folder
    by hand before the next run, so INBOX alone is not enough. Sent and Drafts hold only our own mail."""
    names = ["INBOX"]
    _, boxes = conn.list()
    for raw in boxes or []:
        line = raw.decode("utf-8", "replace") if isinstance(raw, bytes) else ""
        m = re.match(r'\((.*?)\)\s+(?:"[^"]*"|NIL)\s+(?:"((?:[^"\\]|\\.)*)"|(\S+))\s*$', line)
        if not m:
            continue
        flags, name = m.group(1).lower(), m.group(2) or m.group(3) or ""
        last = re.split(r"[./]", name.lower())[-1]
        if (name.upper() == "INBOX" or any(f in flags for f in ("\\noselect", "\\sent", "\\drafts"))
                or last in ("sent", "sent items", "sent messages", "drafts")):
            continue
        names.append(name)
    return names


def sync(cfg, db):
    """Record replies and bounces. Returns False when the mailbox could not be read completely,
    so the caller can hold back the follow-ups instead of writing to someone who already answered."""
    contacted = {r["email"].lower(): r for r in db.execute(
        "SELECT * FROM p WHERE status IN ('sent','followed') AND email<>''")}
    if not contacted:
        return True
    try:
        conn = imap_login(cfg)
    except (OSError, imaplib.IMAP4.error) as exc:
        log(f"sync: inbox not reachable ({str(exc)[:100]})")
        return False
    replies = bounces = 0
    complete = True
    own = cfg["sender"]["email"].lower()
    by_site = {r["domain"]: r for r in contacted.values() if not in_list(r["email"].split("@")[1], FREE_MAIL)}
    # People often answer from another address than the one we wrote to, so the thread decides first.
    by_msgid = {r["msgid"].strip(): r for r in contacted.values() if r["msgid"]}
    by_subject = {}
    for r in contacted.values():
        by_subject.setdefault(plain_subject(r["subject"])[0], []).append(r)
    since = (dt.date.today() - dt.timedelta(days=45)).strftime("%d-%b-%Y")
    try:
        for folder in reply_folders(conn):
            try:
                typ, data = conn.select('"' + folder + '"', readonly=True)
                if typ != "OK":
                    raise imaplib.IMAP4.error(f"select {typ}")
                _, data = conn.search(None, "SINCE", since)
                mids = (data[0] or b"").split()
                heads = []
                for i in range(0, len(mids), 200):  # one request per 200 mails, not one per mail
                    _, parts = conn.fetch(b",".join(mids[i:i + 200]).decode(),
                                          "(BODY.PEEK[HEADER.FIELDS (FROM SUBJECT IN-REPLY-TO REFERENCES)])")
                    heads += [(x[0].split()[0], email.message_from_bytes(x[1])) for x in parts or [] if isinstance(x, tuple)]
                if len(heads) < len(mids):
                    complete = False
                for mid, head in heads:
                    sender = email.utils.parseaddr(str(head.get("From", "")))[1].lower()
                    if sender == own:
                        continue
                    bounce = re.match(r"(mailer-daemon|postmaster)@", sender)
                    r = None
                    if not bounce:
                        ids = MSGID_RE.findall(f"{head.get('In-Reply-To', '')} {head.get('References', '')}")
                        r = next((by_msgid[i] for i in ids if i in by_msgid), None)
                        r = r or contacted.get(sender) or by_site.get(site_key("http://" + sender.split("@")[-1]))
                        if not r:  # mail programs that drop the thread headers: same subject, only one candidate
                            subject, is_reply = plain_subject(head.get("Subject"))
                            same = by_subject.get(subject, []) if is_reply and subject else []
                            r = same[0] if len(same) == 1 else None
                        if not r:
                            continue
                    _, parts = conn.fetch(mid, "(BODY.PEEK[])")
                    if not parts or not isinstance(parts[0], tuple):
                        complete = False
                        continue
                    text = msg_text(email.message_from_bytes(parts[0][1]))
                    if bounce:
                        for addr, row in contacted.items():
                            if addr in text.lower():
                                bounces += db.execute("UPDATE p SET status='bounced' WHERE id=? AND status IN ('sent','followed')",
                                                      (row["id"],)).rowcount
                        continue
                    fresh = text.split("\nOn ")[0][:600]
                    status = "dnc" if STOP_RE.search(fresh) else "replied"
                    changed = db.execute("UPDATE p SET status=?,reply=? WHERE id=? AND status IN ('sent','followed')",
                                         (status, fresh.strip()[:400], r["id"])).rowcount
                    replies += changed
                    if changed and status == "dnc":
                        with open(HERE / "dnc.txt", "a", encoding="utf-8") as fh:
                            fh.write("".join(a + "\n" for a in sorted({sender, r["email"].lower()})))
            except imaplib.IMAP4.abort:
                raise
            except imaplib.IMAP4.error as exc:
                complete = False
                log(f"sync: folder {folder} not read ({str(exc)[:80]})")
    except (OSError, imaplib.IMAP4.error) as exc:
        complete = False
        log(f"sync: stopped early ({str(exc)[:100]})")
    finally:
        db.commit()
        try:
            conn.logout()
        except (OSError, imaplib.IMAP4.error):
            pass
    log(f"sync: {replies} new replies, {bounces} new bounces")
    return complete


def verify_links(cfg, db):
    own = host_of(cfg["site"])
    old = (dt.datetime.now() - dt.timedelta(days=6)).isoformat()
    recent = (dt.datetime.now() - dt.timedelta(days=120)).isoformat()
    for r in db.execute("SELECT * FROM p WHERE status IN ('sent','followed','replied') AND sent_at>? AND "
                        "(checked_at IS NULL OR checked_at<?) ORDER BY checked_at LIMIT 15", (recent, old)).fetchall():
        won = False
        try:
            page = fetch_page(r["url"])
            won = any(in_list(host_of(urllib.parse.urljoin(r["url"], h)), [own]) for h, _ in A_RE.findall(page))
        except (OSError, ValueError, subprocess.SubprocessError):
            pass
        if won:
            db.execute("UPDATE p SET status='won',won_at=?,checked_at=? WHERE id=?", (now(), now(), r["id"]))
            with open(HERE / "WON-LINKS.txt", "a", encoding="utf-8") as fh:
                fh.write(f"{dt.date.today()}  {r['url']}  ->  {r['tool_url']}\n")
            log(f"WON LINK: {r['url']}")
        else:
            db.execute("UPDATE p SET checked_at=? WHERE id=?", (now(), r["id"]))
        db.commit()


# ---------------------------------------------------------------- reports
def write_status(cfg, db, st, note=""):
    c = dict(db.execute("SELECT status, COUNT(*) FROM p GROUP BY status").fetchall())
    g = lambda k: c.get(k, 0)
    lines = [f"DENWIX BACKLINK AUTOPILOT - STATUS  ({dt.datetime.now():%d %b %Y %I:%M %p})", "",
             f"Sending: {'ON' if cfg.get('send_enabled') else 'OFF  (config.json me send_enabled true karein)'}"
             f"   |   Aaj bheji: {sent_today(db)} / {daily_limit(cfg, st)}",
             f"Is run ka haal: {note}",
             f"Ubersuggest: {st.get('uber_note', 'abhi pull nahi hua')}", "",
             f"Backlinks mil gaye (WON):   {g('won')}      -> WON-LINKS.txt",
             f"Jawab aaye (replied):       {g('replied')}      -> admin@denwix.com inbox me jawab dein",
             f"Email gayi, jawab ka wait:  {g('sent') + g('followed')}   (follow-up ho chuka: {g('followed')})",
             f"Tayyar (agli emails):       {g('qualified')}",
             f"Check hona baqi:            {g('new')}",
             f"Email nahi mili (form):     {g('no_email')}      -> NO-EMAIL.txt (chahein to haath se contact form bharein)",
             f"Bounce: {g('bounced')}   |   Mana kiya (dnc): {g('dnc')}   |   Reject (spam/bekaar): {g('rejected')}", ""]
    rep = db.execute("SELECT url,email,reply FROM p WHERE status='replied' ORDER BY id DESC LIMIT 10").fetchall()
    if rep:
        lines.append("TAZA JAWAB (inka jawab aap dein):")
        lines += [f"  {r['email']}  |  {r['url']}\n      \"{(r['reply'] or '').replace(chr(10), ' ')[:160]}\"" for r in rep]
        lines.append("")
    if g("new") + g("qualified") < 15:
        lines.append("! Prospects kam hain: Ubersuggest > Backlinks > Backlink Opportunity ka CSV export inbox\\ folder me daal dein.")
    lines.append("Record: backlinks.log   |   Agli emails ka namoona: PREVIEW.txt")
    (HERE / "STATUS.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    rows = db.execute("SELECT url,title,competitor_url,tool_url FROM p WHERE status='no_email' ORDER BY id DESC LIMIT 300").fetchall()
    (HERE / "NO-EMAIL.txt").write_text("".join(
        f"{r['url']}\n   page: {r['title']}\n   wahan link hai: {r['competitor_url']}\n\n" for r in rows), encoding="utf-8")
    nxt = db.execute("SELECT * FROM p WHERE status='qualified' AND body IS NOT NULL ORDER BY (dead_link<>'') DESC, id LIMIT 12").fetchall()
    (HERE / "PREVIEW.txt").write_text("".join(
        f"{'=' * 78}\nTO: {r['email']}\nPAGE: {r['url']}\nSUBJECT: {r['subject']}\n\n{r['body']}\n\n"
        f"--- follow-up ({cfg['followup_days']} din baad, agar jawab na aaye) ---\n{r['followup']}\n\n" for r in nxt), encoding="utf-8")


# ---------------------------------------------------------------- Ubersuggest, direct (no Claude needed)
UBER_FILE = HERE / "secrets" / "ubersuggest.json"


def uber_form(url, fields):
    req = urllib.request.Request(url, data=urllib.parse.urlencode(fields).encode(),
                                 headers={"Content-Type": "application/x-www-form-urlencoded", "User-Agent": UA})
    with urllib.request.urlopen(req, timeout=40) as res:
        return json.loads(res.read())


def uber_login(cfg):
    """One time: opens the browser, the owner approves, tokens are saved and renew themselves afterwards."""
    u = cfg["ubersuggest"]
    root = u["server"].rstrip("/")
    import socket
    with socket.socket() as probe:  # any free local port: fixed ones can be reserved by Windows
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
    redirect = f"http://127.0.0.1:{port}/callback"
    req = urllib.request.Request(root + "/register", data=json.dumps({
        "client_name": "Denwix backlink autopilot", "redirect_uris": [redirect],
        "grant_types": ["authorization_code", "refresh_token"], "response_types": ["code"],
        "token_endpoint_auth_method": "none"}).encode(), headers={"Content-Type": "application/json", "User-Agent": UA})
    client_id = json.loads(urllib.request.urlopen(req, timeout=40).read())["client_id"]
    verifier = pysecrets.token_urlsafe(48)
    challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
    state = pysecrets.token_urlsafe(16)
    got = {}

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            q = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query)
            if q.get("state", [""])[0] == state:
                got.update({k: v[0] for k, v in q.items()})
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.end_headers()
            self.wfile.write(b"<h2>Ubersuggest connected. Ye tab band kar dein.</h2>" if "code" in got
                             else b"<h2>Login nahi hua. Dobara try karein.</h2>")

        def log_message(self, *a):
            pass

    server = http.server.HTTPServer(("127.0.0.1", port), Handler)
    server.timeout = 5
    url = root + "/authorize?" + urllib.parse.urlencode({
        "response_type": "code", "client_id": client_id, "redirect_uri": redirect, "state": state,
        "code_challenge": challenge, "code_challenge_method": "S256", "scope": u.get("scope", "profile backlinks domain"),
        "resource": root + "/mcp"})
    webbrowser.open(url)
    log("ubersuggest login: browser opened, waiting for approval (10 min)")
    end = time.time() + 600
    while time.time() < end and "code" not in got and "error" not in got:
        server.handle_request()
    server.server_close()
    if "code" not in got:
        raise RuntimeError("login not completed: " + got.get("error", "timeout"))
    tok = uber_form(root + "/token", {"grant_type": "authorization_code", "code": got["code"], "redirect_uri": redirect,
                                      "client_id": client_id, "code_verifier": verifier, "resource": root + "/mcp"})
    tok.update(client_id=client_id, at=time.time())
    UBER_FILE.write_text(json.dumps(tok), encoding="utf-8")
    log("ubersuggest login: connected, token saved")


def uber_token(cfg):
    tok = json.loads(UBER_FILE.read_text(encoding="utf-8"))
    if time.time() < tok.get("at", 0) + int(tok.get("expires_in", 3600)) - 120:
        return tok["access_token"]
    root = cfg["ubersuggest"]["server"].rstrip("/")
    new = uber_form(root + "/token", {"grant_type": "refresh_token", "refresh_token": tok["refresh_token"],
                                      "client_id": tok["client_id"], "resource": root + "/mcp"})
    new.setdefault("refresh_token", tok["refresh_token"])
    new.update(client_id=tok["client_id"], at=time.time())
    UBER_FILE.write_text(json.dumps(new), encoding="utf-8")
    return new["access_token"]


class Uber:
    """Minimal MCP client (streamable HTTP): initialize once, then tools/call."""

    def __init__(self, cfg):
        self.url = cfg["ubersuggest"]["server"].rstrip("/") + "/mcp"
        self.head = {"Authorization": "Bearer " + uber_token(cfg), "Content-Type": "application/json",
                     "Accept": "application/json, text/event-stream", "User-Agent": UA}
        self.n = 0
        res = self.rpc("initialize", {"protocolVersion": "2025-03-26", "capabilities": {},
                                      "clientInfo": {"name": "denwix-backlink-autopilot", "version": "1.0"}})
        self.head["MCP-Protocol-Version"] = res.get("protocolVersion", "2025-03-26")
        self.rpc("notifications/initialized", None, notify=True)

    def rpc(self, method, params, notify=False):
        self.n += 1
        msg = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        if not notify:
            msg["id"] = self.n
        req = urllib.request.Request(self.url, data=json.dumps(msg).encode(), headers=self.head)
        with urllib.request.urlopen(req, timeout=120) as res:
            sid = res.headers.get("Mcp-Session-Id")
            if sid:
                self.head["Mcp-Session-Id"] = sid
            raw = res.read().decode("utf-8", "replace")
        if notify or not raw.strip():
            return {}
        if raw.lstrip().startswith("{"):
            data = json.loads(raw)
        else:  # server-sent events: the answer is the last data: line that carries our id
            data = {}
            for line in raw.splitlines():
                if line.startswith("data:"):
                    try:
                        d = json.loads(line[5:].strip())
                    except ValueError:
                        continue
                    if d.get("id") == self.n:
                        data = d
        if "error" in data:
            raise RuntimeError(str(data["error"])[:200])
        return data.get("result", {})

    def tool(self, name, args):
        res = self.rpc("tools/call", {"name": name, "arguments": args})
        text = "".join(c.get("text", "") for c in res.get("content", []) if c.get("type") == "text")
        if res.get("isError"):
            raise RuntimeError(text[:200])
        return json.loads(text) if text.strip().startswith(("{", "[")) else {"text": text}


def uber_pull(cfg, db, st, force=False):
    """Fresh pages that just linked to competitor tools, straight from Ubersuggest. Weekly, or sooner when the list is thin."""
    u = cfg.get("ubersuggest") or {}
    if not u.get("enabled"):
        return
    if not UBER_FILE.exists():
        st["uber_note"] = "Ubersuggest connect nahi: 'Ubersuggest login.cmd' par ek baar double-click karein"
        return
    last = st.get("uber_last", 0)
    thin = db.execute("SELECT COUNT(*) FROM p WHERE status IN ('new','qualified')").fetchone()[0] < int(cfg.get("min_ready", 40))
    if not force and time.time() - last < (86400 if thin else 7 * 86400):
        return
    st["uber_last"] = time.time()
    save_state(st)
    try:
        client = Uber(cfg)
        doms, per, pos = u["domains"], int(u.get("domains_per_pull", 4)), st.get("uber_pos", 0)
        total = 0
        for i in range(per):
            dom = doms[(pos + i) % len(doms)]
            rows = []
            for attempt in range(3):  # reports are built in the background: an empty unfinished answer means ask again
                out = client.tool("linking_domains", {"domain": dom, "filter_by": "new", "limit": int(u.get("limit", 100))})
                rows = out.get("linking_domains") or []
                if rows or out.get("done"):
                    break
                time.sleep(10)
            added = 0
            for r in rows:
                if (r.get("spam_score") or 0) >= int(u.get("max_spam_score", 30)) or not r.get("url_from"):
                    continue
                added += add_prospect(db, r["url_from"], "ubersuggest:" + dom, r.get("url_to", ""),
                                      (r.get("anchor") or "")[:120], (r.get("title") or "")[:200])
            db.commit()
            total += added
            log(f"ubersuggest {dom}: {len(rows)} rows, {added} new prospects")
        st["uber_pos"] = (pos + per) % len(doms)
        st["uber_note"] = f"Ubersuggest theek: aakhri baar {dt.date.today()} ko {total} naye prospects"
    except Exception as exc:
        st["uber_last"] = last + 6 * 3600 if last else time.time() - 6 * 86400 - 18 * 3600  # try again in ~6 hours
        st["uber_note"] = f"Ubersuggest masla ({str(exc)[:90]}) - web search se kaam jari; na theek ho to 'Ubersuggest login.cmd' chalayein"
        log("ubersuggest: " + str(exc)[:200])
    save_state(st)


def lock():
    path = HERE / "run.lock"
    try:
        if path.exists() and time.time() - path.stat().st_mtime < 3 * 3600:
            return False
        path.write_text(str(os.getpid()))
        return True
    except OSError:
        return False


def ensure_task():
    if os.name != "nt" or os.environ.get("DENWIX_CLOUD"):
        return  # runs on GitHub Actions now (2026-12-12), no Windows task
    try:
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        if subprocess.run(["schtasks", "/query", "/tn", "Denwix Backlinks"], capture_output=True,
                          creationflags=flags, timeout=30).returncode != 0:
            subprocess.run(["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", str(HERE / "install.ps1")],
                           capture_output=True, creationflags=flags, timeout=120)
            log("self-heal: hourly task was missing - installed again")
    except (OSError, subprocess.SubprocessError) as exc:
        log(f"self-heal check skipped: {exc}")


def cmd_run():
    cfg, st = load_cfg(), load_state()
    ensure_task()
    if not lock():
        log("another run is still working - skipped")
        return
    db = open_db()
    note = ""
    try:
        inbox_read = sync(cfg, db)
        ingest(db)
        uber_pull(cfg, db, st)
        ready = db.execute("SELECT COUNT(*) FROM p WHERE status IN ('new','qualified')").fetchone()[0]
        if ready < int(cfg.get("min_ready", 40)):
            discover(cfg, db, st)
        dnc = dnc_set(cfg)
        have = db.execute("SELECT COUNT(*) FROM p WHERE status='qualified'").fetchone()[0]
        if have < int(cfg.get("min_ready", 40)):
            for row in db.execute("SELECT * FROM p WHERE status='new' ORDER BY (source LIKE 'list:%') DESC, id LIMIT ?",
                                  (int(cfg.get("qualify_per_run", 25)),)).fetchall():
                try:
                    res = qualify(cfg, db, row, dnc)
                except Exception as exc:  # one odd page must never stop the run
                    res = "rejected"
                    db.execute("UPDATE p SET status='rejected',reason=?,checked_at=? WHERE id=?",
                               (f"check error: {type(exc).__name__} {str(exc)[:80]}", now(), row["id"]))
                    db.commit()
                log(f"check {res}: {row['url'][:110]}")
        for row in db.execute("SELECT * FROM p WHERE status='qualified' AND (body IS NULL OR reason='template') ORDER BY (body IS NULL) DESC, id LIMIT 8").fetchall():
            write_email(cfg, db, row)
        if not inbox_read:  # someone may have answered: no reminders until the mailbox is readable again
            log("follow-ups held back: mailbox not fully read")
        note = send_due(cfg, db, st, dnc, followups=inbox_read)
        verify_links(cfg, db)
    except Exception as exc:  # the next hourly run starts clean
        note = f"ERROR {type(exc).__name__}: {str(exc)[:160]}"
        log(note)
    finally:
        write_status(cfg, db, st, note)
        (HERE / "run.lock").unlink(missing_ok=True)
    log(f"run done: {note}")


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "run"
    if cmd == "run":
        cmd_run()
    elif cmd == "status":
        cfg, db = load_cfg(), open_db()
        write_status(cfg, db, load_state(), "status only")
        print((HERE / "STATUS.txt").read_text(encoding="utf-8").encode("ascii", "replace").decode())
    elif cmd == "add" and len(sys.argv) > 2:
        db = open_db()
        print("added" if add_prospect(db, sys.argv[2], "manual") else "already known / invalid")
        db.commit()
    elif cmd == "ubersuggest-login":
        uber_login(load_cfg())
        print("Ubersuggest connected.")
    elif cmd == "ubersuggest-pull":
        cfg, db, st = load_cfg(), open_db(), load_state()
        uber_pull(cfg, db, st, force=True)
        print(st.get("uber_note"))
    elif cmd == "testmail":  # one email to our own inbox: proves SMTP + Sent-folder copy
        cfg = load_cfg()
        smtp_send(cfg, build_msg(cfg, cfg["sender"]["email"], "Backlink autopilot test", "SMTP works.\n\n" + signature(cfg)))
        print("test email sent to", cfg["sender"]["email"])
    else:
        print(__doc__)


if __name__ == "__main__":
    main()
