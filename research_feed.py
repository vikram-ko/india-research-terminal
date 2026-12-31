#!/usr/bin/env python3
"""
Standalone Equity Research & Filings Terminal (v1.6 — ₹0/month)
---------------------------------------------------------------
Completely independent from any swing-trading scanner.
Zero hardcoded stocks — reads dynamically from `watchlist.csv`.

Fixes in v1.3:
  - Strict BSE Scrip Code matching (exact ISIN or exact Symbol only) — prevents
    NSE-only stocks from falsely mapping to lookalike BSE companies, and auto-
    purges stale wrong mappings from `bse_scrip_map.json`.
  - Automatic NSE-only stock coverage: for stocks with no BSE listing, tries
    NSE corporate announcements/actions (curl_cffi) + targeted Google News RSS
    filing fallback (never triggers false DEGRADED warnings if NSE blocks cloud).
  - Hardened BSE Corporate Actions (`bse_actions`) with retries + dual HTTP
    fallback (`curl_cffi` and `requests`).
  - Classifier fix: CGST/SGST/GST/Tax/Commissioner/Tribunal orders are now
    checked BEFORE `Order / Capex` so regulatory orders are tagged accurately
    as `Regulatory / Rating` instead of contract wins.
"""

import argparse
import csv
import inspect
import json
import os
import re
import shutil
import time
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from urllib.parse import quote_plus

import feedparser
import pandas as pd
import requests
import yfinance as yf

try:
    from curl_cffi import requests as cffi_requests
except Exception:
    cffi_requests = None

try:
    from bse import BSE
except Exception:
    BSE = None

IST = timezone(timedelta(hours=5, minutes=30))
ROOT = Path(__file__).resolve().parent
WATCHLIST_CSV = ROOT / "watchlist.csv"
YOUTUBE_CSV = ROOT / "youtube_channels.csv"
OUT_JSON = ROOT / "docs" / "research_feed.json"
OUT_WATCHLIST_JSON = ROOT / "docs" / "watchlist.json"
OUT_DIRECTORY_JSON = ROOT / "docs" / "bse_directory.json"
STATE_FILE = ROOT / "research_state.json"
SCRIP_MAP_FILE = ROOT / "bse_scrip_map.json"
BSE_TMP_DIR = ROOT / ".bse_tmp"

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "").strip()
DASHBOARD_URL = os.getenv("DASHBOARD_URL", "").strip()

BSE_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": "https://www.bseindia.com/",
    "Origin": "https://www.bseindia.com",
}

NSE_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": "https://www.nseindia.com/companies-listing/corporate-filings-announcements",
}

GLOBAL_MACRO_TICKERS = [
    ("US", "S&P 500", "^GSPC"),
    ("US", "Nasdaq Comp", "^IXIC"),
    ("EU", "Euro Stoxx 50", "^STOXX50E"),
    ("EU", "DAX (Germany)", "^GDAXI"),
    ("China", "Shanghai Comp", "000001.SS"),
    ("China", "Hang Seng (HK)", "^HSI"),
    ("Japan", "Nikkei 225", "^N225"),
    ("S. Korea", "KOSPI", "^KS11"),
    ("UK", "FTSE 100", "^FTSE"),
    ("India", "Nifty 50", "^NSEI"),
    ("India", "India VIX", "^INDIAVIX"),
    ("Macro", "USD / INR", "INR=X"),
    ("Macro", "Brent Crude", "BZ=F"),
    ("Macro", "Gold Futures", "GC=F"),
]

ROUTINE_PATTERNS = [
    r"trading\s+window",
    r"loss\s+of\s+share\s+certificate",
    r"duplicate\s+share\s+certificate",
    r"newspaper\s+publication",
    r"newspaper\s+advertisement",
    r"reg\.?\s*74\(5\)",
    r"74\s*\(5\)",
    r"reconciliation\s+of\s+share\s+capital",
    r"investor\s+grievance",
    r"statement\s+of\s+investor\s+complaints",
    r"compliance\s+certificate.*reg\.?\s*7",
    r"change\s+in\s+address.*rta",
    r"registrar\s+and\s+transfer\s+agent",
    r"dematerialization\s+of\s+shares",
    r"dispatch\s+of\s+annual\s+report",
    r"postal\s+ballot\s+notice",
    r"scrutinizer",
    r"voting\s+results",
    r"esop.*allotment",
]

# NOTE: Regulatory / Rating MUST come BEFORE Order / Capex so CGST/GST/Tax/SEBI orders
# are never misclassified as commercial order wins.
HIGH_SIGNAL_RULES = [
    ("Results", [r"financial\s+result", r"unaudited.*result", r"audited.*result", r"quarterly\s+result", r"earnings\s+release", r"outcome\s+of\s+board\s+meeting"]),
    ("Corp Action", [r"dividend", r"bonus\s+issue", r"stock\s+split", r"sub-?division", r"buyback", r"rights\s+issue", r"record\s+date"]),
    ("Regulatory / Rating", [
        r"\bcgst\b", r"\bsgst\b", r"\bigst\b", r"\bgst\b", r"goods\s+and\s+services\s+tax",
        r"joint\s+commissioner", r"assistant\s+commissioner", r"deputy\s+commissioner",
        r"commissioner\s+of", r"customs", r"central\s+excise", r"income\s+tax", r"tax\s+demand",
        r"assessment\s+order", r"adjudicat", r"tribunal", r"nclt\b", r"nclat\b",
        r"credit\s+rating", r"usfda", r"sebi\s+order", r"show\s+cause", r"penalty",
        r"fine\s+imposed", r"search\s+and\s+seizure", r"litigation", r"arbitration",
    ]),
    ("Order / Capex", [r"order\s+win", r"bagged\s+order", r"receipt\s+of\s+order", r"letter\s+of\s+award", r"work\s+order", r"contract\s+worth", r"purchase\s+order", r"capex", r"commercial\s+production", r"commissioning", r"capacity\s+expansion", r"mou\b"]),
    ("M&A / Deal", [r"acquisition", r"amalgamation", r"merger", r"demerger", r"joint\s+venture", r"divestment", r"slump\s+sale", r"stake\s+sale", r"open\s+offer"]),
    ("Insider / PIT", [r"insider\s+trading", r"sast", r"reg\.?\s*29\(2\)", r"promoter.*acquir", r"pledge", r"inter-?se\s+transfer"]),
    ("Fund Raise", [r"qip\b", r"preferential\s+issue", r"fund\s+rais", r"warrant", r"ncd\b", r"debenture"]),
    ("Press / Pres", [r"investor\s+presentation", r"earnings\s+presentation", r"press\s+release", r"media\s+release", r"transcript", r"concall", r"earnings\s+call", r"business\s+update", r"monthly\s+sales", r"operational\s+update"]),
    ("Management", [r"resignation\s+of.*(ceo|cfo|md|managing|director|auditor)", r"appointment\s+of.*(ceo|cfo|md|managing|director)", r"cessation\s+of.*(ceo|cfo|md)"]),
    ("Board Meeting", [r"board\s+meeting\s+intimation", r"prior\s+intimation.*board\s+meeting"]),
]


def now_ist() -> datetime:
    return datetime.now(IST)


def now_ist_str() -> str:
    return now_ist().strftime("%Y-%m-%d %H:%M IST")


def load_json(path: Path, default):
    if not path.exists():
        return default
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        return default


def save_json(path: Path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")


def clean_symbol(val: str) -> str:
    s = str(val or "").strip().upper()
    s = re.sub(r"\.(NS|BO)$", "", s)
    s = re.sub(r"-(EQ|BE|BZ|SM|ST)$", "", s)
    s = re.sub(r"[^A-Z0-9&\-]", "", s)
    return s


def normalize_company(name: str) -> str:
    s = re.sub(r"[^a-z0-9 ]", " ", str(name or "").lower())
    s = re.sub(r"\b(ltd|limited|india|private|pvt|industries|corp|corporation|co|the)\b", " ", s)
    return re.sub(r"\s+", " ", s).strip()


def make_http_session(headers: dict, warm_url: str = ""):
    if cffi_requests is not None:
        try:
            sess = cffi_requests.Session(impersonate="chrome")
            sess.headers.update(headers)
            if warm_url:
                try:
                    sess.get(warm_url, timeout=12)
                except Exception:
                    pass
            return sess
        except Exception as e:
            print(f"[WARN] curl_cffi init failed ({e}); falling back to requests.Session.")
    sess = requests.Session()
    sess.headers.update(headers)
    if warm_url:
        try:
            sess.get(warm_url, timeout=12)
        except Exception:
            pass
    return sess


def send_telegram(text: str):
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        print("[INFO] Telegram credentials not set; skipping Telegram push.")
        return
    url = f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage"
    chunks = []
    cur = ""
    for line in text.splitlines(keepends=True):
        if len(cur) + len(line) > 3800:
            chunks.append(cur)
            cur = line
        else:
            cur += line
    if cur:
        chunks.append(cur)
    for chunk in chunks:
        try:
            r = requests.post(
                url,
                json={
                    "chat_id": TELEGRAM_CHAT_ID,
                    "text": chunk,
                    "parse_mode": "HTML",
                    "disable_web_page_preview": True,
                },
                timeout=20,
            )
            if not r.ok:
                print(f"[WARN] Telegram HTTP {r.status_code}: {r.text[:200]}")
        except Exception as e:
            print(f"[WARN] Telegram send error: {e}")


# ------------------------------------------------------------------
# 1. Dynamic Watchlist Loader & Strict BSE Scrip Code Auto-Resolver
# ------------------------------------------------------------------
def load_watchlist() -> list[dict]:
    items = {}
    if not WATCHLIST_CSV.exists():
        return []
    with WATCHLIST_CSV.open("r", encoding="utf-8-sig") as f:
        reader = csv.DictReader(f)
        fields = reader.fieldnames or []
        for row in reader:
            raw_sym = row.get("Symbol") or (row.get(fields[0]) if fields else "")
            if str(raw_sym or "").strip().startswith("#"):
                continue
            sym = clean_symbol(raw_sym)
            if not sym:
                continue
            cname = str(row.get("Company Name", "") or "").strip()
            bse_code = str(row.get("BSE Code", "") or "").strip()
            if bse_code.endswith(".0"):
                bse_code = bse_code[:-2]
            if bse_code.upper() in ("NSE", "NSE_ONLY", "NA", "NONE", "0", "000000"):
                bse_code = ""
            isin = str(row.get("ISIN", "") or "").strip().upper()
            grp = str(row.get("Group", "Core") or "Core").strip() or "Core"
            items[sym] = {
                "symbol": sym,
                "company": cname,
                "bse_code": bse_code,
                "isin": isin,
                "group": grp,
                "exchange": "BSE+NSE" if bse_code else "",
            }
    return sorted(items.values(), key=lambda x: x["symbol"])


def _strict_parse_peer_search(html_text: str, target_sym: str, target_isin: str) -> str:
    """Parse BSE PeerSmartSearch HTML strictly — accept ONLY exact ISIN or exact symbol match."""
    if not html_text:
        return ""
    blocks = re.findall(r"<li[^>]*>.*?</li>", html_text, flags=re.I | re.S)
    if not blocks:
        blocks = [html_text]
    for blk in blocks:
        clean_txt = re.sub(r"<[^>]+>", " ", blk)
        clean_txt = re.sub(r"\s+", " ", clean_txt).strip().upper()
        m_code = re.search(r"\b(\d{6})\b", clean_txt)
        if not m_code:
            continue
        code = m_code.group(1)
        if target_isin and target_isin in clean_txt:
            return code
        # Exact ticker token match separated by whitespace/pipes (not substring inside a company name)
        # BSE PeerSmartSearch formats rows like: "COMPANY NAME | SYMBOL | INE... | 500325" or "SYMBOL  INE...  500325"
        if re.search(rf"(?:^|[\s|(/]){re.escape(target_sym)}(?:$|[\s|)/])", clean_txt):
            # Reject if target_sym only appears as the first word of a multi-word company name without matching ticker slot
            parts = [p.strip() for p in re.split(r"[|\n]+", clean_txt) if p.strip()]
            if any(p == target_sym for p in parts):
                return code
    return ""


def refresh_bse_scrip_map(watchlist: list[dict], bse_client, http_sess) -> dict:
    smap = load_json(SCRIP_MAP_FILE, {"schema": 0, "updated_at": "", "by_isin": {}, "by_symbol": {}, "name_by_symbol": {}, "isin_by_symbol": {}})

    # Force clean rebuild if upgrading from pre-v1.3 (purges any fuzzy/false mappings like NSE-only stocks)
    needs_rebuild = smap.get("schema", 0) < 2
    by_isin = {} if needs_rebuild else dict(smap.get("by_isin", {}))
    by_symbol = {} if needs_rebuild else dict(smap.get("by_symbol", {}))
    name_by_symbol = {} if needs_rebuild else dict(smap.get("name_by_symbol", {}))
    isin_by_symbol = {} if needs_rebuild else dict(smap.get("isin_by_symbol", {}))

    stale = needs_rebuild
    if not stale and smap.get("updated_at"):
        try:
            dt = datetime.strptime(smap["updated_at"][:10], "%Y-%m-%d").date()
            stale = (now_ist().date() - dt).days >= 7
        except Exception:
            stale = True

    missing = [w for w in watchlist if not w["bse_code"] and w["isin"] not in by_isin and w["symbol"] not in by_symbol]
    fetched_master = False

    if watchlist and (stale or len(by_symbol) < 1000 or missing):
        rows = []
        if bse_client is not None and hasattr(bse_client, "listSecurities"):
            for call_kwargs in ({}, {"segment": "Equity", "status": "Active"}):
                try:
                    sig = inspect.signature(bse_client.listSecurities)
                    valid_kw = {k: v for k, v in call_kwargs.items() if k in sig.parameters}
                    res = bse_client.listSecurities(**valid_kw)
                    cand = res if isinstance(res, list) else (res.get("Table", []) if isinstance(res, dict) else [])
                    if cand:
                        rows = cand
                        print(f"[OK] bse.listSecurities({valid_kw}) returned {len(rows)} rows.")
                        break
                except Exception as e:
                    print(f"[WARN] bse.listSecurities({call_kwargs}) failed: {e}")

        if not rows:
            try:
                r = http_sess.get(
                    "https://api.bseindia.com/BseIndiaAPI/api/ListofScripData/w",
                    params={"Group": "", "Scripcode": "", "industry": "", "segment": "Equity", "status": "Active"},
                    timeout=30,
                )
                if r.status_code == 200:
                    data = r.json()
                    rows = data if isinstance(data, list) else (data.get("Table", []) if isinstance(data, dict) else [])
                    print(f"[OK] Direct ListofScripData returned {len(rows)} rows.")
                else:
                    print(f"[WARN] Direct ListofScripData HTTP {r.status_code}")
            except Exception as e:
                print(f"[WARN] Direct BSE ListofScripData failed: {e}")

        if rows:
            fetched_master = True
            fresh_by_isin, fresh_by_symbol, fresh_names, fresh_isins = {}, {}, {}, {}
            for item in rows:
                code = str(item.get("SCRIP_CD") or item.get("scrip_cd") or item.get("Scrip_cd") or "").strip()
                isin = str(item.get("ISIN_NUMBER") or item.get("isin_number") or item.get("ISIN") or "").strip().upper()
                sym = clean_symbol(item.get("scrip_id") or item.get("SCRIP_ID") or item.get("Scrip_id") or "")
                cname = str(item.get("Scrip_Name") or item.get("Issuer_Name") or item.get("SCRIP_NAME") or "").strip()
                if code:
                    if isin:
                        fresh_by_isin[isin] = code
                    if sym:
                        fresh_by_symbol[sym] = code
                        if cname:
                            fresh_names[sym] = cname
                        if isin:
                            fresh_isins[sym] = isin
            # Replace with authoritative fresh BSE master so no bogus symbols remain
            by_isin = fresh_by_isin
            by_symbol = fresh_by_symbol
            name_by_symbol = fresh_names
            isin_by_symbol = fresh_isins

    # Strict matching only: exact ISIN or exact BSE Scrip ID; strict PeerSmartSearch only if master wasn't fetched
    resolved_extra = 0
    for w in watchlist:
        if not w["bse_code"]:
            code = by_isin.get(w["isin"], "") or by_symbol.get(w["symbol"], "")
            # Only attempt strict PeerSmartSearch if we have an ISIN (or master list didn't load)
            if not code and (w["isin"] or not fetched_master) and resolved_extra < 80:
                q_list = [w["isin"]] if w["isin"] else [w["symbol"]]
                for q in q_list:
                    try:
                        sr = http_sess.get(
                            "https://api.bseindia.com/BseIndiaAPI/api/PeerSmartSearch/w",
                            params={"Type": "SS", "text": q},
                            timeout=10,
                        )
                        if sr.status_code == 200:
                            strict_code = _strict_parse_peer_search(sr.text, w["symbol"], w["isin"])
                            if strict_code:
                                code = strict_code
                                by_symbol[w["symbol"]] = code
                                if w["isin"]:
                                    by_isin[w["isin"]] = code
                                resolved_extra += 1
                                break
                    except Exception:
                        pass
                    time.sleep(0.10)
            w["bse_code"] = code

        w["exchange"] = "BSE+NSE" if w["bse_code"] else "NSE-Only"
        if not w["company"] and w["symbol"] in name_by_symbol:
            w["company"] = name_by_symbol[w["symbol"]]
        if not w["isin"] and w["symbol"] in isin_by_symbol:
            w["isin"] = isin_by_symbol[w["symbol"]]

    if fetched_master or resolved_extra > 0 or needs_rebuild:
        smap = {
            "schema": 2,
            "updated_at": now_ist_str(),
            "by_isin": by_isin,
            "by_symbol": by_symbol,
            "name_by_symbol": name_by_symbol,
            "isin_by_symbol": isin_by_symbol,
        }
        save_json(SCRIP_MAP_FILE, smap)
        print(f"[OK] Saved strict bse_scrip_map.json (schema v2, {len(by_symbol)} BSE symbols, +{resolved_extra} strict lookups).")

    if by_symbol:
        # Lightweight directory (~4,500 BSE equities) powering instant Off-Watchlist Vetting Cards
        dir_items = {
            sym: [code, name_by_symbol.get(sym, "")]
            for sym, code in sorted(by_symbol.items())
            if sym and code
        }
        save_json(OUT_DIRECTORY_JSON, {
            "updated_at": smap.get("updated_at") or now_ist_str(),
            "count": len(dir_items),
            "items": dir_items,
        })

    save_json(OUT_WATCHLIST_JSON, {
        "updated_at": now_ist_str(),
        "count": len(watchlist),
        "items": watchlist,
    })
    return smap


# ------------------------------------------------------------------
# 2. Filing Classifier & Deep Links
# ------------------------------------------------------------------
def classify_filing(headline: str, category: str, subcat: str) -> tuple[bool, str]:
    blob = f"{category} {subcat} {headline}".lower()
    for pat in ROUTINE_PATTERNS:
        if re.search(pat, blob):
            return False, "Routine"
    for label, pats in HIGH_SIGNAL_RULES:
        for pat in pats:
            if re.search(pat, blob):
                return True, label
    cat_low = (category or "").lower()
    if any(k in cat_low for k in ("result", "corp. action", "insider", "company update")):
        return True, category.strip() or "Update"
    return False, category.strip() or "General"


def _is_valid_bse_pdf_url(http_sess, url: str) -> bool:
    """Verify BSE PDF exists (BSE often serves an HTML 'Page Moved' page with HTTP 200)."""
    try:
        r = http_sess.head(url, timeout=8, allow_redirects=True)
        ctype = str(r.headers.get("Content-Type") or r.headers.get("content-type") or "").lower()
        if r.status_code == 200 and ("pdf" in ctype or "octet-stream" in ctype):
            return True
        if r.status_code in (403, 405) or (r.status_code == 200 and not ctype):
            rg = http_sess.get(url, headers={"Range": "bytes=0-15"}, timeout=8, allow_redirects=True)
            ctype_g = str(rg.headers.get("Content-Type") or rg.headers.get("content-type") or "").lower()
            content_head = getattr(rg, "content", b"")[:8]
            if rg.status_code in (200, 206) and ("pdf" in ctype_g or content_head.startswith(b"%PDF")):
                return True
    except Exception:
        pass
    return False


def build_bse_pdf_url(attachment_name: str, http_sess=None, is_recent: bool = True) -> tuple[str, str]:
    """
    Resolve the exact working BSE PDF URL between AttachLive and AttachHis.
    Returns (primary_url, alt_url). Never trusts BSE's ambiguous `OLD` flag blindly.
    """
    att = str(attachment_name or "").strip()
    if not att:
        return "", ""
    if att.startswith("http"):
        return att, ""

    live_url = f"https://www.bseindia.com/xml-data/corpfiling/AttachLive/{att}"
    his_url = f"https://www.bseindia.com/xml-data/corpfiling/AttachHis/{att}"
    order = (live_url, his_url) if is_recent else (his_url, live_url)

    if http_sess is not None:
        for idx, cand in enumerate(order):
            if _is_valid_bse_pdf_url(http_sess, cand):
                return cand, order[1 - idx]
    return order[0], order[1]


def enrich_filing_headline(headline: str, newssub: str, subcat: str) -> str:
    """Upgrade generic cover-letter headlines ('Please find enclosed...') using SUBCATNAME / NEWSSUB."""
    hl = str(headline or "").strip()
    sub = str(subcat or "").strip()
    ns = str(newssub or "").strip()

    # Strip boilerplate prefix from NEWSSUB like "Company Ltd - 500330 - Announcement under Regulation 30 (LODR)-"
    ns_clean = re.sub(r"^.*?(?:LODR\)\s*[-–:]\s*|Regulation\s*30\s*[-–:]\s*)", "", ns, flags=re.I).strip()

    generic_hl = (
        not hl
        or len(hl) < 18
        or bool(re.match(r"^(please\s+(find|refer)|enclosed\s+herewith|intimation\s+under\s+regulation\s+30|regulation\s+30|announcement\s+under\s+regulation)", hl, flags=re.I))
    )

    if generic_hl:
        extra = sub or (ns_clean if ns_clean and ns_clean.lower() != hl.lower() else "")
        if extra and extra.lower() not in hl.lower():
            return f"{extra} — {hl}" if hl else extra
    elif sub and sub.lower() not in hl.lower() and len(sub) >= 4 and sub.lower() not in ("others", "general", "update"):
        return f"[{sub}] {hl}"
    return hl or sub or ns


def build_nse_filings_url(symbol: str) -> str:
    return f"https://www.nseindia.com/companies-listing/corporate-filings-announcements?symbol={quote_plus(symbol)}&tabIndex=equity"


# ------------------------------------------------------------------
# 3. BSE Announcements (Single-Day Pagination + curl_cffi + Per-Scrip Fallback)
# ------------------------------------------------------------------
def _fetch_bse_ann_single_day_client(bse_client, target_date, max_pages: int) -> tuple[list[dict], bool]:
    if bse_client is None or not hasattr(bse_client, "announcements"):
        return [], False
    sig = inspect.signature(bse_client.announcements)
    day_dt = datetime(target_date.year, target_date.month, target_date.day)
    rows = []
    any_ok = False
    total_cnt = None

    for page in range(1, max_pages + 1):
        kwargs = {"page_no": page}
        if "from_date" in sig.parameters:
            kwargs["from_date"] = day_dt
        if "to_date" in sig.parameters:
            kwargs["to_date"] = day_dt

        res = None
        for attempt in range(2):
            try:
                res = bse_client.announcements(**kwargs)
                break
            except Exception as e:
                if attempt == 0:
                    time.sleep(0.5)
                else:
                    print(f"[WARN] bse.announcements({target_date}, p={page}) failed: {e}")

        if not isinstance(res, dict):
            break
        any_ok = True
        tbl = res.get("Table") or []
        if page == 1:
            t1 = res.get("Table1") or []
            if t1 and isinstance(t1, list) and t1[0].get("ROWCNT") is not None:
                try:
                    total_cnt = int(t1[0]["ROWCNT"])
                except Exception:
                    total_cnt = None
        if not tbl:
            break
        rows.extend(tbl)
        if total_cnt is not None and len(rows) >= total_cnt:
            break
        time.sleep(0.12)

    return rows, any_ok


def _fetch_bse_ann_single_day_http(http_sess, target_date, max_pages: int) -> tuple[list[dict], str]:
    d_str = target_date.strftime("%Y%m%d")
    rows = []
    total_cnt = None
    status = "OK"
    for page in range(1, max_pages + 1):
        params = {
            "pageno": page,
            "strCat": "-1",
            "strPrevDate": d_str,
            "strScrip": "",
            "strSearch": "P",
            "strToDate": d_str,
            "strType": "C",
            "subcategory": "-1",
        }
        try:
            r = http_sess.get("https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w", params=params, timeout=25)
            if r.status_code != 200:
                status = f"HTTP_{r.status_code}"
                print(f"[WARN] Direct AnnSubCategoryGetData({d_str}, p={page}) -> HTTP {r.status_code}")
                break
            res = r.json()
            tbl = res.get("Table") or []
            if page == 1:
                t1 = res.get("Table1") or []
                if t1 and isinstance(t1, list) and t1[0].get("ROWCNT") is not None:
                    try:
                        total_cnt = int(t1[0]["ROWCNT"])
                    except Exception:
                        total_cnt = None
            if not tbl:
                break
            rows.extend(tbl)
            if total_cnt is not None and len(rows) >= total_cnt:
                break
            time.sleep(0.12)
        except Exception as e:
            print(f"[WARN] Direct AnnSubCategoryGetData({d_str}, p={page}) error: {e}")
            status = "DEGRADED"
            break
    return rows, status


def _fetch_bse_ann_per_scrip(bse_client, watchlist: list[dict], from_dt, to_dt) -> tuple[list[dict], bool]:
    if bse_client is None or not hasattr(bse_client, "announcements"):
        return [], False
    sig = inspect.signature(bse_client.announcements)
    if "scripcode" not in sig.parameters:
        return [], False
    f_dt = datetime(from_dt.year, from_dt.month, from_dt.day)
    t_dt = datetime(to_dt.year, to_dt.month, to_dt.day)
    rows = []
    any_ok = False
    for w in watchlist:
        code = w.get("bse_code")
        if not code:
            continue
        try:
            res = bse_client.announcements(page_no=1, from_date=f_dt, to_date=t_dt, scripcode=code)
            if isinstance(res, dict):
                any_ok = True
                rows.extend(res.get("Table") or [])
        except Exception:
            pass
        time.sleep(0.08)
    return rows, any_ok


def fetch_bse_announcements(bse_client, http_sess, watchlist: list[dict], days_back: int = 1, max_pages_per_day: int = 50) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"

    today = now_ist().date()
    day_list = [today - timedelta(days=offset) for offset in range(days_back + 1)]
    by_code = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
    # Only use normalized-name matching for stocks that ARE BSE-listed (avoid false hits)
    by_norm = {normalize_company(w["company"]): w for w in watchlist if w["bse_code"] and len(normalize_company(w["company"])) >= 6}

    raw_rows = []
    any_day_ok = False
    last_err_status = "OK"

    for d in day_list:
        d_rows, ok = _fetch_bse_ann_single_day_client(bse_client, d, max_pages=max_pages_per_day)
        if ok:
            any_day_ok = True
            raw_rows.extend(d_rows)
            print(f"[OK] bse.announcements({d}): {len(d_rows)} market filings fetched.")
        else:
            h_rows, h_status = _fetch_bse_ann_single_day_http(http_sess, d, max_pages=max_pages_per_day)
            if h_status == "OK":
                any_day_ok = True
                raw_rows.extend(h_rows)
                print(f"[OK] Direct BSE announcements({d}): {len(h_rows)} market filings fetched.")
            else:
                last_err_status = h_status

    if not any_day_ok:
        print("[INFO] Whole-market BSE announcements unavailable; trying per-scrip fallback...")
        ps_rows, ps_ok = _fetch_bse_ann_per_scrip(bse_client, watchlist, day_list[-1], day_list[0])
        if ps_ok:
            any_day_ok = True
            raw_rows.extend(ps_rows)
            print(f"[OK] Per-scrip BSE announcements fetched {len(ps_rows)} rows.")

    source_status = "OK" if any_day_ok else (last_err_status if last_err_status != "OK" else "DEGRADED")

    matched = []
    seen_ids = set()
    for row in raw_rows:
        code = str(row.get("SCRIP_CD") or "").strip()
        comp_name = str(row.get("SLONGNAME") or "").strip()
        w = by_code.get(code)
        if not w and comp_name:
            w = by_norm.get(normalize_company(comp_name))
        if not w:
            continue

        news_id = str(row.get("NEWSID") or f"{code}_{row.get('NEWS_DT', '')}_{str(row.get('NEWSSUB', ''))[:30]}")
        if news_id in seen_ids:
            continue
        seen_ids.add(news_id)

        raw_hl = str(row.get("HEADLINE") or "").strip()
        newssub = str(row.get("NEWSSUB") or "").strip()
        cat = str(row.get("CATEGORYNAME") or "").strip()
        subcat = str(row.get("SUBCATNAME") or "").strip()
        dt_str = str(row.get("DissemDT") or row.get("NEWS_DT") or "").strip()
        att = str(row.get("ATTACHMENTNAME") or "").strip()

        headline = enrich_filing_headline(raw_hl, newssub, subcat)
        is_high, tag = classify_filing(f"{raw_hl} {newssub}", cat, subcat)

        # Recent filings (today/yesterday) normally sit in AttachLive first, then migrate to AttachHis.
        # Verify the actual PDF URL via HEAD/Range check so BSE's 'Page Moved' HTML never breaks links.
        is_recent = True
        m_dt = re.match(r"(\d{4}-\d{2}-\d{2})", dt_str)
        if m_dt:
            try:
                f_date = datetime.strptime(m_dt.group(1), "%Y-%m-%d").date()
                is_recent = (today - f_date).days <= 2
            except Exception:
                pass
        pdf_url, pdf_alt_url = build_bse_pdf_url(att, http_sess=http_sess, is_recent=is_recent)

        matched.append({
            "news_id": news_id,
            "symbol": w["symbol"],
            "company": w["company"] or comp_name or w["symbol"],
            "group": w["group"],
            "bse_code": code or w["bse_code"],
            "category": cat,
            "tag": tag,
            "high_signal": is_high,
            "headline": headline,
            "timestamp": dt_str,
            "pdf_url": pdf_url,
            "pdf_alt_url": pdf_alt_url,
            "nse_url": build_nse_filings_url(w["symbol"]),
            "screener_url": f"https://www.screener.in/company/{quote_plus(w['symbol'])}/consolidated/",
            "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(w['symbol'])}",
        })

    high_list = sorted([m for m in matched if m["high_signal"]], key=lambda x: x["timestamp"], reverse=True)
    rout_list = sorted([m for m in matched if not m["high_signal"]], key=lambda x: x["timestamp"], reverse=True)
    return high_list + rout_list, source_status


# ------------------------------------------------------------------
# 4. Automatic Coverage for NSE-Only Stocks (Zero False BSE Mapping)
# ------------------------------------------------------------------
def fetch_nse_only_updates(watchlist: list[dict], days_back: int = 3) -> tuple[list[dict], list[dict], str]:
    nse_only = [w for w in watchlist if not w.get("bse_code")]
    if not nse_only:
        return [], [], "NONE_NEEDED"

    print(f"[INFO] Checking {len(nse_only)} NSE-only stock(s): {', '.join(w['symbol'] for w in nse_only[:15])}")
    filings = []
    actions = []
    nse_ok = 0

    # Attempt 1: Direct NSE JSON API via Chrome-impersonated curl_cffi (best effort; NSE may block cloud IPs)
    nse_sess = make_http_session(NSE_HEADERS, warm_url="https://www.nseindia.com/")
    to_dt = now_ist().date()
    from_dt = to_dt - timedelta(days=max(days_back, 3))

    for w in nse_only[:20]:
        sym = w["symbol"]
        got_nse = False
        try:
            r = nse_sess.get(
                "https://www.nseindia.com/api/corporate-announcements",
                params={
                    "index": "equities",
                    "symbol": sym,
                    "from_date": from_dt.strftime("%d-%m-%Y"),
                    "to_date": to_dt.strftime("%d-%m-%Y"),
                },
                timeout=12,
            )
            if r.status_code == 200 and r.text.strip().startswith("["):
                got_nse = True
                nse_ok += 1
                for item in r.json()[:10]:
                    hl = str(item.get("attchmntText") or item.get("desc") or "").strip()
                    cat = str(item.get("desc") or "NSE Filing").strip()
                    dt_s = str(item.get("an_dt") or item.get("sort_date") or "").strip()
                    pdf = str(item.get("attchmntFile") or "").strip()
                    if not hl:
                        continue
                    is_high, tag = classify_filing(hl, cat, "")
                    filings.append({
                        "news_id": f"NSE_{sym}_{dt_s}_{hl[:30]}",
                        "symbol": sym,
                        "company": w["company"] or sym,
                        "group": w["group"],
                        "bse_code": "",
                        "category": f"NSE • {cat}",
                        "tag": tag,
                        "high_signal": is_high,
                        "headline": hl,
                        "timestamp": dt_s,
                        "pdf_url": pdf if pdf.startswith("http") else "",
                        "nse_url": build_nse_filings_url(sym),
                        "screener_url": f"https://www.screener.in/company/{quote_plus(sym)}/consolidated/",
                        "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(sym)}",
                    })
        except Exception:
            pass

        try:
            ra = nse_sess.get(
                "https://www.nseindia.com/api/corporates-corporateActions",
                params={"index": "equities", "symbol": sym},
                timeout=12,
            )
            if ra.status_code == 200 and ra.text.strip().startswith("["):
                for item in ra.json()[:5]:
                    ex_dt = str(item.get("exDate") or "-").strip()
                    # Keep only upcoming or recent actions
                    try:
                        parsed_ex = datetime.strptime(ex_dt, "%d-%b-%Y").date()
                        if parsed_ex < to_dt:
                            continue
                    except Exception:
                        pass
                    actions.append({
                        "symbol": sym,
                        "company": w["company"] or sym,
                        "group": w["group"],
                        "bse_code": "",
                        "purpose": f"[NSE] {str(item.get('subject') or '').strip()}",
                        "ex_date": ex_dt,
                        "record_date": str(item.get("recDate") or "-").strip(),
                        "payment_date": "-",
                        "nse_url": build_nse_filings_url(sym),
                    })
        except Exception:
            pass

        # Attempt 2: Trusted-desk Google News RSS filing/dividend fallback if NSE blocked the cloud IP
        if not got_nse:
            search_term = f'"{w["company"]}"' if w["company"] else f'"{sym}"'
            q = f'{search_term} ("NSE" OR "exchange filing" OR "dividend" OR "quarterly results" OR "board meeting" OR "order") when:5d'
            try:
                feed = feedparser.parse(f"https://news.google.com/rss/search?q={quote_plus(q)}&hl=en-IN&gl=IN&ceid=IN:en")
                now_dt_nse = now_ist()
                cutoff_nse = now_dt_nse - timedelta(days=5)
                kept_nse = 0
                for entry in feed.entries[:10]:
                    raw_t = str(entry.get("title", "")).strip()
                    link = str(entry.get("link", "")).strip()
                    if not raw_t:
                        continue
                    title, src_name, src_href = _extract_entry_source(entry, raw_t)
                    if not _is_trusted_news_source(src_name, src_href, link):
                        continue
                    pub_dt = _parse_rss_dt(entry)
                    if pub_dt is not None and pub_dt < cutoff_nse:
                        continue
                    if _is_stale_quarter_result_headline(title, now_dt_nse):
                        continue
                    is_high, tag = classify_filing(title, "NSE-Only RSS", "")
                    filings.append({
                        "news_id": f"NSERSS_{sym}_{title[:40]}",
                        "symbol": sym,
                        "company": w["company"] or sym,
                        "group": w["group"],
                        "bse_code": "",
                        "category": f"NSE-Only RSS • {src_name}" if src_name else "NSE-Only RSS",
                        "tag": tag,
                        "high_signal": is_high,
                        "headline": title,
                        "timestamp": pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else str(entry.get("published", "")).strip()[:22],
                        "pdf_url": link,
                        "nse_url": build_nse_filings_url(sym),
                        "screener_url": f"https://www.screener.in/company/{quote_plus(sym)}/consolidated/",
                        "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(sym)}",
                    })
                    kept_nse += 1
                    if kept_nse >= 3:
                        break
            except Exception:
                pass
        time.sleep(0.15)

    status = f"OK_NSE({nse_ok}/{len(nse_only)})" if nse_ok else f"RSS_FALLBACK({len(nse_only)})"
    return filings, actions, status


# ------------------------------------------------------------------
# 5. Hardened Corporate Actions & Resilient Results Calendar
# ------------------------------------------------------------------
def fetch_bse_corporate_actions(bse_client, http_sess, watchlist: list[dict], days_ahead: int = 45) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    from_dt = now_ist().date()
    to_dt = from_dt + timedelta(days=days_ahead)
    by_code = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
    raw_rows = []
    status = "OK"
    got_response = False

    # Attempt 1: bse.actions() with retry (both date-ranged and default-argument forms)
    if bse_client is not None and hasattr(bse_client, "actions"):
        sig = inspect.signature(bse_client.actions)
        param_variants = []
        kw_dated = {}
        if "from_date" in sig.parameters:
            kw_dated["from_date"] = datetime(from_dt.year, from_dt.month, from_dt.day)
        if "to_date" in sig.parameters:
            kw_dated["to_date"] = datetime(to_dt.year, to_dt.month, to_dt.day)
        if kw_dated:
            param_variants.append(kw_dated)
        param_variants.append({})

        for kw in param_variants:
            for attempt in range(2):
                try:
                    res = bse_client.actions(**kw)
                    if isinstance(res, (list, dict)):
                        got_response = True
                        raw_rows = res if isinstance(res, list) else (res.get("Table", []) or [])
                        print(f"[OK] bse.actions({kw}) returned {len(raw_rows)} rows.")
                        break
                except Exception as e:
                    print(f"[WARN] bse.actions({kw}) attempt {attempt + 1} failed: {e}")
                    time.sleep(0.8)
            if got_response:
                break

    # Attempt 2: Direct BSE DefaultData/w via Chrome-impersonated session AND standard requests
    if not got_response:
        params = {
            "Fdate": from_dt.strftime("%Y%m%d"),
            "Purposecode": "",
            "TDate": to_dt.strftime("%Y%m%d"),
            "ddlcategorys": "E",
            "ddlindustrys": "",
            "scripcode": "",
            "segment": "0",
            "strSearch": "S",
        }
        for label, getter in [("curl_cffi", http_sess.get), ("requests", requests.get)]:
            try:
                kw = {"params": params, "timeout": 25}
                if label == "requests":
                    kw["headers"] = BSE_HEADERS
                r = getter("https://api.bseindia.com/BseIndiaAPI/api/DefaultData/w", **kw)
                if r.status_code == 200 and r.text.strip():
                    data = r.json()
                    raw_rows = data if isinstance(data, list) else (data.get("Table", []) or [])
                    got_response = True
                    status = "OK"
                    print(f"[OK] Direct DefaultData/w ({label}) returned {len(raw_rows)} rows.")
                    break
                else:
                    status = f"HTTP_{r.status_code}"
                    print(f"[WARN] Direct DefaultData/w ({label}) HTTP {r.status_code}")
            except Exception as e:
                print(f"[WARN] Direct DefaultData/w ({label}) failed: {e}")
                status = "DEGRADED"

    actions = []
    for row in raw_rows:
        code = str(row.get("scrip_code") or row.get("SCRIP_CD") or "").strip()
        w = by_code.get(code)
        if not w:
            continue
        actions.append({
            "symbol": w["symbol"],
            "company": w["company"] or w["symbol"],
            "group": w["group"],
            "bse_code": code,
            "purpose": str(row.get("Purpose") or row.get("purpose") or "").strip(),
            "ex_date": str(row.get("Ex_date") or row.get("ex_date") or "-").strip(),
            "record_date": str(row.get("RD_Date") or row.get("record_date") or "-").strip(),
            "payment_date": str(row.get("payment_date") or "-").strip(),
            "nse_url": build_nse_filings_url(w["symbol"]),
        })
    return actions, status


def fetch_bse_results_calendar(bse_client, http_sess, watchlist: list[dict], filings: list[dict]) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    by_code = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
    raw_rows = []
    got_response = False
    status = "OK"

    if bse_client is not None:
        for meth_name in ("resultCalendar", "result_calendar", "forthcomingResults", "forthcoming_results", "corporateResultCalendar"):
            if hasattr(bse_client, meth_name):
                try:
                    res = getattr(bse_client, meth_name)()
                    if isinstance(res, (list, dict)):
                        got_response = True
                        raw_rows = res if isinstance(res, list) else (res.get("Table", []) or [])
                        print(f"[OK] bse.{meth_name}() returned {len(raw_rows)} rows.")
                        break
                except Exception as e:
                    print(f"[WARN] bse.{meth_name}() failed: {e}")

    if not got_response:
        from_s = now_ist().date().strftime("%Y%m%d")
        to_s = (now_ist().date() + timedelta(days=45)).strftime("%Y%m%d")
        urls_to_try = [
            ("https://api.bseindia.com/BseIndiaAPI/api/Corpforthresults/w", {}),
            ("https://api.bseindia.com/BseIndiaAPI/api/Corpforthresults/w", {"fromdate": from_s, "todate": to_s, "scripcode": ""}),
            ("https://api.bseindia.com/BseIndiaAPI/api/ForthcomingResults/w", {}),
        ]
        for url, params in urls_to_try:
            try:
                r = http_sess.get(url, params=params, timeout=20)
                if r.status_code == 200 and r.text.strip():
                    data = r.json()
                    cand = data if isinstance(data, list) else (data.get("Table", []) if isinstance(data, dict) else [])
                    got_response = True
                    raw_rows = cand
                    print(f"[OK] Direct {url} returned {len(raw_rows)} rows.")
                    break
                else:
                    status = f"HTTP_{r.status_code}"
            except Exception as e:
                print(f"[WARN] Direct {url} failed: {e}")
                status = "DEGRADED"

    results = []
    seen_syms = set()
    for row in raw_rows:
        code = str(row.get("scrip_Code") or row.get("SCRIP_CD") or row.get("scrip_code") or "").strip()
        w = by_code.get(code)
        if not w:
            continue
        mdate = str(row.get("meeting_date") or row.get("MeetingDate") or row.get("result_date") or "-").strip()
        key = (w["symbol"], mdate)
        if key in seen_syms:
            continue
        seen_syms.add(key)
        results.append({
            "symbol": w["symbol"],
            "company": w["company"] or w["symbol"],
            "group": w["group"],
            "bse_code": code,
            "meeting_date": mdate,
            "purpose": str(row.get("short_name") or row.get("Purpose") or "Financial Results Board Meeting").strip(),
            "nse_url": build_nse_filings_url(w["symbol"]),
        })

    for f in filings:
        hl_low = f.get("headline", "").lower()
        if ("board meeting" in hl_low and "result" in hl_low) or f.get("tag") == "Board Meeting":
            key = (f["symbol"], f.get("timestamp", "")[:10])
            if key not in seen_syms:
                seen_syms.add(key)
                results.append({
                    "symbol": f["symbol"],
                    "company": f["company"],
                    "group": f["group"],
                    "bse_code": f.get("bse_code", ""),
                    "meeting_date": f.get("timestamp", "")[:10] or "Announced",
                    "purpose": f.get("headline", "")[:120],
                    "nse_url": f["nse_url"],
                })

    if got_response:
        status = "OK"
    elif results:
        status = "OK_FROM_FILINGS"

    return results, status


def fetch_bse_notices_rss(http_sess, watchlist: list[dict]) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    notices = []
    try:
        r = http_sess.get("https://www.bseindia.com/data/xml/notices.xml", timeout=20)
        if r.status_code != 200:
            return [], f"HTTP_{r.status_code}"
        feed = feedparser.parse(r.text)
        code_map = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
        name_map = [(normalize_company(w["company"]), w) for w in watchlist if w["bse_code"] and len(normalize_company(w["company"])) >= 6]

        for entry in feed.entries[:250]:
            title = str(entry.get("title", "")).strip()
            summary = str(entry.get("summary", "")).strip()
            link = str(entry.get("link", "")).strip()
            pub = str(entry.get("published", "")).strip()
            blob = f"{title} {summary}"
            blob_norm = normalize_company(blob)

            matched_w = None
            for code, w in code_map.items():
                if code and re.search(rf"\b{re.escape(code)}\b", blob):
                    matched_w = w
                    break
            if not matched_w:
                for nname, w in name_map:
                    if nname in blob_norm:
                        matched_w = w
                        break
            if matched_w:
                notices.append({
                    "notice_id": link or title[:80],
                    "symbol": matched_w["symbol"],
                    "company": matched_w["company"] or matched_w["symbol"],
                    "group": matched_w["group"],
                    "title": title,
                    "published": pub,
                    "link": link,
                })
        return notices[:40], "OK"
    except Exception as e:
        print(f"[WARN] BSE notices.xml RSS failed: {e}")
        return [], "DEGRADED"


# ------------------------------------------------------------------
# 6. Global Macro, Broker News RSS, YouTube XML & Weekly Movers
# ------------------------------------------------------------------
def fetch_global_macro() -> tuple[list[dict], str]:
    tickers = [t[2] for t in GLOBAL_MACRO_TICKERS]
    out = []
    try:
        df = yf.download(tickers, period="15d", interval="1d", group_by="ticker", auto_adjust=False, progress=False, threads=True)
        for region, name, tk in GLOBAL_MACRO_TICKERS:
            try:
                sub = df[tk] if isinstance(df.columns, pd.MultiIndex) else df
                closes = sub["Close"].dropna()
                if len(closes) < 2:
                    continue
                last_val = float(closes.iloc[-1])
                prev_val = float(closes.iloc[-2])
                chg_1d = ((last_val - prev_val) / prev_val) * 100.0 if prev_val else 0.0
                base_5d = float(closes.iloc[-6]) if len(closes) >= 6 else float(closes.iloc[0])
                chg_5d = ((last_val - base_5d) / base_5d) * 100.0 if base_5d else 0.0
                out.append({
                    "region": region,
                    "name": name,
                    "ticker": tk,
                    "last": round(last_val, 2),
                    "chg_1d": round(chg_1d, 2),
                    "chg_5d": round(chg_5d, 2),
                    "date": closes.index[-1].strftime("%Y-%m-%d"),
                })
            except Exception:
                continue
        return out, ("OK" if out else "DEGRADED")
    except Exception as e:
        print(f"[WARN] Global macro download failed: {e}")
        return [], "DEGRADED"


TRUSTED_NEWS_DOMAINS = (
    # Indian Primary Business Desks (English)
    "moneycontrol.com",
    "economictimes.indiatimes.com",
    "livemint.com",
    "business-standard.com",
    "cnbctv18.com",
    "ndtvprofit.com",
    "thehindubusinessline.com",
    "financialexpress.com",
    "businesstoday.in",
    "etnownews.com",
    "zeebiz.com",
    # Global Institutional Wires
    "reuters.com",
    "bloomberg.com",
    # Legal & Governance Red-Flag Desks
    "barandbench.com",
    "livelaw.in",
    # Hindi Business Desks
    "hindi.moneycontrol.com",
    "hindi.economictimes.com",
    "hindi.cnbctv18.com",
    "zeebiz.com/hindi",
)

TRUSTED_NEWS_PUBLISHERS = (
    "moneycontrol",
    "moneycontrol hindi",
    "economic times",
    "economictimes",
    "et hindi",
    "mint",
    "livemint",
    "business standard",
    "cnbctv18",
    "cnbc-tv18",
    "cnbc tv18",
    "cnbc awaaz",
    "ndtv profit",
    "businessline",
    "business line",
    "financial express",
    "business today",
    "et now",
    "zee business",
    "reuters",
    "bloomberg",
    "bar & bench",
    "bar and bench",
    "livelaw",
    "live law",
)

HINDI_NEWS_MARKERS = (
    "hindi.moneycontrol.com",
    "hindi.economictimes.com",
    "hindi.cnbctv18.com",
    "zeebiz.com/hindi",
    "moneycontrol hindi",
    "cnbc awaaz",
    "zee business hindi",
    "et hindi",
)

LEGAL_DESK_MARKERS = (
    "barandbench.com",
    "livelaw.in",
    "bar & bench",
    "bar and bench",
    "livelaw",
    "live law",
)

GLOBAL_DESK_MARKERS = (
    "reuters.com",
    "bloomberg.com",
    "reuters",
    "bloomberg",
)

BLOCKED_NEWS_DOMAINS = (
    "scanx.trade",
    "marketsmojo.com",
    "tipranks.com",
    "simplywall.st",
    "equitymaster.com",
    "investing.com",
    "goodreturns.in",
    "msn.com",
    "yahoo.com",
)


def _parse_rss_dt(entry) -> datetime | None:
    pub_str = str(entry.get("published") or entry.get("updated") or "").strip()
    if pub_str:
        try:
            dt = parsedate_to_datetime(pub_str)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return dt.astimezone(IST)
        except Exception:
            pass
    pp = entry.get("published_parsed") or entry.get("updated_parsed")
    if pp:
        try:
            return datetime(*pp[:6], tzinfo=timezone.utc).astimezone(IST)
        except Exception:
            pass
    return None


def _extract_entry_source(entry, title: str) -> tuple[str, str, str]:
    """Return (clean_title, source_name, source_href)."""
    src_obj = entry.get("source")
    src_name = ""
    src_href = ""
    if isinstance(src_obj, dict):
        src_name = str(src_obj.get("title") or "").strip()
        src_href = str(src_obj.get("href") or "").strip()
    elif src_obj is not None:
        src_name = str(getattr(src_obj, "title", "") or "").strip()
        src_href = str(getattr(src_obj, "href", "") or "").strip()

    clean_title = title
    if " - " in title:
        left, right = title.rsplit(" - ", 1)
        if not src_name and len(right.strip()) <= 45:
            src_name = right.strip()
        if src_name and right.strip().lower() == src_name.lower():
            clean_title = left.strip()
    return clean_title, src_name, src_href


def _is_trusted_news_source(src_name: str, src_href: str, link: str) -> bool:
    blob_url = f"{src_href} {link}".lower()
    if any(b in blob_url for b in BLOCKED_NEWS_DOMAINS):
        return False
    src_low = (src_name or "").lower()
    if any(b.split(".")[0] in src_low for b in BLOCKED_NEWS_DOMAINS):
        return False
    if any(d in blob_url for d in TRUSTED_NEWS_DOMAINS):
        return True
    if any(p in src_low for p in TRUSTED_NEWS_PUBLISHERS):
        return True
    return False


def classify_news_desk(src_name: str, src_href: str, link: str, title: str = "", lang_hint: str = "EN") -> tuple[str, str]:
    """Return (lang, desk_type) where lang in {'EN','HI'} and desk_type categorizes signal desk."""
    blob = f"{src_name} {src_href} {link}".lower()
    has_devanagari = bool(re.search(r"[ऀ-ॿ]", title or ""))
    lang = "HI" if (lang_hint == "HI" or has_devanagari or any(m in blob for m in HINDI_NEWS_MARKERS)) else "EN"
    if any(m in blob for m in LEGAL_DESK_MARKERS):
        return lang, "Legal / Red Flag"
    if any(m in blob for m in GLOBAL_DESK_MARKERS):
        return lang, "Global Wire"
    if lang == "HI":
        return "HI", "Hindi Desk"
    return "EN", "Business Desk"


def _is_stale_quarter_result_headline(title: str, ref_dt: datetime) -> bool:
    """Catch re-stamped old quarterly results articles (e.g. Q2FY27 results re-indexed in late Dec)."""
    t = title.lower()
    result_release_cue = re.search(
        r"(results?:|earnings\s+call|audio\s+recording|concall|transcript|net\s+profit|net\s+loss|revenue\s+(up|down|rises|falls|jumps|slips)|arpu\s+(rises|up|falls)|ebitda|pat\s+(up|down|rises|falls))",
        t,
    )
    if not result_release_cue:
        return False

    m = re.search(r"\bq([1-4])\s*fy\s*(\d{2,4})\b", t)
    if not m:
        return False
    q_num = int(m.group(1))
    fy_raw = int(m.group(2))
    fy_end_year = (2000 + fy_raw) if fy_raw < 100 else fy_raw

    q_end_map = {
        1: (fy_end_year - 1, 6, 30),
        2: (fy_end_year - 1, 9, 30),
        3: (fy_end_year - 1, 12, 31),
        4: (fy_end_year, 3, 31),
    }
    y, mo, dy = q_end_map[q_num]
    q_end_dt = datetime(y, mo, dy, tzinfo=IST)
    max_age_days = 85 if q_num == 4 else 70
    return (ref_dt - q_end_dt).days > max_age_days


def fetch_broker_news_rss(watchlist: list[dict]) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"

    site_en_1 = "(site:moneycontrol.com OR site:economictimes.indiatimes.com OR site:livemint.com OR site:business-standard.com OR site:cnbctv18.com)"
    site_en_2 = "(site:ndtvprofit.com OR site:thehindubusinessline.com OR site:financialexpress.com OR site:businesstoday.in OR site:etnownews.com OR site:zeebiz.com OR site:reuters.com OR site:bloomberg.com)"
    site_legal = "(site:barandbench.com OR site:livelaw.in)"
    site_hi = "(site:hindi.moneycontrol.com OR site:hindi.economictimes.com OR site:hindi.cnbctv18.com OR site:zeebiz.com/hindi)"

    query_specs = [
        (f'("target price" OR "initiates coverage" OR "upgrade" OR "downgrade" OR "buy rating" OR "brokerage") {site_en_1} when:2d', "en-IN", "IN:en", "EN", 54),
        (f'("order win" OR "bagged order" OR "earnings" OR "dividend" OR "buyback" OR "acquisition" OR "capex") {site_en_1} when:2d', "en-IN", "IN:en", "EN", 54),
        (f'("target price" OR "brokerage" OR "upgrade" OR "order win" OR "earnings" OR "dividend" OR "acquisition" OR "block deal") {site_en_2} when:2d', "en-IN", "IN:en", "EN", 54),
        (f'("SEBI" OR "NCLT" OR "NCLAT" OR "GST" OR "penalty" OR "insolvency" OR "probe" OR "show cause") {site_legal} when:5d', "en-IN", "IN:en", "EN", 130),
        (f'("target price" OR "brokerage" OR "order" OR "dividend" OR "results" OR "share" OR "stock") {site_hi} when:2d', "hi", "IN:hi", "HI", 54),
    ]

    now_dt = now_ist()
    matches = []
    seen = set()
    common_words = {"TOTAL", "IDEA", "POWER", "INDIA", "STEEL", "BANK", "ENERGY", "SOLAR", "METRO", "TREND", "PRIME"}
    match_tokens = []
    for w in watchlist:
        toks = []
        if len(w["symbol"]) >= 4 and w["symbol"] not in common_words:
            toks.append(w["symbol"].lower())
        norm = normalize_company(w["company"])
        if len(norm) >= 6:
            toks.append(norm)
        if toks:
            match_tokens.append((w, toks))

    try:
        for q, hl_param, ceid_param, lang_hint, max_hrs in query_specs:
            url = f"https://news.google.com/rss/search?q={quote_plus(q)}&hl={hl_param}&gl=IN&ceid={ceid_param}"
            feed = feedparser.parse(url)
            cutoff_dt = now_dt - timedelta(hours=max_hrs)
            for entry in feed.entries[:65]:
                raw_title = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                if not raw_title:
                    continue

                clean_title, src_name, src_href = _extract_entry_source(entry, raw_title)
                if not _is_trusted_news_source(src_name, src_href, link):
                    continue

                pub_dt = _parse_rss_dt(entry)
                if pub_dt is not None and pub_dt < cutoff_dt:
                    continue

                if _is_stale_quarter_result_headline(clean_title, now_dt):
                    continue

                dedup_key = re.sub(r"[^a-z0-9\u0900-\u097f]", "", clean_title.lower())[:70]
                if dedup_key in seen:
                    continue

                t_low = clean_title.lower()
                t_norm = normalize_company(clean_title)
                hit_w = None
                for w, toks in match_tokens:
                    for tok in toks:
                        if " " in tok:
                            if tok in t_norm:
                                hit_w = w
                                break
                        elif re.search(rf"\b{re.escape(tok)}\b", t_low):
                            hit_w = w
                            break
                    if hit_w:
                        break
                if hit_w:
                    seen.add(dedup_key)
                    lang, desk_type = classify_news_desk(src_name, src_href, link, clean_title, lang_hint=lang_hint)
                    pub_disp = pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else str(entry.get("published", "")).strip()
                    sort_ts = pub_dt.timestamp() if pub_dt else 0.0
                    matches.append({
                        "symbol": hit_w["symbol"],
                        "company": hit_w["company"] or hit_w["symbol"],
                        "title": clean_title,
                        "source": src_name or desk_type,
                        "lang": lang,
                        "desk_type": desk_type,
                        "published": pub_disp,
                        "link": link,
                        "_ts": sort_ts,
                    })

        matches.sort(key=lambda x: x["_ts"], reverse=True)
        for m in matches:
            m.pop("_ts", None)
        return matches[:50], "OK"
    except Exception as e:
        print(f"[WARN] Broker news RSS failed: {e}")
        return [], "DEGRADED"


YT_MARKET_CUES = re.compile(
    r"(stock|share|market|nifty|sensex|earnings|result|concall|transcript|capex|order|dividend|buyback|"
    r"ipo|brokerage|target|sector|bank|psu|pharma|defence|defense|solar|power|infra|auto|steel|ems|it\b|"
    r"rbi|fed\b|budget|fii|dii|gdp|inflation|tariff|crude|oil|gold|silver|rupee|bond|yield|economy|"
    r"ceo|cmd|cfo|managing director|guidance|margin|multibagger|portfolio|investing|fund|etf|ai\b|chip|"
    r"शेयर|बाजार|स्टॉक|निफ्टी|सेंसेक्स|निवेश|बजट|कंपनी|रिजल्ट|बैंक|गोल्ड|सिल्वर|म्यूचुअल|फंड)",
    flags=re.I,
)

YT_NOISE_CUES = re.compile(
    r"(seat sharing|election rally|firing|murder|bollywood|cricket|ipl\b|horoscope|astrology|"
    r"bridal|wedding|celebrity|viral video|biggboss|cyclone|weather|parliament speech|assembly election)",
    flags=re.I,
)


def classify_youtube_video(title: str, category: str, matched_symbols: list[str]) -> tuple[bool, str]:
    """Filter out non-market TV noise and tag high-signal research/concall/macro videos."""
    t = title or ""
    cat_low = (category or "").lower()

    if matched_symbols:
        if re.search(r"(concall|earnings|result|cmd|ceo|cfo|guidance|interview|margin|q[1-4])", t, re.I):
            return True, "Watchlist • Mgmt/Results"
        return True, "Watchlist Hit"

    # Drop obvious non-market politics/entertainment noise on broadcast TV channels
    if YT_NOISE_CUES.search(t) and not YT_MARKET_CUES.search(t):
        return False, "Noise"

    # Research & macro specialist channels stay high-signal even without explicit ticker words
    is_specialist = any(k in cat_low for k in ("research", "fundamental", "macro", "podcast", "deep"))
    if not is_specialist and not YT_MARKET_CUES.search(t):
        return False, "Off-Topic"

    if re.search(r"(concall|earnings call|cmd|ceo|cfo|md\s|management|interview|townhall|explains|reveals)", t, re.I):
        return True, "Concall / Mgmt"
    if re.search(r"(capex|sector|defence|defense|solar|banking|pharma|ems|psu|steel|auto|infra|multibagger|outlook)", t, re.I):
        return True, "Sector / Capex"
    if re.search(r"(rbi|fed\b|budget|fii|tariff|crude|oil|gold|inflation|gdp|yield|china|wall street|odd lots|global)", t, re.I) or "macro" in cat_low:
        return True, "Global / Macro"
    if is_specialist:
        return True, "Deep Research"
    return True, "Market Desk"


def _extract_yt_video_id(entry, link: str) -> str:
    vid = str(entry.get("yt_videoid") or "").strip()
    if vid:
        return vid
    m = re.search(r"(?:v=|/shorts/|youtu\.be/|/live/)([A-Za-z0-9_-]{11})", link or "")
    return m.group(1) if m else ""


def fetch_youtube_feeds(watchlist: list[dict]) -> tuple[list[dict], str]:
    if not YOUTUBE_CSV.exists():
        return [], "NOT_CONFIGURED"
    channels = []
    with YOUTUBE_CSV.open("r", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            name = str(row.get("Channel Name", "")).strip()
            cid = str(row.get("Channel ID", "")).strip()
            cat = str(row.get("Category", "Research")).strip() or "Research"
            lang = str(row.get("Language", "") or "").strip().upper()
            if not lang:
                lang = "HI" if any(k in f"{name} {cat}".lower() for k in ("hindi", "awaaz", "swadesh", "zee business")) else "EN"
            if name and not name.startswith("#") and cid.startswith("UC"):
                channels.append((name, cid, cat, lang))
    if not channels:
        return [], "NOT_CONFIGURED"

    common_words = {"TOTAL", "IDEA", "POWER", "INDIA", "STEEL", "BANK", "ENERGY", "SOLAR", "METRO", "TREND", "PRIME"}
    wl_tokens = []
    for w in watchlist:
        toks = []
        if len(w["symbol"]) >= 4 and w["symbol"] not in common_words:
            toks.append(w["symbol"].lower())
        norm = normalize_company(w["company"])
        if len(norm) >= 6:
            toks.append(norm)
        if toks:
            wl_tokens.append((w["symbol"], toks))

    videos = []
    seen_links = set()
    ok_any = False
    for ch_name, cid, cat, lang in channels:
        try:
            url = f"https://www.youtube.com/feeds/videos.xml?channel_id={cid}"
            feed = feedparser.parse(url)
            if feed.entries:
                ok_any = True
            non_wl_kept = 0
            for entry in feed.entries[:15]:
                title = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                if not title or link in seen_links:
                    continue
                pub = str(entry.get("published", "")).strip()[:16].replace("T", " ")

                t_low = title.lower()
                t_norm = normalize_company(title)
                matched = []
                for sym, toks in wl_tokens:
                    for tok in toks:
                        if " " in tok:
                            if tok in t_norm:
                                matched.append(sym)
                                break
                        elif re.search(rf"\b{re.escape(tok)}\b", t_low):
                            matched.append(sym)
                            break

                keep, sig_tag = classify_youtube_video(title, cat, matched)
                if not keep:
                    continue
                if not matched:
                    if non_wl_kept >= 4:
                        continue
                    non_wl_kept += 1

                seen_links.add(link)
                vid = _extract_yt_video_id(entry, link)
                videos.append({
                    "channel": ch_name,
                    "category": cat,
                    "lang": lang,
                    "signal_tag": sig_tag,
                    "title": title,
                    "published": pub,
                    "link": link,
                    "thumb": f"https://i.ytimg.com/vi/{vid}/mqdefault.jpg" if vid else "",
                    "matched_symbols": sorted(set(matched)),
                })
        except Exception as e:
            print(f"[WARN] YouTube feed error ({ch_name}): {e}")

    # Bubble Watchlist Hits to the top, then newest published first
    videos.sort(key=lambda x: (1 if x["matched_symbols"] else 0, x["published"]), reverse=True)
    return videos[:45], ("OK" if ok_any else "EMPTY_OR_INVALID_ID")


def compute_weekly_movers(watchlist: list[dict]) -> dict | None:
    if not watchlist:
        return None
    tickers = [f"{w['symbol']}.NS" for w in watchlist]
    movers = []
    for i in range(0, len(tickers), 60):
        batch = tickers[i : i + 60]
        try:
            df = yf.download(batch, period="12d", interval="1d", group_by="ticker", auto_adjust=False, progress=False, threads=True)
            for tk in batch:
                sym = tk.replace(".NS", "")
                try:
                    sub = df[tk] if isinstance(df.columns, pd.MultiIndex) else df
                    closes = sub["Close"].dropna()
                    if len(closes) < 2:
                        continue
                    last_c = float(closes.iloc[-1])
                    base_c = float(closes.iloc[-6]) if len(closes) >= 6 else float(closes.iloc[0])
                    pct = ((last_c - base_c) / base_c) * 100.0 if base_c else 0.0
                    movers.append({"symbol": sym, "ltp": round(last_c, 2), "chg_5d": round(pct, 2)})
                except Exception:
                    continue
        except Exception as e:
            print(f"[WARN] Weekly mover batch failed: {e}")

    movers.sort(key=lambda x: x["chg_5d"], reverse=True)
    return {
        "scanned": len(movers),
        "top_gainers": movers[:8],
        "top_losers": sorted(movers[-8:], key=lambda x: x["chg_5d"]) if len(movers) >= 8 else [],
    }


def prune_state(state: dict) -> dict:
    cutoff = (now_ist() - timedelta(days=14)).strftime("%Y-%m-%d")
    for key in ("sent_news_ids", "sent_notice_ids"):
        d = state.get(key, {})
        state[key] = {k: v for k, v in d.items() if str(v) >= cutoff}
    return state


def build_and_send_telegram(mode: str, payload: dict, new_high_filings: list[dict], new_notices: list[dict], no_tg: bool):
    if no_tg:
        return
    if mode == "midday" and not new_high_filings and not new_notices:
        print("[INFO] Midday run: 0 new high-signal filings/notices — staying silent on Telegram.")
        return

    title_map = {
        "morning": "☀️ <b>PRE-MARKET RESEARCH &amp; GLOBAL BRIEF</b>",
        "midday": "⚡ <b>MID-DAY EXCHANGE FILINGS ALERT</b>",
        "evening": "🌆 <b>EVENING FILINGS &amp; RESEARCH DIGEST</b>",
        "weekly": "📅 <b>WEEKLY RESEARCH &amp; MACRO WRAP</b>",
    }
    nse_only_cnt = payload["meta"]["watchlist_count"] - payload["meta"]["mapped_bse_count"]
    map_note = f"{payload['meta']['mapped_bse_count']} BSE" + (f" + {nse_only_cnt} NSE-only" if nse_only_cnt > 0 else "")
    lines = [
        title_map.get(mode, "📰 <b>RESEARCH TERMINAL DIGEST</b>"),
        f"<i>{now_ist_str()} | Tracking {payload['meta']['watchlist_count']} stocks ({map_note})</i>",
        "",
    ]

    if mode in ("morning", "weekly") and payload["global_macro"]:
        lines.append("<b>🌍 Global Macro (1D / 5D)</b>")
        for m in payload["global_macro"]:
            if m["name"] in ("S&P 500", "Nasdaq Comp", "Euro Stoxx 50", "Shanghai Comp", "Nikkei 225", "KOSPI", "FTSE 100", "Nifty 50", "USD / INR", "Brent Crude"):
                ico = "🟢" if m["chg_1d"] >= 0 else "🔴"
                lines.append(f"{ico} {m['name']}: {m['chg_1d']:+.2f}% (5d {m['chg_5d']:+.1f}%)")
        lines.append("")

    if new_high_filings:
        lines.append(f"<b>🏛️ New High-Signal Filings ({len(new_high_filings)})</b>")
        for f in new_high_filings[:12]:
            pdf_part = f' <a href="{f["pdf_url"]}">[PDF]</a>' if f["pdf_url"] else ""
            lines.append(f"• <b>{f['symbol']}</b> [{f['tag']}]: {f['headline'][:110]}{pdf_part}")
        if len(new_high_filings) > 12:
            lines.append(f"<i>+{len(new_high_filings) - 12} more inside Terminal...</i>")
        lines.append("")

    if new_notices:
        lines.append(f"<b>🚨 BSE Surveillance / Exchange Notices ({len(new_notices)})</b>")
        for n in new_notices[:6]:
            lnk = f' <a href="{n["link"]}">[View]</a>' if n["link"] else ""
            lines.append(f"• <b>{n['symbol']}</b>: {n['title'][:100]}{lnk}")
        lines.append("")

    if mode in ("morning", "evening", "weekly"):
        if payload["corporate_actions"]:
            lines.append(f"<b>💎 Upcoming Corp Actions ({len(payload['corporate_actions'])})</b>")
            for a in payload["corporate_actions"][:8]:
                lines.append(f"• <b>{a['symbol']}</b> — {a['purpose'][:60]} (Ex: {a['ex_date']})")
            lines.append("")
        if payload["results_calendar"]:
            lines.append(f"<b>📊 Upcoming Results Dates ({len(payload['results_calendar'])})</b>")
            for r in payload["results_calendar"][:8]:
                lines.append(f"• <b>{r['symbol']}</b> — {r['meeting_date']}")
            lines.append("")

    if mode == "weekly" and payload.get("weekly_summary"):
        ws = payload["weekly_summary"]
        if ws.get("top_gainers"):
            lines.append("<b>🚀 Weekly Top Gainers:</b> " + ", ".join(f"{x['symbol']} ({x['chg_5d']:+.1f}%)" for x in ws["top_gainers"][:5]))
        if ws.get("top_losers"):
            lines.append("<b>🔻 Weekly Top Losers:</b> " + ", ".join(f"{x['symbol']} ({x['chg_5d']:+.1f}%)" for x in ws["top_losers"][:5]))
        lines.append("")

    if payload["meta"]["health"]["status"] not in ("OK",):
        lines.append(f"⚠️ <i>{payload['meta']['health']['message']}</i>")

    if DASHBOARD_URL:
        lines.append(f"Open Terminal: {DASHBOARD_URL}")

    send_telegram("\n".join(lines))


def main():
    parser = argparse.ArgumentParser(description="Standalone Equity Research & Filings Terminal v1.6")
    parser.add_argument("--mode", choices=["morning", "midday", "evening", "weekly"], default="evening")
    parser.add_argument("--no-telegram", action="store_true")
    args = parser.parse_args()

    print(f"=== Standalone Research Terminal v1.6 [{args.mode.upper()}] @ {now_ist_str()} ===")
    watchlist = load_watchlist()
    print(f"[INFO] Loaded {len(watchlist)} symbols from watchlist.csv.")

    BSE_TMP_DIR.mkdir(parents=True, exist_ok=True)
    bse_client = None
    if BSE is not None:
        try:
            bse_client = BSE(download_folder=str(BSE_TMP_DIR))
        except Exception as e:
            print(f"[WARN] Could not init BSE client: {e}")

    http_sess = make_http_session(BSE_HEADERS, warm_url="https://www.bseindia.com/")

    try:
        refresh_bse_scrip_map(watchlist, bse_client, http_sess)
        mapped_cnt = sum(1 for w in watchlist if w["bse_code"])
        nse_only_syms = [w["symbol"] for w in watchlist if not w["bse_code"]]
        print(f"[INFO] Strict BSE Scrip Codes mapped: {mapped_cnt}/{len(watchlist)}")
        if nse_only_syms:
            print(f"[INFO] NSE-only / unmapped symbols ({len(nse_only_syms)}): {', '.join(nse_only_syms[:25])}")

        days_back = 6 if args.mode == "weekly" else (2 if args.mode == "morning" else 1)
        max_pages_day = 55 if args.mode == "weekly" else 45

        filings, st_ann = fetch_bse_announcements(bse_client, http_sess, watchlist, days_back=days_back, max_pages_per_day=max_pages_day)
        corp_actions, st_act = fetch_bse_corporate_actions(bse_client, http_sess, watchlist, days_ahead=45)
        results_cal, st_res = fetch_bse_results_calendar(bse_client, http_sess, watchlist, filings)
    finally:
        if bse_client is not None and hasattr(bse_client, "exit"):
            try:
                bse_client.exit()
            except Exception:
                pass
        if BSE_TMP_DIR.exists():
            shutil.rmtree(BSE_TMP_DIR, ignore_errors=True)

    # Supplement with NSE-only stocks (e.g., stocks listed exclusively on NSE)
    nse_filings, nse_actions, st_nse_only = fetch_nse_only_updates(watchlist, days_back=days_back)
    if nse_filings:
        filings = filings + nse_filings
        high_f = sorted([m for m in filings if m["high_signal"]], key=lambda x: x["timestamp"], reverse=True)
        rout_f = sorted([m for m in filings if not m["high_signal"]], key=lambda x: x["timestamp"], reverse=True)
        filings = high_f + rout_f
    if nse_actions:
        corp_actions = corp_actions + nse_actions

    notices, st_not = fetch_bse_notices_rss(http_sess, watchlist)
    global_macro, st_mac = fetch_global_macro()
    broker_news, st_brk = fetch_broker_news_rss(watchlist) if args.mode in ("evening", "weekly", "morning") else ([], "SKIPPED_MIDDAY")
    yt_videos, st_yt = fetch_youtube_feeds(watchlist) if args.mode in ("evening", "weekly", "morning") else ([], "SKIPPED_MIDDAY")
    weekly_summary = compute_weekly_movers(watchlist) if args.mode == "weekly" else None

    prev_out = load_json(OUT_JSON, {})
    if args.mode == "midday":
        if not broker_news:
            broker_news = prev_out.get("broker_news", [])
        if not yt_videos:
            yt_videos = prev_out.get("youtube_videos", [])
        if weekly_summary is None:
            weekly_summary = prev_out.get("weekly_summary")

    state = prune_state(load_json(STATE_FILE, {"sent_news_ids": {}, "sent_notice_ids": {}, "last_run": ""}))
    today_str = now_ist().strftime("%Y-%m-%d")

    new_high_filings = []
    for f in filings:
        if f["high_signal"] and f["news_id"] not in state["sent_news_ids"]:
            new_high_filings.append(f)
            state["sent_news_ids"][f["news_id"]] = today_str

    new_notices = []
    for n in notices:
        if n["notice_id"] not in state["sent_notice_ids"]:
            new_notices.append(n)
            state["sent_notice_ids"][n["notice_id"]] = today_str

    state["last_run"] = now_ist_str()
    save_json(STATE_FILE, state)

    sources_status = {
        "bse_announcements": st_ann,
        "bse_actions": st_act,
        "bse_results": st_res,
        "bse_notices": st_not,
        "nse_only": st_nse_only,
        "global_macro": st_mac,
        "broker_news": st_brk,
        "youtube": st_yt,
    }
    degraded = [k for k, v in sources_status.items() if str(v).startswith("HTTP_") or v == "DEGRADED"]
    if not watchlist:
        health = {
            "status": "EMPTY_WATCHLIST",
            "message": "Watchlist is empty. Use the Watchlist tab to add stocks or bulk upload a CSV/XLSX file.",
            "sources": sources_status,
        }
    elif degraded:
        health = {
            "status": "DEGRADED",
            "message": f"Feed warning on {', '.join(degraded)} ({', '.join(f'{k}={sources_status[k]}' for k in degraded)}) — check Actions log if persistent.",
            "sources": sources_status,
        }
    else:
        health = {
            "status": "OK",
            "message": f"Healthy — {mapped_cnt}/{len(watchlist)} BSE-mapped (+{len(nse_only_syms)} NSE-only), {len(filings)} filings, {len(corp_actions)} upcoming actions.",
            "sources": sources_status,
        }

    payload = {
        "meta": {
            "generated_at": now_ist_str(),
            "mode": args.mode,
            "watchlist_count": len(watchlist),
            "mapped_bse_count": mapped_cnt,
            "nse_only_symbols": nse_only_syms,
            "high_signal_count": sum(1 for f in filings if f["high_signal"]),
            "health": health,
        },
        "global_macro": global_macro,
        "filings": filings[:200],
        "corporate_actions": corp_actions[:100],
        "results_calendar": results_cal[:100],
        "surveillance_notices": notices[:40],
        "broker_news": broker_news[:50],
        "youtube_videos": yt_videos[:45],
        "weekly_summary": weekly_summary,
    }
    save_json(OUT_JSON, payload)
    print(f"[OK] Wrote {OUT_JSON} ({len(filings)} filings, {len(corp_actions)} actions, {len(results_cal)} results, {len(global_macro)} macro).")
    build_and_send_telegram(args.mode, payload, new_high_filings, new_notices, args.no_telegram)


if __name__ == "__main__":
    main()
