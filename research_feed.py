#!/usr/bin/env python3
"""
Standalone Equity Research & Filings Terminal (v1.9.1 — ₹0/month)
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

Upgrades in v1.7:
  - Anti-403 Multi-Profile curl_cffi BSE session (no mismatched hardcoded UA).
  - Official Exchange XML RSS Fallbacks (BSE announcements.xml + NSE public
    Online_announcements.xml, Board_Meetings.xml, InsiderTrading.xml, Circulars.xml).
  - Official Regulator RSS: SEBI (sebirss.xml) & RBI (pressreleases_rss.xml,
    notifications_rss.xml) for enforcement/penalty/supervisory alerts.
  - Smart Cache Retention: never wipes corporate_actions/results_calendar/filings
    to 0 on transient HTTP_403 from cloud IPs; prunes only expired dates.
  - Expanded Enforcement / Fraud / Forensic Red-Flag classifier (phrase-level
    ED/IT safeguards — zero false positives on Executive Director or IT services).
  - Strict headline-level ticker matcher (short 2–3 char tickers extra strict),
    shorter Google News site: queries, weekend lookback, Mint & Pulse direct RSS,
    and fuzzy syndicated-story deduplication.

Upgrades in v1.8:
  - Cross-Asset Macro Shock Gauges: US 10Y/5Y/3M Treasury Yields (with bps move),
    US Dollar Index (DXY), WTI Crude, Silver, Brent, Gold, USD/INR & India VIX,
    plus automated Macro Stress Badges & overall Risk-Off/Caution/Normal regime.
  - Geopolitics & Central Bank Wire (`macro_news`): pulls OilPrice.com, FT Markets,
    Reuters, Bloomberg, WSJ, CNBC, RBI, and Indian macro desks across Energy/Hormuz,
    Fed/Yields/FX, Tariffs/China, and Bullion/Commodities with fuzzy deduplication.

Upgrades in v1.9 (100% Cloud-Only, PC-Independent Architecture):
  - Layer 1: Whole-market NSE JSON API fallback warmed on NSE's filings page
    (`/companies-listing/corporate-filings-announcements`), covering announcements,
    corporate actions, board meetings, and daily Bulk/Block deals (`largedeal`).
  - Layer 2: Dual-exchange cookie-free XML RSS pack — adds BSE `CorpActionFeed.xml`
    & `BoardMeetingsFeed.xml`, and switches NSE to live `InsiderTrading.xml` (no
    underscore) alongside `Corporate_action.xml`, `Board_Meetings.xml`, etc.
  - Layer 3: Persistent Calendar Ledger (`calendar_state.json`) + `yfinance`
    `Est. (Yahoo)` gap-filler with strict Upgrade & Lock: any exchange-confirmed
    date immediately replaces and locks over Yahoo estimates, and past dates prune.

Refinements in v1.9.1:
  - Per-endpoint NSE API health tracking (`ann`, `ca`, `bm`, `deals`) — eliminates
    false `bse_actions=HTTP_403` when NSE returns 200 with 0 watchlist matches.
  - Calm `NSE Primary Active` info status in UI (no false `⚠️` warning on Telegram).
  - Per-feed Layer 2 XML RSS gating + cross-layer filing deduplication (PDF URL +
    same-day symbol/headline similarity).
  - Strict subsidiary boundary guard in `_match_watchlist_entity()` (prevents parent
    companies from matching distinct listed subsidiaries like Financial Services).
  - Expanded Reg. 8 PIT business-update detection & cleaner NSE PDF filename stripping.
"""

import argparse
import csv
import inspect
import json
import os
import re
import shutil
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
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
CALENDAR_STATE_FILE = ROOT / "calendar_state.json"
SCRIP_MAP_FILE = ROOT / "bse_scrip_map.json"
BSE_TMP_DIR = ROOT / ".bse_tmp"

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "").strip()
DASHBOARD_URL = os.getenv("DASHBOARD_URL", "").strip()

BSE_API_HEADERS = {
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": "https://www.bseindia.com/corporates/ann.html",
    "Origin": "https://www.bseindia.com",
    "Sec-Fetch-Dest": "empty",
    "Sec-Fetch-Mode": "cors",
    "Sec-Fetch-Site": "same-site",
}

BSE_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36",
    **BSE_API_HEADERS,
}

NSE_FILINGS_WARM_URL = "https://www.nseindia.com/companies-listing/corporate-filings-announcements"

NSE_API_HEADERS = {
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
    "Referer": NSE_FILINGS_WARM_URL,
}

NSE_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36",
    **NSE_API_HEADERS,
}

RSS_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/134.0.0.0 Safari/537.36",
    "Accept": "application/rss+xml, application/xml, text/xml;q=0.9, */*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}

BSE_CFFI_PROFILES = ("chrome", "chrome131", "chrome124", "safari17_0")

# Tuple: (kind, region, name, ticker, unit, headwind_up)
# headwind_up=True means rising values are typically a headwind for Indian equities
GLOBAL_MACRO_TICKERS = [
    # --- Macro Shock Gauges (Yields · FX · Crude · Bullion · VIX) ---
    ("shock", "Commodities", "Brent Crude", "BZ=F", "$", True),
    ("shock", "Commodities", "WTI Crude", "CL=F", "$", True),
    ("shock", "Commodities", "Gold Futures", "GC=F", "$", False),
    ("shock", "Commodities", "Silver Futures", "SI=F", "$", False),
    ("shock", "Rates", "US 10Y Yield", "^TNX", "%", True),
    ("shock", "Rates", "US 5Y Yield", "^FVX", "%", True),
    ("shock", "Rates", "US 3M T-Bill", "^IRX", "%", True),
    ("shock", "FX", "US Dollar (DXY)", "DX-Y.NYB", "", True),
    ("shock", "FX", "USD / INR", "INR=X", "₹", True),
    ("shock", "India", "India VIX", "^INDIAVIX", "", True),
    # --- Global Equity Benchmarks ---
    ("equity", "US", "S&P 500", "^GSPC", "", False),
    ("equity", "US", "Nasdaq Comp", "^IXIC", "", False),
    ("equity", "EU", "Euro Stoxx 50", "^STOXX50E", "", False),
    ("equity", "EU", "DAX (Germany)", "^GDAXI", "", False),
    ("equity", "China", "Shanghai Comp", "000001.SS", "", False),
    ("equity", "China", "Hang Seng (HK)", "^HSI", "", False),
    ("equity", "Japan", "Nikkei 225", "^N225", "", False),
    ("equity", "S. Korea", "KOSPI", "^KS11", "", False),
    ("equity", "UK", "FTSE 100", "^FTSE", "", False),
    ("equity", "India", "Nifty 50", "^NSEI", "", False),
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
    ("Enforcement / Fraud", [
        r"\bcbi\b", r"enforcement\s+directorate",
        r"\bed\s+(raid|raids|summons|attach|attaches|attached|probe|search|notice|arrest)",
        r"\bpmla\b", r"\bsfio\b", r"serious\s+fraud", r"\beow\b",
        r"economic\s+offences\s+wing", r"\bdri\b", r"\bdggi\b",
        r"income\s+tax\s+(raid|raids|search|survey|notice|demand|action)",
        r"\bit\s+(raid|raids|search|survey)\b",
        r"search\s+and\s+seizure", r"provisional\s+attachment",
        r"\bfir\b", r"chargesheet", r"charge-?sheet", r"\barrest(ed)?\b",
        r"\bfraud\b", r"fraudulent", r"forensic\s+audit", r"whistle-?blower",
        r"auditor\s+resign", r"resignation\s+of\s+(statutory\s+)?auditor",
        r"\bnfra\b", r"qualified\s+opinion", r"restatement",
        r"diversion\s+of\s+funds", r"siphoning", r"shell\s+compan",
        r"fake\s+invoice", r"related\s+party\s+(transaction|dispute|violation)",
        r"debarred", r"restrained\s+from\s+accessing", r"\bsat\s+order\b",
        r"securities\s+appellate\s+tribunal", r"wilful\s+defaulter",
        r"pledge\s+invocation", r"invocation\s+of\s+pledge",
        r"rating\s+downgrade", r"downgraded\s+to", r"outlook\s+negative",
        r"warning\s+letter", r"import\s+alert", r"\boai\b",
        r"\bcirp\b", r"corporate\s+insolvency", r"insolvency", r"bankruptcy",
    ]),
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
    ("Insider / PIT", [r"insider\s+trading", r"sast", r"reg\.?\s*29\(2\)", r"promoter.*(acquir|dispos|sell|sold|bought)", r"bulk\s+deal", r"block\s+deal", r"substantial\s+acquisition", r"pledge", r"inter-?se\s+transfer"]),
    ("M&A / Deal", [r"acquisition", r"amalgamation", r"merger", r"demerger", r"joint\s+venture", r"divestment", r"slump\s+sale", r"stake\s+sale", r"open\s+offer"]),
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


def parse_any_date(date_str: str):
    """Parse common BSE/NSE/ISO dates ('15 Jan 2027', '15-Jan-2027', '2027-01-15', '15/01/2027')."""
    s = str(date_str or "").strip()
    if not s or s in ("-", "NA", "N/A", "Announced"):
        return None
    s_head = re.sub(r"T.*$", "", s).strip()
    s_head = re.sub(r"\s+\d{2}:\d{2}.*$", "", s_head).strip()
    s_head = re.sub(r",\s*", " ", s_head).strip()
    for fmt in ("%Y-%m-%d", "%d %b %Y", "%d-%b-%Y", "%d %B %Y", "%d-%B-%Y", "%d/%m/%Y", "%d-%m-%Y", "%Y%m%d"):
        try:
            return datetime.strptime(s_head, fmt).date()
        except Exception:
            continue
    return None


def make_http_session(headers: dict, warm_url: str = "", impersonate: str = "chrome"):
    """
    Create a browser-fingerprinted session. When using curl_cffi, strip any manually
    hardcoded User-Agent so it matches curl_cffi's TLS/Sec-Ch-Ua fingerprint (avoids Akamai 403).
    """
    if cffi_requests is not None:
        try:
            sess = cffi_requests.Session(impersonate=impersonate)
            clean_hdrs = {k: v for k, v in (headers or {}).items() if k.lower() != "user-agent"}
            sess.headers.update(clean_hdrs)
            if warm_url:
                try:
                    sess.get(warm_url, timeout=12)
                except Exception:
                    pass
            return sess
        except Exception as e:
            print(f"[WARN] curl_cffi({impersonate}) init failed ({e}); falling back.")
    sess = requests.Session()
    sess.headers.update(headers or {})
    if warm_url:
        try:
            sess.get(warm_url, timeout=12)
        except Exception:
            pass
    return sess


def bse_api_get(http_sess, url: str, params: dict = None, timeout: int = 25):
    """GET against api.bseindia.com with automatic curl_cffi profile rotation on HTTP 403."""
    last_resp = None
    try:
        r = http_sess.get(url, params=params, timeout=timeout)
        last_resp = r
        if r.status_code != 403:
            return r
    except Exception as e:
        print(f"[WARN] Primary BSE session error on {url}: {e}")

    # Rotate curl_cffi TLS profiles if WAF returned HTTP 403
    if cffi_requests is not None:
        for prof in BSE_CFFI_PROFILES[1:]:
            try:
                alt = make_http_session(BSE_API_HEADERS, warm_url="https://www.bseindia.com/corporates/ann.html", impersonate=prof)
                r2 = alt.get(url, params=params, timeout=timeout)
                last_resp = r2
                if r2.status_code == 200:
                    print(f"[OK] BSE API accepted alternate TLS profile: {prof}")
                    return r2
            except Exception:
                continue

    if last_resp is not None and last_resp.status_code == 403:
        srv = last_resp.headers.get("Server") or last_resp.headers.get("server") or "unknown"
        print(f"[DIAG] BSE HTTP 403 on {url} (Server={srv}). Likely datacenter IP WAF block.")
    return last_resp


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
    # Pre-results / Reg. 8 PIT code disclosures (e.g. quarterly AUM/disbursement/business updates)
    # are company business updates, NOT insider trades — catch them before Insider / PIT.
    if re.search(r"(schedule\s+a\s+of\s+reg\.?\s*8|(?:read\s+with|r/w)\s+reg(?:ulation)?\.?\s*8\b|reg(?:ulation)?\.?\s*8\s+of\s+sebi\s*\(?prohibition\s+of\s+insider\s+trading|pre[-_\s]?results?|quarterly\s+business\s+update|business\s+update|fair\s+disclosure|gross\s+disbursement|aum\s+grew)", blob):
        return True, "Press / Pres"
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
            r = bse_api_get(http_sess, "https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w", params=params, timeout=25)
            if r is None:
                status = "DEGRADED"
                break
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
    nse_sess = make_http_session(NSE_API_HEADERS, warm_url=NSE_FILINGS_WARM_URL, impersonate="chrome")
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
                        "confidence": "confirmed",
                        "source": "NSE API",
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
        for label, getter in [("bse_api_get", lambda u, **kw: bse_api_get(http_sess, u, **kw)), ("requests", requests.get)]:
            try:
                kw = {"params": params, "timeout": 25}
                if label == "requests":
                    kw["headers"] = BSE_HEADERS
                r = getter("https://api.bseindia.com/BseIndiaAPI/api/DefaultData/w", **kw)
                if r is not None and r.status_code == 200 and r.text.strip():
                    data = r.json()
                    raw_rows = data if isinstance(data, list) else (data.get("Table", []) or [])
                    got_response = True
                    status = "OK"
                    print(f"[OK] Direct DefaultData/w ({label}) returned {len(raw_rows)} rows.")
                    break
                else:
                    status = f"HTTP_{r.status_code}" if r is not None else "DEGRADED"
                    print(f"[WARN] Direct DefaultData/w ({label}) {status}")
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
            "confidence": "confirmed",
            "source": "BSE API",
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
                r = bse_api_get(http_sess, url, params=params, timeout=20)
                if r is None:
                    status = "DEGRADED"
                    continue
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
            "confidence": "confirmed",
            "source": "BSE API",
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
                    "confidence": "confirmed",
                    "source": "Exchange Filing",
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
def _parse_exchange_rss_dt(raw: str) -> datetime | None:
    s = str(raw or "").strip()
    if not s:
        return None
    try:
        dt = parsedate_to_datetime(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.astimezone(IST)
    except Exception:
        pass
    for fmt in ("%d-%b-%Y %H:%M:%S", "%d-%b-%Y %H:%M", "%d %b %Y %H:%M:%S", "%Y-%m-%d %H:%M:%S", "%d/%m/%Y %H:%M:%S", "%d-%m-%Y %H:%M:%S"):
        try:
            return datetime.strptime(s, fmt).replace(tzinfo=IST)
        except Exception:
            continue
    return None


def _build_wl_match_index(watchlist: list[dict]):
    by_code = {w["bse_code"]: w for w in watchlist if w.get("bse_code")}
    by_sym = {w["symbol"].upper(): w for w in watchlist if w.get("symbol")}
    norms = []
    for w in watchlist:
        n = normalize_company(w.get("company", ""))
        if len(n) >= 6:
            norms.append((n, w))
    # Match longest normalized names first so shorter prefixes don't collide
    norms.sort(key=lambda x: len(x[0]), reverse=True)
    return by_code, by_sym, norms


SUBSIDIARY_QUALIFIERS = {
    "financial", "finance", "finserv", "housing", "life", "capital", "motors",
    "logistics", "holidays", "power", "green", "energy", "holdings", "holding",
    "technologies", "tech", "agro", "chemicals", "steel", "retail", "hotels",
    "ports", "transmission", "gas", "infra", "infrastructure", "consumer",
    "healthcare", "pharma", "bank", "insurance", "securities", "amc", "asset",
    "ventures", "realty", "properties", "telecom", "communications", "media",
    "cement", "passenger", "commercial", "digital", "global", "international",
    "electronics", "defence", "defense", "aviation", "mobility", "solar",
}


def _match_watchlist_entity(blob: str, by_code: dict, by_sym: dict, norms: list):
    """Match an exchange/regulator RSS item strictly to a watchlist company (guards parent vs subsidiary)."""
    for code, w in by_code.items():
        if code and re.search(rf"\b{re.escape(code)}\b", blob):
            return w

    # Preserve 'ltd'/'limited' in a lightweight raw-word string so "Parent Ltd - financial results"
    # is NOT confused with "Parent Financial Services Ltd".
    raw_words = re.sub(r"[^a-z0-9 ]", " ", str(blob or "").lower())
    raw_words = re.sub(r"\s+", " ", raw_words).strip()
    b_norm = normalize_company(blob)

    for nname, w in norms:
        if not re.search(rf"(?:^|\s){re.escape(nname)}(?:$|\s)", b_norm):
            continue
        # Check the word immediately following the matched company name in raw_words (before Ltd/Limited)
        toks = nname.split()
        raw_pat = r"(?:^|\s)" + r"(?:\s+(?:and|the|india))?\s+".join(re.escape(t) for t in toks) + r"\s+([a-z0-9]+)"
        m_next = re.search(raw_pat, raw_words)
        if m_next:
            nxt = m_next.group(1)
            if nxt not in ("ltd", "limited", "india", "private", "pvt") and nxt in SUBSIDIARY_QUALIFIERS and nxt not in toks:
                continue
        return w

    # Exact uppercase ticker match only for symbols >= 4 chars (avoids short acronym noise)
    for sym, w in by_sym.items():
        if len(sym) >= 4 and re.search(rf"(?:^|[\s(\[,:]){re.escape(sym)}(?:$|[\s)\],:])", blob):
            return w
    return None


def _fetch_xml_text(http_sess, url: str, timeout: int = 20) -> tuple[str, str]:
    """Fetch public XML RSS feed cleanly with browser headers and fallback requests."""
    for client in (http_sess, requests):
        try:
            kw = {"timeout": timeout}
            if client is requests:
                kw["headers"] = RSS_HEADERS
            else:
                kw["headers"] = {"Accept": RSS_HEADERS["Accept"]}
            r = client.get(url, **kw)
            if r.status_code == 200 and r.text.strip().startswith("<"):
                return r.text, "OK"
            last_st = f"HTTP_{r.status_code}"
        except Exception as e:
            last_st = "DEGRADED"
    return "", last_st


def fetch_bse_announcements_rss(http_sess, watchlist: list[dict], max_age_days: int = 7) -> tuple[list[dict], str]:
    """Fallback Layer 1: Official BSE announcements XML (www.bseindia.com/data/xml/announcements.xml)."""
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    xml_text, st = _fetch_xml_text(http_sess, "https://www.bseindia.com/data/xml/announcements.xml", timeout=20)
    if st != "OK":
        return [], st
    feed = feedparser.parse(xml_text)
    by_code, by_sym, norms = _build_wl_match_index(watchlist)
    cutoff_dt = now_ist() - timedelta(days=max_age_days)
    filings = []
    seen = set()
    for entry in feed.entries[:350]:
        title = str(entry.get("title", "")).strip()
        summary = str(entry.get("summary", "") or entry.get("description", "")).strip()
        link = str(entry.get("link", "")).strip()
        pub_raw = str(entry.get("published", "")).strip()
        pub_dt = _parse_exchange_rss_dt(pub_raw)
        if pub_dt is not None and pub_dt < cutoff_dt:
            continue
        w = _match_watchlist_entity(f"{title} {summary}", by_code, by_sym, norms)
        if not w:
            continue
        clean_desc = re.sub(r"<[^>]+>", " ", summary)
        clean_desc = re.sub(r"\s+", " ", clean_desc).strip()
        hl = clean_desc or title
        nid = f"BSERSS_{w['symbol']}_{re.sub(r'[^A-Za-z0-9]', '', hl)[:32]}"
        if nid in seen:
            continue
        seen.add(nid)
        is_high, tag = classify_filing(hl, "BSE RSS", "")
        alt_url = ""
        if "AttachLive/" in link:
            alt_url = link.replace("AttachLive/", "AttachHis/")
        elif "AttachHis/" in link:
            alt_url = link.replace("AttachHis/", "AttachLive/")
        filings.append({
            "news_id": nid,
            "symbol": w["symbol"],
            "company": w["company"] or w["symbol"],
            "group": w["group"],
            "bse_code": w["bse_code"],
            "category": "BSE RSS Backup",
            "tag": tag,
            "high_signal": is_high,
            "headline": hl,
            "timestamp": pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else pub_raw[:22],
            "pdf_url": link if link.startswith("http") else "",
            "pdf_alt_url": alt_url,
            "nse_url": build_nse_filings_url(w["symbol"]),
            "screener_url": f"https://www.screener.in/company/{quote_plus(w['symbol'])}/consolidated/",
            "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(w['symbol'])}",
        })
    return filings, f"OK_RSS({len(filings)})"


def _enrich_nse_rss_headline(hl: str, link: str) -> str:
    """Append clean context from NSE PDF filename when description is generic (e.g. Pre_Results_December_2026)."""
    if not link or not link.lower().endswith(".pdf"):
        return hl
    fname = link.rsplit("/", 1)[-1]
    fname = re.sub(r"\.pdf$", "", fname, flags=re.I)
    # Strip any uploader/symbol prefix (including lowercase or underscores like M_MFIN_ or ferozebaria_) + 10-14 digit timestamp
    fname = re.sub(r"^[A-Za-z0-9_\-]+?_\d{10,14}_", "", fname)
    fname = re.sub(r"^(?:signed|final)[_\-]+", "", fname, flags=re.I)
    fname = re.sub(r"[_\-]*(signed|final|nse|bse)$", "", fname, flags=re.I)
    # Insert spaces in camelCase/joined tokens like Q3FY27quarterlyupdate -> Q3FY27 quarterlyupdate
    label = re.sub(r"[_\-]+", " ", fname).strip()
    label = re.sub(r"\s+", " ", label).strip()
    if label and len(label) >= 6 and label.lower() not in hl.lower():
        if re.search(r"(general\s+updates|updates|type\s+of\s+security|reg\.?\s*30|press\s+release)", hl, re.I):
            return f"{label} — {hl}"
    return hl


def fetch_nse_rss_pack(watchlist: list[dict], max_age_days: int = 7) -> tuple[list[dict], list[dict], list[dict], list[dict], str]:
    """
    Fallback Layer 2: Official cookie-free NSE public XML RSS feeds on nsearchives.nseindia.com.
    Includes Corporate_action.xml (keeps Actions populated during BSE API 403) and enforces strict
    date cutoffs on Online_announcements.xml & InsiderTrading.xml (drops stale months-old items).
    Returns (filings, corp_actions, board_meetings_results_cal, circular_notices, status).
    """
    if not watchlist:
        return [], [], [], [], "EMPTY_WATCHLIST"
    nse_rss_sess = make_http_session(RSS_HEADERS)
    by_code, by_sym, norms = _build_wl_match_index(watchlist)
    filings, corp_actions, results_cal, notices = [], [], [], []
    seen_f, seen_a, seen_r, seen_n = set(), set(), set(), set()
    ok_feeds = 0
    today_d = now_ist().date()
    cutoff_dt = now_ist() - timedelta(days=max_age_days)

    feeds_spec = [
        ("ann", "https://nsearchives.nseindia.com/content/RSS/Online_announcements.xml"),
        ("ca", "https://nsearchives.nseindia.com/content/RSS/Corporate_action.xml"),
        ("bm", "https://nsearchives.nseindia.com/content/RSS/Board_Meetings.xml"),
        ("pit", "https://nsearchives.nseindia.com/content/RSS/InsiderTrading.xml"),
        ("circ", "https://nsearchives.nseindia.com/content/RSS/Circulars.xml"),
    ]
    for kind, url in feeds_spec:
        xml_text, st = _fetch_xml_text(nse_rss_sess, url, timeout=18)
        if st != "OK":
            continue
        ok_feeds += 1
        feed = feedparser.parse(xml_text)
        for entry in feed.entries[:250]:
            title = str(entry.get("title", "")).strip()
            summary = re.sub(r"<[^>]+>", " ", str(entry.get("summary", "") or entry.get("description", "")))
            summary = re.sub(r"\s+", " ", summary).strip()
            link = str(entry.get("link", "")).strip()
            pub_raw = str(entry.get("published", "")).strip()
            pub_dt = _parse_exchange_rss_dt(pub_raw)
            ts_str = pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else pub_raw[:22]

            w = _match_watchlist_entity(f"{title} {summary}", by_code, by_sym, norms)
            if not w:
                continue

            if kind in ("ann", "pit"):
                # Drop stale entries (NSE InsiderTrading.xml frequently holds months-old rows!)
                if pub_dt is not None and pub_dt < cutoff_dt:
                    continue
                if pub_dt is None and link:
                    m_fn = re.search(r"_(\d{2})(\d{2})(202\d)\d{6}", link)
                    if m_fn:
                        try:
                            fn_dt = datetime(int(m_fn.group(3)), int(m_fn.group(2)), int(m_fn.group(1)), tzinfo=IST)
                            if fn_dt < cutoff_dt:
                                continue
                        except Exception:
                            pass

                raw_hl = summary or title
                hl = _enrich_nse_rss_headline(raw_hl, link)
                cat_lbl = "NSE RSS • Insider/PIT" if kind == "pit" else "NSE RSS"
                nid = f"NSERSSXML_{kind}_{w['symbol']}_{re.sub(r'[^A-Za-z0-9]', '', raw_hl)[:30]}_{ts_str[:10]}"
                if nid in seen_f:
                    continue
                seen_f.add(nid)
                is_high, tag = classify_filing(hl, "Insider / PIT" if kind == "pit" else cat_lbl, "")
                if kind == "pit" and not is_high:
                    is_high, tag = True, "Insider / PIT"
                filings.append({
                    "news_id": nid,
                    "symbol": w["symbol"],
                    "company": w["company"] or w["symbol"],
                    "group": w["group"],
                    "bse_code": w["bse_code"],
                    "category": cat_lbl,
                    "tag": tag,
                    "high_signal": is_high,
                    "headline": hl,
                    "timestamp": ts_str,
                    "pdf_url": link if link.startswith("http") else "",
                    "pdf_alt_url": "",
                    "nse_url": build_nse_filings_url(w["symbol"]),
                    "screener_url": f"https://www.screener.in/company/{quote_plus(w['symbol'])}/consolidated/",
                    "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(w['symbol'])}",
                })
            elif kind == "ca":
                blob_ca = f"{title} {summary}"
                m_ex = re.search(r"Ex[-\s]*Date\s*[:\-]\s*(\d{1,2}[-\s][A-Za-z]{3}[-\s]\d{4})", blob_ca, re.I)
                ex_str = m_ex.group(1) if m_ex else "-"
                ex_d = parse_any_date(ex_str)
                if ex_d is not None and ex_d < today_d:
                    continue
                if ex_d is None and pub_dt is not None and pub_dt < cutoff_dt:
                    continue
                m_rec = re.search(r"Record\s*Date\s*[:\-]\s*(\d{1,2}[-\s][A-Za-z]{3}[-\s]\d{4})", blob_ca, re.I)
                rec_str = m_rec.group(1) if m_rec else "-"
                purpose = re.sub(r"\|?\s*(Ex[-\s]*Date|Record\s*Date)\s*[:\-].*$", "", summary, flags=re.I).strip()
                purpose = re.sub(r"^(Purpose\s*[:\-]\s*)", "", purpose, flags=re.I).strip() or title
                key = (w["symbol"], ex_str, purpose[:40])
                if key in seen_a:
                    continue
                seen_a.add(key)
                corp_actions.append({
                    "symbol": w["symbol"],
                    "company": w["company"] or w["symbol"],
                    "group": w["group"],
                    "bse_code": w["bse_code"],
                    "purpose": f"[NSE] {purpose[:110]}",
                    "ex_date": ex_str,
                    "record_date": rec_str,
                    "payment_date": "-",
                    "confidence": "confirmed",
                    "source": "NSE XML",
                    "nse_url": build_nse_filings_url(w["symbol"]),
                })
            elif kind == "bm":
                m_dt = re.search(r"\b(\d{1,2}[-\s][A-Za-z]{3}[-\s]\d{4})\b", f"{summary} {title}")
                mdate = m_dt.group(1) if m_dt else (pub_dt.strftime("%Y-%m-%d") if pub_dt else "Announced")
                md_obj = parse_any_date(mdate)
                if md_obj is not None and md_obj < today_d:
                    continue
                if md_obj is None and pub_dt is not None and pub_dt < cutoff_dt:
                    continue
                key = (w["symbol"], mdate)
                if key in seen_r:
                    continue
                seen_r.add(key)
                results_cal.append({
                    "symbol": w["symbol"],
                    "company": w["company"] or w["symbol"],
                    "group": w["group"],
                    "bse_code": w["bse_code"],
                    "meeting_date": mdate,
                    "purpose": (summary or title)[:120],
                    "confidence": "confirmed",
                    "source": "NSE XML",
                    "nse_url": build_nse_filings_url(w["symbol"]),
                })
            elif kind == "circ":
                if pub_dt is not None and pub_dt < cutoff_dt:
                    continue
                nid = link or title[:80]
                if nid in seen_n:
                    continue
                seen_n.add(nid)
                notices.append({
                    "notice_id": nid,
                    "symbol": w["symbol"],
                    "company": w["company"] or w["symbol"],
                    "group": w["group"],
                    "source_tag": "NSE Circular",
                    "title": f"[NSE] {title}",
                    "published": ts_str,
                    "link": link,
                })

    status = f"OK_NSE_RSS({ok_feeds}/5)" if ok_feeds else "DEGRADED"
    return filings, corp_actions, results_cal, notices, status


def fetch_nse_market_fallback(watchlist: list[dict], days_back: int = 2, days_ahead: int = 45) -> tuple[list[dict], list[dict], list[dict], dict, str]:
    """
    Layer 1 (v1.9): Whole-market NSE JSON API fallback warmed on NSE's filings page
    (avoids NSE homepage 403). Pulls equity announcements, corporate actions, board meetings,
    and daily bulk/block large deals in 4 fast requests.
    """
    ep_ok = {"ann": False, "ca": False, "bm": False, "deals": False}
    if not watchlist:
        return [], [], [], ep_ok, "EMPTY_WATCHLIST"

    by_sym = {w["symbol"].upper(): w for w in watchlist}
    nse_sess = make_http_session(NSE_API_HEADERS, warm_url=NSE_FILINGS_WARM_URL, impersonate="chrome")
    today_d = now_ist().date()
    from_past = (today_d - timedelta(days=days_back)).strftime("%d-%m-%Y")
    today_s = today_d.strftime("%d-%m-%Y")
    to_fut = (today_d + timedelta(days=days_ahead)).strftime("%d-%m-%Y")

    filings, corp_actions, results_cal = [], [], []
    seen_f, seen_a, seen_r = set(), set(), set()
    ok_parts = []

    def _nse_get_json(url: str, params: dict = None):
        for attempt in range(2):
            try:
                r = nse_sess.get(url, params=params, timeout=18)
                if r.status_code == 200 and r.text.strip()[:1] in ("[", "{"):
                    return r.json()
                if r.status_code in (401, 403) and attempt == 0:
                    try:
                        nse_sess.get(NSE_FILINGS_WARM_URL, timeout=12)
                    except Exception:
                        pass
                    time.sleep(0.5)
                    continue
                return None
            except Exception:
                if attempt == 0:
                    time.sleep(0.4)
        return None

    # 1. Whole-market corporate announcements
    ann_data = _nse_get_json(
        "https://www.nseindia.com/api/corporate-announcements",
        params={"index": "equities", "from_date": from_past, "to_date": today_s},
    )
    if isinstance(ann_data, list):
        ep_ok["ann"] = True
        ok_parts.append(f"ann:{len(ann_data)}")
        for item in ann_data:
            sym = clean_symbol(item.get("symbol", ""))
            w = by_sym.get(sym)
            if not w:
                continue
            raw_hl = str(item.get("attchmntText") or item.get("desc") or "").strip()
            cat = str(item.get("desc") or "NSE Filing").strip()
            dt_s = str(item.get("an_dt") or item.get("sort_date") or "").strip()
            pdf = str(item.get("attchmntFile") or "").strip()
            if not raw_hl:
                continue
            hl = _enrich_nse_rss_headline(raw_hl, pdf)
            nid = f"NSEAPI_{sym}_{dt_s}_{re.sub(r'[^A-Za-z0-9]', '', raw_hl)[:28]}"
            if nid in seen_f:
                continue
            seen_f.add(nid)
            is_high, tag = classify_filing(f"{cat} {hl}", cat, "")
            pub_dt = _parse_exchange_rss_dt(dt_s)
            filings.append({
                "news_id": nid,
                "symbol": sym,
                "company": w["company"] or str(item.get("sm_name") or sym).strip(),
                "group": w["group"],
                "bse_code": w["bse_code"],
                "category": f"NSE API • {cat}",
                "tag": tag,
                "high_signal": is_high,
                "headline": hl,
                "timestamp": pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else dt_s,
                "pdf_url": pdf if pdf.startswith("http") else "",
                "pdf_alt_url": "",
                "nse_url": build_nse_filings_url(sym),
                "screener_url": f"https://www.screener.in/company/{quote_plus(sym)}/consolidated/",
                "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(sym)}",
            })

    # 2. Whole-market upcoming corporate actions
    ca_data = _nse_get_json(
        "https://www.nseindia.com/api/corporates-corporateActions",
        params={"index": "equities", "from_date": today_s, "to_date": to_fut},
    )
    if isinstance(ca_data, list):
        ep_ok["ca"] = True
        ok_parts.append(f"ca:{len(ca_data)}")
        for item in ca_data:
            sym = clean_symbol(item.get("symbol", ""))
            w = by_sym.get(sym)
            if not w:
                continue
            ex_dt = str(item.get("exDate") or "-").strip()
            ex_d = parse_any_date(ex_dt)
            if ex_d is not None and ex_d < today_d:
                continue
            subj = str(item.get("subject") or "").strip()
            key = (sym, ex_dt, subj[:40])
            if key in seen_a:
                continue
            seen_a.add(key)
            corp_actions.append({
                "symbol": sym,
                "company": w["company"] or str(item.get("comp") or sym).strip(),
                "group": w["group"],
                "bse_code": w["bse_code"],
                "purpose": subj or "Corporate Action",
                "ex_date": ex_dt,
                "record_date": str(item.get("recDate") or "-").strip(),
                "payment_date": "-",
                "confidence": "confirmed",
                "source": "NSE API",
                "nse_url": build_nse_filings_url(sym),
            })

    # 3. Whole-market upcoming board meetings / results calendar
    bm_data = _nse_get_json(
        "https://www.nseindia.com/api/corporate-board-meetings",
        params={"index": "equities", "from_date": today_s, "to_date": to_fut},
    )
    if isinstance(bm_data, list):
        ep_ok["bm"] = True
        ok_parts.append(f"bm:{len(bm_data)}")
        for item in bm_data:
            sym = clean_symbol(item.get("bm_symbol") or item.get("symbol") or "")
            w = by_sym.get(sym)
            if not w:
                continue
            mdate = str(item.get("bm_date") or item.get("meeting_date") or "-").strip()
            md = parse_any_date(mdate)
            if md is not None and md < today_d:
                continue
            purp = str(item.get("bm_purpose") or item.get("bm_desc") or "Board Meeting / Results").strip()
            key = (sym, mdate)
            if key in seen_r:
                continue
            seen_r.add(key)
            results_cal.append({
                "symbol": sym,
                "company": w["company"] or str(item.get("sm_name") or sym).strip(),
                "group": w["group"],
                "bse_code": w["bse_code"],
                "meeting_date": mdate,
                "purpose": purp[:140],
                "confidence": "confirmed",
                "source": "NSE API",
                "nse_url": build_nse_filings_url(sym),
            })

    # 4. Latest trading day's Bulk & Block Deals snapshot
    ld_data = _nse_get_json("https://www.nseindia.com/api/snapshot-capital-market-largedeal")
    if isinstance(ld_data, dict):
        ep_ok["deals"] = True
        as_on = str(ld_data.get("as_on_date") or today_d.strftime("%Y-%m-%d")).strip()
        deal_hits = 0
        for bucket_key, label in (("BULK_DEALS_DATA", "Bulk Deal"), ("BLOCK_DEALS_DATA", "Block Deal")):
            for row in (ld_data.get(bucket_key) or []):
                sym = clean_symbol(row.get("symbol", ""))
                w = by_sym.get(sym)
                if not w:
                    continue
                client = str(row.get("clientName") or "").strip()
                side = str(row.get("buySell") or "").strip().upper()
                qty = str(row.get("qty") or "").strip()
                watp = str(row.get("watp") or "").strip()
                hl = f"[{label}] {side} {qty} shares @ ₹{watp} by {client}".strip()
                nid = f"NSEDEAL_{label[:3]}_{sym}_{as_on}_{re.sub(r'[^A-Za-z0-9]', '', client)[:18]}_{side}"
                if nid in seen_f:
                    continue
                seen_f.add(nid)
                deal_hits += 1
                filings.append({
                    "news_id": nid,
                    "symbol": sym,
                    "company": w["company"] or sym,
                    "group": w["group"],
                    "bse_code": w["bse_code"],
                    "category": f"NSE {label}",
                    "tag": "Insider / PIT",
                    "high_signal": True,
                    "headline": hl,
                    "timestamp": as_on,
                    "pdf_url": "",
                    "pdf_alt_url": "",
                    "nse_url": build_nse_filings_url(sym),
                    "screener_url": f"https://www.screener.in/company/{quote_plus(sym)}/consolidated/",
                    "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(sym)}",
                })
        ok_parts.append(f"deals:{deal_hits}")

    status = f"OK({','.join(ok_parts)})" if ok_parts else "BLOCKED_CLOUD"
    return filings, corp_actions, results_cal, ep_ok, status


def fetch_bse_xml_calendar(http_sess, watchlist: list[dict]) -> tuple[list[dict], list[dict], str]:
    """
    Layer 2B (v1.9): Official BSE public XML calendar feeds on www.bseindia.com/data/XML/:
      - CorpActionFeed.xml (verified live: includes scrip code & Ex-Date)
      - BoardMeetingsFeed.xml (best-effort board meetings feed)
    """
    if not watchlist:
        return [], [], "EMPTY_WATCHLIST"

    by_code, by_sym, norms = _build_wl_match_index(watchlist)
    today_d = now_ist().date()
    corp_actions, results_cal = [], []
    seen_a, seen_r = set(), set()
    ok_cnt = 0

    # 1. BSE CorpActionFeed.xml (fallback .aspx)
    ca_xml = ""
    for url in (
        "https://www.bseindia.com/data/XML/CorpActionFeed.xml",
        "https://www.bseindia.com/data/XML/CorpActionFeed.aspx",
    ):
        txt, st = _fetch_xml_text(http_sess, url, timeout=18)
        if st == "OK":
            ca_xml = txt
            ok_cnt += 1
            break

    if ca_xml:
        feed = feedparser.parse(ca_xml)
        for entry in feed.entries[:300]:
            title = str(entry.get("title", "")).strip()
            summary = re.sub(r"<[^>]+>", " ", str(entry.get("summary", "") or entry.get("description", "")))
            summary = re.sub(r"\s+", " ", summary).strip()
            blob = f"{title} {summary}"
            w = _match_watchlist_entity(blob, by_code, by_sym, norms)
            if not w:
                continue
            m_ex = re.search(r"EX\s*Date\s*[:\-]\s*(\d{1,2}\s+[A-Za-z]{3,9},?\s*\d{4}|\d{1,2}[-/]\w+[-/]\d{4})", blob, re.I)
            ex_str = m_ex.group(1).replace(",", "").strip() if m_ex else "-"
            ex_d = parse_any_date(ex_str)
            if ex_d is not None and ex_d < today_d:
                continue
            purpose = summary or title
            purpose = re.sub(r"^.*?\(\d{6}\)\s*[-–:]?\s*", "", purpose).strip() or title
            key = (w["symbol"], ex_str, purpose[:40])
            if key in seen_a:
                continue
            seen_a.add(key)
            corp_actions.append({
                "symbol": w["symbol"],
                "company": w["company"] or w["symbol"],
                "group": w["group"],
                "bse_code": w["bse_code"],
                "purpose": purpose[:120],
                "ex_date": ex_str,
                "record_date": "-",
                "payment_date": "-",
                "confidence": "confirmed",
                "source": "BSE XML",
                "nse_url": build_nse_filings_url(w["symbol"]),
            })

    # 2. BSE BoardMeetingsFeed.xml (best-effort)
    bm_xml = ""
    for url in (
        "https://www.bseindia.com/data/XML/BoardMeetingsFeed.xml",
        "https://www.bseindia.com/data/xml/BoardMeetingsFeed.xml",
    ):
        txt, st = _fetch_xml_text(http_sess, url, timeout=16)
        if st == "OK":
            bm_xml = txt
            ok_cnt += 1
            break

    if bm_xml:
        feed = feedparser.parse(bm_xml)
        for entry in feed.entries[:250]:
            title = str(entry.get("title", "")).strip()
            summary = re.sub(r"<[^>]+>", " ", str(entry.get("summary", "") or entry.get("description", "")))
            summary = re.sub(r"\s+", " ", summary).strip()
            blob = f"{title} {summary}"
            w = _match_watchlist_entity(blob, by_code, by_sym, norms)
            if not w:
                continue
            m_dt = re.search(r"(\d{1,2}[-\s][A-Za-z]{3,9},?[-\s]\d{4}|\d{1,2}/\d{1,2}/\d{4})", blob)
            mdate = m_dt.group(1).replace(",", "").strip() if m_dt else "-"
            md = parse_any_date(mdate)
            if md is not None and md < today_d:
                continue
            key = (w["symbol"], mdate)
            if key in seen_r:
                continue
            seen_r.add(key)
            results_cal.append({
                "symbol": w["symbol"],
                "company": w["company"] or w["symbol"],
                "group": w["group"],
                "bse_code": w["bse_code"],
                "meeting_date": mdate,
                "purpose": (summary or title)[:120],
                "confidence": "confirmed",
                "source": "BSE XML",
                "nse_url": build_nse_filings_url(w["symbol"]),
            })

    return corp_actions, results_cal, (f"OK({ok_cnt}/2)" if ok_cnt else "UNAVAILABLE")


def _extract_yf_date(val):
    """Normalize a yfinance calendar value (date, datetime, Timestamp, or list thereof) into date."""
    if val is None:
        return None
    if isinstance(val, (list, tuple)):
        dates = [d for d in (_extract_yf_date(x) for x in val) if d is not None]
        return min(dates) if dates else None
    if hasattr(val, "date") and callable(val.date):
        try:
            return val.date()
        except Exception:
            pass
    if isinstance(val, datetime):
        return val.date()
    if hasattr(val, "year") and hasattr(val, "month") and hasattr(val, "day"):
        return val
    return parse_any_date(str(val))


def fetch_yfinance_calendar_estimates(
    watchlist: list[dict],
    confirmed_res_syms: set[str],
    confirmed_act_syms: set[str],
    days_ahead: int = 60,
) -> tuple[list[dict], list[dict], str]:
    """
    Layer 3B (v1.9): Fast threaded `yfinance` calendar gap-filler.
    Queries ONLY symbols lacking an exchange-confirmed date, returning clearly tagged
    `confidence="estimated"` / `source="Est. (Yahoo)"` entries within the next 60 days.
    """
    targets = [w for w in watchlist if (w["symbol"] not in confirmed_res_syms) or (w["symbol"] not in confirmed_act_syms)]
    if not targets:
        return [], [], "NONE_NEEDED"

    today_d = now_ist().date()
    max_d = today_d + timedelta(days=days_ahead)
    est_actions, est_results = [], []

    def _probe_one(w: dict):
        sym = w["symbol"]
        out_a, out_r = None, None
        for suffix in (".NS", ".BO"):
            try:
                cal = yf.Ticker(f"{sym}{suffix}").calendar
                if cal is None:
                    continue
                if hasattr(cal, "to_dict") and not isinstance(cal, dict):
                    try:
                        cal = cal.to_dict()
                    except Exception:
                        continue
                if not isinstance(cal, dict) or not cal:
                    continue

                if sym not in confirmed_res_syms:
                    ed = _extract_yf_date(cal.get("Earnings Date"))
                    if ed is not None and today_d <= ed <= max_d:
                        out_r = {
                            "symbol": sym,
                            "company": w["company"] or sym,
                            "group": w["group"],
                            "bse_code": w["bse_code"],
                            "meeting_date": ed.strftime("%d %b %Y"),
                            "purpose": "Estimated Earnings Window (Yahoo Finance — awaits exchange notice)",
                            "confidence": "estimated",
                            "source": "Est. (Yahoo)",
                            "nse_url": build_nse_filings_url(sym),
                        }

                if sym not in confirmed_act_syms:
                    exd = _extract_yf_date(cal.get("Ex-Dividend Date"))
                    if exd is not None and today_d <= exd <= max_d:
                        out_a = {
                            "symbol": sym,
                            "company": w["company"] or sym,
                            "group": w["group"],
                            "bse_code": w["bse_code"],
                            "purpose": "Estimated Ex-Dividend Date (Yahoo Finance — awaits exchange notice)",
                            "ex_date": exd.strftime("%d %b %Y"),
                            "record_date": "-",
                            "payment_date": "-",
                            "confidence": "estimated",
                            "source": "Est. (Yahoo)",
                            "nse_url": build_nse_filings_url(sym),
                        }
                break
            except Exception:
                continue
        return out_a, out_r

    try:
        with ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(_probe_one, w) for w in targets]
            for fut in as_completed(futs):
                try:
                    a, r = fut.result()
                    if a:
                        est_actions.append(a)
                    if r:
                        est_results.append(r)
                except Exception:
                    continue
        return est_actions, est_results, f"OK({len(est_results)}res,{len(est_actions)}act)"
    except Exception as e:
        print(f"[WARN] yfinance calendar estimate sweep failed: {e}")
        return [], [], "DEGRADED"


def _cal_sort_key(item: dict, date_field: str):
    d = parse_any_date(item.get(date_field, ""))
    conf_rank = 0 if item.get("confidence", "confirmed") == "confirmed" else 1
    return (0 if d is not None else 1, d.toordinal() if d is not None else 9999999, conf_rank, item.get("symbol", ""))


def reconcile_calendar_ledger(
    cal_state: dict,
    watchlist: list[dict],
    fresh_actions: list[dict],
    fresh_results: list[dict],
    est_actions: list[dict],
    est_results: list[dict],
    today_date,
) -> tuple[list[dict], list[dict], dict]:
    """
    Layer 3A (v1.9): Persistent Calendar Ledger (`calendar_state.json`) with strict Upgrade & Lock:
      1. Preserves previously captured upcoming exchange dates across rolling RSS / 403 runs.
      2. Auto-prunes expired dates (< today_date) and symbols removed from watchlist.csv.
      3. UPGRADE: When an exchange-confirmed date arrives for a symbol, it immediately
         replaces/removes any `estimated` Yahoo entry for that symbol.
      4. LOCK: Yahoo estimates can NEVER overwrite or sit alongside a `confirmed` date
         for the same symbol.
    """
    wl_syms = {w["symbol"] for w in watchlist}

    # --- 1. Results / Board Meetings Ledger ---
    res_map: dict[tuple[str, str], dict] = {}
    for item in (cal_state.get("results_calendar") or []):
        sym = clean_symbol(item.get("symbol", ""))
        if not sym or sym not in wl_syms:
            continue
        md = parse_any_date(item.get("meeting_date", ""))
        if md is not None and md < today_date:
            continue
        it = dict(item)
        it.setdefault("confidence", "confirmed")
        it.setdefault("source", "Exchange")
        key = (sym, md.isoformat() if md else str(it.get("meeting_date", "")))
        res_map[key] = it

    # Apply fresh exchange-confirmed results (UPGRADE: purge all estimated entries for that symbol!)
    for item in fresh_results:
        sym = clean_symbol(item.get("symbol", ""))
        if not sym or sym not in wl_syms:
            continue
        md = parse_any_date(item.get("meeting_date", ""))
        if md is not None and md < today_date:
            continue
        for k in [k for k, v in res_map.items() if k[0] == sym and v.get("confidence") == "estimated"]:
            res_map.pop(k, None)
        it = dict(item)
        it["confidence"] = "confirmed"
        it.setdefault("source", "Exchange")
        key = (sym, md.isoformat() if md else str(it.get("meeting_date", "")))
        res_map[key] = it

    confirmed_res_syms = {k[0] for k, v in res_map.items() if v.get("confidence") == "confirmed"}

    # Apply Yahoo estimates ONLY for symbols WITHOUT a confirmed date (LOCK)
    for item in est_results:
        sym = clean_symbol(item.get("symbol", ""))
        if not sym or sym not in wl_syms or sym in confirmed_res_syms:
            continue
        md = parse_any_date(item.get("meeting_date", ""))
        if md is None or md < today_date:
            continue
        for k in [k for k, v in res_map.items() if k[0] == sym and v.get("confidence") == "estimated"]:
            res_map.pop(k, None)
        it = dict(item)
        it["confidence"] = "estimated"
        it["source"] = "Est. (Yahoo)"
        res_map[(sym, md.isoformat())] = it

    # --- 2. Corporate Actions Ledger ---
    act_map: dict[tuple[str, str, str], dict] = {}
    for item in (cal_state.get("corporate_actions") or []):
        sym = clean_symbol(item.get("symbol", ""))
        if not sym or sym not in wl_syms:
            continue
        exd = parse_any_date(item.get("ex_date", ""))
        if exd is not None and exd < today_date:
            continue
        it = dict(item)
        it.setdefault("confidence", "confirmed")
        it.setdefault("source", "Exchange")
        key = (sym, exd.isoformat() if exd else str(it.get("ex_date", "")), str(it.get("purpose", ""))[:30].lower())
        act_map[key] = it

    for item in fresh_actions:
        sym = clean_symbol(item.get("symbol", ""))
        if not sym or sym not in wl_syms:
            continue
        exd = parse_any_date(item.get("ex_date", ""))
        if exd is not None and exd < today_date:
            continue
        for k in [k for k, v in act_map.items() if k[0] == sym and v.get("confidence") == "estimated"]:
            act_map.pop(k, None)
        it = dict(item)
        it["confidence"] = "confirmed"
        it.setdefault("source", "Exchange")
        key = (sym, exd.isoformat() if exd else str(it.get("ex_date", "")), str(it.get("purpose", ""))[:30].lower())
        act_map[key] = it

    confirmed_act_syms = {k[0] for k, v in act_map.items() if v.get("confidence") == "confirmed"}

    for item in est_actions:
        sym = clean_symbol(item.get("symbol", ""))
        if not sym or sym not in wl_syms or sym in confirmed_act_syms:
            continue
        exd = parse_any_date(item.get("ex_date", ""))
        if exd is None or exd < today_date:
            continue
        for k in [k for k, v in act_map.items() if k[0] == sym and v.get("confidence") == "estimated"]:
            act_map.pop(k, None)
        it = dict(item)
        it["confidence"] = "estimated"
        it["source"] = "Est. (Yahoo)"
        act_map[(sym, exd.isoformat(), "est_div")] = it

    merged_actions = sorted(act_map.values(), key=lambda x: _cal_sort_key(x, "ex_date"))
    merged_results = sorted(res_map.values(), key=lambda x: _cal_sort_key(x, "meeting_date"))

    new_state = {
        "updated_at": now_ist_str(),
        "yahoo_refreshed_at": cal_state.get("yahoo_refreshed_at", ""),
        "corporate_actions": merged_actions,
        "results_calendar": merged_results,
    }
    return merged_actions, merged_results, new_state


def dedupe_filings(filings: list[dict]) -> list[dict]:
    """
    Collapse duplicate filings across BSE API, NSE API, BSE XML, and NSE XML:
      1. Exact PDF/XML URL match (e.g. identical NSE PDF from both NSE API & NSE RSS).
      2. Same symbol + same date + same disclosure (e.g. same Reg. 30 / Q3 update filed on
         both BSE and NSE with slightly different cover-letter text).
    Prefers NSE API / BSE API over RSS fallbacks and richer headlines over generic ones.
    """
    if len(filings) <= 1:
        return filings

    def _prio(f: dict) -> tuple:
        cat = str(f.get("category") or "").lower()
        src_rank = 0 if ("nse api" in cat or ("rss" not in cat and "backup" not in cat)) else 1
        hl_len = len(str(f.get("headline") or ""))
        has_pdf = 0 if f.get("pdf_url") else 1
        return (src_rank, has_pdf, -hl_len)

    ordered = sorted(filings, key=_prio)
    kept = []
    seen_pdfs = set()
    seen_sym_day_sig = []

    for f in ordered:
        pdf = str(f.get("pdf_url") or "").strip().lower()
        if pdf and pdf in seen_pdfs:
            continue

        sym = str(f.get("symbol") or "").upper()
        day = str(f.get("timestamp") or "")[:10]
        tag = str(f.get("tag") or "")
        hl_low = re.sub(r"[^a-z0-9 ]", " ", str(f.get("headline") or "").lower())
        toks = {w for w in hl_low.split() if len(w) >= 3 and w not in _DEDUP_STOP}

        is_dup = False
        for ksym, kday, ktag, ktoks in seen_sym_day_sig:
            if ksym != sym or (day and kday and kday != day):
                continue
            # Same symbol + same day + same high-signal tag & overlapping keywords or both Press/Pres business updates
            if toks and ktoks:
                inter = len(toks & ktoks)
                union = len(toks | ktoks)
                if union and (inter / union) >= 0.45:
                    is_dup = True
                    break
            # Cross-exchange same-day Reg. 30 / Reg. 8 business update duplicate check
            if ktag == tag and tag == "Press / Pres":
                is_reg8 = any(w in toks for w in ("regulation", "sebi", "pre", "results", "quarterly", "business", "update"))
                k_reg8 = any(w in ktoks for w in ("regulation", "sebi", "pre", "results", "quarterly", "business", "update"))
                if is_reg8 and k_reg8:
                    is_dup = True
                    break
        if is_dup:
            continue

        if pdf:
            seen_pdfs.add(pdf)
        seen_sym_day_sig.append((sym, day, tag, toks))
        kept.append(f)

    return kept


def fetch_regulator_rss(http_sess, watchlist: list[dict]) -> tuple[list[dict], str]:
    """
    Official Regulator RSS (verified live):
      - SEBI: https://www.sebi.gov.in/sebirss.xml
      - RBI Press Releases: https://rbi.org.in/pressreleases_rss.xml
      - RBI Notifications: https://rbi.org.in/notifications_rss.xml
    Surfaces watchlist-specific orders, enforcement actions, and bank/NBFC penalties.
    """
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    by_code, by_sym, norms = _build_wl_match_index(watchlist)
    reg_sess = make_http_session(RSS_HEADERS)
    hits = []
    seen = set()
    ok_cnt = 0

    reg_feeds = [
        ("SEBI Order", "https://www.sebi.gov.in/sebirss.xml", True),
        ("RBI Penalty/PR", "https://rbi.org.in/pressreleases_rss.xml", False),
        ("RBI Directive", "https://rbi.org.in/notifications_rss.xml", False),
    ]
    for src_tag, url, skip_rc in reg_feeds:
        xml_text, st = _fetch_xml_text(reg_sess, url, timeout=18)
        if st != "OK":
            continue
        ok_cnt += 1
        feed = feedparser.parse(xml_text)
        for entry in feed.entries[:60]:
            title = str(entry.get("title", "")).strip()
            summary = re.sub(r"<[^>]+>", " ", str(entry.get("summary", "") or entry.get("description", "")))
            link = str(entry.get("link", "")).strip()
            pub_raw = str(entry.get("published", "")).strip()
            pub_dt = _parse_exchange_rss_dt(pub_raw)
            blob = f"{title} {summary}"
            w = _match_watchlist_entity(blob, by_code, by_sym, norms)
            if not w:
                # Skip unrelated recovery certificates / general notices
                if skip_rc and re.search(r"\b(rc\s*no|recovery\s+certificate|appeal\s+no)\b", title, re.I):
                    continue
                continue
            nid = link or f"{src_tag}_{w['symbol']}_{title[:50]}"
            if nid in seen:
                continue
            seen.add(nid)
            hits.append({
                "notice_id": nid,
                "symbol": w["symbol"],
                "company": w["company"] or w["symbol"],
                "group": w["group"],
                "source_tag": src_tag,
                "title": f"[{src_tag}] {title}",
                "published": pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else pub_raw[:22],
                "link": link,
            })

    return hits, (f"OK({ok_cnt}/3)" if ok_cnt else "DEGRADED")


def _evaluate_tile_stress(name: str, last_val: float, chg_1d: float, chg_bps: float | None) -> dict | None:
    """Return automated macro stress badge for key shock gauges."""
    if name == "Brent Crude":
        if chg_1d >= 3.5:
            return {"level": "high", "label": "OIL SPIKE"}
        if last_val >= 90.0:
            return {"level": "high", "label": "STRESS >$90"}
        if last_val >= 85.0:
            return {"level": "warn", "label": "ELEVATED"}
    elif name == "WTI Crude":
        if chg_1d >= 3.5:
            return {"level": "high", "label": "OIL SPIKE"}
        if last_val >= 82.0:
            return {"level": "high", "label": "STRESS >$82"}
    elif name == "US 10Y Yield":
        if chg_bps is not None and chg_bps >= 10.0:
            return {"level": "high", "label": "YIELD SPIKE"}
        if last_val >= 5.0:
            return {"level": "high", "label": "STRESS >5%"}
        if last_val >= 4.6:
            return {"level": "warn", "label": "HIGH YIELD"}
    elif name == "US 5Y Yield":
        if last_val >= 4.9:
            return {"level": "warn", "label": "HIGH YIELD"}
    elif name == "US Dollar (DXY)":
        if chg_1d >= 0.8:
            return {"level": "high", "label": "DXY SURGE"}
        if last_val >= 106.0:
            return {"level": "high", "label": "STRONG USD"}
        if last_val >= 104.0:
            return {"level": "warn", "label": "FIRM USD"}
    elif name == "USD / INR":
        if chg_1d >= 0.6:
            return {"level": "high", "label": "INR DROP"}
        if last_val >= 90.0:
            return {"level": "warn", "label": "WEAK INR"}
    elif name == "India VIX":
        if chg_1d >= 12.0:
            return {"level": "high", "label": "VIX SPIKE"}
        if last_val >= 20.0:
            return {"level": "high", "label": "HIGH VIX"}
        if last_val >= 16.0:
            return {"level": "warn", "label": "ELEVATED VIX"}
    elif name == "Gold Futures":
        if chg_1d >= 2.0:
            return {"level": "warn", "label": "SAFE HAVEN"}
    return None


def summarize_macro_regime(macro_items: list[dict]) -> dict:
    """Compute overall VCP pre-trade macro regime from active stress badges."""
    highs = []
    warns = []
    for m in macro_items:
        st = m.get("stress")
        if not st:
            continue
        unit = m.get("unit", "")
        val_s = f"{m['last']:.2f}%" if unit == "%" else (f"{unit}{m['last']:.2f}" if unit else f"{m['last']:.2f}")
        tag = f"{m['name']} {val_s} ({st['label']})"
        if st.get("level") == "high":
            highs.append(tag)
        else:
            warns.append(tag)
    if len(highs) >= 2:
        return {
            "level": "SHOCK",
            "label": "RISK-OFF / MACRO SHOCK",
            "summary": "Multiple cross-asset stress thresholds active — tighten VCP breakout selectivity & watch gap risk.",
            "triggers": highs + warns,
        }
    if len(highs) == 1 or len(warns) >= 2:
        return {
            "level": "CAUTION",
            "label": "CAUTION / ELEVATED STRESS",
            "summary": "Elevated macro headwind(s) active — favor relative-strength leaders and avoid stretched entries.",
            "triggers": highs + warns,
        }
    return {
        "level": "NORMAL",
        "label": "NORMAL MACRO REGIME",
        "summary": "No major cross-asset stress triggers active across crude, yields, DXY, INR, or VIX.",
        "triggers": warns,
    }


def fetch_global_macro() -> tuple[list[dict], dict, str]:
    tickers = [t[3] for t in GLOBAL_MACRO_TICKERS]
    out = []
    try:
        df = yf.download(tickers, period="15d", interval="1d", group_by="ticker", auto_adjust=False, progress=False, threads=True)
        for kind, region, name, tk, unit, headwind_up in GLOBAL_MACRO_TICKERS:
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
                chg_bps = round((last_val - prev_val) * 100.0, 1) if unit == "%" else None
                chg_bps_5d = round((last_val - base_5d) * 100.0, 1) if unit == "%" else None
                stress = _evaluate_tile_stress(name, last_val, chg_1d, chg_bps)
                out.append({
                    "kind": kind,
                    "region": region,
                    "name": name,
                    "ticker": tk,
                    "unit": unit,
                    "headwind_up": headwind_up,
                    "last": round(last_val, 2),
                    "chg_1d": round(chg_1d, 2),
                    "chg_5d": round(chg_5d, 2),
                    "chg_bps": chg_bps,
                    "chg_bps_5d": chg_bps_5d,
                    "stress": stress,
                    "date": closes.index[-1].strftime("%Y-%m-%d"),
                })
            except Exception:
                continue
        regime = summarize_macro_regime(out)
        return out, regime, ("OK" if out else "DEGRADED")
    except Exception as e:
        print(f"[WARN] Global macro download failed: {e}")
        return [], summarize_macro_regime([]), "DEGRADED"


MACRO_TRUSTED_DOMAINS = (
    "reuters.com",
    "bloomberg.com",
    "ft.com",
    "wsj.com",
    "cnbc.com",
    "oilprice.com",
    "rbi.org.in",
    "federalreserve.gov",
    "economictimes.indiatimes.com",
    "livemint.com",
    "business-standard.com",
    "moneycontrol.com",
    "cnbctv18.com",
    "ndtvprofit.com",
    "informistmedia.com",
)

MACRO_TRUSTED_PUBLISHERS = (
    "reuters",
    "bloomberg",
    "financial times",
    "wall street journal",
    "wsj",
    "cnbc",
    "oilprice",
    "rbi",
    "reserve bank of india",
    "economic times",
    "mint",
    "livemint",
    "business standard",
    "moneycontrol",
    "ndtv profit",
    "informist",
)

MACRO_CAT_RULES = [
    ("Geopolitics / Energy", re.compile(
        r"(hormuz|iran|israel|middle\s+east|gulf|opec|brent|wti|crude|oil\s+price|oil\s+market|tanker|red\s+sea|shipping|"
        r"ukraine|russia|venezuela|sanction|pipeline|lng\b|refiner|airstrike|missile|war\s+premium|energy\s+crisis)",
        re.I,
    )),
    ("Tariffs / Trade", re.compile(
        r"(tariff|trade\s+war|rare\s+earth|export\s+control|us-china|china\s+trade|semiconductor\s+(ban|sanction|export)|"
        r"section\s+301|duties|customs\s+duty|supply\s+chain|embargo)",
        re.I,
    )),
    ("Fed / Yields / FX", re.compile(
        r"(federal\s+reserve|\bfed\b|fomc|powell|treasury\s+yield|10-year|bond\s+yield|\bcpi\b|\bpce\b|inflation|"
        r"interest\s+rate|rate\s+hike|rate\s+cut|\brbi\b|mpc\b|repo\s+rate|rupee|usd/inr|dollar\s+index|\bdxy\b|forex\s+reserves|fii\s+outflow)",
        re.I,
    )),
    ("Gold / Commodities", re.compile(
        r"(\bgold\b|\bsilver\b|bullion|spot\s+gold|gold\s+futures|copper|safe\s+haven|precious\s+metal|commodit)",
        re.I,
    )),
]


def classify_macro_headline(title: str) -> str:
    t = title or ""
    for cat, pat in MACRO_CAT_RULES:
        if pat.search(t):
            return cat
    return "Global Macro"


def _is_trusted_macro_source(src_name: str, src_href: str, link: str) -> bool:
    blob_url = f"{src_href} {link}".lower()
    if any(b in blob_url for b in BLOCKED_NEWS_DOMAINS):
        return False
    src_low = (src_name or "").lower()
    if any(d in blob_url for d in MACRO_TRUSTED_DOMAINS):
        return True
    if any(p in src_low for p in MACRO_TRUSTED_PUBLISHERS):
        return True
    return False


def fetch_geopolitics_macro_rss() -> tuple[list[dict], str]:
    """
    Fetch institutional Geopolitics, Energy, Central Bank & Commodities headlines:
      - Direct RSS: OilPrice.com, Financial Times Markets, RBI Press Releases (macro-filtered)
      - Compact Google News RSS across Reuters, Bloomberg, FT, WSJ, CNBC, OilPrice & Indian macro desks
    """
    now_dt = now_ist()
    is_weekend = now_dt.weekday() in (5, 6, 0)
    win_tag = "when:4d" if is_weekend else "when:3d"
    max_hrs = 108 if is_weekend else 78
    cutoff_dt = now_dt - timedelta(hours=max_hrs)

    items = []
    seen_urls = set()
    ok_sources = 0

    MACRO_NOISE_SUBDOMAINS = (
        "hr.economictimes.", "ciso.economictimes.", "retail.economictimes.",
        "auto.economictimes.", "health.economictimes.", "realty.economictimes.",
        "travel.economictimes.", "telecom.economictimes.", "hospitality.economictimes.",
        "cio.economictimes.", "brandequity.economictimes.", "ethrworld", "et ciso",
        "et retail", "et auto", "et health", "et realty", "et hospitality",
    )
    MACRO_NOISE_TITLE_RE = re.compile(
        r"(\|\s*tag\s*\||\w\+\w\+\w|starts\s+hiring|appoints\s+.{2,35}\s+as\s+executive\s+director|"
        r"new\s+rs\s*10|new\s+rs\s*20|banknotes?|enhanced\s+security\s+features|chief\s+information\s+security)",
        re.I,
    )

    def _add_item(title: str, link: str, src_name: str, src_href: str, pub_dt: datetime | None, cat_hint: str = ""):
        if not title or not link or link in seen_urls:
            return
        if not _is_trusted_macro_source(src_name, src_href, link):
            return
        blob_src = f"{src_name} {src_href} {link}".lower()
        if any(ns in blob_src for ns in MACRO_NOISE_SUBDOMAINS):
            return
        if MACRO_NOISE_TITLE_RE.search(title):
            return
        if pub_dt is not None and pub_dt < cutoff_dt:
            return
        cat = classify_macro_headline(title)
        if cat == "Global Macro" and cat_hint:
            cat = cat_hint
        seen_urls.add(link)
        # Priority: Geopolitics/Energy & Fed/Yields first when tie-breaking dedup
        desk_prio_type = "Global Wire" if any(k in f"{src_name} {src_href} {link}".lower() for k in ("reuters", "bloomberg", "ft.com", "financial times", "rbi")) else "Business Desk"
        items.append({
            "title": title,
            "source": src_name or "Macro Wire",
            "category": cat,
            "desk_type": desk_prio_type,
            "published": pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else "",
            "link": link,
            "_ts": pub_dt.timestamp() if pub_dt else 0.0,
        })

    # 1. Direct cookie-free RSS feeds (OilPrice, FT Markets, RBI macro releases)
    rss_sess = make_http_session(RSS_HEADERS)
    direct_macro = [
        ("OilPrice.com", "https://oilprice.com/rss/main", "https://oilprice.com", "Geopolitics / Energy", False),
        ("Financial Times", "https://www.ft.com/markets?format=rss", "https://www.ft.com", "", True),
        ("RBI", "https://rbi.org.in/pressreleases_rss.xml", "https://rbi.org.in", "Fed / Yields / FX", True),
    ]
    for d_name, d_url, d_href, cat_hint, require_cue in direct_macro:
        xml_txt, st = _fetch_xml_text(rss_sess, d_url, timeout=16)
        if st != "OK":
            continue
        ok_sources += 1
        dfeed = feedparser.parse(xml_txt)
        for entry in dfeed.entries[:35]:
            raw_t = str(entry.get("title", "")).strip()
            link = str(entry.get("link", "")).strip()
            if not raw_t:
                continue
            if require_cue and classify_macro_headline(raw_t) == "Global Macro":
                continue
            pub_dt = _parse_rss_dt(entry)
            _add_item(raw_t, link, d_name, d_href, pub_dt, cat_hint=cat_hint)

    # 2. Targeted Google News RSS queries across top global & Indian macro wires
    gnews_macro_specs = [
        (f'("Strait of Hormuz" OR "Iran" OR "OPEC" OR "Brent" OR "crude oil" OR "sanctions" OR "Middle East") (site:reuters.com OR site:bloomberg.com OR site:ft.com OR site:oilprice.com) {win_tag}', "Geopolitics / Energy"),
        (f'("Federal Reserve" OR "FOMC" OR "Treasury yield" OR "US CPI" OR "inflation" OR "dollar index" OR "RBI" OR "rupee") (site:reuters.com OR site:bloomberg.com OR site:ft.com OR site:cnbc.com) {win_tag}', "Fed / Yields / FX"),
        (f'("tariffs" OR "trade war" OR "rare earth" OR "export controls" OR "US-China" OR "semiconductor") (site:reuters.com OR site:bloomberg.com OR site:ft.com OR site:wsj.com) {win_tag}', "Tariffs / Trade"),
        (f'("gold prices" OR "crude oil" OR "rupee" OR "RBI" OR "FII" OR "Hormuz") (site:livemint.com OR site:economictimes.indiatimes.com OR site:business-standard.com OR site:cnbctv18.com) {win_tag}', ""),
    ]
    for q, cat_hint in gnews_macro_specs:
        try:
            url = f"https://news.google.com/rss/search?q={quote_plus(q)}&hl=en-IN&gl=IN&ceid=IN:en"
            feed = feedparser.parse(url)
            if feed.entries:
                ok_sources += 1
            for entry in feed.entries[:25]:
                raw_t = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                if not raw_t:
                    continue
                clean_title, src_name, src_href = _extract_entry_source(entry, raw_t)
                pub_dt = _parse_rss_dt(entry)
                _add_item(clean_title, link, src_name, src_href, pub_dt, cat_hint=cat_hint)
        except Exception as e:
            print(f"[WARN] Macro RSS query error: {e}")

    deduped = dedupe_similar_articles(items, jaccard_threshold=0.52)
    deduped.sort(key=lambda x: x["_ts"], reverse=True)
    for m in deduped:
        m.pop("_ts", None)
        m.pop("desk_type", None)
    return deduped[:30], (f"OK({len(deduped)})" if ok_sources else "DEGRADED")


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
    "informistmedia.com",
    "pulse.zerodha.com",
    # Global Institutional Wires
    "reuters.com",
    "bloomberg.com",
    # Legal, Regulator & Credit Rating Desks
    "barandbench.com",
    "livelaw.in",
    "sebi.gov.in",
    "rbi.org.in",
    "crisilratings.com",
    "icra.in",
    "careratings.com",
    "indiaratings.co.in",
    "the-ken.com",
    "themorningcontext.com",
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
    "informist",
    "pulse by zerodha",
    "reuters",
    "bloomberg",
    "bar & bench",
    "bar and bench",
    "livelaw",
    "live law",
    "sebi",
    "rbi",
    "crisil",
    "icra",
    "careedge",
    "care ratings",
    "india ratings",
    "the ken",
    "the morning context",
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
    "sebi.gov.in",
    "rbi.org.in",
    "bar & bench",
    "bar and bench",
    "livelaw",
    "live law",
    "enforcement",
)

RATING_DESK_MARKERS = (
    "crisilratings.com",
    "icra.in",
    "careratings.com",
    "indiaratings.co.in",
    "crisil",
    "icra",
    "careedge",
    "care ratings",
    "india ratings",
)

GLOBAL_DESK_MARKERS = (
    "reuters.com",
    "bloomberg.com",
    "informistmedia.com",
    "reuters",
    "bloomberg",
    "informist",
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


BLOCKED_ET_VERTICALS = (
    "hr.economictimes.", "ciso.economictimes.", "health.economictimes.",
    "travel.economictimes.", "hospitality.economictimes.", "ethrworld", "et ciso",
)


def _is_trusted_news_source(src_name: str, src_href: str, link: str) -> bool:
    blob_url = f"{src_href} {link}".lower()
    if any(b in blob_url for b in BLOCKED_NEWS_DOMAINS):
        return False
    if any(v in f"{src_name} {blob_url}".lower() for v in BLOCKED_ET_VERTICALS):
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
    has_devanagari = bool(re.search(r"[\u0900-\u097F]", title or ""))
    lang = "HI" if (lang_hint == "HI" or has_devanagari or any(m in blob for m in HINDI_NEWS_MARKERS)) else "EN"
    if any(m in blob for m in LEGAL_DESK_MARKERS):
        return lang, "Legal / Red Flag"
    if any(m in blob for m in RATING_DESK_MARKERS):
        return lang, "Credit Rating"
    if any(m in blob for m in GLOBAL_DESK_MARKERS):
        return lang, "Global Wire"
    if lang == "HI":
        return "HI", "Hindi Desk"
    return "EN", "Business Desk"


def _matches_stock_headline(title: str, symbol: str, company: str) -> bool:
    """
    Strictly verify a stock actually appears in the ARTICLE HEADLINE itself
    (prevents Google's full-page/footer 'Latest Stories' matches from leaking in).
    Extra strict for short 2–3 character tickers.
    """
    t = str(title or "").strip()
    if not t:
        return False
    sym = clean_symbol(symbol)
    t_norm = normalize_company(t)

    # 1. Core multi-word or distinctive company name (e.g. 'abc industries' -> 'abc')
    raw_c = re.sub(r"\([^)]*\)", " ", str(company or "")).strip()
    raw_c = re.sub(r",?\s*\b(Limited|Ltd\.?|Private|Pvt\.?|PLC|Inc\.?)\b\.?", " ", raw_c, flags=re.I)
    raw_c = re.sub(r"\s+", " ", raw_c).strip()
    c_words = [w for w in raw_c.split() if len(w) >= 2]
    # Full core company phrase (up to 3 words, keeping 'Industries' etc. when first token is short!)
    if len(c_words) >= 2:
        short_2w = f"{c_words[0]} {c_words[1]}".lower()
        if len(short_2w) >= 6 and re.search(rf"\b{re.escape(short_2w)}\b", t.lower()):
            return True
    if len(t_norm) >= 3 and len(normalize_company(company)) >= 6:
        comp_norm = normalize_company(company)
        if re.search(rf"(?:^|\s){re.escape(comp_norm)}(?:$|\s)", t_norm):
            return True

    # 2. Exact ticker symbol match (strict case/word-boundary rules for short 2–3 letter tickers!)
    if sym:
        if len(sym) >= 4:
            if re.search(rf"(?<![A-Za-z0-9]){re.escape(sym)}(?![A-Za-z0-9])", t, re.I):
                return True
        elif len(sym) in (2, 3):
            # Must appear EXACT UPPERCASE with word boundary (not lowercase word or footer substring)
            if re.search(rf"(?<![A-Za-z0-9]){re.escape(sym)}(?![A-Za-z0-9])", t):
                # Reject common 2-3 letter English words unless paired with finance cue
                ambiguous = {"IT", "ON", "UP", "IN", "AT", "TO", "GO", "NO", "OR", "AS", "BY", "BE", "IS", "OF", "ALL", "ONE", "NEW", "SUN", "OIL", "GAS", "RED", "MAX", "BEL"}
                if sym not in ambiguous or re.search(r"(share|stock|q[1-4]|fy\d|result|order|target|rating|dividend|ltd|ind|corp|nse|bse|sebi)", t, re.I):
                    return True
    return False


_DEDUP_STOP = {"the", "a", "an", "to", "of", "for", "in", "on", "at", "and", "or", "by", "from", "with", "as", "is", "are", "after", "over", "amid", "says", "report", "reports", "shares", "share", "stock", "stocks", "rs", "crore", "cr", "lakh"}
_DESK_PRIORITY = {
    "Legal / Red Flag": 0,
    "Credit Rating": 1,
    "Global Wire": 2,
    "Business Desk": 3,
    "Hindi Desk": 4,
}


def dedupe_similar_articles(items: list[dict], jaccard_threshold: float = 0.68) -> list[dict]:
    """Collapse syndicated near-duplicate headlines (PTI/Reuters rewrites), keeping highest-tier desk."""
    from difflib import SequenceMatcher

    if len(items) <= 1:
        return items

    def _toks(title: str) -> set[str]:
        words = re.findall(r"[a-z0-9\u0900-\u097f]{2,}", (title or "").lower())
        return {w for w in words if w not in _DEDUP_STOP}

    ordered = sorted(
        items,
        key=lambda x: (_DESK_PRIORITY.get(x.get("desk_type", "Business Desk"), 5), -(x.get("_ts") or 0.0)),
    )
    kept = []
    kept_sigs = []
    for it in ordered:
        t_clean = re.sub(r"[^a-z0-9\u0900-\u097f ]", " ", (it.get("title") or "").lower()).strip()
        toks = _toks(t_clean)
        dup = False
        for kt, ktoks in kept_sigs:
            if t_clean == kt:
                dup = True
                break
            if toks and ktoks:
                inter = len(toks & ktoks)
                union = len(toks | ktoks)
                if union and (inter / union) >= jaccard_threshold:
                    dup = True
                    break
            if len(t_clean) > 25 and len(kt) > 25 and SequenceMatcher(None, t_clean, kt).ratio() >= 0.80:
                dup = True
                break
        if not dup:
            kept.append(it)
            kept_sigs.append((t_clean, toks))
    return kept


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

    now_dt = now_ist()
    # Widen lookback automatically on weekends/Mondays so Saturday/Sunday Media tabs stay rich
    is_weekend = now_dt.weekday() in (5, 6, 0)
    win_tag = "when:4d" if is_weekend else "when:3d"
    max_hrs_std = 108 if is_weekend else 80

    # Shorter 3–4 domain site: groups (avoids silent 0-result truncation on Google News RSS!)
    query_specs = [
        (f'("target price" OR "upgrade" OR "downgrade" OR "buy rating" OR "brokerage") (site:moneycontrol.com OR site:economictimes.indiatimes.com OR site:livemint.com) {win_tag}', "en-IN", "IN:en", "EN", max_hrs_std),
        (f'("order win" OR "earnings" OR "dividend" OR "buyback" OR "acquisition" OR "capex") (site:moneycontrol.com OR site:business-standard.com OR site:cnbctv18.com) {win_tag}', "en-IN", "IN:en", "EN", max_hrs_std),
        (f'("target price" OR "order" OR "results" OR "block deal" OR "acquisition" OR "rating") (site:ndtvprofit.com OR site:thehindubusinessline.com OR site:financialexpress.com) {win_tag}', "en-IN", "IN:en", "EN", max_hrs_std),
        (f'("target price" OR "order" OR "results" OR "upgrade" OR "downgrade" OR "share") (site:businesstoday.in OR site:etnownews.com OR site:zeebiz.com) {win_tag}', "en-IN", "IN:en", "EN", max_hrs_std),
        (f'("India" OR "NSE" OR "BSE" OR "SEBI" OR "acquisition" OR "block deal") (site:reuters.com OR site:bloomberg.com OR site:informistmedia.com) when:5d', "en-IN", "IN:en", "EN", 130),
        (f'("SEBI" OR "NCLT" OR "NCLAT" OR "GST" OR "penalty" OR "CBI" OR "ED" OR "SFIO" OR "fraud" OR "insolvency") (site:barandbench.com OR site:livelaw.in) when:7d', "en-IN", "IN:en", "EN", 175),
        (f'("target price" OR "order" OR "dividend" OR "results" OR "share") (site:hindi.moneycontrol.com OR site:hindi.economictimes.com OR site:hindi.cnbctv18.com OR site:zeebiz.com/hindi) {win_tag}', "hi", "IN:hi", "HI", max_hrs_std),
    ]

    matches = []
    seen_urls = set()

    def _try_match_entry(raw_title: str, link: str, src_name: str, src_href: str, pub_dt: datetime | None, lang_hint: str, cutoff_dt: datetime):
        if not raw_title or link in seen_urls:
            return
        if not _is_trusted_news_source(src_name, src_href, link):
            return
        if pub_dt is not None and pub_dt < cutoff_dt:
            return
        if _is_stale_quarter_result_headline(raw_title, now_dt):
            return
        hit_w = None
        for w in watchlist:
            if _matches_stock_headline(raw_title, w["symbol"], w.get("company", "")):
                hit_w = w
                break
        if not hit_w:
            return
        seen_urls.add(link)
        lang, desk_type = classify_news_desk(src_name, src_href, link, raw_title, lang_hint=lang_hint)
        pub_disp = pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else ""
        matches.append({
            "symbol": hit_w["symbol"],
            "company": hit_w["company"] or hit_w["symbol"],
            "title": raw_title,
            "source": src_name or desk_type,
            "lang": lang,
            "desk_type": desk_type,
            "published": pub_disp,
            "link": link,
            "_ts": pub_dt.timestamp() if pub_dt else 0.0,
        })

    try:
        for q, hl_param, ceid_param, lang_hint, max_hrs in query_specs:
            url = f"https://news.google.com/rss/search?q={quote_plus(q)}&hl={hl_param}&gl=IN&ceid={ceid_param}"
            feed = feedparser.parse(url)
            cutoff_dt = now_dt - timedelta(hours=max_hrs)
            for entry in feed.entries[:65]:
                raw_t = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                clean_title, src_name, src_href = _extract_entry_source(entry, raw_t)
                pub_dt = _parse_rss_dt(entry)
                _try_match_entry(clean_title, link, src_name, src_href, pub_dt, lang_hint, cutoff_dt)

        # Direct cookie-free RSS backups: Mint Markets + Pulse by Zerodha
        rss_sess = make_http_session(RSS_HEADERS)
        direct_feeds = [
            ("Mint Markets", "https://www.livemint.com/rss/markets", "https://www.livemint.com"),
            ("Pulse by Zerodha", "https://pulse.zerodha.com/feed.xml", "https://pulse.zerodha.com"),
        ]
        cutoff_dir = now_dt - timedelta(hours=max_hrs_std)
        for d_name, d_url, d_href in direct_feeds:
            xml_txt, st = _fetch_xml_text(rss_sess, d_url, timeout=15)
            if st != "OK":
                continue
            dfeed = feedparser.parse(xml_txt)
            for entry in dfeed.entries[:50]:
                raw_t = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                pub_dt = _parse_rss_dt(entry)
                _try_match_entry(raw_t, link, d_name, d_href, pub_dt, "EN", cutoff_dir)

        deduped = dedupe_similar_articles(matches, jaccard_threshold=0.68)
        deduped.sort(key=lambda x: x["_ts"], reverse=True)
        for m in deduped:
            m.pop("_ts", None)
        return deduped[:50], f"OK({len(deduped)})"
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
        reg = payload.get("macro_regime") or {}
        if reg.get("level") in ("SHOCK", "CAUTION"):
            lines.append(f"<b>⚠️ Macro Regime: {reg.get('label', '')}</b>")
            if reg.get("triggers"):
                lines.append(f"<i>{' · '.join(reg['triggers'][:4])}</i>")
            lines.append("")
        lines.append("<b>🌍 Global Macro &amp; Shock Gauges</b>")
        tg_names = ("Brent Crude", "Gold Futures", "US 10Y Yield", "US Dollar (DXY)", "USD / INR", "India VIX", "S&P 500", "Nasdaq Comp", "Nikkei 225", "Nifty 50")
        for m in payload["global_macro"]:
            if m["name"] in tg_names:
                if m.get("unit") == "%" and m.get("chg_bps") is not None:
                    ico = "🔺" if m["chg_bps"] >= 0 else "🔻"
                    lines.append(f"{ico} {m['name']}: {m['last']:.2f}% ({m['chg_bps']:+.0f} bps)")
                else:
                    ico = "🟢" if m["chg_1d"] >= 0 else "🔴"
                    u = m.get("unit", "")
                    lines.append(f"{ico} {m['name']}: {u}{m['last']:.2f} ({m['chg_1d']:+.2f}%, 5d {m['chg_5d']:+.1f}%)")
        lines.append("")
        if payload.get("macro_news"):
            lines.append("<b>🌐 Geopolitics &amp; Central Bank Wire</b>")
            for mn in payload["macro_news"][:4]:
                lines.append(f"• [{mn['category']}] {mn['title'][:95]} <i>({mn['source']})</i>")
            lines.append("")

    if new_high_filings:
        lines.append(f"<b>🏛️ New High-Signal Filings ({len(new_high_filings)})</b>")
        for f in new_high_filings[:12]:
            pdf_lbl = "[XML]" if f.get("pdf_url", "").lower().endswith(".xml") else "[PDF]"
            pdf_part = f' <a href="{f["pdf_url"]}">{pdf_lbl}</a>' if f["pdf_url"] else ""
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
                c_tag = " [Est.]" if a.get("confidence") == "estimated" else ""
                lines.append(f"• <b>{a['symbol']}</b>{c_tag} — {a['purpose'][:58]} (Ex: {a['ex_date']})")
            lines.append("")
        if payload["results_calendar"]:
            lines.append(f"<b>📊 Upcoming Results Dates ({len(payload['results_calendar'])})</b>")
            for r in payload["results_calendar"][:8]:
                c_tag = " <i>(Est. Yahoo)</i>" if r.get("confidence") == "estimated" else ""
                lines.append(f"• <b>{r['symbol']}</b> — {r['meeting_date']}{c_tag}")
            lines.append("")

    if mode == "weekly" and payload.get("weekly_summary"):
        ws = payload["weekly_summary"]
        if ws.get("top_gainers"):
            lines.append("<b>🚀 Weekly Top Gainers:</b> " + ", ".join(f"{x['symbol']} ({x['chg_5d']:+.1f}%)" for x in ws["top_gainers"][:5]))
        if ws.get("top_losers"):
            lines.append("<b>🔻 Weekly Top Losers:</b> " + ", ".join(f"{x['symbol']} ({x['chg_5d']:+.1f}%)" for x in ws["top_losers"][:5]))
        lines.append("")

    h_obj = payload["meta"]["health"]
    if h_obj.get("nse_primary_healthy"):
        lines.append("ℹ️ <i>NSE Primary Active (BSE cloud API bypassed)</i>")
    elif h_obj["status"] not in ("OK",):
        lines.append(f"⚠️ <i>{h_obj['message']}</i>")

    if DASHBOARD_URL:
        lines.append(f"Open Terminal: {DASHBOARD_URL}")

    send_telegram("\n".join(lines))


def main():
    parser = argparse.ArgumentParser(description="Standalone Equity Research & Filings Terminal v1.9.1")
    parser.add_argument("--mode", choices=["morning", "midday", "evening", "weekly"], default="evening")
    parser.add_argument("--no-telegram", action="store_true")
    args = parser.parse_args()

    print(f"=== Standalone Research Terminal v1.9.1 [{args.mode.upper()}] @ {now_ist_str()} ===")
    watchlist = load_watchlist()
    print(f"[INFO] Loaded {len(watchlist)} symbols from watchlist.csv.")

    BSE_TMP_DIR.mkdir(parents=True, exist_ok=True)
    bse_client = None
    if BSE is not None:
        try:
            bse_client = BSE(download_folder=str(BSE_TMP_DIR))
        except Exception as e:
            print(f"[WARN] Could not init BSE client: {e}")

    prev_out = load_json(OUT_JSON, {})
    today_date = now_ist().date()
    http_sess = make_http_session(BSE_API_HEADERS, warm_url="https://www.bseindia.com/corporates/ann.html", impersonate="chrome")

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

    # Layer 1 (v1.9.1): Whole-market NSE JSON API fallback when BSE API returns 403/degraded
    st_nse_api = "SKIPPED"
    nse_ep_ok = {"ann": False, "ca": False, "bm": False, "deals": False}
    if st_ann != "OK" or st_act != "OK" or st_res not in ("OK", "OK_FROM_FILINGS"):
        print(f"[INFO] BSE API status (ann={st_ann}, act={st_act}, res={st_res}) — trying NSE filings-page JSON API...")
        nse_api_f, nse_api_act, nse_api_res, nse_ep_ok, st_nse_api = fetch_nse_market_fallback(watchlist, days_back=days_back, days_ahead=45)
        if nse_api_f:
            seen_fids = {f["news_id"] for f in filings}
            for nf in nse_api_f:
                if nf["news_id"] not in seen_fids:
                    filings.append(nf)
                    seen_fids.add(nf["news_id"])
        if nse_ep_ok.get("ann") and st_ann != "OK":
            st_ann = f"NSE_API({st_ann})"
        if nse_api_act:
            corp_actions.extend(nse_api_act)
        if nse_ep_ok.get("ca") and st_act != "OK":
            st_act = f"NSE_API({st_act})"
        if nse_api_res:
            results_cal.extend(nse_api_res)
        if nse_ep_ok.get("bm") and st_res not in ("OK", "OK_FROM_FILINGS"):
            st_res = f"NSE_API({st_res})"

    # Layer 2 (v1.9.1): Per-feed XML RSS Fallback — ONLY engage for feeds where BOTH BSE API & NSE API failed!
    st_nse_rss = "SKIPPED"
    st_bse_xml_cal = "SKIPPED"
    nse_rss_notices = []
    need_xml_ann = (st_ann != "OK" and not nse_ep_ok.get("ann"))
    need_xml_act = (st_act != "OK" and not nse_ep_ok.get("ca"))
    need_xml_res = (st_res not in ("OK", "OK_FROM_FILINGS") and not nse_ep_ok.get("bm"))
    if need_xml_ann or need_xml_act or need_xml_res:
        print(f"[INFO] Engaging per-feed XML RSS fallback (ann={need_xml_ann}, act={need_xml_act}, res={need_xml_res})...")
        rss_age = max(days_back + 3, 7)
        bse_rss_filings = []
        bse_xml_act, bse_xml_res = [], []
        if need_xml_ann:
            bse_rss_filings, _ = fetch_bse_announcements_rss(http_sess, watchlist, max_age_days=rss_age)
        if need_xml_act or need_xml_res:
            bse_xml_act, bse_xml_res, st_bse_xml_cal = fetch_bse_xml_calendar(http_sess, watchlist)
        nse_rss_filings, nse_rss_actions, nse_rss_res, nse_rss_notices, st_nse_rss = fetch_nse_rss_pack(watchlist, max_age_days=rss_age)

        if need_xml_ann:
            extra_f = bse_rss_filings + nse_rss_filings
            if extra_f:
                seen_fids = {f["news_id"] for f in filings}
                for ef in extra_f:
                    if ef["news_id"] not in seen_fids:
                        filings.append(ef)
                        seen_fids.add(ef["news_id"])
                if str(st_ann).startswith("HTTP_") or st_ann == "DEGRADED":
                    st_ann = f"RSS_FALLBACK({st_ann})"

        if need_xml_act:
            extra_act = bse_xml_act + nse_rss_actions
            if extra_act:
                corp_actions.extend(extra_act)
                if str(st_act).startswith("HTTP_") or st_act == "DEGRADED":
                    st_act = f"XML_RSS({st_act})"

        if need_xml_res:
            extra_res = bse_xml_res + nse_rss_res
            if extra_res:
                results_cal.extend(extra_res)
                if str(st_res).startswith("HTTP_") or st_res == "DEGRADED":
                    st_res = f"XML_RSS({st_res})"

    # Supplement with NSE-only stocks (e.g., stocks listed exclusively on NSE)
    nse_filings, nse_actions, st_nse_only = fetch_nse_only_updates(watchlist, days_back=days_back)
    if nse_filings:
        seen_fids = {f["news_id"] for f in filings}
        for nf in nse_filings:
            if nf["news_id"] not in seen_fids:
                filings.append(nf)
                seen_fids.add(nf["news_id"])
    if nse_actions:
        corp_actions = corp_actions + nse_actions

    # Layer 3 (v1.9): Persistent Calendar Ledger (`calendar_state.json`) + `yfinance` Est. (Yahoo) Gap-Filler
    cal_state = load_json(CALENDAR_STATE_FILE, {
        "updated_at": "",
        "yahoo_refreshed_at": "",
        "corporate_actions": prev_out.get("corporate_actions", []),
        "results_calendar": prev_out.get("results_calendar", []),
    })
    _, _, tmp_cal_state = reconcile_calendar_ledger(
        cal_state, watchlist, corp_actions, results_cal, [], [], today_date
    )
    confirmed_res_syms = {r["symbol"] for r in tmp_cal_state["results_calendar"] if r.get("confidence") == "confirmed"}
    confirmed_act_syms = {a["symbol"] for a in tmp_cal_state["corporate_actions"] if a.get("confidence") == "confirmed"}

    st_yf_cal = "CACHED"
    est_actions, est_results = [], []
    need_yf = args.mode in ("morning", "evening", "weekly")
    if need_yf and cal_state.get("yahoo_refreshed_at") and (tmp_cal_state["results_calendar"] or tmp_cal_state["corporate_actions"]):
        try:
            last_yf_dt = datetime.strptime(cal_state["yahoo_refreshed_at"][:16], "%Y-%m-%d %H:%M").replace(tzinfo=IST)
            if (now_ist() - last_yf_dt) < timedelta(hours=12):
                need_yf = False
        except Exception:
            pass

    if need_yf:
        print(f"[INFO] Running yfinance calendar estimate gap-filler ({len(watchlist) - len(confirmed_res_syms)} stocks without confirmed results date)...")
        est_actions, est_results, st_yf_cal = fetch_yfinance_calendar_estimates(
            watchlist, confirmed_res_syms, confirmed_act_syms, days_ahead=60
        )
        cal_state["yahoo_refreshed_at"] = now_ist_str()
    elif args.mode == "midday":
        st_yf_cal = "SKIPPED_MIDDAY"

    corp_actions, results_cal, new_cal_state = reconcile_calendar_ledger(
        cal_state, watchlist, corp_actions, results_cal, est_actions, est_results, today_date
    )
    save_json(CALENDAR_STATE_FILE, new_cal_state)

    if str(st_act).startswith("HTTP_") and corp_actions:
        st_act = f"LEDGER_FALLBACK({st_act})"
    if str(st_res).startswith("HTTP_") and results_cal:
        st_res = f"LEDGER_FALLBACK({st_res})"

    if str(st_ann).startswith(("HTTP_", "RSS_FALLBACK")) and len(filings) == 0:
        cutoff_keep = (today_date - timedelta(days=4)).strftime("%Y-%m-%d")
        cached_f = [f for f in prev_out.get("filings", []) if str(f.get("timestamp", ""))[:10] >= cutoff_keep]
        if cached_f:
            filings = cached_f
            st_ann = f"CACHED_FALLBACK({st_ann})"

    # Cross-layer filing deduplication & final sort: high-signal newest first, then routine newest first
    filings = dedupe_filings(filings)
    high_f = sorted([m for m in filings if m.get("high_signal")], key=lambda x: x.get("timestamp", ""), reverse=True)
    rout_f = sorted([m for m in filings if not m.get("high_signal")], key=lambda x: x.get("timestamp", ""), reverse=True)
    filings = high_f + rout_f

    # Official BSE Notices + NSE Circulars + SEBI/RBI Regulator RSS
    notices, st_not = fetch_bse_notices_rss(http_sess, watchlist)
    reg_notices, st_reg = fetch_regulator_rss(http_sess, watchlist)
    seen_nids = {n["notice_id"] for n in notices}
    for n in (reg_notices + nse_rss_notices):
        if n["notice_id"] not in seen_nids:
            notices.append(n)
            seen_nids.add(n["notice_id"])

    global_macro, macro_regime, st_mac = fetch_global_macro()
    macro_news, st_mnews = fetch_geopolitics_macro_rss() if args.mode in ("evening", "weekly", "morning") else ([], "SKIPPED_MIDDAY")
    broker_news, st_brk = fetch_broker_news_rss(watchlist) if args.mode in ("evening", "weekly", "morning") else ([], "SKIPPED_MIDDAY")
    yt_videos, st_yt = fetch_youtube_feeds(watchlist) if args.mode in ("evening", "weekly", "morning") else ([], "SKIPPED_MIDDAY")
    weekly_summary = compute_weekly_movers(watchlist) if args.mode == "weekly" else None
    if args.mode == "midday":
        if not macro_news:
            macro_news = prev_out.get("macro_news", [])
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
        "bse_xml_cal": st_bse_xml_cal,
        "nse_api": st_nse_api,
        "nse_rss": st_nse_rss,
        "yf_calendar": st_yf_cal,
        "regulator_rss": st_reg,
        "nse_only": st_nse_only,
        "global_macro": st_mac,
        "macro_news": st_mnews,
        "broker_news": st_brk,
        "youtube": st_yt,
    }
    degraded = [k for k, v in sources_status.items() if str(v).startswith("HTTP_") or v == "DEGRADED"]
    cached_fb = [k for k, v in sources_status.items() if any(tag in str(v) for tag in ("CACHED_FALLBACK", "RSS_FALLBACK", "LEDGER_FALLBACK", "XML_RSS", "NSE_API"))]
    if not watchlist:
        health = {
            "status": "EMPTY_WATCHLIST",
            "message": "Watchlist is empty. Use the Watchlist tab to add stocks or bulk upload a CSV/XLSX file.",
            "sources": sources_status,
        }
    elif not degraded and nse_ep_ok.get("ann") and nse_ep_ok.get("ca") and nse_ep_ok.get("bm"):
        # All 3 exchange feeds succeeded live via NSE API while BSE API returned 403 from cloud IP.
        # Uses PARTIAL_CACHED so the UI renders a calm blue info badge without noisy ⚠️ warnings.
        health = {
            "status": "PARTIAL_CACHED",
            "nse_primary_healthy": True,
            "message": f"NSE Primary Active — Live filings ({len(filings)}), corporate actions ({len(corp_actions)}), and results calendar ({len(results_cal)}) served via NSE API (BSE cloud API bypassed).",
            "sources": sources_status,
        }
    elif degraded or cached_fb:
        flagged = sorted(set(degraded + cached_fb))
        status_lbl = "PARTIAL_CACHED" if cached_fb and not any(k in ("global_macro", "broker_news") for k in degraded) else "DEGRADED"
        note = "Using NSE API + BSE/NSE/SEBI/RBI XML RSS + persistent calendar ledger (with Est. Yahoo gap-filler) while BSE API returns 403 from cloud IP." if any("403" in str(sources_status[k]) for k in flagged) else "Check Actions log if persistent."
        health = {
            "status": status_lbl,
            "nse_primary_healthy": False,
            "message": f"Partial fallback on {', '.join(flagged)} ({', '.join(f'{k}={sources_status[k]}' for k in flagged)}) — {note}",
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
        "macro_regime": macro_regime,
        "macro_news": macro_news[:30],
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
