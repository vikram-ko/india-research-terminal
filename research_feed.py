#!/usr/bin/env python3
"""
Standalone Equity Research & Filings Terminal (₹0/month)
--------------------------------------------------------
Completely independent from any swing-trading scanner.
Zero hardcoded stocks — reads dynamically from `watchlist.csv`.

Tracks:
  1. BSE Unified Daily Announcements (zero missed filings + direct PDF links)
  2. BSE Upcoming Corporate Actions (dividends, splits, bonuses, buybacks, rights)
  3. BSE Results Calendar / Board Meetings
  4. BSE Surveillance & Exchange Notices RSS (notices.xml: ASM/GSM, price bands, tenders)
  5. Global Macro Scorecard via yfinance (US, EU, China, Japan, S. Korea, UK, India, FX/Oil/Gold)
  6. Broker Target & Coverage News (Google News RSS scoped dynamically to watchlist)
  7. YouTube Research Feed (free native XML feeds from `youtube_channels.csv`)
  8. Sunday Weekly Highlights & Top Movers across your watchlist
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
from pathlib import Path
from urllib.parse import quote_plus

import feedparser
import pandas as pd
import requests
import yfinance as yf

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
STATE_FILE = ROOT / "research_state.json"
SCRIP_MAP_FILE = ROOT / "bse_scrip_map.json"
BSE_TMP_DIR = ROOT / ".bse_tmp"

TELEGRAM_BOT_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.getenv("TELEGRAM_CHAT_ID", "").strip()
DASHBOARD_URL = os.getenv("DASHBOARD_URL", "").strip()

BSE_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "application/json, text/plain, */*",
    "Referer": "https://www.bseindia.com/",
    "Origin": "https://www.bseindia.com",
}

# Broad regional market benchmarks & macro cross-assets (no individual stocks)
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

HIGH_SIGNAL_RULES = [
    ("Results", [r"financial\s+result", r"unaudited.*result", r"audited.*result", r"quarterly\s+result", r"earnings\s+release", r"outcome\s+of\s+board\s+meeting"]),
    ("Corp Action", [r"dividend", r"bonus\s+issue", r"stock\s+split", r"sub-?division", r"buyback", r"rights\s+issue", r"record\s+date"]),
    ("Order / Capex", [r"order\s+win", r"bagged\s+order", r"receipt\s+of\s+order", r"letter\s+of\s+award", r"work\s+order", r"contract\s+worth", r"capex", r"commercial\s+production", r"commissioning", r"capacity\s+expansion", r"mou\b"]),
    ("M&A / Deal", [r"acquisition", r"amalgamation", r"merger", r"demerger", r"joint\s+venture", r"divestment", r"slump\s+sale", r"stake\s+sale", r"open\s+offer"]),
    ("Insider / PIT", [r"insider\s+trading", r"sast", r"reg\.?\s*29\(2\)", r"promoter.*acquir", r"pledge", r"inter-?se\s+transfer"]),
    ("Fund Raise", [r"qip\b", r"preferential\s+issue", r"fund\s+rais", r"warrant", r"ncd\b", r"debenture"]),
    ("Press / Pres", [r"investor\s+presentation", r"earnings\s+presentation", r"press\s+release", r"media\s+release", r"transcript", r"concall", r"earnings\s+call", r"business\s+update", r"monthly\s+sales", r"operational\s+update"]),
    ("Regulatory / Rating", [r"credit\s+rating", r"usfda", r"sebi\s+order", r"show\s+cause", r"penalty", r"fine\s+imposed", r"search\s+and\s+seizure", r"gst\s+demand", r"income\s+tax"]),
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
# 1. Dynamic Watchlist Loader & BSE Scrip Code Auto-Resolver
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
            isin = str(row.get("ISIN", "") or "").strip().upper()
            grp = str(row.get("Group", "Core") or "Core").strip() or "Core"
            items[sym] = {
                "symbol": sym,
                "company": cname,
                "bse_code": bse_code,
                "isin": isin,
                "group": grp,
            }
    return sorted(items.values(), key=lambda x: x["symbol"])


def refresh_bse_scrip_map(watchlist: list[dict], bse_client) -> dict:
    smap = load_json(SCRIP_MAP_FILE, {"updated_at": "", "by_isin": {}, "by_symbol": {}, "name_by_symbol": {}})
    by_isin = smap.get("by_isin", {})
    by_symbol = smap.get("by_symbol", {})
    name_by_symbol = smap.get("name_by_symbol", {})
    isin_by_symbol = smap.get("isin_by_symbol", {})

    missing = [w for w in watchlist if not w["bse_code"] and w["isin"] not in by_isin and w["symbol"] not in by_symbol]
    stale = True
    if smap.get("updated_at"):
        try:
            dt = datetime.strptime(smap["updated_at"][:10], "%Y-%m-%d").date()
            stale = (now_ist().date() - dt).days >= 7
        except Exception:
            stale = True

    if watchlist and (missing or stale or not by_symbol):
        rows = []
        if bse_client is not None and hasattr(bse_client, "listSecurities"):
            try:
                sig = inspect.signature(bse_client.listSecurities)
                kwargs = {}
                if "segment" in sig.parameters:
                    kwargs["segment"] = "Equity"
                if "status" in sig.parameters:
                    kwargs["status"] = "Active"
                res = bse_client.listSecurities(**kwargs)
                rows = res if isinstance(res, list) else (res.get("Table", []) if isinstance(res, dict) else [])
            except Exception as e:
                print(f"[WARN] bse.listSecurities failed: {e}")

        if not rows:
            try:
                r = requests.get(
                    "https://api.bseindia.com/BseIndiaAPI/api/ListofScripData/w",
                    params={"Group": "", "Scripcode": "", "industry": "", "segment": "Equity", "status": "Active"},
                    headers=BSE_HEADERS,
                    timeout=30,
                )
                if r.ok:
                    data = r.json()
                    rows = data if isinstance(data, list) else (data.get("Table", []) if isinstance(data, dict) else [])
            except Exception as e:
                print(f"[WARN] Direct BSE ListofScripData failed: {e}")

        if rows:
            for item in rows:
                code = str(item.get("SCRIP_CD") or item.get("scrip_cd") or "").strip()
                isin = str(item.get("ISIN_NUMBER") or item.get("isin_number") or "").strip().upper()
                sym = clean_symbol(item.get("scrip_id") or item.get("SCRIP_ID") or "")
                cname = str(item.get("Scrip_Name") or item.get("Issuer_Name") or item.get("SCRIP_NAME") or "").strip()
                if code:
                    if isin:
                        by_isin[isin] = code
                    if sym:
                        by_symbol[sym] = code
                        if cname:
                            name_by_symbol[sym] = cname
                        if isin:
                            isin_by_symbol[sym] = isin
            smap = {
                "updated_at": now_ist_str(),
                "by_isin": by_isin,
                "by_symbol": by_symbol,
                "name_by_symbol": name_by_symbol,
                "isin_by_symbol": isin_by_symbol,
            }
            save_json(SCRIP_MAP_FILE, smap)
            print(f"[OK] Refreshed BSE scrip master ({len(by_symbol)} symbols).")

    resolved_extra = 0
    for w in watchlist:
        if not w["bse_code"]:
            code = by_isin.get(w["isin"], "") or by_symbol.get(w["symbol"], "")
            if not code and bse_client is not None and hasattr(bse_client, "getScripCode") and resolved_extra < 30:
                try:
                    c = bse_client.getScripCode(w["symbol"])
                    if c:
                        code = str(c).strip()
                        by_symbol[w["symbol"]] = code
                        if w["isin"]:
                            by_isin[w["isin"]] = code
                        resolved_extra += 1
                except Exception:
                    pass
            w["bse_code"] = code
        if not w["company"] and w["symbol"] in name_by_symbol:
            w["company"] = name_by_symbol[w["symbol"]]
        if not w["isin"] and w["symbol"] in isin_by_symbol:
            w["isin"] = isin_by_symbol[w["symbol"]]

    if resolved_extra > 0:
        smap["updated_at"] = now_ist_str()
        smap["by_isin"] = by_isin
        smap["by_symbol"] = by_symbol
        save_json(SCRIP_MAP_FILE, smap)

    # Publish clean resolved watchlist.json for the PWA Watchlist tab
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


def build_bse_pdf_url(attachment_name: str, is_his: bool = False) -> str:
    att = str(attachment_name or "").strip()
    if not att:
        return ""
    if att.startswith("http"):
        return att
    folder = "AttachHis" if is_his else "AttachLive"
    return f"https://www.bseindia.com/xml-data/corpfiling/{folder}/{att}"


def build_nse_filings_url(symbol: str) -> str:
    return f"https://www.nseindia.com/companies-listing/corporate-filings-announcements?symbol={quote_plus(symbol)}&tabIndex=equity"


# ------------------------------------------------------------------
# 3. BSE Unified Daily Announcements, Actions & Results Calendar
# ------------------------------------------------------------------
def fetch_bse_announcements(bse_client, watchlist: list[dict], days_back: int = 1, max_pages: int = 60) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    to_dt = now_ist().date()
    from_dt = to_dt - timedelta(days=days_back)

    by_code = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
    by_norm = {normalize_company(w["company"]): w for w in watchlist if len(normalize_company(w["company"])) >= 5}

    raw_rows = []
    source_status = "OK"

    if bse_client is not None and hasattr(bse_client, "announcements"):
        try:
            sig = inspect.signature(bse_client.announcements)
            page = 1
            total_cnt = None
            while page <= max_pages:
                kwargs = {"page_no": page}
                if "from_date" in sig.parameters:
                    kwargs["from_date"] = datetime(from_dt.year, from_dt.month, from_dt.day)
                if "to_date" in sig.parameters:
                    kwargs["to_date"] = datetime(to_dt.year, to_dt.month, to_dt.day)
                res = bse_client.announcements(**kwargs)
                if not isinstance(res, dict):
                    break
                tbl = res.get("Table") or []
                if page == 1:
                    t1 = res.get("Table1") or []
                    if t1 and isinstance(t1, list) and "ROWCNT" in t1[0]:
                        total_cnt = int(t1[0]["ROWCNT"])
                if not tbl:
                    break
                raw_rows.extend(tbl)
                if total_cnt is not None and len(raw_rows) >= total_cnt:
                    break
                page += 1
                time.sleep(0.12)
        except Exception as e:
            print(f"[WARN] bse.announcements failed ({e}); using direct HTTP fallback.")
            raw_rows = []

    if not raw_rows:
        try:
            sess = requests.Session()
            sess.headers.update(BSE_HEADERS)
            page = 1
            total_cnt = None
            while page <= max_pages:
                params = {
                    "pageno": page,
                    "strCat": "-1",
                    "strPrevDate": from_dt.strftime("%Y%m%d"),
                    "strScrip": "",
                    "strSearch": "P",
                    "strToDate": to_dt.strftime("%Y%m%d"),
                    "strType": "C",
                    "subcategory": "-1",
                }
                r = sess.get("https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w", params=params, timeout=25)
                if not r.ok:
                    source_status = f"HTTP_{r.status_code}"
                    break
                res = r.json()
                tbl = res.get("Table") or []
                if page == 1:
                    t1 = res.get("Table1") or []
                    if t1 and isinstance(t1, list) and "ROWCNT" in t1[0]:
                        total_cnt = int(t1[0]["ROWCNT"])
                if not tbl:
                    break
                raw_rows.extend(tbl)
                if total_cnt is not None and len(raw_rows) >= total_cnt:
                    break
                page += 1
                time.sleep(0.12)
        except Exception as e:
            print(f"[WARN] Direct BSE announcements HTTP failed: {e}")
            source_status = "DEGRADED"

    if not raw_rows and source_status == "OK":
        source_status = "EMPTY_OR_HOLIDAY"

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

        headline = str(row.get("HEADLINE") or row.get("NEWSSUB") or "").strip()
        cat = str(row.get("CATEGORYNAME") or "").strip()
        subcat = str(row.get("SUBCATNAME") or "").strip()
        dt_str = str(row.get("DissemDT") or row.get("NEWS_DT") or "").strip()
        att = str(row.get("ATTACHMENTNAME") or "").strip()
        is_his = str(row.get("OLD", "")).strip() == "1"

        is_high, tag = classify_filing(headline, cat, subcat)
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
            "pdf_url": build_bse_pdf_url(att, is_his=is_his),
            "nse_url": build_nse_filings_url(w["symbol"]),
            "screener_url": f"https://www.screener.in/company/{quote_plus(w['symbol'])}/consolidated/",
            "tv_url": f"https://www.tradingview.com/chart/?symbol=NSE%3A{quote_plus(w['symbol'])}",
        })

    high_list = sorted([m for m in matched if m["high_signal"]], key=lambda x: x["timestamp"], reverse=True)
    rout_list = sorted([m for m in matched if not m["high_signal"]], key=lambda x: x["timestamp"], reverse=True)
    return high_list + rout_list, source_status


def fetch_bse_corporate_actions(bse_client, watchlist: list[dict], days_ahead: int = 45) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    from_dt = now_ist().date()
    to_dt = from_dt + timedelta(days=days_ahead)
    by_code = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
    raw_rows = []
    status = "OK"

    if bse_client is not None and hasattr(bse_client, "actions"):
        try:
            sig = inspect.signature(bse_client.actions)
            kwargs = {}
            if "from_date" in sig.parameters:
                kwargs["from_date"] = datetime(from_dt.year, from_dt.month, from_dt.day)
            if "to_date" in sig.parameters:
                kwargs["to_date"] = datetime(to_dt.year, to_dt.month, to_dt.day)
            res = bse_client.actions(**kwargs)
            raw_rows = res if isinstance(res, list) else (res.get("Table", []) if isinstance(res, dict) else [])
        except Exception as e:
            print(f"[WARN] bse.actions failed: {e}")

    if not raw_rows:
        try:
            r = requests.get(
                "https://api.bseindia.com/BseIndiaAPI/api/DefaultData/w",
                params={
                    "Fdate": from_dt.strftime("%Y%m%d"),
                    "Purposecode": "",
                    "TDate": to_dt.strftime("%Y%m%d"),
                    "ddlcategorys": "E",
                    "ddlindustrys": "",
                    "scripcode": "",
                    "segment": "0",
                    "strSearch": "S",
                },
                headers=BSE_HEADERS,
                timeout=25,
            )
            if r.ok:
                data = r.json()
                raw_rows = data if isinstance(data, list) else (data.get("Table", []) or [])
            else:
                status = f"HTTP_{r.status_code}"
        except Exception as e:
            print(f"[WARN] Direct BSE corporate actions failed: {e}")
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


def fetch_bse_results_calendar(bse_client, watchlist: list[dict]) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    by_code = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
    raw_rows = []
    status = "OK"

    if bse_client is not None and hasattr(bse_client, "resultCalendar"):
        try:
            res = bse_client.resultCalendar()
            raw_rows = res if isinstance(res, list) else (res.get("Table", []) if isinstance(res, dict) else [])
        except Exception as e:
            print(f"[WARN] bse.resultCalendar failed: {e}")

    if not raw_rows:
        try:
            r = requests.get("https://api.bseindia.com/BseIndiaAPI/api/Corpforthresults/w", headers=BSE_HEADERS, timeout=25)
            if r.ok:
                data = r.json()
                raw_rows = data if isinstance(data, list) else (data.get("Table", []) or [])
            else:
                status = f"HTTP_{r.status_code}"
        except Exception as e:
            print(f"[WARN] Direct BSE resultCalendar failed: {e}")
            status = "DEGRADED"

    results = []
    for row in raw_rows:
        code = str(row.get("scrip_Code") or row.get("SCRIP_CD") or row.get("scrip_code") or "").strip()
        w = by_code.get(code)
        if not w:
            continue
        results.append({
            "symbol": w["symbol"],
            "company": w["company"] or w["symbol"],
            "group": w["group"],
            "bse_code": code,
            "meeting_date": str(row.get("meeting_date") or row.get("MeetingDate") or "-").strip(),
            "purpose": str(row.get("short_name") or "Financial Results Board Meeting").strip(),
            "nse_url": build_nse_filings_url(w["symbol"]),
        })
    return results, status


def fetch_bse_notices_rss(watchlist: list[dict]) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    notices = []
    try:
        r = requests.get("https://www.bseindia.com/data/xml/notices.xml", headers=BSE_HEADERS, timeout=20)
        if not r.ok:
            return [], f"HTTP_{r.status_code}"
        feed = feedparser.parse(r.text)
        code_map = {w["bse_code"]: w for w in watchlist if w["bse_code"]}
        name_map = [(normalize_company(w["company"]), w) for w in watchlist if len(normalize_company(w["company"])) >= 6]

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
# 4. Global Macro, Broker News RSS, YouTube XML & Weekly Movers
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


def fetch_broker_news_rss(watchlist: list[dict]) -> tuple[list[dict], str]:
    if not watchlist:
        return [], "EMPTY_WATCHLIST"
    queries = [
        '("target price" OR "initiates coverage" OR "upgrade" OR "downgrade") (NSE OR BSE OR India stock) when:2d',
        '("buy rating" OR "brokerage" OR "order win" OR "earnings") (NSE OR India shares) when:2d',
    ]
    matches = []
    seen = set()
    match_tokens = []
    for w in watchlist:
        toks = [w["symbol"].lower()]
        norm = normalize_company(w["company"])
        if len(norm) >= 5:
            toks.append(norm)
        match_tokens.append((w, toks))

    try:
        for q in queries:
            url = f"https://news.google.com/rss/search?q={quote_plus(q)}&hl=en-IN&gl=IN&ceid=IN:en"
            feed = feedparser.parse(url)
            for entry in feed.entries[:60]:
                title = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                pub = str(entry.get("published", "")).strip()
                if not title or title in seen:
                    continue
                t_low = title.lower()
                t_norm = normalize_company(title)
                hit_sym = None
                for w, toks in match_tokens:
                    sym_tok = toks[0]
                    if len(sym_tok) >= 4 and re.search(rf"\b{re.escape(sym_tok)}\b", t_low):
                        hit_sym = w["symbol"]
                        break
                    if len(toks) > 1 and toks[1] in t_norm:
                        hit_sym = w["symbol"]
                        break
                if hit_sym:
                    seen.add(title)
                    matches.append({"symbol": hit_sym, "title": title, "published": pub, "link": link})
        return matches[:35], "OK"
    except Exception as e:
        print(f"[WARN] Broker news RSS failed: {e}")
        return [], "DEGRADED"


def fetch_youtube_feeds(watchlist: list[dict]) -> tuple[list[dict], str]:
    if not YOUTUBE_CSV.exists():
        return [], "NOT_CONFIGURED"
    channels = []
    with YOUTUBE_CSV.open("r", encoding="utf-8-sig") as f:
        for row in csv.DictReader(f):
            name = str(row.get("Channel Name", "")).strip()
            cid = str(row.get("Channel ID", "")).strip()
            cat = str(row.get("Category", "Research")).strip() or "Research"
            if name and not name.startswith("#") and cid.startswith("UC"):
                channels.append((name, cid, cat))
    if not channels:
        return [], "NOT_CONFIGURED"

    syms = {w["symbol"] for w in watchlist if len(w["symbol"]) >= 4}
    videos = []
    ok_any = False
    for ch_name, cid, cat in channels:
        try:
            url = f"https://www.youtube.com/feeds/videos.xml?channel_id={cid}"
            feed = feedparser.parse(url)
            if feed.entries:
                ok_any = True
            for entry in feed.entries[:5]:
                title = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                pub = str(entry.get("published", "")).strip()[:16].replace("T", " ")
                words = set(re.findall(r"[A-Z]{4,}", title.upper()))
                videos.append({
                    "channel": ch_name,
                    "category": cat,
                    "title": title,
                    "published": pub,
                    "link": link,
                    "matched_symbols": sorted(words & syms),
                })
        except Exception as e:
            print(f"[WARN] YouTube feed error ({ch_name}): {e}")
    videos.sort(key=lambda x: x["published"], reverse=True)
    return videos[:30], ("OK" if ok_any else "EMPTY_OR_INVALID_ID")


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
    lines = [
        title_map.get(mode, "📰 <b>RESEARCH TERMINAL DIGEST</b>"),
        f"<i>{now_ist_str()} | Tracking {payload['meta']['watchlist_count']} stocks</i>",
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
    parser = argparse.ArgumentParser(description="Standalone Equity Research & Filings Terminal")
    parser.add_argument("--mode", choices=["morning", "midday", "evening", "weekly"], default="evening")
    parser.add_argument("--no-telegram", action="store_true")
    args = parser.parse_args()

    print(f"=== Standalone Research Terminal [{args.mode.upper()}] @ {now_ist_str()} ===")
    watchlist = load_watchlist()
    print(f"[INFO] Loaded {len(watchlist)} symbols from watchlist.csv.")

    BSE_TMP_DIR.mkdir(parents=True, exist_ok=True)
    bse_client = None
    if BSE is not None:
        try:
            bse_client = BSE(download_folder=str(BSE_TMP_DIR))
        except Exception as e:
            print(f"[WARN] Could not init BSE client: {e}")

    try:
        refresh_bse_scrip_map(watchlist, bse_client)
        mapped_cnt = sum(1 for w in watchlist if w["bse_code"])
        print(f"[INFO] BSE Scrip Codes mapped: {mapped_cnt}/{len(watchlist)}")

        days_back = 7 if args.mode == "weekly" else (2 if args.mode == "morning" else 1)
        max_pages = 80 if args.mode == "weekly" else 45

        filings, st_ann = fetch_bse_announcements(bse_client, watchlist, days_back=days_back, max_pages=max_pages)
        corp_actions, st_act = fetch_bse_corporate_actions(bse_client, watchlist, days_ahead=45)
        results_cal, st_res = fetch_bse_results_calendar(bse_client, watchlist)
    finally:
        if bse_client is not None and hasattr(bse_client, "exit"):
            try:
                bse_client.exit()
            except Exception:
                pass
        if BSE_TMP_DIR.exists():
            shutil.rmtree(BSE_TMP_DIR, ignore_errors=True)

    notices, st_not = fetch_bse_notices_rss(watchlist)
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
            "message": f"Feed warning on {', '.join(degraded)} — BSE or cloud throttling possible; cross-check key stocks if needed.",
            "sources": sources_status,
        }
    else:
        health = {
            "status": "OK",
            "message": f"Healthy — {mapped_cnt}/{len(watchlist)} stocks BSE-mapped, {len(filings)} filings, {len(corp_actions)} upcoming actions.",
            "sources": sources_status,
        }

    payload = {
        "meta": {
            "generated_at": now_ist_str(),
            "mode": args.mode,
            "watchlist_count": len(watchlist),
            "mapped_bse_count": mapped_cnt,
            "high_signal_count": sum(1 for f in filings if f["high_signal"]),
            "health": health,
        },
        "global_macro": global_macro,
        "filings": filings[:200],
        "corporate_actions": corp_actions[:100],
        "results_calendar": results_cal[:100],
        "surveillance_notices": notices[:40],
        "broker_news": broker_news[:35],
        "youtube_videos": yt_videos[:30],
        "weekly_summary": weekly_summary,
    }
    save_json(OUT_JSON, payload)
    print(f"[OK] Wrote {OUT_JSON} ({len(filings)} filings, {len(corp_actions)} actions, {len(results_cal)} results, {len(global_macro)} macro).")
    build_and_send_telegram(args.mode, payload, new_high_filings, new_notices, args.no_telegram)


if __name__ == "__main__":
    main()
