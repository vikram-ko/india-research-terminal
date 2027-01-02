#!/usr/bin/env python3
"""
On-Demand Single-Stock 60-Day Cloud Dossier (v1.9 — Option 3)
-------------------------------------------------------------
Triggered via `.github/workflows/stock_lookup.yml` for any NSE/BSE ticker
(even if NOT in `watchlist.csv`). Never alters `watchlist.csv` or sends
Telegram alerts. Writes rolling cache of last 6 dossiers to `docs/stock_lookup.json`.
"""

import argparse
import inspect
import re
import shutil
import time
from datetime import datetime, timedelta
from pathlib import Path
from urllib.parse import quote_plus

import feedparser
import yfinance as yf

import research_feed as rf

ROOT = Path(__file__).resolve().parent
OUT_LOOKUP_JSON = ROOT / "docs" / "stock_lookup.json"
LOOKUP_TMP_DIR = ROOT / ".bse_lookup_tmp"


def resolve_single_stock(symbol: str, bse_client, http_sess) -> dict:
    """Resolve symbol -> BSE scrip code, company name, ISIN using bse_scrip_map.json + strict fallback."""
    sym = rf.clean_symbol(symbol)
    smap = rf.load_json(rf.SCRIP_MAP_FILE, {})
    by_sym = smap.get("by_symbol", {})
    names = smap.get("name_by_symbol", {})
    isins = smap.get("isin_by_symbol", {})

    bse_code = str(by_sym.get(sym, "") or "").strip()
    company = str(names.get(sym, "") or "").strip()
    isin = str(isins.get(sym, "") or "").strip()

    # Fallback: check docs/watchlist.json if present
    if not bse_code or not company:
        wl_doc = rf.load_json(rf.OUT_WATCHLIST_JSON, {})
        for item in wl_doc.get("items", []):
            if item.get("symbol") == sym:
                bse_code = bse_code or str(item.get("bse_code") or "").strip()
                company = company or str(item.get("company") or "").strip()
                isin = isin or str(item.get("isin") or "").strip()
                break

    # Strict PeerSmartSearch fallback for newly listed tickers not yet in bse_scrip_map.json
    if not bse_code:
        try:
            sr = http_sess.get(
                "https://api.bseindia.com/BseIndiaAPI/api/PeerSmartSearch/w",
                params={"Type": "SS", "text": isin or sym},
                timeout=10,
            )
            if sr.status_code == 200:
                bse_code = rf._strict_parse_peer_search(sr.text, sym, isin)
        except Exception as e:
            print(f"[WARN] PeerSmartSearch lookup for {sym} failed: {e}")

    return {
        "symbol": sym,
        "company": company or sym,
        "bse_code": bse_code,
        "isin": isin,
        "exchange": "BSE+NSE" if bse_code else "NSE-Only",
    }


def fetch_price_context(symbol: str) -> dict:
    """Quick VCP pre-trade price snapshot: LTP, 1D/1M/3M %, and distance from 52W High."""
    for suffix in (".NS", ".BO"):
        try:
            df = yf.download(f"{symbol}{suffix}", period="1y", interval="1d", auto_adjust=False, progress=False)
            if df is None or df.empty:
                continue
            closes = df["Close"].dropna()
            highs = df["High"].dropna()
            lows = df["Low"].dropna()
            if hasattr(closes, "columns"):
                closes = closes.iloc[:, 0]
                highs = highs.iloc[:, 0]
                lows = lows.iloc[:, 0]
            if len(closes) < 2:
                continue
            ltp = float(closes.iloc[-1])
            prev = float(closes.iloc[-2])
            c_1m = float(closes.iloc[-22]) if len(closes) >= 22 else float(closes.iloc[0])
            c_3m = float(closes.iloc[-64]) if len(closes) >= 64 else float(closes.iloc[0])
            hi_52 = float(highs.max())
            lo_52 = float(lows.min())
            pct_off_hi = ((ltp - hi_52) / hi_52) * 100.0 if hi_52 else 0.0
            return {
                "ticker": f"{symbol}{suffix}",
                "ltp": round(ltp, 2),
                "chg_1d": round(((ltp - prev) / prev) * 100.0, 2) if prev else 0.0,
                "chg_1m": round(((ltp - c_1m) / c_1m) * 100.0, 2) if c_1m else 0.0,
                "chg_3m": round(((ltp - c_3m) / c_3m) * 100.0, 2) if c_3m else 0.0,
                "high_52w": round(hi_52, 2),
                "low_52w": round(lo_52, 2),
                "pct_from_52w_high": round(pct_off_hi, 2),
                "as_of": closes.index[-1].strftime("%Y-%m-%d"),
            }
        except Exception as e:
            print(f"[WARN] Price snapshot failed for {symbol}{suffix}: {e}")
    return {}


def fetch_stock_filings_60d(stock: dict, bse_client, http_sess, days: int = 60) -> tuple[list[dict], str]:
    """Fetch last N days of filings for a single scrip (BSE primary, NSE fallback)."""
    today = rf.now_ist().date()
    from_dt = today - timedelta(days=days)
    code = stock["bse_code"]
    sym = stock["symbol"]
    raw_rows = []
    status = "OK"

    if code:
        # Attempt 1: bse.announcements(scripcode=...)
        got_bse = False
        if bse_client is not None and hasattr(bse_client, "announcements"):
            sig = inspect.signature(bse_client.announcements)
            if "scripcode" in sig.parameters:
                f_dt = datetime(from_dt.year, from_dt.month, from_dt.day)
                t_dt = datetime(today.year, today.month, today.day)
                total_cnt = None
                for page in range(1, 7):
                    try:
                        res = bse_client.announcements(page_no=page, from_date=f_dt, to_date=t_dt, scripcode=code)
                        if not isinstance(res, dict):
                            break
                        got_bse = True
                        tbl = res.get("Table") or []
                        if page == 1:
                            t1 = res.get("Table1") or []
                            if t1 and isinstance(t1, list) and t1[0].get("ROWCNT") is not None:
                                try:
                                    total_cnt = int(t1[0]["ROWCNT"])
                                except Exception:
                                    pass
                        if not tbl:
                            break
                        raw_rows.extend(tbl)
                        if total_cnt is not None and len(raw_rows) >= total_cnt:
                            break
                        time.sleep(0.12)
                    except Exception as e:
                        print(f"[WARN] bse.announcements({code}, p={page}) error: {e}")
                        break

        # Attempt 2: Direct AnnSubCategoryGetData/w with strScrip=code
        if not got_bse:
            f_s = from_dt.strftime("%Y%m%d")
            t_s = today.strftime("%Y%m%d")
            total_cnt = None
            for page in range(1, 7):
                params = {
                    "pageno": page,
                    "strCat": "-1",
                    "strPrevDate": f_s,
                    "strScrip": code,
                    "strSearch": "P",
                    "strToDate": t_s,
                    "strType": "C",
                    "subcategory": "-1",
                }
                try:
                    r = rf.bse_api_get(http_sess, "https://api.bseindia.com/BseIndiaAPI/api/AnnSubCategoryGetData/w", params=params, timeout=25)
                    if r is None:
                        status = "DEGRADED"
                        break
                    if r.status_code != 200:
                        status = f"HTTP_{r.status_code}"
                        break
                    res = r.json()
                    got_bse = True
                    tbl = res.get("Table") or []
                    if page == 1:
                        t1 = res.get("Table1") or []
                        if t1 and isinstance(t1, list) and t1[0].get("ROWCNT") is not None:
                            try:
                                total_cnt = int(t1[0]["ROWCNT"])
                            except Exception:
                                pass
                    if not tbl:
                        break
                    raw_rows.extend(tbl)
                    if total_cnt is not None and len(raw_rows) >= total_cnt:
                        break
                    time.sleep(0.12)
                except Exception as e:
                    print(f"[WARN] Direct BSE single-scrip lookup failed: {e}")
                    status = "DEGRADED"
                    break

    filings = []
    seen = set()
    for row in raw_rows:
        news_id = str(row.get("NEWSID") or f"{code}_{row.get('NEWS_DT', '')}_{str(row.get('NEWSSUB', ''))[:30]}")
        if news_id in seen:
            continue
        seen.add(news_id)

        comp_name = str(row.get("SLONGNAME") or "").strip()
        if comp_name and stock["company"] == sym:
            stock["company"] = comp_name

        raw_hl = str(row.get("HEADLINE") or "").strip()
        newssub = str(row.get("NEWSSUB") or "").strip()
        cat = str(row.get("CATEGORYNAME") or "").strip()
        subcat = str(row.get("SUBCATNAME") or "").strip()
        dt_str = str(row.get("DissemDT") or row.get("NEWS_DT") or "").strip()
        att = str(row.get("ATTACHMENTNAME") or "").strip()

        headline = rf.enrich_filing_headline(raw_hl, newssub, subcat)
        is_high, tag = rf.classify_filing(f"{raw_hl} {newssub}", cat, subcat)

        is_recent = True
        m_dt = re.match(r"(\d{4}-\d{2}-\d{2})", dt_str)
        if m_dt:
            try:
                f_date = datetime.strptime(m_dt.group(1), "%Y-%m-%d").date()
                is_recent = (today - f_date).days <= 2
            except Exception:
                pass
        # Verify PDF live folder for high-signal or top 25 filings to keep runtime fast (~35s)
        verify_sess = http_sess if (is_high or len(filings) < 25) else None
        pdf_url, pdf_alt_url = rf.build_bse_pdf_url(att, http_sess=verify_sess, is_recent=is_recent)

        filings.append({
            "news_id": news_id,
            "symbol": sym,
            "company": stock["company"],
            "bse_code": code,
            "category": cat,
            "tag": tag,
            "high_signal": is_high,
            "headline": headline,
            "timestamp": dt_str,
            "pdf_url": pdf_url,
            "pdf_alt_url": pdf_alt_url,
            "nse_url": rf.build_nse_filings_url(sym),
        })

    # Fallback to NSE announcements API if NSE-only or BSE returned 0 rows
    if not filings:
        nse_sess = rf.make_http_session(rf.NSE_API_HEADERS, warm_url=rf.NSE_FILINGS_WARM_URL, impersonate="chrome")
        try:
            r = nse_sess.get(
                "https://www.nseindia.com/api/corporate-announcements",
                params={
                    "index": "equities",
                    "symbol": sym,
                    "from_date": from_dt.strftime("%d-%m-%Y"),
                    "to_date": today.strftime("%d-%m-%Y"),
                },
                timeout=15,
            )
            if r.status_code == 200 and r.text.strip().startswith("["):
                status = "OK_NSE"
                for item in r.json()[:40]:
                    hl = str(item.get("attchmntText") or item.get("desc") or "").strip()
                    cat = str(item.get("desc") or "NSE Filing").strip()
                    dt_s = str(item.get("an_dt") or item.get("sort_date") or "").strip()
                    pdf = str(item.get("attchmntFile") or "").strip()
                    if not hl:
                        continue
                    is_high, tag = rf.classify_filing(hl, cat, "")
                    filings.append({
                        "news_id": f"NSE_{sym}_{dt_s}_{hl[:30]}",
                        "symbol": sym,
                        "company": stock["company"],
                        "bse_code": code,
                        "category": f"NSE • {cat}",
                        "tag": tag,
                        "high_signal": is_high,
                        "headline": hl,
                        "timestamp": dt_s,
                        "pdf_url": pdf if pdf.startswith("http") else "",
                        "pdf_alt_url": "",
                        "nse_url": rf.build_nse_filings_url(sym),
                    })
        except Exception as e:
            print(f"[WARN] NSE fallback for {sym} failed: {e}")

    # Fallback Layer 2: Official cookie-free BSE/NSE XML RSS feeds if API was blocked from cloud IP
    if not filings:
        wl_one = [{
            "symbol": sym,
            "company": stock["company"],
            "group": "Lookup",
            "bse_code": code,
            "isin": stock["isin"],
        }]
        bse_rss_f, _ = rf.fetch_bse_announcements_rss(http_sess, wl_one)
        nse_rss_f, _, _, _, _ = rf.fetch_nse_rss_pack(wl_one, max_age_days=max(days, 14))
        for item in (bse_rss_f + nse_rss_f):
            if item["news_id"] not in seen:
                seen.add(item["news_id"])
                filings.append(item)
        if filings:
            status = "OK_RSS_FALLBACK"

    filings.sort(key=lambda x: x["timestamp"], reverse=True)
    return filings[:80], status


def fetch_stock_calendar(stock: dict, bse_client, http_sess, filings: list[dict]) -> tuple[list[dict], list[dict]]:
    """Fetch upcoming corporate actions & results dates (BSE API -> calendar ledger -> Est. Yahoo)."""
    wl_single = [{
        "symbol": stock["symbol"],
        "company": stock["company"],
        "group": "Lookup",
        "bse_code": stock["bse_code"],
        "isin": stock["isin"],
        "exchange": stock["exchange"],
    }]
    today_d = rf.now_ist().date()
    actions, _ = rf.fetch_bse_corporate_actions(bse_client, http_sess, wl_single, days_ahead=60)
    results, _ = rf.fetch_bse_results_calendar(bse_client, http_sess, wl_single, filings)

    cal_ledger = rf.load_json(rf.CALENDAR_STATE_FILE, {})
    sym = stock["symbol"]
    if not actions:
        for a in cal_ledger.get("corporate_actions", []):
            if a.get("symbol") == sym and a.get("confidence") == "confirmed":
                d = rf.parse_any_date(a.get("ex_date", ""))
                if d is None or d >= today_d:
                    actions.append(a)
    if not results:
        for r in cal_ledger.get("results_calendar", []):
            if r.get("symbol") == sym and r.get("confidence") == "confirmed":
                d = rf.parse_any_date(r.get("meeting_date", ""))
                if d is None or d >= today_d:
                    results.append(r)

    if not actions or not results:
        conf_r = {sym} if results else set()
        conf_a = {sym} if actions else set()
        est_a, est_r, _ = rf.fetch_yfinance_calendar_estimates(wl_single, conf_r, conf_a, days_ahead=60)
        if not actions and est_a:
            actions = est_a
        if not results and est_r:
            results = est_r

    return actions, results


def _clean_short_name(company: str, sym: str) -> str:
    s = re.sub(r"\([^)]*\)", "", str(company or "")).strip()
    s = re.sub(r",?\s*\b(Limited|Ltd\.?|Private|Pvt\.?|PLC|Inc\.?)\b\.?", "", s, flags=re.I).strip()
    s = re.sub(r"[\s,&.-]+$", "", s).strip()
    words = [w for w in s.split() if w]
    generic_tail = {"india", "industries", "holdings", "holding", "enterprises", "enterprise", "corporation", "company"}
    while len(words) > 2 and words[-1].lower().rstrip(".") in generic_tail:
        words.pop()
    cleaned = " ".join(words[:3]).strip()
    return cleaned or sym


_MEDIA_HIGH_REL_RE = re.compile(
    r"(sebi|sat\s+order|nclt|nclat|cbi|enforcement\s+directorate|ed\s+raid|pmla|sfio|eow|dri|dggi|"
    r"income\s+tax|it\s+raid|search\s+and\s+seizure|fraud|forensic|whistle-?blower|auditor|nfra|"
    r"penalty|show\s+cause|downgrade|default|insolvency|cirp|warning\s+letter|import\s+alert|pledge|"
    r"chargesheet|arrest|fir\b|siphoning|diversion)",
    flags=re.I,
)
_MEDIA_CATALYST_RE = re.compile(
    r"(q[1-4]|result|earning|profit|revenue|margin|dividend|bonus|split|buyback|order|contract|capex|"
    r"expansion|acquisit|merger|demerger|target\s+price|upgrade|rating|crisil|icra|care|block\s+deal|bulk\s+deal|qip|guidance)",
    flags=re.I,
)


def fetch_stock_media_30d(stock: dict, days: int = 30) -> list[dict]:
    """
    Pull last 30 days of strictly HEADLINE-MATCHED Trusted-Desk news:
      - Uses `intitle:` in Google News RSS (prevents footer/sidebar 'Latest Stories' leaks)
      - Re-verifies every returned headline with rf._matches_stock_headline()
      - Includes English desks, Global wires, Legal/Enforcement, Credit Ratings, & Hindi desks
      - Deduplicates syndicated rewrites & ranks Red-Flag / Catalyst stories first
    """
    sym = stock["symbol"]
    short_name = _clean_short_name(stock["company"], sym)
    # Build concise intitle clause (handles short 2-3 char tickers safely by pairing with full name)
    if short_name.upper() == sym:
        term_title = f'intitle:"{sym}"'
    else:
        term_title = f'(intitle:"{sym}" OR intitle:"{short_name}")'

    # Keep site: groups compact (3–4 domains each) so Google News RSS returns real matches
    specs = [
        (f'{term_title} (site:moneycontrol.com OR site:economictimes.indiatimes.com OR site:livemint.com) when:{days}d', "en-IN", "IN:en", "EN"),
        (f'{term_title} (site:business-standard.com OR site:cnbctv18.com OR site:ndtvprofit.com OR site:thehindubusinessline.com) when:{days}d', "en-IN", "IN:en", "EN"),
        (f'{term_title} (site:financialexpress.com OR site:businesstoday.in OR site:etnownews.com OR site:zeebiz.com) when:{days}d', "en-IN", "IN:en", "EN"),
        (f'{term_title} (site:reuters.com OR site:bloomberg.com OR site:informistmedia.com) when:{days}d', "en-IN", "IN:en", "EN"),
        (f'{term_title} (site:barandbench.com OR site:livelaw.in OR site:sebi.gov.in) when:180d', "en-IN", "IN:en", "EN"),
        (f'{term_title} (site:crisilratings.com OR site:icra.in OR site:careratings.com OR site:indiaratings.co.in) when:180d', "en-IN", "IN:en", "EN"),
        (f'{term_title} (site:hindi.moneycontrol.com OR site:hindi.economictimes.com OR site:hindi.cnbctv18.com OR site:zeebiz.com/hindi) when:{days}d', "hi", "IN:hi", "HI"),
    ]

    now_dt = rf.now_ist()
    items = []
    seen_links = set()

    for q, hl_p, ceid_p, lang_hint in specs:
        max_days = 185 if "when:180d" in q else (days + 2)
        cutoff_dt = now_dt - timedelta(days=max_days)
        try:
            url = f"https://news.google.com/rss/search?q={quote_plus(q)}&hl={hl_p}&gl=IN&ceid={ceid_p}"
            feed = feedparser.parse(url)
            for entry in feed.entries[:25]:
                raw_t = str(entry.get("title", "")).strip()
                link = str(entry.get("link", "")).strip()
                if not raw_t or link in seen_links:
                    continue
                clean_title, src_name, src_href = rf._extract_entry_source(entry, raw_t)
                if not rf._is_trusted_news_source(src_name, src_href, link):
                    continue
                # STRICT HEADLINE GATE: rejects footer/sidebar 'Latest Stories' false positives!
                if not rf._matches_stock_headline(clean_title, sym, stock["company"]):
                    continue
                pub_dt = rf._parse_rss_dt(entry)
                if pub_dt is not None and pub_dt < cutoff_dt:
                    continue
                if rf._is_stale_quarter_result_headline(clean_title, now_dt):
                    continue
                seen_links.add(link)
                lang, desk_type = rf.classify_news_desk(src_name, src_href, link, clean_title, lang_hint=lang_hint)
                # Relevance rank: 0 = Red Flag / Enforcement / Legal, 1 = Earnings/Rating/Order/Deal, 2 = General
                if desk_type == "Legal / Red Flag" or _MEDIA_HIGH_REL_RE.search(clean_title):
                    rel_tier = 0
                elif desk_type == "Credit Rating" or _MEDIA_CATALYST_RE.search(clean_title):
                    rel_tier = 1
                else:
                    rel_tier = 2
                items.append({
                    "symbol": sym,
                    "title": clean_title,
                    "source": src_name or desk_type,
                    "lang": lang,
                    "desk_type": desk_type,
                    "relevance": rel_tier,
                    "published": pub_dt.strftime("%Y-%m-%d %H:%M IST") if pub_dt else str(entry.get("published", "")).strip(),
                    "link": link,
                    "_ts": pub_dt.timestamp() if pub_dt else 0.0,
                })
        except Exception as e:
            print(f"[WARN] Stock media RSS error ({lang_hint}): {e}")

    deduped = rf.dedupe_similar_articles(items, jaccard_threshold=0.68)
    # Sort: Red Flags first, then Key Catalysts, then General — newest first within each tier
    deduped.sort(key=lambda x: (x.get("relevance", 2), -(x.get("_ts") or 0.0)))
    for m in deduped:
        m.pop("_ts", None)
    return deduped[:30]


def main():
    parser = argparse.ArgumentParser(description="On-Demand 60-Day Single-Stock Cloud Dossier (v1.9)")
    parser.add_argument("--symbol", required=True, help="NSE/BSE stock ticker symbol")
    parser.add_argument("--days", type=int, default=60, help="Filing lookback days (default: 60)")
    args = parser.parse_args()

    sym = rf.clean_symbol(args.symbol)
    if not sym:
        raise SystemExit("Invalid stock symbol provided.")

    days = max(7, min(180, int(args.days or 60)))
    print(f"=== 60-Day Cloud Dossier Lookup: {sym} ({days}d) @ {rf.now_ist_str()} ===")

    LOOKUP_TMP_DIR.mkdir(parents=True, exist_ok=True)
    bse_client = None
    if rf.BSE is not None:
        try:
            bse_client = rf.BSE(download_folder=str(LOOKUP_TMP_DIR))
        except Exception as e:
            print(f"[WARN] BSE client init failed: {e}")

    http_sess = rf.make_http_session(rf.BSE_API_HEADERS, warm_url="https://www.bseindia.com/corporates/ann.html", impersonate="chrome")

    try:
        stock = resolve_single_stock(sym, bse_client, http_sess)
        print(f"[INFO] Resolved: {stock['symbol']} | {stock['company']} | BSE={stock['bse_code'] or 'NSE-Only'}")
        filings, st_fil = fetch_stock_filings_60d(stock, bse_client, http_sess, days=days)
        actions, results = fetch_stock_calendar(stock, bse_client, http_sess, filings)
    finally:
        if bse_client is not None and hasattr(bse_client, "exit"):
            try:
                bse_client.exit()
            except Exception:
                pass
        if LOOKUP_TMP_DIR.exists():
            shutil.rmtree(LOOKUP_TMP_DIR, ignore_errors=True)

    media = fetch_stock_media_30d(stock, days=min(days, 35))
    price = fetch_price_context(sym)

    red_flag_tags = {"Enforcement / Fraud", "Regulatory / Rating", "Management", "Fund Raise"}
    red_flag_cnt = sum(1 for f in filings if f.get("tag") in red_flag_tags) + sum(
        1 for m in media if m.get("relevance") == 0 or m.get("desk_type") == "Legal / Red Flag"
    )
    insider_cnt = sum(1 for f in filings if f.get("tag") == "Insider / PIT" or re.search(r"(bulk\s+deal|block\s+deal|sast|pledge)", f.get("headline", ""), re.I))
    high_cnt = sum(1 for f in filings if f.get("high_signal"))

    upcoming_res_str = results[0]["meeting_date"] if results else ""
    upcoming_res_conf = results[0].get("confidence", "confirmed") if results else ""
    days_to_res = None
    if upcoming_res_str:
        rd = rf.parse_any_date(upcoming_res_str)
        if rd is not None:
            diff = (rd - rf.now_ist().date()).days
            if diff >= 0:
                days_to_res = diff

    dossier = {
        "symbol": stock["symbol"],
        "company": stock["company"],
        "bse_code": stock["bse_code"],
        "isin": stock["isin"],
        "exchange": stock["exchange"],
        "days": days,
        "generated_at": rf.now_ist_str(),
        "status": st_fil,
        "price": price,
        "summary": {
            "total_filings": len(filings),
            "high_signal_count": high_cnt,
            "red_flag_count": red_flag_cnt,
            "insider_deal_count": insider_cnt,
            "media_count": len(media),
            "media_hi_count": sum(1 for m in media if m.get("lang") == "HI"),
            "upcoming_results": upcoming_res_str,
            "upcoming_results_confidence": upcoming_res_conf,
            "days_to_results": days_to_res,
            "upcoming_action": f"{actions[0]['purpose'][:48]} (Ex: {actions[0]['ex_date']})" if actions else "",
        },
        "filings": filings,
        "corporate_actions": actions,
        "results_calendar": results,
        "media": media,
    }

    store = rf.load_json(OUT_LOOKUP_JSON, {"latest_symbol": "", "updated_at": "", "order": [], "dossiers": {}})
    dossiers = dict(store.get("dossiers", {}))
    order = [s for s in store.get("order", []) if s != sym]
    order.insert(0, sym)
    dossiers[sym] = dossier

    # Retain only the 6 most recent vetted dossiers to keep docs/stock_lookup.json compact
    keep_order = order[:6]
    dossiers = {k: dossiers[k] for k in keep_order if k in dossiers}

    out_payload = {
        "latest_symbol": sym,
        "updated_at": rf.now_ist_str(),
        "order": keep_order,
        "dossiers": dossiers,
    }
    rf.save_json(OUT_LOOKUP_JSON, out_payload)
    print(f"[OK] Saved {OUT_LOOKUP_JSON} for {sym}: {len(filings)} filings ({high_cnt} high-signal, {red_flag_cnt} red flags), {len(media)} media.")


if __name__ == "__main__":
    main()
