#!/usr/bin/env python3
"""
Privacy-Safe Watchlist Builder (Optional Local PC CLI Helper)
-------------------------------------------------------------
Converts Zerodha Console / Kite / Yahoo Finance / custom CSV or XLSX files
into a clean `watchlist.csv` with ZERO quantities, prices, P&L, or PANs.
(You can also do this directly inside the Terminal's Watchlist tab!)

Usage:
    python export_watchlist_helper.py holdings.csv
    python export_watchlist_helper.py file1.xlsx file2.csv --group Core --replace
"""

import argparse
import csv
import re
from pathlib import Path
import pandas as pd

SYMBOL_COLS = ["symbol", "tradingsymbol", "trading symbol", "ticker", "nse symbol", "stock", "scrip"]
ISIN_COLS = ["isin", "isin code", "isin_code"]
BSE_COLS = ["bse code", "scrip code", "bse_code", "scrip_code", "bse"]
NAME_COLS = ["company name", "company", "name", "instrument", "security name"]


def clean_symbol(val) -> str:
    s = str(val or "").strip().upper()
    s = re.sub(r"\.(NS|BO)$", "", s)
    s = re.sub(r"-(EQ|BE|BZ|SM|ST)$", "", s)
    s = re.sub(r"[^A-Z0-9&\-]", "", s)
    return s


def read_input_file(fp: Path) -> pd.DataFrame:
    ext = fp.suffix.lower()
    if ext in (".xlsx", ".xls"):
        raw = pd.read_excel(fp, header=None)
        header_row = 0
        for i in range(min(30, len(raw))):
            row_vals = [str(x).strip().lower() for x in raw.iloc[i].tolist()]
            if any(c in row_vals for c in SYMBOL_COLS):
                header_row = i
                break
        return pd.read_excel(fp, header=header_row)
    return pd.read_csv(fp)


def pick_col(df: pd.DataFrame, candidates: list) -> str:
    lower_map = {str(c).strip().lower(): c for c in df.columns}
    for cand in candidates:
        if cand in lower_map:
            return lower_map[cand]
    return ""


def main():
    parser = argparse.ArgumentParser(description="Build privacy-safe watchlist.csv (zero hardcoded stocks).")
    parser.add_argument("files", nargs="+", help="One or more CSV/XLSX files containing symbols")
    parser.add_argument("--out", default="watchlist.csv", help="Output CSV path (default: watchlist.csv)")
    parser.add_argument("--group", default="Core", help="Group label (Core / Sector / Watch)")
    parser.add_argument("--replace", action="store_true", help="Replace existing watchlist.csv instead of merging")
    args = parser.parse_args()

    merged = {}
    out_path = Path(args.out)

    if out_path.exists() and not args.replace:
        with out_path.open("r", encoding="utf-8-sig") as f:
            for row in csv.DictReader(f):
                sym = clean_symbol(row.get("Symbol", ""))
                if sym:
                    merged[sym] = {
                        "Symbol": sym,
                        "Company Name": str(row.get("Company Name", "")).strip(),
                        "BSE Code": str(row.get("BSE Code", "")).strip(),
                        "ISIN": str(row.get("ISIN", "")).strip().upper(),
                        "Group": str(row.get("Group", args.group)).strip() or args.group,
                    }

    for fstr in args.files:
        fp = Path(fstr)
        if not fp.exists():
            print(f"[SKIP] File not found: {fp}")
            continue
        df = read_input_file(fp)
        sym_col = pick_col(df, SYMBOL_COLS)
        isin_col = pick_col(df, ISIN_COLS)
        bse_col = pick_col(df, BSE_COLS)
        name_col = pick_col(df, NAME_COLS)
        if not sym_col:
            sym_col = df.columns[0]

        for _, r in df.iterrows():
            sym = clean_symbol(r[sym_col]) if sym_col else ""
            if not sym or sym in ("NAN", "NONE", "TOTAL", "SYMBOL", "TRADINGSYMBOL"):
                continue
            isin = str(r[isin_col]).strip().upper() if isin_col and pd.notna(r[isin_col]) else ""
            bse = str(r[bse_col]).strip() if bse_col and pd.notna(r[bse_col]) else ""
            if bse.endswith(".0"):
                bse = bse[:-2]
            cname = str(r[name_col]).strip() if name_col and pd.notna(r[name_col]) else ""

            if sym not in merged:
                merged[sym] = {
                    "Symbol": sym,
                    "Company Name": cname,
                    "BSE Code": bse,
                    "ISIN": isin,
                    "Group": args.group,
                }
            else:
                if cname and not merged[sym]["Company Name"]:
                    merged[sym]["Company Name"] = cname
                if isin and not merged[sym]["ISIN"]:
                    merged[sym]["ISIN"] = isin
                if bse and not merged[sym]["BSE Code"]:
                    merged[sym]["BSE Code"] = bse

    rows = sorted(merged.values(), key=lambda x: x["Symbol"])
    with out_path.open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=["Symbol", "Company Name", "BSE Code", "ISIN", "Group"])
        w.writeheader()
        w.writerows(rows)

    print(f"[OK] Saved {len(rows)} clean symbols to {out_path} (no quantities, prices, or PANs).")


if __name__ == "__main__":
    main()
