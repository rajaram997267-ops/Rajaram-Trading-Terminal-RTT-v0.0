from __future__ import annotations

import csv
import gc
import gzip
import hmac
import io
import sys
import json
import math
import os
import re
import threading
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from datetime import datetime, timedelta
from pathlib import Path

import psycopg2
import psycopg2.extras
import psycopg2.pool

from flask import Flask, jsonify, render_template, render_template_string, request, redirect, url_for, make_response, Response

BASE_DIR = Path(__file__).resolve().parent
DATABASE_URL = os.environ.get("DATABASE_URL", "")
IST_OFFSET = timedelta(hours=5, minutes=30)

app = Flask(__name__)


# --- Indian digit grouping (1,00,000 / 2,75,97,219) for every Rs amount ----
def fmt_inr(value, decimals=None, plus=False) -> str:
    """Group digits the Indian way: last three digits, then pairs
    (27,18,597.05). The decimals already present are kept as they are
    unless `decimals` is given; `plus` adds a + to positive numbers.
    Anything that is not a plain number ("-", text, None) is returned
    untouched, so it is safe to wrap any displayed value."""
    if value is None:
        return ""
    if isinstance(value, bool):
        return str(value)
    if decimals is not None:
        try:
            s = f"{float(value):.{int(decimals)}f}"
        except (TypeError, ValueError):
            return str(value)
    else:
        s = str(value).strip()
    m = re.fullmatch(r"([+-]?)(\d+)(\.\d+)?", s)
    if not m:
        return str(value)
    sign, ip, frac = m.group(1), m.group(2), m.group(3) or ""
    if len(ip) > 3:
        head, tail = ip[:-3], ip[-3:]
        ip = re.sub(r"(?<=\d)(?=(\d{2})+$)", ",", head) + "," + tail
    if plus and not sign and float(s) > 0:
        sign = "+"
    return sign + ip + frac


app.add_template_filter(fmt_inr, "inr")

# Same grouping for the browser side: every HTML page gets window.inr(v, decimals, plus).
_INR_JS = ("<script>window.inr=function(v,d,p){if(v===null||v===undefined)return '';var s;"
           "if(d!==undefined&&d!==null){var n=Number(v);if(!isFinite(n))return String(v);s=n.toFixed(d);}else{s=String(v).trim();}"
           "var m=/^([+-]?)(\\d+)(\\.\\d+)?$/.exec(s);if(!m)return String(v);var sg=m[1],ip=m[2],fr=m[3]||'';"
           "if(ip.length>3){var h=ip.slice(0,-3),t=ip.slice(-3);h=h.replace(/\\B(?=(\\d{2})+(?!\\d))/g,',');ip=h+','+t;}"
           "if(p&&!sg&&Number(s)>0)sg='+';return sg+ip+fr;};</script>")


# Live feed badge (top-right of every page except the WS Speed page itself): connection status + age of the
# last tick, refreshed every 3 s while the tab is visible. Reads the same in-memory stats as the WS Speed page.
_WS_BADGE_JS = ("<script>(function(){if(window.__wsBadge)return;window.__wsBadge=1;"
    "var el=document.createElement('a');el.href='/websocket-stats';el.id='ws-age-badge';el.title='WS Speed - last tick age';"
    "el.style.cssText='position:fixed;top:6px;right:14px;z-index:99999;display:flex;align-items:center;gap:7px;padding:3px 11px;"
    "border-radius:999px;background:rgba(12,18,26,.93);border:1px solid rgba(130,150,170,.35);font:600 11px/1.2 -apple-system,Segoe UI,Roboto,sans-serif;"
    "color:#8b98a5;text-decoration:none;box-shadow:0 2px 8px rgba(0,0,0,.4)';"
    "el.innerHTML='<span id=\"wsb-dot\" style=\"width:9px;height:9px;border-radius:50%;background:#6b7785\"></span>"
    "<span id=\"wsb-st\">WS</span><b id=\"wsb-age\" style=\"font-size:15px;color:#6b7785\">-</b>"
    "<span style=\"font-size:8px;letter-spacing:.07em\">LAST TICK AGE</span>';"
    "function add(){document.body.appendChild(el);}if(document.body)add();else document.addEventListener('DOMContentLoaded',add);"
    "var ST={streaming:'Streaming',connecting:'Connecting',stale_reconnecting:'Reconnecting',error:'Error',disconnected:'Disconnected',not_started:'Not started'};"
    "function paint(c,st,age){document.getElementById('wsb-dot').style.background=c;var s=document.getElementById('wsb-st');s.textContent=st;s.style.color=c;"
    "var a=document.getElementById('wsb-age');a.textContent=age;a.style.color=c;"
    "var cb=document.getElementById('csvBar');if(cb)cb.style.right=(el.offsetWidth+22)+'px';}"   # keep the CSV button left of the badge, whatever its width
    "function tick(){if(document.hidden)return;fetch('/api/paper-trading/websocket-stats').then(function(r){return r.json()}).then(function(d){"
    "var q=d.feed_quality,c=(q==='EXCELLENT'||q==='GOOD')?'#19d69a':q==='DELAYED'?'#f5c542':q==='SLOW'?'#ff9f43':q==='STALE'?'#ff5370':'#6b7785';"
    "paint(c,ST[d.status]||d.status||'WS',(d.current_tick_age===null||d.current_tick_age===undefined)?'-':d.current_tick_age+'s');"
    "}).catch(function(){paint('#6b7785','WS offline','-');});}"
    "tick();setInterval(tick,3000);})();</script>")


_TAB_ORDER_JS = ("<script>/*__tabOrder*/document.addEventListener('DOMContentLoaded',function(){document.querySelectorAll('.tabbar').forEach("
                  "function(tb){var lv=tb.querySelector('a[href=\"/low-volume\"]'),d=tb.querySelector('a[href=\"/\"]');"
                  "if(lv&&d&&d.nextElementSibling!==lv){d.after(lv);}});});</script>")


@app.after_request
def _inject_inr_helper(resp):
    try:
        if resp.mimetype == "text/html" and not resp.direct_passthrough:
            body = resp.get_data(as_text=True)
            changed = False
            if "__tabOrder" not in body and "/low-volume" in body and "</head>" in body:
                body = body.replace("</head>", _TAB_ORDER_JS + "</head>", 1)
                changed = True
            if "window.inr=" not in body:
                body = body.replace("</head>", _INR_JS + "</head>", 1) if "</head>" in body else _INR_JS + body
                changed = True
            if resp.status_code == 200 and request.path != "/websocket-stats" and "__wsBadge" not in body and "</body>" in body:
                body = body.replace("</body>", _WS_BADGE_JS + "</body>", 1)
                changed = True
            if changed:
                resp.set_data(body)
    except Exception:
        pass
    return resp


# --- Access control -------------------------------------------------------
# Staged on purpose: each protection switches on only once its env var is set
# on Render, so deploying this file alone changes nothing and can never lock
# you out or stop Chartink's alerts. Set APP_USER + APP_PASS to password-
# protect the whole app (browser login prompt), and WEBHOOK_SECRET to require
# ?key=<secret> on the Chartink webhook URL (update the URL in Chartink at
# the same time you set it). Without them the app is fully open, as before.
APP_USER = os.environ.get("APP_USER", "")
APP_PASS = os.environ.get("APP_PASS", "")
WEBHOOK_SECRET = os.environ.get("WEBHOOK_SECRET", "")


@app.before_request
def _access_guard():
    # Render's health check hits "HEAD /" - HEAD returns headers only, so
    # letting it through leaks nothing, and demanding a login here would
    # make Render see 401 and treat the service as unhealthy.
    if request.method == "HEAD" and request.path == "/":
        return None
    if request.path == "/webhook/chartink":
        if not WEBHOOK_SECRET:
            return None
        key = request.args.get("key", "")
        if not hmac.compare_digest(key.encode("utf-8"), WEBHOOK_SECRET.encode("utf-8")):
            return jsonify({"status": "forbidden"}), 403
        return None
    if not APP_PASS:
        return None
    auth = request.authorization
    if (auth and hmac.compare_digest((auth.username or "").encode("utf-8"), APP_USER.encode("utf-8"))
            and hmac.compare_digest((auth.password or "").encode("utf-8"), APP_PASS.encode("utf-8"))):
        return None
    return make_response("Authentication required", 401, {"WWW-Authenticate": 'Basic realm="RTT"'})


# Alert names for indices (BANKNIFTY, NIFTY...) vs. how Upstox's
# instrument master actually names those same indices under NSE_INDEX.
# Best-guess values below - after deploy, hit /api/paper-trading/debug-instruments
# and check "index_sample_rows"/"index_matched" to confirm or correct these.
INDEX_SYMBOL_ALIASES = {
    "BANKNIFTY": "NIFTY BANK",
    "NIFTY": "NIFTY 50",
    "FINNIFTY": "NIFTY FIN SERVICE",
    "MIDCPNIFTY": "NIFTY MIDCAP SELECT",
    "SENSEX": "SENSEX",
    "BANKEX": "BANKEX",
}

SECTOR_MAP = {
    "360ONE": "Financials",
    "ABB": "Industrials",
    "ABCAPITAL": "Financials",
    "ADANIENSOL": "Power & Utilities",
    "ADANIENT": "Services",
    "ADANIGREEN": "Power & Utilities",
    "ADANIPORTS": "Transportation",
    "ADANIPOWER": "Power & Utilities",
    "ALKEM": "Healthcare",
    "AMBER": "Consumer Discretionary",
    "AMBUJACEM": "Building Materials",
    "ANGELONE": "Financials",
    "APLAPOLLO": "Industrials",
    "APOLLOHOSP": "Healthcare",
    "ASHOKLEY": "Auto",
    "ASIANPAINT": "Building Materials",
    "ASTRAL": "Plastic Products",
    "AUBANK": "Bank",
    "AUROPHARMA": "Healthcare",
    "AXISBANK": "Bank",
    "BAJAJ-AUTO": "Auto",
    "BAJAJFINSV": "Financials",
    "BAJAJHLDNG": "Financials",
    "BAJFINANCE": "Financials",
    "BANDHANBNK": "Bank",
    "BANKBARODA": "Bank",
    "BANKINDIA": "Bank",
    "BANKNIFTY": "Indices",
    "BDL": "Aerospace & Defence",
    "BEL": "Aerospace & Defence",
    "BHARATFORG": "Industrials",
    "BHARTIARTL": "Telecom-Service",
    "BHEL": "Industrials",
    "BIOCON": "Healthcare",
    "BLUESTARCO": "Consumer Discretionary",
    "BOSCHLTD": "Auto",
    "BPCL": "Energy",
    "BRITANNIA": "Fmcg",
    "BSE": "Financials",
    "CAMS": "Financials",
    "CANBK": "Bank",
    "CDSL": "Financials",
    "CGPOWER": "Industrials",
    "CHOLAFIN": "Financials",
    "CIPLA": "Healthcare",
    "CNXMIDCAP": "Indices",
    "COALINDIA": "Metals & Mining",
    "COCHINSHIP": "Aerospace & Defence",
    "COFORGE": "I.T",
    "COLPAL": "Fmcg",
    "CONCOR": "Transportation",
    "CROMPTON": "Consumer Discretionary",
    "CUMMINSIND": "Industrials",
    "DABUR": "Fmcg",
    "DALBHARAT": "Building Materials",
    "DELHIVERY": "Transportation",
    "DIVISLAB": "Healthcare",
    "DIXON": "Consumer Discretionary",
    "DLF": "Realty",
    "DMART": "Consumer Discretionary",
    "DRREDDY": "Healthcare",
    "EICHERMOT": "Auto",
    "ETERNAL": "I.T",
    "EXIDEIND": "Auto",
    "FEDERALBNK": "Bank",
    "FORCEMOT": "Auto",
    "FORTIS": "Healthcare",
    "GAIL": "Energy",
    "GLENMARK": "Healthcare",
    "GMRAIRPORT": "Miscellaneous",
    "GODFRYPHLP": "Fmcg",
    "GODREJCP": "Fmcg",
    "GODREJPROP": "Realty",
    "GRASIM": "Textiles",
    "GVT&D": "Industrials",
    "HAL": "Aerospace & Defence",
    "HAVELLS": "Consumer Discretionary",
    "HCLTECH": "I.T",
    "HDFCAMC": "Financials",
    "HDFCBANK": "Bank",
    "HDFCLIFE": "Financials",
    "HEROMOTOCO": "Auto",
    "HINDALCO": "Metals & Mining",
    "HINDPETRO": "Energy",
    "HINDUNILVR": "Fmcg",
    "HINDZINC": "Metals & Mining",
    "HYUNDAI": "Auto",
    "ICICIBANK": "Bank",
    "ICICIGI": "Financials",
    "ICICIPRULI": "Financials",
    "IDEA": "Telecom-Service",
    "IDFCFIRSTB": "Bank",
    "IEX": "Financials",
    "INDHOTEL": "Services",
    "INDIANB": "Bank",
    "INDIGO": "Transportation",
    "INDUSINDBK": "Bank",
    "INDUSTOWER": "Telecom",
    "INFY": "I.T",
    "INOXWIND": "Industrials",
    "IOC": "Energy",
    "IREDA": "Financials",
    "IRFC": "Financials",
    "ITC": "Fmcg",
    "JINDALSTEL": "Metals & Mining",
    "JIOFIN": "Financials",
    "JSWENERGY": "Power & Utilities",
    "JSWSTEEL": "Metals & Mining",
    "JUBLFOOD": "Consumer Discretionary",
    "KALYANKJIL": "Consumer Discretionary",
    "KAYNES": "Consumer Discretionary",
    "KEI": "Industrials",
    "KFINTECH": "Financials",
    "KOTAKBANK": "Bank",
    "KPITTECH": "I.T",
    "LAURUSLABS": "Healthcare",
    "LICHSGFIN": "Financials",
    "LICI": "Financials",
    "LODHA": "Realty",
    "LT": "Realty",
    "LTF": "Financials",
    "LTM": "I.T",
    "LUPIN": "Healthcare",
    "M&M": "Auto",
    "MANAPPURAM": "Financials",
    "MANKIND": "Healthcare",
    "MARICO": "Fmcg",
    "MARUTI": "Auto",
    "MAXHEALTH": "Healthcare",
    "MAZDOCK": "Aerospace & Defence",
    "MCX": "Financials",
    "MFSL": "Miscellaneous",
    "MOTHERSON": "Auto",
    "MOTILALOFS": "Financials",
    "MPHASIS": "I.T",
    "MUTHOOTFIN": "Financials",
    "NAM-INDIA": "Financials",
    "NATIONALUM": "Metals & Mining",
    "NAUKRI": "I.T",
    "NBCC": "Miscellaneous",
    "NESTLEIND": "Fmcg",
    "NHPC": "Power & Utilities",
    "NIFTY": "Indices",
    "NMDC": "Metals & Mining",
    "NTPC": "Power & Utilities",
    "NUVAMA": "Financials",
    "NYKAA": "I.T",
    "OBEROIRLTY": "Realty",
    "OFSS": "I.T",
    "OIL": "Energy",
    "ONGC": "Energy",
    "PAGEIND": "Consumer Discretionary",
    "PATANJALI": "Fmcg",
    "PAYTM": "I.T",
    "PERSISTENT": "I.T",
    "PETRONET": "Energy",
    "PFC": "Financials",
    "PGEL": "Consumer Discretionary",
    "PHOENIXLTD": "Realty",
    "PIDILITIND": "Chemicals",
    "PIIND": "Chemicals",
    "PNB": "Bank",
    "PNBHOUSING": "Financials",
    "POLICYBZR": "I.T",
    "POLYCAB": "Industrials",
    "POWERGRID": "Power & Utilities",
    "POWERINDIA": "Industrials",
    "PREMIERENE": "Services",
    "PRESTIGE": "Realty",
    "RADICO": "Fmcg",
    "RBLBANK": "Bank",
    "RECLTD": "Financials",
    "RELIANCE": "Energy",
    "RVNL": "Realty",
    "SAIL": "Metals & Mining",
    "SBICARD": "Financials",
    "SBILIFE": "Financials",
    "SBIN": "Bank",
    "SHREECEM": "Building Materials",
    "SHRIRAMFIN": "Financials",
    "SIEMENS": "Industrials",
    "SOLARINDS": "Aerospace & Defence",
    "SONACOMS": "Auto",
    "SRF": "Chemicals",
    "SUNPHARMA": "Healthcare",
    "SUPREMEIND": "Plastic Products",
    "SUZLON": "Industrials",
    "SWIGGY": "I.T",
    "TATACONSUM": "Fmcg",
    "TATAELXSI": "I.T",
    "TATAPOWER": "Power & Utilities",
    "TATASTEEL": "Metals & Mining",
    "TCS": "I.T",
    "TECHM": "I.T",
    "TIINDIA": "Industrials",
    "TITAN": "Consumer Discretionary",
    "TMPV": "Auto",
    "TORNTPHARM": "Healthcare",
    "TRENT": "Consumer Discretionary",
    "TVSMOTOR": "Auto",
    "ULTRACEMCO": "Building Materials",
    "UNIONBANK": "Bank",
    "UNITDSPR": "Fmcg",
    "UNOMINDA": "Auto",
    "UPL": "Chemicals",
    "VBL": "Fmcg",
    "VEDL": "Metals & Mining",
    "VMM": "Consumer Discretionary",
    "VOLTAS": "Consumer Discretionary",
    "WAAREEENER": "Industrials",
    "WIPRO": "I.T",
    "YESBANK": "Bank",
    "ZYDUSLIFE": "Healthcare",
}


def get_sector(symbol: str) -> str:
    """Look up the sector for a stock symbol from the F&O watchlist mapping.
    Any symbol not in the list (new listings, non-F&O stocks, test data)
    falls back to 'Unclassified' rather than breaking the page."""
    return SECTOR_MAP.get((symbol or "").strip().upper(), "Unclassified")


# The full, static universe of sectors this app knows about - independent of
# which sectors happen to have an alert today. Used to show every sector in
# the sidebar (with today's % change) rather than only sectors that alerted.
ALL_SECTOR_NAMES = sorted(set(SECTOR_MAP.values()))


def ist_stamp(utc_iso: str | None) -> str:
    """A stored UTC timestamp as an IST wall-clock string, 'YYYY-MM-DD HH:MM:SS'.
    The database keeps every timestamp as naive UTC (datetime.utcnow()), which is
    right for storage and sorting but reads as 5h30m 'early' next to the
    dashboard, the volume badge and the broker, all of which show IST. Trade
    tables now display this instead of the raw value. '' if missing/unparseable."""
    if not utc_iso:
        return ""
    try:
        return (datetime.fromisoformat(utc_iso) + IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S")
    except (ValueError, TypeError):
        return ""


def attach_ist_times(trades: list[dict]) -> None:
    """Adds IST display twins of a trade row's timestamps (the originals are
    left untouched for sorting/grouping/storage): entry_time_ist,
    last_checked_ist, exit_time_ist, live_exit_time_ist."""
    for t in trades:
        t["entry_time_ist"] = ist_stamp(t.get("entry_time"))
        t["last_checked_ist"] = ist_stamp(t.get("last_checked_time"))
        t["exit_time_ist"] = ist_stamp(t.get("exit_time"))
        t["live_exit_time_ist"] = ist_stamp(t.get("live_exit_time"))


def ist_date_str(created_at_iso: str) -> str:
    """Convert a stored UTC timestamp to its IST calendar date (YYYY-MM-DD),
    so 'today' matches the Indian trading day rather than the UTC day."""
    try:
        dt = datetime.fromisoformat(created_at_iso)
    except (ValueError, TypeError):
        return ""
    return (dt + IST_OFFSET).strftime("%Y-%m-%d")


# Every column the dashboard uses - deliberately NOT raw_payload. That column
# holds the full Chartink webhook body, is never read after being saved, and
# was being re-downloaded from Neon for up to 2,000 rows on every poll: the
# main reason the 5 GB/month network-transfer allowance ran out.
ALERT_COLS = "id, batch_id, symbol, trigger_price, scan_name, scan_url, alert_name, triggered_at, created_at"

_ALERTS_CACHE_TTL = 4.0
_alerts_api_cache: dict = {}   # selected_date -> (fetched_at, merged_alerts)


def _alerts_for_ist_date(date_str: str) -> list[dict]:
    """Only the alerts of ONE IST calendar day, filtered in SQL (created_at is
    stored as UTC isoformat, so the IST day maps to a UTC range)."""
    try:
        day = datetime.strptime(date_str, "%Y-%m-%d")
    except (ValueError, TypeError):
        return []
    start = (day - IST_OFFSET).isoformat()
    end = (day + timedelta(days=1) - IST_OFFSET).isoformat()
    with get_db() as conn:
        rows = conn.execute(
            f"SELECT {ALERT_COLS} FROM alerts WHERE created_at >= ? AND created_at < ? "
            "ORDER BY id DESC LIMIT 3000",
            (start, end),
        ).fetchall()
    return [dict(r) for r in rows]


def categorize(alert: dict) -> str:
    """Group an alert into Sell / Buy / Others based on the scan name (and
    alert name as a fallback) Chartink assigned to it."""
    text = f"{alert.get('scan_name', '')} {alert.get('alert_name', '')}".lower()
    if "sell" in text:
        return "Sell"
    if "buy" in text:
        return "Buy"
    return "Others"


CATEGORY_ORDER = ["Sell", "Buy", "Others"]


def merge_duplicate_symbols(items: list[dict]) -> list[dict]:
    """Merge alerts for the same stock (within one category) into a single
    card. When two different scans both flag the same stock - e.g.
    'Rajaram369-Buy' and the RSI-combined scan - that's one stronger signal,
    not two separate things to show, so it becomes one card listing both
    scan names instead of a duplicate card per scan."""
    groups: dict[str, list[dict]] = {}
    for a in items:
        groups.setdefault(a.get("symbol", ""), []).append(a)

    merged = []
    for symbol, group in groups.items():
        seen_scans = set()
        scan_names = []
        alert_name = ""
        for a in group:
            sn = a.get("scan_name", "")
            if sn not in seen_scans:
                seen_scans.add(sn)
                scan_names.append(sn)
            if not alert_name and a.get("alert_name"):
                alert_name = a["alert_name"]

        newest = group[0]  # group[0] is newest since input is newest-first
        combined = dict(newest)
        combined["alert_name"] = alert_name
        combined["scan_names"] = scan_names
        combined["confirmed_count"] = len(scan_names)
        merged.append(combined)
    return merged


def group_by_category(alerts: list[dict]) -> list[tuple[str, list[dict]]]:
    """Split alerts into Sell / Buy / Others sections, in that fixed order,
    merging duplicate stocks within each section, skipping any section that
    has no alerts."""
    buckets = {name: [] for name in CATEGORY_ORDER}
    for alert in alerts:
        buckets[categorize(alert)].append(alert)
    result = []
    for name in CATEGORY_ORDER:
        if buckets[name]:
            result.append((name, merge_duplicate_symbols(buckets[name])))
    return result


_db_pool = None
_db_pool_lock = threading.Lock()


def _get_pool():
    """Lazily creates ONE small connection pool for the whole process,
    shared by every Flask request thread and every background thread
    (exit-check loop, volume refresh, prev-close loader, etc). Replaces
    the old pattern of opening a brand-new psycopg2.connect() - a full
    fresh TLS handshake to Neon - on every single call, which at the
    exit-check loop's 5s cadence alone was ~17,000 fresh connections/day.
    This is the fix for the Neon free-tier data-transfer cap being hit."""
    global _db_pool
    if _db_pool is None:
        with _db_pool_lock:
            if _db_pool is None:
                if not DATABASE_URL:
                    raise RuntimeError(
                        "DATABASE_URL environment variable is not set - add your Neon "
                        "connection string in Render's Environment settings."
                    )
                _db_pool = psycopg2.pool.ThreadedConnectionPool(1, 10, dsn=DATABASE_URL)
    return _db_pool


class PGConnWrapper:
    """Makes a pooled psycopg2 connection usable the same way the rest of
    this file already uses sqlite3 connections: conn.execute(sql, params)
    returns a cursor with .fetchall()/.fetchone(), and rows support
    row["column"] access via RealDictCursor. This lets every existing
    query in this file work completely unchanged.

    Unlike the old version, __exit__ returns the connection to the pool
    (putconn) instead of closing it - the connection itself stays open
    and gets reused by the next caller. If a query fails with a
    connection-level error (e.g. Neon closed an idle connection
    server-side), the broken connection is discarded from the pool
    (close=True) instead of being handed back, so the next get_db() call
    transparently gets a fresh, healthy one."""

    def __init__(self, conn, pool):
        self._conn = conn
        self._pool = pool
        self._broken = False

    def execute(self, query, params=None):
        pg_query = query.replace("?", "%s")  # sqlite-style -> psycopg2-style
        try:
            cur = self._conn.cursor(cursor_factory=psycopg2.extras.RealDictCursor)
            cur.execute(pg_query, params or ())
            return cur
        except psycopg2.OperationalError:
            self._broken = True
            raise

    def commit(self):
        self._conn.commit()

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        try:
            if exc_type is None and not self._broken:
                self._conn.commit()
            else:
                try:
                    self._conn.rollback()
                except Exception:
                    self._broken = True
        finally:
            if self._broken:
                self._pool.putconn(self._conn, close=True)
            else:
                self._pool.putconn(self._conn)
        return False


def get_db():
    """Pulls a connection from the shared pool (_get_pool()) instead of
    opening a fresh one - this was the missing link: _get_pool() and the
    pool-aware PGConnWrapper already existed, but this function was never
    updated to actually use them, so every call still paid for a brand
    new TLS handshake to Neon regardless."""
    pool = _get_pool()
    conn = pool.getconn()
    return PGConnWrapper(conn, pool)


def init_db():
    with get_db() as conn:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS alerts (
                id SERIAL PRIMARY KEY,
                batch_id TEXT,
                symbol TEXT,
                trigger_price TEXT,
                scan_name TEXT,
                scan_url TEXT,
                alert_name TEXT,
                triggered_at TEXT,
                raw_payload TEXT,
                created_at TEXT NOT NULL
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS settings (
                key TEXT PRIMARY KEY,
                value TEXT
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS volume_alert_log (
                id SERIAL PRIMARY KEY,
                alert_time TEXT, ist_date TEXT, symbol TEXT, category TEXT,
                decision TEXT, vol_label TEXT, vol_ratio DOUBLE PRECISION, vol_asof TEXT,
                spot_price DOUBLE PRECISION, option_key TEXT, option_label TEXT,
                p0 DOUBLE PRECISION, p15 DOUBLE PRECISION, p30 DOUBLE PRECISION,
                p60 DOUBLE PRECISION, p_eod DOUBLE PRECISION,
                opt_candles_30 INTEGER, final INTEGER DEFAULT 0,
                traded_min_30 INTEGER, vol30 DOUBLE PRECISION,
                pk60 DOUBLE PRECISION, pk60_min INTEGER, dd60 DOUBLE PRECISION, dd_pre60 DOUBLE PRECISION,
                pk_day DOUBLE PRECISION, pk_day_min INTEGER,
                opt_path TEXT, vol_path TEXT, rsi_simple_min INTEGER, rsi_mom_min INTEGER
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS alert_decisions (
                id SERIAL PRIMARY KEY,
                created_at TEXT, ist_date TEXT, symbol TEXT, category TEXT,
                decision TEXT, reason TEXT, price DOUBLE PRECISION
            )
            """
        )
        conn.execute("CREATE INDEX IF NOT EXISTS idx_alert_decisions_date ON alert_decisions (ist_date)")
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS exit_replay (
                trade_id INTEGER PRIMARY KEY,
                trade_date TEXT, computed_at TEXT, status TEXT, note TEXT, results TEXT
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS gate_bt_trades (
                trade_id INTEGER PRIMARY KEY,
                trade_date TEXT, status TEXT, note TEXT, path TEXT
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS rsi_shadow (
                trade_id INTEGER PRIMARY KEY,
                trade_date TEXT, symbol TEXT, direction TEXT,
                quantity INTEGER, entry_price DOUBLE PRECISION,
                manual_exit_time TEXT, manual_exit_price DOUBLE PRECISION, manual_pnl DOUBLE PRECISION,
                rsi_fired INTEGER, rsi_fire_time TEXT, rsi_fire_value DOUBLE PRECISION,
                rsi_price DOUBLE PRECISION, rsi_pnl DOUBLE PRECISION, rsi_basis TEXT,
                diff_pnl DOUBLE PRECISION,
                option_minutes_traded INTEGER, minutes_held INTEGER,
                note TEXT, final INTEGER DEFAULT 0, computed_at TEXT
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS paper_trades (
                id SERIAL PRIMARY KEY,
                symbol TEXT,
                direction TEXT,
                entry_price DOUBLE PRECISION,
                entry_time TEXT,
                status TEXT DEFAULT 'OPEN',
                exit_price DOUBLE PRECISION,
                exit_time TEXT,
                pnl DOUBLE PRECISION,
                exit_reason TEXT,
                last_checked_price DOUBLE PRECISION,
                last_checked_time TEXT,
                last_error TEXT,
                quantity INTEGER DEFAULT 0,
                pnl_pct DOUBLE PRECISION,
                live_status TEXT DEFAULT 'NONE',
                live_entry_order_id TEXT,
                live_exit_order_id TEXT,
                live_error TEXT,
                live_quantity INTEGER,
                live_instrument_key TEXT,
                live_option_label TEXT,
                paper_instrument_key TEXT,
                paper_option_label TEXT,
                strategy TEXT DEFAULT 'EMA',
                entry_reason TEXT,
                original_quantity INTEGER,
                target1_hit_time TEXT,
                target1_exit_price DOUBLE PRECISION,
                target1_qty INTEGER,
                target1_pnl DOUBLE PRECISION,
                trail_high_pct DOUBLE PRECISION,
                live_trail_high_pct DOUBLE PRECISION,
                live_exit_reason TEXT,
                live_exit_price DOUBLE PRECISION,
                live_entry_price DOUBLE PRECISION,
                live_exit_time TEXT,
                live_sl_order_id TEXT,
                live_sl_trigger_price DOUBLE PRECISION,
                atr_trail_peak_price DOUBLE PRECISION,
                alert_name TEXT,
                scan_name TEXT,
                live_gtt_order_id TEXT,
                live_gtt_trailing_gap DOUBLE PRECISION,
                spot_entry_price DOUBLE PRECISION,
                spot_atr_trail_peak_price DOUBLE PRECISION,
                paper_strike DOUBLE PRECISION,
                entry_rsi DOUBLE PRECISION,
                exit_rsi DOUBLE PRECISION,
                live_entry_rsi DOUBLE PRECISION,
                live_exit_rsi DOUBLE PRECISION,
                mae_pct DOUBLE PRECISION,
                live_mae_pct DOUBLE PRECISION,
                planned_risk_pct DOUBLE PRECISION,
                live_planned_risk_pct DOUBLE PRECISION,
                entry_volume_label TEXT,
                entry_volume_ratio DOUBLE PRECISION,
                exit_volume_label TEXT,
                exit_volume_ratio DOUBLE PRECISION,
                lab_state TEXT,
                shadow_tracked INTEGER,
                shadow_weak_price DOUBLE PRECISION,
                shadow_weak_time TEXT
            )
            """
        )
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS sector_prev_close (
                symbol TEXT PRIMARY KEY,
                close DOUBLE PRECISION,
                date TEXT
            )
            """
        )
        # One row per F&O stock per trading day: close vs previous close. Feeds the
        # "top movers study" (which alerts end up among the day's biggest gainers/losers).
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS fno_daily_change (
                date TEXT NOT NULL,
                symbol TEXT NOT NULL,
                pct DOUBLE PRECISION,
                close DOUBLE PRECISION,
                prev_close DOUBLE PRECISION,
                PRIMARY KEY (date, symbol)
            )
            """
        )
        for _col in ("buy_val", "sell_val", "buy_stocks", "sell_stocks"):
            conn.execute(f"ALTER TABLE sector_0925 ADD COLUMN IF NOT EXISTS {_col} DOUBLE PRECISION")
        # Pre-open context: ONE row per trading day (a small JSON summary, ~50 KB), the last 45 days kept.
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS preopen_context (
                date TEXT PRIMARY KEY,
                built_at TEXT,
                payload TEXT
            )
            """
        )
        # ~09:25 IST snapshot of every F&O stock future's open interest (cannot be backfilled, so it is logged daily).
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS oi_snapshot (
                date TEXT NOT NULL,
                symbol TEXT NOT NULL,
                oi DOUBLE PRECISION,
                prev_oi DOUBLE PRECISION,
                price_pct DOUBLE PRECISION,
                vwap_pct DOUBLE PRECISION,
                buy_qty DOUBLE PRECISION,
                sell_qty DOUBLE PRECISION,
                PRIMARY KEY (date, symbol)
            )
            """
        )
        # Each sector's % change at 09:25 IST (average over its F&O stocks: close of the 09:20-09:25
        # 5-min candle vs the previous close). Fixed once stored - it never changes later in the day.
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS sector_0925 (
                date TEXT NOT NULL,
                sector TEXT NOT NULL,
                pct DOUBLE PRECISION,
                n INTEGER,
                PRIMARY KEY (date, sector)
            )
            """
        )
        # Notes of previous-day inside-bar BREAKS, written the first time the app sees one (see _ib_log_note).
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS ib_break_log (
                date TEXT NOT NULL,
                symbol TEXT NOT NULL,
                category TEXT NOT NULL,
                ib_date TEXT,
                level DOUBLE PRECISION,
                first_seen TEXT,
                price_seen DOUBLE PRECISION,
                vol_x_seen DOUBLE PRECISION,
                vol_ok_seen INTEGER,
                vol_ok_time TEXT,
                vol_ok_price DOUBLE PRECISION,
                vol_ok_x DOUBLE PRECISION,
                max_px DOUBLE PRECISION,
                min_px DOUBLE PRECISION,
                last_px DOUBLE PRECISION,
                last_time TEXT,
                PRIMARY KEY (date, symbol, category)
            )
            """
        )
        # Funds added to / removed from the PAPER account, kept apart from the
        # trades themselves so topping up never touches (or re-bases) the
        # trade history - see get_current_capital / attach_running_balance.
        # Append-only: a mistake is corrected with an offsetting entry.
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS paper_capital_adjustments (
                id SERIAL PRIMARY KEY,
                amount DOUBLE PRECISION NOT NULL,
                note TEXT,
                created_at TEXT NOT NULL
            )
            """
        )
        # ADD COLUMN IF NOT EXISTS so existing Render/Neon databases (created
        # before live trading existed) pick up the new columns without
        # needing a manual migration.
        for stmt in (
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_status TEXT DEFAULT 'NONE'",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_entry_order_id TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_exit_order_id TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_error TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_quantity INTEGER",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_instrument_key TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_option_label TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS paper_instrument_key TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS paper_option_label TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS strategy TEXT DEFAULT 'EMA'",
            "ALTER TABLE rsi_shadow ADD COLUMN IF NOT EXISTS strategy TEXT",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS traded_min_30 INTEGER",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS vol30 DOUBLE PRECISION",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS pk60 DOUBLE PRECISION",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS pk60_min INTEGER",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS dd60 DOUBLE PRECISION",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS dd_pre60 DOUBLE PRECISION",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS pk_day DOUBLE PRECISION",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS pk_day_min INTEGER",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS opt_path TEXT",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS vol_path TEXT",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS rsi_simple_min INTEGER",
            "ALTER TABLE volume_alert_log ADD COLUMN IF NOT EXISTS rsi_mom_min INTEGER",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_reason TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS original_quantity INTEGER",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS target1_hit_time TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS target1_exit_price DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS target1_qty INTEGER",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS target1_pnl DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS trail_high_pct DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_trail_high_pct DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_exit_reason TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_exit_price DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_entry_price DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_exit_time TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_sl_order_id TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_sl_trigger_price DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS atr_trail_peak_price DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS alert_name TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS scan_name TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_gtt_order_id TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_gtt_trailing_gap DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS spot_entry_price DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS spot_atr_trail_peak_price DOUBLE PRECISION",
            # RSI Momentum Exit strategy (#10) + system-wide R:R/RSI logging.
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS paper_strike DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_rsi DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS exit_rsi DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_entry_rsi DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_exit_rsi DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS mae_pct DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_mae_pct DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_ref_spot DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_ref_premium DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_deadline DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_result TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_mode TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_note TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_dry INTEGER DEFAULT 0",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_worst_pct DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS gate_decision_spot DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS planned_risk_pct DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_planned_risk_pct DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_volume_label TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_volume_ratio DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_cvd_pct DOUBLE PRECISION",
            # First-candle (09:15) volume snapshot, logged on every trade at entry.
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_fc_ratio DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_fc_dir_share DOUBLE PRECISION",
            # Result of the Entry rule (recipe) at the moment this trade opened (JSON: verdict, OI% at 09:15 and at entry, text).
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS entry_rule TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS exit_volume_label TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS exit_volume_ratio DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS lab_state TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS shadow_tracked INTEGER",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS shadow_weak_price DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS shadow_weak_time TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS camarilla_t1 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS camarilla_t2 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS camarilla_t3 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS camarilla_t4 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS camarilla_ratchet_stage INTEGER DEFAULT 0",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS camarilla_stop_premium DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS camarilla_captured_json TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_camarilla_ratchet_stage INTEGER DEFAULT 0",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_camarilla_stop_premium DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_camarilla_captured_json TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t1 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t2 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t3 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t4 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t5 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t6 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t7 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_t8 DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_stage INTEGER DEFAULT 0",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_fib_stage INTEGER DEFAULT 0",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS fib_stage_at TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS live_fib_stage_at TEXT",
            # Low Volume trades: the stop (on the STOCK) = low of the low-volume candle for a Buy / its high for a Sell
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS lv_stop DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS lv_level DOUBLE PRECISION",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS lv_candle_time TEXT",
            "ALTER TABLE paper_trades ADD COLUMN IF NOT EXISTS lv_target DOUBLE PRECISION",
        ):
            conn.execute(stmt)
        conn.commit()


DEFAULT_CAPITAL = 100000.0


def get_capital() -> float:
    value = get_setting("paper_trade_capital", str(DEFAULT_CAPITAL))
    try:
        return float(value)
    except (ValueError, TypeError):
        return DEFAULT_CAPITAL


def get_capital_adjustments() -> list[dict]:
    """Every top-up / withdrawal on the paper account, oldest first. Each is
    {id, amount (negative = withdrawal), note, created_at (UTC ISO)}."""
    with get_db() as conn:
        rows = conn.execute(
            "SELECT id, amount, note, created_at FROM paper_capital_adjustments "
            "ORDER BY created_at ASC, id ASC"
        ).fetchall()
    return [dict(r) for r in rows]


def get_adjustments_total() -> float:
    with get_db() as conn:
        row = conn.execute(
            "SELECT COALESCE(SUM(amount), 0) AS total FROM paper_capital_adjustments"
        ).fetchone()
    return float(row["total"] or 0)


def get_paper_closed_summary() -> dict:
    """Closed-trade count, wins and total P&L over ALL closed paper trades.
    The Paper page only LISTS the latest 200 (to keep the page light), but its
    headline cards used to be computed from that same 200-row list - so
    'Closed trades' sat at 200 forever and Win rate / Total P&L silently
    became 'last 200 trades only' while Current Capital counted everything."""
    with get_db() as conn:
        row = conn.execute(
            "SELECT COUNT(*) AS n, "
            "COALESCE(SUM(CASE WHEN pnl > 0 THEN 1 ELSE 0 END), 0) AS wins, "
            "COALESCE(SUM(pnl), 0) AS total FROM paper_trades WHERE status = 'CLOSED'"
        ).fetchone()
    n, wins, total = int(row["n"] or 0), int(row["wins"] or 0), float(row["total"] or 0)
    return {
        "total_closed": n, "wins": wins, "total_pnl": round(total, 2),
        "win_rate": round(wins / n * 100, 1) if n else 0,
    }


def get_live_broker_stop_enabled() -> bool:
    """Whether a live position gets the real -2% Stop-Loss Limit order at the broker when it fills (and when a late fill
    price is recovered). ON by default - the app never removes that safety net unless this is switched OFF in Settings.
    OFF = no stop order is placed at all; the position is then closed only by the chosen strategy's own software exits,
    the volume exit if enabled, the trailing exit after +2%, or the end-of-day auto-exit."""
    return get_setting("live_broker_stop_enabled", "true") != "false"


def get_live_trading_enabled() -> bool:
    """Master safety switch for placing real orders on Upstox. Defaults to
    OFF - live orders only fire once this is explicitly turned on via
    /api/paper-trading/live-toggle, so the app can never start placing real
    trades just because the code was deployed."""
    return get_setting("live_trading_enabled", "false") == "true"


def get_exit_strategy() -> str:
    """Which exit strategy new trades use. Defaults to TRAIL_FROM_2 (hard
    -2% stop-loss, full quantity trails from +2% in 0.2% steps) since
    'EMA' was retired from selection - it let losses run too deep waiting
    for a pattern reversal to confirm, instead of a hard stop."""
    return get_setting("exit_strategy", "TRAIL_FROM_2")


def get_sector_filter_enabled() -> bool:
    """Off by default - when on, an alert only opens a trade if its sector
    is currently among the top/bottom N performing sectors (Buy needs a
    top-performing sector, Sell needs a bottom-performing one)."""
    return get_setting("sector_filter_enabled", "false") == "true"


def get_buy_alerts_enabled() -> bool:
    """On by default - when off, Buy alerts still show up on the dashboard
    (the raw alert feed is untouched) but never open a paper or live
    trade. Lets the user favor one side based on market sentiment without
    losing visibility into what's firing."""
    return get_setting("buy_alerts_enabled", "true") == "true"


def get_sell_alerts_enabled() -> bool:
    """Same as get_buy_alerts_enabled() but for Sell alerts."""
    return get_setting("sell_alerts_enabled", "true") == "true"


def get_poc_filter_enabled() -> bool:
    """Off by default - when on, an alert only opens a trade if the
    option's own price has closed on the correct side of its Volume
    Profile POC (above for a Call/Buy alert, below for a Put/Sell alert),
    computed over today's session so far."""
    return get_setting("poc_filter_enabled", "false") == "true"


def get_sector_filter_top_n() -> int:
    try:
        return int(get_setting("sector_filter_top_n", "5"))
    except (TypeError, ValueError):
        return 5


def get_live_entry_mode() -> str:
    """'SL' (default) - direct BUY entry, then a separate SL (Stop-Loss
    Limit) order for protection, already confirmed exchange-compliant
    for options.
    'GTT' - the entry itself AND a trailing stop-loss are combined into
    one GTT order, letting Upstox's own engine trail the stop server-
    side instead of this app's polling loop. Structurally different
    from SL mode (GTT requires the ENTRY leg to BE the actual order
    placement, so the two modes are mutually exclusive per trade) -
    defaults to SL since it's the longer-proven path in this app."""
    return get_setting("live_entry_mode", "SL")


def get_supertrend_length() -> int:
    """SuperTrend ATR length (strategy #14). Default 10."""
    try:
        return min(100, max(2, int(get_setting("supertrend_length", "10"))))
    except (TypeError, ValueError):
        return 10


def get_supertrend_factor() -> float:
    """SuperTrend ATR factor/multiplier (strategy #14). Default 1.3."""
    try:
        return min(10.0, max(0.1, float(get_setting("supertrend_factor", "1.3"))))
    except (TypeError, ValueError):
        return 1.3


def get_live_funds_use_pct() -> float:
    """Share of your available Upstox funds that live lot sizing may use
    (editable in Settings next to the live trading toggle). Default 95 -
    the unused 5% is a buffer so a market fill slightly above the quoted
    premium doesn't get the order rejected for insufficient funds."""
    try:
        v = float(get_setting("live_funds_use_pct", "95"))
    except (TypeError, ValueError):
        return 95.0
    return min(100.0, max(1.0, v))


def get_gtt_trailing_gap_mode() -> str:
    """'percent' (default) or 'points'. The GTT API itself only accepts
    an absolute trailing_gap in price points - 'percent' mode computes
    that absolute value fresh off the actual entry fill price before
    each GTT placement, so the effective gap scales with the option's
    own premium instead of being a flat rupee amount that means very
    different things on a Rs 5 option vs a Rs 200 one."""
    return get_setting("gtt_trailing_gap_mode", "percent")


def get_gtt_trailing_gap_value() -> float:
    """The trailing gap itself - interpreted as points or percent
    depending on get_gtt_trailing_gap_mode(). Defaults to 2 (i.e. 2% by
    default, matching this app's usual -2% risk sizing elsewhere)."""
    try:
        return max(0.01, float(get_setting("gtt_trailing_gap_value", "2")))
    except (TypeError, ValueError):
        return 2.0


def get_entry_time_filter() -> str | None:
    """Earliest clock time (IST, 'HH:MM') new trades are allowed to open,
    e.g. '09:45' - alerts before this are simply skipped, same as if the
    sector filter or a single-position lock rejected them. Empty/unset
    means no filter (any time is fine). Stored as plain 'HH:MM' text so
    it sorts/compares as a string against the current IST time cleanly."""
    value = (get_setting("entry_time_filter", "") or "").strip()
    return value or None


def is_after_entry_time_filter() -> bool:
    """True if either no entry-time filter is set, or the current IST
    clock time is at/after the configured cutoff."""
    cutoff = get_entry_time_filter()
    if not cutoff:
        return True
    now_hhmm = (datetime.utcnow() + IST_OFFSET).strftime("%H:%M")
    return now_hhmm >= cutoff


# NSE equity derivatives (stock + index options/futures) trade until 15:40
# since 3 Aug 2026, but F&O STOCKS stop continuous trading at 15:15 (closing
# auction after that) - so the underlying's candles freeze at 15:15 while
# the option keeps trading. RSI/EMA-based exits can't see anything new after
# 15:15, and RTT places live orders as carry-forward (product "D") that the
# broker does not square off. These two settings are the end-of-day safety:
DERIVATIVES_CLOSE_HHMM = "15:40"


def _ist_hhmm() -> str:
    return (datetime.utcnow() + IST_OFFSET).strftime("%H:%M")


def get_entry_cutoff_time() -> str | None:
    """'Stop new entries from HH:MM' (IST) - alerts at/after this clock time
    are skipped, same as the earliest-entry filter skips early ones. Unset
    means no latest-entry limit."""
    value = (get_setting("entry_cutoff_time", "") or "").strip()
    return value or None


def get_auto_exit_time() -> str | None:
    """'Auto-exit open trades at HH:MM' (IST) - any trade still open when
    this time arrives is closed, paper at the option's price and live with a
    real market SELL (resting SL/GTT cancelled first). Unset means off."""
    value = (get_setting("auto_exit_time", "") or "").strip()
    return value or None


def new_entry_blocked_by_clock() -> str | None:
    """Reason string if the clock says no NEW trade may open right now, else
    None. Blocks from the entry cutoff, and also from the auto-exit time on -
    a trade opened after that would just be force-closed on the next pass,
    paying slippage and charges for nothing."""
    now_hhmm = _ist_hhmm()
    cutoff = get_entry_cutoff_time()
    if cutoff and now_hhmm >= cutoff:
        return f"past the latest-entry time {cutoff}"
    auto_exit = get_auto_exit_time()
    if auto_exit and now_hhmm >= auto_exit:
        return f"past the auto-exit time {auto_exit}"
    return None


def is_auto_exit_due() -> bool:
    """True while the auto-exit time has arrived AND the derivatives market
    is still open (weekdays, before 15:40) - outside that window a market
    SELL would just be rejected. (Exchange holidays aren't modelled; on one,
    a stray attempt would simply fail and be recorded as an error.)"""
    auto_exit = get_auto_exit_time()
    if not auto_exit:
        return False
    now_ist = datetime.utcnow() + IST_OFFSET
    if now_ist.weekday() >= 5:
        return False
    return auto_exit <= now_ist.strftime("%H:%M") < DERIVATIVES_CLOSE_HHMM


def get_atr_period() -> int:
    """Lookback period (in 5-min candles) for the ATR_TRAIL exit
    strategy's Average True Range calculation. Defaults to 10."""
    try:
        return max(2, int(get_setting("atr_period", "10")))
    except (TypeError, ValueError):
        return 10


def get_atr_multiplier() -> float:
    """Multiplier applied to ATR for the ATR_TRAIL exit strategy's
    Chandelier-style trailing stop: stop = highest price since entry -
    (ATR * multiplier). Defaults to 2.0."""
    try:
        return max(0.1, float(get_setting("atr_multiplier", "2")))
    except (TypeError, ValueError):
        return 2.0


def get_atr_period_c() -> int:
    """Separate ATR period specifically for Test-C (JOAT_TEST_C) - kept
    distinct from the shared get_atr_period() used by ATR_TRAIL/Test-B so
    that C's results are tagged under its own strategy name even if the
    shared ATR settings get changed later for a different test batch.
    Defaults to 14 (vs. 8 for the shared setting), matching the 'wider
    initial protection' comparison this variant is for."""
    try:
        return max(2, int(get_setting("atr_period_c", "14")))
    except (TypeError, ValueError):
        return 14


def get_atr_multiplier_c() -> float:
    """Multiplier for Test-C's ATR - see get_atr_period_c(). Defaults to 2.0."""
    try:
        return max(0.1, float(get_setting("atr_multiplier_c", "2")))
    except (TypeError, ValueError):
        return 2.0


# ---------------------------------------------------------------------------
# RSI Momentum Exit (#10) settings - every number here is user-editable from
# Settings (see /api/paper-trading/rsi-settings) specifically so different
# RSI/EMA/threshold combinations can be A/B tested against each other, same
# spirit as the ATR period/multiplier above. All apply to the UNDERLYING's
# own 5-min candles, not the option premium - see check_rsi_momentum_exit().
def get_rsi_period() -> int:
    """RSI lookback period (in 5-min candles). Defaults to 14 (standard)."""
    try:
        return max(2, int(get_setting("rsi_period", "14")))
    except (TypeError, ValueError):
        return 14


def get_rsi_ema_period() -> int:
    """EMA period used for the 'structure confirmation' leg (Close vs
    EMA of Close, on the underlying). Defaults to 9."""
    try:
        return max(2, int(get_setting("rsi_ema_period", "9")))
    except (TypeError, ValueError):
        return 9


def get_rsi_call_threshold() -> float:
    """CALL side: momentum warning triggers once RSI drops below this.
    ('Strong momentum' is simply RSI at/above this same line.) Defaults
    to 70."""
    try:
        return float(get_setting("rsi_call_threshold", "70"))
    except (TypeError, ValueError):
        return 70.0


def get_rsi_put_strong_threshold() -> float:
    """PUT side: RSI at/below this counts as 'strong momentum' - purely
    informational (shown in stop_info), not itself an exit trigger.
    Defaults to 35."""
    try:
        return float(get_setting("rsi_put_strong_threshold", "35"))
    except (TypeError, ValueError):
        return 35.0


def get_rsi_put_warning_threshold() -> float:
    """PUT side: momentum warning triggers once RSI rises above this.
    Deliberately a different number from the strong threshold (35) per
    the original method - there's an intentional 35-40 neutral band that
    counts as neither. Defaults to 40 (lowered from 45 after live use
    showed 45 confirming too late on the SELL side)."""
    try:
        return float(get_setting("rsi_put_warning_threshold", "40"))
    except (TypeError, ValueError):
        return 45.0


def get_rsi_confirm_candles() -> int:
    """How many consecutive 5-min candles must hold the warning condition
    before it counts as 'momentum confirmation'. Defaults to 2, per the
    original method. Checked statelessly against the last N candles each
    pass (same style as check_exit's 2-candle rule), not via a persisted
    streak counter - so a missed poll or restart never desyncs it."""
    try:
        return max(1, int(get_setting("rsi_confirm_candles", "2")))
    except (TypeError, ValueError):
        return 2


def get_rsi_deep_itm_moneyness_pct() -> float:
    """How far spot must sit beyond the option's strike (as a % of
    strike) before that option counts as 'Deep ITM' for enhancement #2's
    widened threshold. Defaults to 3.0%."""
    try:
        return max(0.0, float(get_setting("rsi_deep_itm_moneyness_pct", "3.0")))
    except (TypeError, ValueError):
        return 3.0


def get_rsi_deep_itm_call_threshold() -> float:
    """Widened CALL threshold used instead of get_rsi_call_threshold()
    once the option is Deep ITM (needs a bigger RSI drop before exiting,
    since a Deep ITM premium moves less per point of underlying than an
    ATM/OTM one - see the doc's enhancement #2). Defaults to 60."""
    try:
        return float(get_setting("rsi_deep_itm_call_threshold", "60"))
    except (TypeError, ValueError):
        return 60.0


def get_rsi_deep_itm_put_warning_threshold() -> float:
    """Widened PUT warning threshold for Deep ITM - symmetric extension
    of the CALL side's 70->60 widening (45->55), applied in the opposite
    direction since PUT momentum fades as RSI rises, not falls. Not
    stated explicitly in the original doc (only the CALL side was), so
    this default is inferred by symmetry - tune freely. Defaults to 55."""
    try:
        return float(get_setting("rsi_deep_itm_put_warning_threshold", "55"))
    except (TypeError, ValueError):
        return 55.0


def get_rsi_midday_start() -> str:
    """Start of the mid-day session (IST, 'HH:MM') where enhancement #3's
    tighter exit trigger applies. Defaults to 11:30."""
    return get_setting("rsi_midday_start", "11:30") or "11:30"


def get_rsi_midday_end() -> str:
    """End of the mid-day session (IST, 'HH:MM'). Defaults to 13:30."""
    return get_setting("rsi_midday_end", "13:30") or "13:30"


def get_rsi_midday_confirm_candles() -> int:
    """Consecutive-candle requirement used INSTEAD of
    get_rsi_confirm_candles() during the mid-day session - lower means a
    faster (tighter) exit trigger when theta decay is highest relative
    to price movement. Defaults to 1 (exit on the first warning candle,
    no second candle needed, still gated by the structure/EMA check)."""
    try:
        return max(1, int(get_setting("rsi_midday_confirm_candles", "1")))
    except (TypeError, ValueError):
        return 1


# Spot-based thresholds shared by the JOAT-inspired strategies (#9, Test-B,
# Test-C) - NOT the same numbers as the option-premium-based -2%/+2%/+4%
# used elsewhere in this file. A % move in the underlying is a much bigger
# deal than the same % move in a leveraged option premium, so reusing the
# old numbers here would make the floor far too loose and the targets far
# too rare to ever fire. These were set deliberately smaller to match how
# far a stock/index actually tends to move intraday.
SPOT_FLOOR_PCT = -0.3
SPOT_BOOK_PCT = 0.5
SPOT_TARGET_PCT = 1.0


def get_spot_pct_change(direction: str, spot_entry_price: float | None, spot_last_price: float | None) -> float | None:
    """% move of the UNDERLYING since entry, sign-flipped so a positive
    number always means the trade is currently favorable regardless of
    Call vs Put direction - a Buy alert (long Call) profits when spot
    rises, a Sell alert (long Put) profits when spot falls. Returns None
    if either price is missing (not yet available)."""
    if not spot_entry_price or spot_last_price is None:
        return None
    raw = (spot_last_price - spot_entry_price) / spot_entry_price * 100
    return raw if direction == "Buy" else -raw


def sector_qualifies(symbol: str, category: str, access_token: str | None) -> bool:
    """True if this alert's sector currently ranks strongly enough to take
    the trade: a Buy alert needs its sector in the top N by % change, a
    Sell alert needs its sector in the bottom N (most negative). Returns
    False (skip the alert) if sector performance data isn't available yet
    or ranks aren't computable - never opens a trade blind when the filter
    is on but the data isn't ready."""
    mode = get_sector_filter_mode()
    if mode in ("flow", "both") and not _flow_qualifies(symbol, category):
        return False
    if mode == "flow":
        return True
    if not access_token:
        return False
    perf = get_sector_performance_cached(access_token)
    if not perf:
        return False
    sector = get_sector(symbol)
    ranked = sorted(perf.items(), key=lambda kv: kv[1]["pct_change"], reverse=True)
    top_n = get_sector_filter_top_n()
    top_sectors = {name for name, _ in ranked[:top_n]}
    bottom_sectors = {name for name, _ in ranked[-top_n:]}
    if category == "Buy":
        return sector in top_sectors
    else:
        return sector in bottom_sectors


def get_setting(key: str, default: str | None = None) -> str | None:
    with get_db() as conn:
        row = conn.execute("SELECT value FROM settings WHERE key = ?", (key,)).fetchone()
    return row["value"] if row else default


def set_setting(key: str, value: str) -> None:
    with get_db() as conn:
        conn.execute(
            "INSERT INTO settings (key, value) VALUES (?, ?) "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
            (key, value),
        )
        conn.commit()


def save_alert_batch(data: dict):
    """Chartink sends one alert per scan trigger, but it can list several
    stocks at once as comma-separated strings. Split them into one row per
    stock so each shows as its own card."""
    stocks = [s.strip() for s in str(data.get("stocks", "")).split(",") if s.strip()]
    prices = [p.strip() for p in str(data.get("trigger_prices", "")).split(",") if p.strip()]

    if not stocks:
        # Fall back gracefully for a hand-sent test payload that only has
        # a single "symbol" field instead of Chartink's real format.
        stocks = [data.get("symbol", "UNKNOWN")]
        prices = [str(data.get("price", ""))]

    batch_id = str(uuid.uuid4())
    created_at = datetime.utcnow().isoformat()
    raw_payload = json.dumps(data, ensure_ascii=False)

    with get_db() as conn:
        for i, symbol in enumerate(stocks):
            price = prices[i] if i < len(prices) else ""
            conn.execute(
                """
                INSERT INTO alerts
                    (batch_id, symbol, trigger_price, scan_name, scan_url,
                     alert_name, triggered_at, raw_payload, created_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    batch_id,
                    symbol,
                    price,
                    data.get("scan_name", ""),
                    data.get("scan_url", ""),
                    data.get("alert_name", ""),
                    data.get("triggered_at", ""),
                    raw_payload,
                    created_at,
                ),
            )
        conn.commit()
    _alerts_api_cache.clear()


# ---------------------------------------------------------------------------
# Paper trading
# ---------------------------------------------------------------------------

def get_current_capital() -> float:
    """The account balance available for the next trade: the starting
    capital plus every closed trade's P&L so far, compounding - this is
    what actually answers 'how would 1 lakh grow over the month'. Funds
    added later through the capital-adjustments ledger count too - they are
    NOT P&L, so they never appear in Total P&L, win rate or Stats."""
    base = get_capital() + get_adjustments_total()
    with get_db() as conn:
        row = conn.execute(
            "SELECT COALESCE(SUM(pnl), 0) AS total FROM paper_trades WHERE status = 'CLOSED'"
        ).fetchone()
    return base + (row["total"] or 0)


def _mark_live_failed(trade_id: int, error: str, live_quantity: int | None = None) -> None:
    with get_db() as conn:
        conn.execute(
            "UPDATE paper_trades SET live_status = 'FAILED', live_error = ?, "
            "live_quantity = COALESCE(?, live_quantity) WHERE id = ?",
            (error, live_quantity, trade_id),
        )
        conn.commit()


def create_paper_trades_for_batch(data: dict) -> None:
    """Single-position paper trading: only one trade is ever open at a
    time, using the full current account balance. A new alert only starts
    a trade if nothing is currently open - it does NOT stack multiple
    simultaneous positions. This simulates actually growing one pool of
    capital sequentially, trade after trade, rather than evaluating every
    signal independently."""
    category = categorize(data)
    if category not in ("Buy", "Sell"):
        return

    # Per-side kill switch - lets the user favor Buy-only or Sell-only
    # based on market sentiment. The alert itself still shows on the
    # dashboard (saved separately in the webhook handler) - only trade
    # creation is skipped here.
    if category == "Buy" and not get_buy_alerts_enabled():
        _record_batch_skip(data, category, "Buy alerts are switched off in Settings")
        return
    if category == "Sell" and not get_sell_alerts_enabled():
        _record_batch_skip(data, category, "Sell alerts are switched off in Settings")
        return

    # Entry-time filter - lets the user skip the noisier opening minutes
    # entirely and only let the system open trades from a chosen clock
    # time onward (e.g. 09:45). Off by default (no filter).
    if not is_after_entry_time_filter():
        _record_batch_skip(data, category, "Before the entry-time filter in Settings")
        return

    # Latest-entry / auto-exit clock guard (both off unless set in
    # Settings): no new trades once the cutoff passes, nor once the
    # auto-exit time has - see new_entry_blocked_by_clock.
    if new_entry_blocked_by_clock():
        _record_batch_skip(data, category, "Past the latest-entry / auto-exit time")
        return

    with get_db() as conn:
        already_open = conn.execute(
            "SELECT id FROM paper_trades WHERE status = 'OPEN' OR live_status IN ('OPEN', 'PENDING', 'ENTERING') LIMIT 1"
        ).fetchone()
    if already_open:
        _record_batch_skip(data, category, "A trade is already open")
        return  # a trade is already running - wait for it to exit first

    stocks = [s.strip() for s in str(data.get("stocks", "")).split(",") if s.strip()]
    prices = [p.strip() for p in str(data.get("trigger_prices", "")).split(",") if p.strip()]
    if not stocks:
        stocks = [data.get("symbol", "UNKNOWN")]
        prices = [str(data.get("price", ""))]

    # Only the first valid stock in this alert becomes the trade - capital
    # is fully committed to one position at a time, not split further.
    symbol = None
    price_val = None
    for i, s in enumerate(stocks):
        p = prices[i] if i < len(prices) else ""
        try:
            candidate = float(p)
        except (ValueError, TypeError):
            continue
        if candidate > 0:
            symbol, price_val = s, candidate
            break
    if symbol is None:
        _record_batch_skip(data, category, "No usable trigger price in the alert")
        return

    for _other, _other_price in _batch_symbols(data):
        if _other != symbol:
            _record_alert_decision(_other, category, "SKIPPED",
                                   "Not tried: only the first valid stock of an alert is traded", _other_price)

    if get_volume_entry_enabled():
        # Volume-rule entry: judge this alert on its own thread (webhook
        # returns immediately) - only a Strong reading opens a trade.
        threading.Thread(
            target=_volume_gated_entry,
            args=(symbol, category, price_val, data.get("alert_name", ""), data.get("scan_name", "")),
            daemon=True,
        ).start()
        return

    _open_trade_if_free(symbol, category, price_val, alert_name=data.get("alert_name", ""), scan_name=data.get("scan_name", ""))


# ---------------------------------------------------------------------------
# Entry rule (recipe): one optional, user-built gate that every new trade - paper AND live - must pass, because
# both are opened through open_trade_for_symbol. Everything is OFF by default. Only readings that are known at
# entry time are used (the two end-of-day conditions of the recipe tester - whole-day volume and the sector's
# full-day move - cannot exist at entry, so they are not part of it).
# ---------------------------------------------------------------------------
def _daypace(slots: dict, candles: list, upto: str):
    """Day volume so far vs the usual by the same clock time, using only candles that STARTED before `upto` (HH:MM):
    the day's volume in those 5-minute slots divided by the sum of the same slots' average volume over previous
    sessions. One definition shared by the Entry rule, the recipe tester and the Top movers autopsy.
    None when a needed slot has no history. A slot with no candle counts as zero volume (thin stocks)."""
    keys, h, m = [], 9, 15
    while f"{h:02d}:{m:02d}" < upto:
        keys.append(f"{h:02d}:{m:02d}")
        m += 5
        if m >= 60:
            h, m = h + 1, m - 60
    if not keys:
        return None
    by = {c[0][11:16]: float(c[5] or 0) for c in candles}
    usual = today = 0.0
    for k in keys:
        sl = slots.get(k)
        if not sl or sl["vol"] <= 0:
            return None
        usual += sl["vol"]
        today += by.get(k, 0.0)
    return round(today / usual, 2) if usual > 0 else None


_entry_dv_cache: dict = {}


def _entry_daypace(sym: str, token: str, upto: str):
    """(ratio, error) at entry time for the snapshot `upto` ('09:30' or '10:30'). The value is fixed once its last
    candle has closed, so it is cached for the day."""
    now_ist = datetime.utcnow() + IST_OFFSET
    today = now_ist.strftime("%Y-%m-%d")
    ck = (sym, today, upto)
    if ck in _entry_dv_cache:
        return _entry_dv_cache[ck], None
    need = datetime.strptime(upto, "%H:%M") + timedelta(minutes=2)
    if now_ist.hour * 60 + now_ist.minute < need.hour * 60 + need.minute:
        return None, f"day volume at {upto} is known after {need.strftime('%H:%M')}"
    key = get_instrument_key(sym)
    if not key:
        return None, "no instrument key"
    try:
        slots = _get_volume_history(key, token) or {}
        raw = _vol_fetch_candles(f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(key, safe='|')}/minutes/5", token)
    except Exception as e:
        return None, f"day volume call failed ({type(e).__name__})"
    ratio = _daypace(slots, [c for c in raw if c[0][:10] == today], upto)
    if ratio is None:
        return None, f"day volume at {upto} not available (no volume history)"
    if len(_entry_dv_cache) > 800:
        _entry_dv_cache.clear()
    _entry_dv_cache[ck] = ratio
    return ratio, None


_entry_dva_cache: dict = {}


def _entry_day_vs_avg(sym: str, token: str, now_ist: datetime | None = None):
    """(ratio, error) = the volume the stock has traded TODAY so far (completed 5-minute candles) divided by its average
    WHOLE-DAY volume over the last ~10 sessions - the dashboard's 'Today / avg day' figure (day_volume.x_daily).
    Unlike the 09:30 / 10:30 day-volume conditions this is not a fixed snapshot: it keeps growing through the day, so it
    is read live at entry (cached for 60 s per stock to spare the Upstox quota)."""
    now_ist = now_ist or (datetime.utcnow() + IST_OFFSET)
    today = now_ist.strftime("%Y-%m-%d")
    ck = (sym, today)
    hit = _entry_dva_cache.get(ck)
    if hit and time.time() - hit[0] < 60:
        return hit[1], None
    key = get_instrument_key(sym)
    if not key:
        return None, "no instrument key"
    try:
        slots = _get_volume_history(key, token) or {}
        raw = _vol_fetch_candles(f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(key, safe='|')}/minutes/5", token)
    except Exception as e:
        return None, f"day volume call failed ({type(e).__name__})"
    avg_full = sum(sb["vol"] for sb in slots.values())
    if avg_full <= 0:
        return None, "average daily volume not available (no volume history)"
    now_min = now_ist.hour * 60 + now_ist.minute
    done = [c for c in raw if c[0][:10] == today and int(c[0][11:13]) * 60 + int(c[0][14:16]) + 5 <= now_min]
    if not done:
        return None, "no completed 5-minute candle today yet"
    ratio = round(sum(float(c[5] or 0) for c in done) / avg_full, 2)
    if len(_entry_dva_cache) > 800:
        _entry_dva_cache.clear()
    _entry_dva_cache[ck] = (time.time(), ratio)
    return ratio, None


ENTRY_RULE_DEFAULT = {
    "enabled": False,
    "alerts": [],                                     # alert names, any of; empty = any alert
    "ratio": {"on": False, "min": 3.0},               # 9:15 volume ratio >= x
    "share": {"on": False, "min": 70.0},              # 9:15 buying (Buy) / selling (Sell) share >= x %
    "pressure": {"on": False, "min": 3.0},            # 9:15 direction pressure >= x times
    "sector25": {"on": False, "min": 0.5},            # sector % at 09:25 moving WITH the alert >= x %
    "oi": {"on": False, "min": 0.0},                  # latest OI% > OI% at 09:15 by at least x points
    "dv0930": {"on": False, "min": 1.5},              # day volume at 09:30 vs usual >= x times
    "dv1030": {"on": False, "min": 1.5},              # day volume at 10:30 vs usual >= x times
    "dvavg": {"on": False, "min": 1.0},               # day volume SO FAR vs the average whole-day volume >= x times
    "opt_volume": {"on": False, "min": 50.0},         # the option to be bought has traded >= x lots today
    "opt_active": {"on": False, "min": 5.0},          # ... and traded in >= x of the last 10 minutes
    "if_missing": "skip",                             # "skip" or "allow" when a reading is not available yet
}
_ENTRY_RULE_LIMITS = {"ratio": (0.0, 100.0), "share": (0.0, 100.0), "pressure": (0.0, 100.0),
                      "sector25": (0.0, 20.0), "oi": (0.0, 20.0), "opt_volume": (0.0, 100000.0), "opt_active": (0.0, 10.0),
                      "dv0930": (0.0, 50.0), "dv1030": (0.0, 50.0), "dvavg": (0.0, 50.0)}
_entry_rule_log: list = []


def get_entry_rule() -> dict:
    cfg = json.loads(json.dumps(ENTRY_RULE_DEFAULT))
    try:
        raw = get_setting("entry_rule", "")
        saved = json.loads(raw) if raw else {}
    except Exception:
        saved = {}
    if isinstance(saved, dict):
        cfg["enabled"] = bool(saved.get("enabled", False))
        if isinstance(saved.get("alerts"), list):
            cfg["alerts"] = [str(a) for a in saved["alerts"]][:50]
        for k, (lo, hi) in _ENTRY_RULE_LIMITS.items():
            v = saved.get(k)
            if isinstance(v, dict):
                cfg[k]["on"] = bool(v.get("on", False))
                try:
                    cfg[k]["min"] = min(max(float(v.get("min", cfg[k]["min"])), lo), hi)
                except (TypeError, ValueError):
                    pass
        if saved.get("if_missing") in ("skip", "allow"):
            cfg["if_missing"] = saved["if_missing"]
    return cfg


def _entry_log(symbol: str, category: str, outcome: str, detail: str) -> None:
    _entry_rule_log.append({"at": (datetime.utcnow() + IST_OFFSET).strftime("%H:%M:%S"), "symbol": symbol,
                            "category": category, "outcome": outcome, "detail": detail})
    del _entry_rule_log[:-40]


def _entry_oi_readings(sym: str, token: str):
    """(oi_pct_at_0915, oi_pct_now, error). OI change % vs the previous day's close, from the nearest stock future.
    Uses what the dashboard job already holds in memory and fetches only what is missing (up to 3 Upstox calls)."""
    now_ist = datetime.utcnow() + IST_OFFSET
    today = now_ist.strftime("%Y-%m-%d")
    if now_ist.hour * 60 + now_ist.minute < 9 * 60 + 20:
        return None, None, "the 09:15 candle has not closed yet"
    key = _fut_key(sym, today)
    if not key:
        return None, None, "no stock future found"
    if _oi_prev["date"] != today:
        _oi_prev["date"], _oi_prev["map"] = today, {}
    if _oi_open["date"] != today:
        _oi_open["date"], _oi_open["map"] = today, {}
    q = urllib.parse.quote(key, safe="|")

    def candles(url: str) -> list:
        req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": BROWSER_USER_AGENT,
                                                   "Authorization": f"Bearer {_mkt_token(token)}"})
        with urllib.request.urlopen(req, timeout=8) as resp:
            return ((json.loads(resp.read().decode()).get("data") or {}).get("candles")) or []
    try:
        if sym not in _oi_prev["map"]:
            frm = (datetime.strptime(today, "%Y-%m-%d") - timedelta(days=10)).strftime("%Y-%m-%d")
            prev = [c for c in sorted(candles(f"https://api.upstox.com/v3/historical-candle/{q}/days/1/{today}/{frm}"),
                                      key=lambda c: c[0]) if c[0][:10] < today and len(c) >= 7]
            if prev:
                _oi_prev["map"][sym] = float(prev[-1][6] or 0)
        if sym not in _oi_open["map"]:
            for c in sorted(candles(f"https://api.upstox.com/v3/historical-candle/intraday/{q}/minutes/5"), key=lambda c: c[0]):
                if c[0][11:16] == "09:15" and len(c) >= 7 and c[6]:
                    _oi_open["map"][sym] = float(c[6])
                    break
        quote = _oi_quotes([sym], token, today).get(sym) or {}
    except Exception as e:
        return None, None, f"OI data call failed ({type(e).__name__})"
    prev_oi, open_oi, now_oi = _oi_prev["map"].get(sym), _oi_open["map"].get(sym), quote.get("oi")
    if not prev_oi or not open_oi or now_oi is None:
        return None, None, "OI reading not available yet"
    return (open_oi - prev_oi) / prev_oi * 100.0, (float(now_oi) - prev_oi) / prev_oi * 100.0, None


def _entry_option_liquidity(symbol: str, category: str, price_val, token: str):
    """(lots traded today, minutes with trades in the last 10, option label, error) for the option this alert would
    buy (the same ATM contract the trade will use). Illiquid far-month contracts often show 0 / 0."""
    option = get_atm_option(symbol, "CE" if category == "Buy" else "PE", float(price_val)) if price_val else None
    if not option:
        return None, None, None, "no option contract found"
    try:
        rows = _fetch_1min_raw(option["instrument_key"], token)
    except Exception as e:
        return None, None, None, f"option candle call failed ({type(e).__name__})"
    now_ist = datetime.utcnow() + IST_OFFSET
    today = now_ist.strftime("%Y-%m-%d")
    lot = float(option.get("lot_size") or 1)
    day_rows = [r for r in rows if _to_naive_ist(r[0]).strftime("%Y-%m-%d") == today]
    lots = sum(float(r[5] or 0) for r in day_rows) / lot
    cutoff = now_ist - timedelta(minutes=10)
    active = len({_to_naive_ist(r[0]).replace(second=0, microsecond=0) for r in day_rows
                  if float(r[5] or 0) > 0 and _to_naive_ist(r[0]) >= cutoff})
    return lots, active, option.get("label") or option.get("trading_symbol") or "", None


def entry_rule_decision(symbol: str, category: str, alert_name: str, scan_name: str, token: str | None,
                        price_val=None) -> tuple[bool, str, dict | None]:
    """(allowed, reason, detail). detail is saved on the trade (None when the rule is off). Evaluates every ON condition; a failed condition blocks the trade, a reading that is not
    available yet follows the 'if a reading is missing' choice (default: skip)."""
    cfg = get_entry_rule()
    if not cfg["enabled"]:
        return True, "", None
    sym = (symbol or "").strip().upper()
    if category not in ("Buy", "Sell"):
        return True, "", None
    passed, failed, missing = [], [], []
    oi_pair = None
    word = "buying" if category == "Buy" else "selling"
    names = {n.lower() for n in cfg["alerts"]}
    if names and not ({(alert_name or "").lower(), (scan_name or "").lower()} & names):
        failed.append(f"alert '{alert_name or scan_name or 'unknown'}' is not one of the selected alerts")
    fc_needed = any(cfg[k]["on"] for k in ("ratio", "share", "pressure"))
    info = None
    if fc_needed:
        try:
            info = get_first_candle_info(sym, token)
        except Exception:
            info = None
        if not info or info.get("status") != "ok":
            why = (info or {}).get("status", "unavailable")
            for k, lab in (("ratio", "9:15 volume ratio"), ("share", f"9:15 {word} share"), ("pressure", "direction pressure")):
                if cfg[k]["on"]:
                    missing.append(f"{lab} not available ({why})")
            info = None
    if info:
        if cfg["ratio"]["on"]:
            v = info.get("ratio")
            (passed if v is not None and v >= cfg["ratio"]["min"] else failed).append(
                f"9:15 volume {v}x " + ("meets" if v is not None and v >= cfg["ratio"]["min"] else "is below") + f" {cfg['ratio']['min']:g}x")
        if cfg["share"]["on"]:
            v = info.get("buy_share") if category == "Buy" else info.get("sell_share")
            ok = v is not None and v >= cfg["share"]["min"]
            (passed if ok else failed).append(f"9:15 {word} share {v}% " + ("meets" if ok else "is below") + f" {cfg['share']['min']:g}%")
        if cfg["pressure"]["on"]:
            v = info.get("buy_ratio") if category == "Buy" else info.get("sell_ratio")
            ok = v is not None and v >= cfg["pressure"]["min"]
            (passed if ok else failed).append(f"direction pressure {v}x " + ("meets" if ok else "is below") + f" {cfg['pressure']['min']:g}x")
    if cfg["sector25"]["on"]:
        try:
            today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
            sec = SECTOR_MAP.get(sym)
            val = _sector_0925_load(today).get(sec) if sec else None
        except Exception:
            val, sec = None, None
        if val is None:
            missing.append("sector % at 09:25 not available" + ("" if sec else " (stock has no sector)"))
        else:
            signed = val if category == "Buy" else -val
            ok = signed >= cfg["sector25"]["min"]
            (passed if ok else failed).append(f"sector {sec} {val:+.2f}% at 09:25 " + ("is with" if ok else "is not far enough with") +
                                              f" the {category} alert (needs {cfg['sector25']['min']:g}%)")
    if cfg["oi"]["on"]:
        o_open, o_now, err = _entry_oi_readings(sym, token) if token else (None, None, "no Upstox token")
        if err:
            missing.append(err)
        else:
            oi_pair = (round(o_open, 2), round(o_now, 2))
            ok = o_now - o_open > cfg["oi"]["min"] if cfg["oi"]["min"] > 0 else o_now > o_open
            need = f" by at least {cfg['oi']['min']:g} pts" if cfg["oi"]["min"] > 0 else ""
            (passed if ok else failed).append(f"OI {o_open:+.2f}% at 09:15 -> {o_now:+.2f}% now " + ("is rising" if ok else "is not rising") + need)
    for k, hhmm in (("dv0930", "09:30"), ("dv1030", "10:30")):
        if cfg[k]["on"]:
            v, err = _entry_daypace(sym, token, hhmm) if token else (None, "no Upstox token")
            if err:
                missing.append(err)
            else:
                ok = v >= cfg[k]["min"]
                (passed if ok else failed).append(f"day volume at {hhmm} {v}x " + ("meets" if ok else "is below") + f" {cfg[k]['min']:g}x")
    if cfg["dvavg"]["on"]:
        v, err = _entry_day_vs_avg(sym, token) if token else (None, "no Upstox token")
        if err:
            missing.append(err)
        else:
            ok = v >= cfg["dvavg"]["min"]
            (passed if ok else failed).append(f"day volume so far {v}x the average daily volume " + ("meets" if ok else "is below") + f" {cfg['dvavg']['min']:g}x")
    liq_pair = None
    if cfg["opt_volume"]["on"] or cfg["opt_active"]["on"]:
        lots, active, _lbl, err = (_entry_option_liquidity(sym, category, price_val, token) if token
                                   else (None, None, None, "no Upstox token"))
        if err:
            missing.append(err)
        else:
            liq_pair = (round(lots, 1), active)
            if cfg["opt_volume"]["on"]:
                ok = lots >= cfg["opt_volume"]["min"]
                (passed if ok else failed).append(f"option traded {lots:.0f} lots today " + ("meets" if ok else "is below") + f" {cfg['opt_volume']['min']:g}")
            if cfg["opt_active"]["on"]:
                ok = active >= cfg["opt_active"]["min"]
                (passed if ok else failed).append(f"option traded in {active} of the last 10 minutes " + ("meets" if ok else "is below") + f" {cfg['opt_active']['min']:g}")
    if failed:
        reason = "Entry rule: " + "; ".join(failed)
        _entry_log(sym, category, "SKIPPED", reason)
        return False, reason, None
    stamp = (datetime.utcnow() + IST_OFFSET).strftime("%H:%M:%S")
    if missing:
        if cfg["if_missing"] == "allow":
            _entry_log(sym, category, "ALLOWED", "reading missing, allowed by setting: " + "; ".join(missing))
            return True, "", {"v": "ALLOWED", "t": stamp, "oi": oi_pair, "liq": liq_pair, "text": "; ".join(passed), "missing": "; ".join(missing)}
        reason = "Entry rule: waiting for data - " + "; ".join(missing)
        _entry_log(sym, category, "SKIPPED", reason)
        return False, reason, None
    _entry_log(sym, category, "PASSED", "; ".join(passed) or "no condition switched on")
    return True, "", {"v": "PASSED", "t": stamp, "oi": oi_pair, "liq": liq_pair, "text": "; ".join(passed)}


def _save_entry_rule_on_trade(trade_id: int, detail: dict) -> None:
    """Stores the entry-rule verdict (and the OI% readings it used) on the trade row. Own thread, best-effort,
    after the order has gone out, so it can never delay an entry."""
    try:
        with get_db() as conn:
            conn.execute("UPDATE paper_trades SET entry_rule = ? WHERE id = ?",
                         (json.dumps(detail, separators=(",", ":")), trade_id))
            conn.commit()
    except Exception as e:
        print(f"[entry-rule] could not save on trade {trade_id}: {type(e).__name__}", flush=True)


@app.route("/api/entry-rule", methods=["GET", "POST"])
def api_entry_rule():
    """GET: rule + known alert names + recent decisions. POST: saves the rule (validated and clamped)."""
    try:
        if request.method == "POST":
            d = request.get_json(silent=True) or {}
            cfg = get_entry_rule()
            if "enabled" in d:
                cfg["enabled"] = bool(d["enabled"])
            if isinstance(d.get("alerts"), list):
                cfg["alerts"] = [str(a)[:120] for a in d["alerts"]][:50]
            for k in _ENTRY_RULE_LIMITS:
                if isinstance(d.get(k), dict):
                    cfg[k]["on"] = bool(d[k].get("on", cfg[k]["on"]))
                    try:
                        lo, hi = _ENTRY_RULE_LIMITS[k]
                        cfg[k]["min"] = min(max(float(d[k].get("min", cfg[k]["min"])), lo), hi)
                    except (TypeError, ValueError):
                        pass
            if d.get("if_missing") in ("skip", "allow"):
                cfg["if_missing"] = d["if_missing"]
            set_setting("entry_rule", json.dumps(cfg, separators=(",", ":")))
        cfg = get_entry_rule()
        cutoff = (datetime.utcnow() + IST_OFFSET - timedelta(days=45)).strftime("%Y-%m-%d")
        with get_db() as conn:
            rows = conn.execute("SELECT DISTINCT alert_name FROM alerts WHERE created_at >= ? AND alert_name IS NOT NULL "
                                "AND alert_name <> '' ORDER BY alert_name", (cutoff,)).fetchall()
        names = sorted({r["alert_name"] for r in rows} | set(cfg["alerts"]))
    except (psycopg2.Error, RuntimeError):
        return jsonify({"status": "error", "message": "database unavailable"}), 503
    return jsonify({"status": "ok", "rule": cfg, "alert_names": names, "live_trading": get_live_trading_enabled(),
                    "log": list(reversed(_entry_rule_log))})


# ---------------------------------------------------------------------------
# Live Confirmation Gate
# ---------------------------------------------------------------------------
# The paper trade opens instantly as always. With the gate ON, the LIVE order
# is parked (live_status = 'PENDING') and only released if the UNDERLYING
# stock moves in the trade's direction (Buy/CE: up, Sell/PE: down) by the
# chosen % within the chosen window. Adverse move, no move by the deadline, or
# an option premium that already ran too far => live is skipped (recorded as
# FAILED with a "Gate:" reason; gate_result = REJECTED/EXPIRED). Paper trade,
# paper exits and every strategy are untouched.

def get_live_gate_enabled() -> bool:
    return get_setting("live_gate_enabled", "0") == "1"


def _gate_float(key: str, default: float, lo: float, hi: float) -> float:
    try:
        v = float(get_setting(key, str(default)))
    except (TypeError, ValueError):
        return default
    return min(hi, max(lo, v))


def get_live_gate_move_pct() -> float:
    """Favourable spot move (%) needed to confirm. 0 = 'any move in direction'."""
    return _gate_float("live_gate_move_pct", 0.2, 0.0, 5.0)


def get_live_gate_window_min() -> float:
    return _gate_float("live_gate_window_min", 3.0, 0.5, 30.0)


def get_live_gate_mode() -> str:
    """Gate mode. '1' = Direct confirmation (adverse move => reject).
    '2' = Pullback-and-recover (adverse 'breathing' is tolerated; live enters
    only when price comes back and continues in the trade's direction)."""
    return "2" if get_setting("live_gate_mode", "1") == "2" else "1"


def get_live_gate_move2_pct() -> float:
    """Case 2's own 'continue in favour' move (%). Until it is saved once, it follows the Case 1 move."""
    raw = get_setting("live_gate_move2_pct", None)
    if raw in (None, ""):
        return get_live_gate_move_pct()
    return _gate_float("live_gate_move2_pct", 0.2, 0.0, 5.0)


def get_live_gate_pullback_pct() -> float:
    """Case 2: deepest adverse spot move (%) tolerated before the trade is
    treated as failed and live is skipped."""
    return _gate_float("live_gate_pullback_pct", 0.5, 0.1, 5.0)


def get_live_gate_window2_min() -> float:
    """Case 2: how long to wait for the dip-and-recover (longer than Case 1)."""
    return _gate_float("live_gate_window2_min", 10.0, 1.0, 60.0)


def get_live_gate_contract_case() -> str:
    """Contract choice - "1" (default): live buys the SAME strike paper bought (ATM at paper-entry spot).
    "2": live buys a FRESH ATM strike chosen from the spot at approval time."""
    return "2" if get_setting("live_gate_contract_case", "1") == "2" else "1"


def get_live_gate_max_chase_pct() -> float:
    """Skip live if the option premium has already risen this % above the paper
    entry premium by the time confirmation arrives. 0 = check off."""
    return _gate_float("live_gate_max_chase_pct", 5.0, 0.0, 100.0)


def _gate_defer_live_entry(trade_id: int, symbol: str, category: str, price_val: float,
                           spot_entry_price, premium, dry: bool = False) -> None:
    ref_spot = spot_entry_price if spot_entry_price else price_val
    mode = get_live_gate_mode()
    window = get_live_gate_window2_min() if mode == "2" else get_live_gate_window_min()
    deadline = time.time() + window * 60
    way = 'up' if category == 'Buy' else 'down'
    note = (f"Gate (Case 2): waiting for pullback to recover and continue {way}" if mode == "2"
            else f"Gate (Case 1): waiting for {way} confirmation")
    prem = premium if premium and premium > 0 else None
    with get_db() as conn:
        if dry:
            # live_status is left alone (NONE): a dry run must never touch live trading state.
            conn.execute(
                "UPDATE paper_trades SET gate_result = 'WATCHING', gate_dry = 1, gate_ref_spot = ?, gate_ref_premium = ?, "
                "gate_deadline = ?, gate_mode = ?, gate_worst_pct = 0, gate_note = ? WHERE id = ?",
                (ref_spot, prem, deadline, mode, "Dry run - " + note, trade_id))
        else:
            conn.execute(
                "UPDATE paper_trades SET live_status = 'PENDING', gate_ref_spot = ?, gate_ref_premium = ?, "
                "gate_deadline = ?, gate_mode = ?, gate_worst_pct = 0, gate_dry = 0, live_error = ?, gate_note = ? WHERE id = ?",
                (ref_spot, prem, deadline, mode, note, note, trade_id))
        conn.commit()


def _gate_finish(trade_id: int, result: str, reason: str, spot, dry: bool = False) -> None:
    with get_db() as conn:
        if dry:
            conn.execute(
                "UPDATE paper_trades SET gate_result = ?, gate_decision_spot = ?, gate_note = ? "
                "WHERE id = ? AND gate_result = 'WATCHING'",
                (result, spot, f"Dry run - gate {result.lower()}: {reason}", trade_id))
        else:
            conn.execute(
                "UPDATE paper_trades SET live_status = 'FAILED', live_error = ?, gate_result = ?, "
                "gate_decision_spot = ?, gate_note = ? WHERE id = ? AND live_status = 'PENDING'",
                (f"Gate {result.lower()}: {reason}", result, spot, f"Gate {result.lower()}: {reason}", trade_id))
        conn.commit()


def process_live_gate_pending() -> None:
    """Called every exit-check pass. Cheap no-op when nothing is PENDING.

    Case 1 (direct): favourable move >= buffer => approve; adverse move >= buffer => reject.
    Case 2 (pullback-and-recover): a dip against the trade is tolerated (price is
    'breathing') down to the pullback limit; approve once price comes back and
    continues in the trade's direction (favourable move >= buffer from the paper
    entry spot); reject only if the dip exceeds the pullback limit."""
    with get_db() as conn:
        pending = [dict(r) for r in conn.execute(
            "SELECT * FROM paper_trades WHERE live_status = 'PENDING' OR gate_result = 'WATCHING'").fetchall()]
    if not pending:
        return
    access_token = get_setting("upstox_access_token")
    move1 = get_live_gate_move_pct()
    move2 = get_live_gate_move2_pct()
    pullback = get_live_gate_pullback_pct()
    for t in pending:
        tid, symbol, category = t["id"], t["symbol"], t["direction"]
        mode = t.get("gate_mode") or "1"
        dry = bool(t.get("gate_dry"))
        move = move2 if mode == "2" else move1      # each case uses its own move setting
        try:
            if t.get("status") != "OPEN":
                _gate_finish(tid, "EXPIRED", "paper trade closed before confirmation", None, dry)
                continue
            ref = t.get("gate_ref_spot")
            spot = None
            if access_token and ref:
                key = get_instrument_key(symbol)
                spot = get_ltp_with_retry(key, access_token, retries=1) if key else None
            worst = t.get("gate_worst_pct") or 0.0
            if spot and ref:
                fav = (spot - ref) / ref * 100.0 * (1 if category == "Buy" else -1)
                confirm_at = move if move > 0 else 0.02
                if fav < worst:  # deepest dip so far (negative number), kept for the record
                    worst = fav
                    with get_db() as conn:
                        conn.execute("UPDATE paper_trades SET gate_worst_pct = ? WHERE id = ?", (worst, tid))
                        conn.commit()
                if mode == "2":
                    if fav <= -pullback:
                        _gate_finish(tid, "REJECTED",
                                     f"pullback went {fav:+.2f}% against the trade, beyond the {pullback:g}% limit "
                                     f"(paper entry {ref:g}) - trend failed", spot, dry)
                        continue
                else:
                    reject_at = move if move > 0 else 0.05
                    if fav <= -reject_at:
                        _gate_finish(tid, "REJECTED",
                                     f"spot moved against the trade ({fav:+.2f}% vs paper entry {ref:g})", spot, dry)
                        continue
                if fav >= confirm_at:
                    if dry:
                        _gate_dry_release(t, spot, fav, access_token)
                    else:
                        _gate_release(t, spot, fav, access_token)
                    continue
            if t.get("gate_deadline") and time.time() >= t["gate_deadline"]:
                win = get_live_gate_window2_min() if mode == "2" else get_live_gate_window_min()
                what = "no recovery and continuation" if mode == "2" else "no confirmation"
                _gate_finish(tid, "EXPIRED",
                             f"{what} {'up' if category == 'Buy' else 'down'} within the window "
                             f"(deepest dip {worst:+.2f}%)", spot, dry)
        except Exception as e:
            print(f"[live-gate] trade {tid} error: {e}")


def _gate_dry_release(t: dict, spot: float, fav: float, access_token: str) -> None:
    """Dry run: direction confirmed. Do everything _gate_release does EXCEPT place an order - look up
    the contract and premium live would pay now, apply the chase cap, and record the verdict."""
    tid, symbol, category = t["id"], t["symbol"], t["direction"]
    opt_type = "CE" if category == "Buy" else "PE"
    try:
        ref_spot = t.get("gate_ref_spot") or t.get("spot_entry_price") or spot
        case2 = get_live_gate_contract_case() == "2"
        option = get_atm_option(symbol, opt_type, spot if case2 else ref_spot)
        premium = get_ltp_with_retry(option["instrument_key"], access_token) if option else None
        ref_prem, max_chase = t.get("gate_ref_premium"), get_live_gate_max_chase_pct()
        detail = f"spot {spot:g} ({fav:+.2f}% from paper entry {ref_spot:g})"
        if premium and ref_prem:
            chase = (premium - ref_prem) / ref_prem * 100.0
            detail += f", {opt_type} premium {premium:g} vs paper {ref_prem:g} ({chase:+.1f}%)"
            if max_chase > 0 and not case2 and chase > max_chase:
                return _gate_finish(tid, "REJECTED", f"{detail} - premium up more than the {max_chase:g}% cap, would not chase", spot, True)
        elif premium:
            detail += f", {opt_type} premium {premium:g}"
        _gate_finish_approved_dry(tid, f"Dry run - gate approved: would have gone live - {detail}", spot)
    except Exception as e:
        _gate_finish_approved_dry(tid, f"Dry run - gate approved at spot {spot:g} ({fav:+.2f}%) (premium lookup failed: {e})", spot)


def _gate_finish_approved_dry(trade_id: int, note: str, spot) -> None:
    with get_db() as conn:
        conn.execute("UPDATE paper_trades SET gate_result = 'APPROVED', gate_decision_spot = ?, gate_note = ? "
                     "WHERE id = ? AND gate_result = 'WATCHING'", (spot, note, trade_id))
        conn.commit()


def _gate_release(t: dict, spot: float, fav: float, access_token: str) -> None:
    """Direction confirmed: revalidate, then hand over to the existing live entry."""
    tid, symbol, category = t["id"], t["symbol"], t["direction"]
    with get_db() as conn:  # atomic claim so a trade is never released twice
        claimed = conn.execute(
            "UPDATE paper_trades SET live_status = 'ENTERING', gate_result = 'APPROVED', "
            "gate_decision_spot = ? WHERE id = ? AND live_status = 'PENDING' RETURNING id",
            (spot, tid)).fetchone()
        conn.commit()
    if not claimed:
        return
    try:
        if not get_live_trading_enabled():
            return _mark_live_failed(tid, "Gate approved but live trading was switched off meanwhile")
        opt_type = "CE" if category == "Buy" else "PE"
        # Same contract paper bought: strike chosen from the ENTRY spot, not the moved one.
        if get_live_gate_contract_case() == "2":
            option = get_atm_option(symbol, opt_type, spot)  # Case 2: fresh ATM at approval spot
        else:
            option = get_atm_option(symbol, opt_type, t.get("gate_ref_spot") or t.get("spot_entry_price") or spot)  # Case 1
        if not option:
            return _mark_live_failed(tid, f"Gate approved but no {opt_type} option chain data found for {symbol}")
        premium = get_ltp_with_retry(option["instrument_key"], access_token)
        if not premium or premium <= 0:
            return _mark_live_failed(tid, f"Gate approved but could not fetch option premium for {symbol} {opt_type}")
        ref_prem, max_chase = t.get("gate_ref_premium"), get_live_gate_max_chase_pct()
        if ref_prem and max_chase > 0 and get_live_gate_contract_case() == "1":
            chase = (premium - ref_prem) / ref_prem * 100.0
            if chase > max_chase:
                _gate_finish_force(tid, f"premium already up {chase:.1f}% from paper entry "
                                        f"({ref_prem:g} -> {premium:g}), limit {max_chase:g}% - not chasing", spot)
                return
        with get_db() as conn:  # funds/lots/duplicate protections live inside _execute_live_entry
            conn.execute("UPDATE paper_trades SET live_error = NULL WHERE id = ?", (tid,))
            conn.commit()
        _execute_live_entry(tid, symbol, category, t.get("spot_entry_price") or spot,
                            t.get("strategy"), t.get("entry_rsi"), option, premium)
    except Exception as e:
        _mark_live_failed(tid, f"Gate approved but live entry errored: {e}")


def _gate_finish_force(trade_id: int, reason: str, spot) -> None:
    with get_db() as conn:
        conn.execute(
            "UPDATE paper_trades SET live_status = 'FAILED', live_error = ?, gate_result = 'REJECTED', "
            "gate_decision_spot = ?, gate_note = ? WHERE id = ?",
            (f"Gate rejected: {reason}", spot, f"Gate rejected: {reason}", trade_id))
        conn.commit()


def _execute_live_entry(trade_id: int, symbol: str, category: str, price_val: float,
                        entry_strategy, entry_rsi_val, option, premium) -> None:
    """The live-order half of a trade entry (option lookup, funds/lot sizing,
    entry order, broker-side SL/GTT). Unchanged logic - lifted out of
    open_trade_for_symbol() so the Live Confirmation Gate can run it LATER
    (once the paper trade has proven the direction) instead of instantly."""
    opt_type = "CE" if category == "Buy" else "PE"
    access_token = get_setting("upstox_access_token")
    if not access_token:
        _mark_live_failed(trade_id, "Live trading is on but no Upstox access token is saved")
    else:
        # Reuse the SAME option lookup + quote the paper trade just
        # used a few lines up, instead of calling get_atm_option/
        # get_ltp_with_retry a second time for the identical
        # contract. That redundant second call was a real, provable
        # source of paper-vs-live entry price drift (two quotes
        # fetched moments apart can simply differ) on top of the
        # real market-order fill slippage that's inherent to live
        # execution and can't be removed - see the paper-vs-live
        # entry price discussion. Only fall back to a fresh lookup
        # here if paper didn't already get a usable one (e.g. paper
        # fell back to equity because no option chain was found).
        live_option = option if (option and premium and premium > 0) else get_atm_option(symbol, opt_type, price_val)
        if not live_option:
            _mark_live_failed(trade_id, f"No {opt_type} option chain data found for {symbol} (nearest monthly expiry)")
        else:
            option = live_option
            live_premium = premium if (option and premium and premium > 0) else get_ltp_with_retry(option["instrument_key"], access_token)
            if not live_premium or live_premium <= 0:
                _mark_live_failed(trade_id, f"Could not fetch option premium for {symbol} {opt_type}")
            else:
                premium = live_premium
                available_funds = get_upstox_available_funds(access_token)
                if available_funds is None:
                    _mark_live_failed(trade_id, "Could not fetch available Upstox funds - live order skipped")
                else:
                    lot_size = option["lot_size"]
                    lots = int((available_funds * get_live_funds_use_pct() / 100.0) // (premium * lot_size))  # buffer: market fill can be above the quoted premium
                    label = f"{symbol} {option['strike']:g} {opt_type} exp {option['expiry']}"
                    if lots < 1:
                        _mark_live_failed(
                            trade_id,
                            f"Available funds (Rs {fmt_inr(available_funds, 2)}) not enough for 1 lot "
                            f"({lot_size} qty) of {label} at premium Rs {fmt_inr(premium)}",
                            live_quantity=0,
                        )
                    else:
                        live_quantity = lots * lot_size
                        label = f"{symbol} {option['strike']:g} {opt_type} exp {option['expiry']}"

                        if get_live_entry_mode() == "GTT" and get_live_broker_stop_enabled() and entry_strategy not in ("RSI_MOMENTUM", "CAMARILLA_LADDER", "FIRST5MIN_FIB", "SUPERTREND", "VOL_FADE_STOP", "VOL_FADE", "LV_STOP", "IB_STOP"):
                            # GTT mode: entry AND trailing stop-loss are
                            # ONE combined order - Upstox's engine
                            # places the entry when the ENTRY leg fires
                            # (IMMEDIATE = right away) and then trails
                            # the STOPLOSS leg itself via trailing_gap,
                            # entirely server-side. See
                            # get_live_entry_mode()'s docstring for why
                            # this can't just be "attach a stop to an
                            # existing position" - the entry itself has
                            # to be part of the same GTT.
                            gap_mode = get_gtt_trailing_gap_mode()
                            gap_value = get_gtt_trailing_gap_value()
                            raw_gap = premium * (gap_value / 100) if gap_mode == "percent" else gap_value
                            # Both the trigger AND the gap need to be
                            # tick-aligned - the gap defines the
                            # increments the trigger will move by as
                            # Upstox trails it, so a non-tick-aligned
                            # gap could just push the same rejection
                            # further down the line on the first trail
                            # update instead of at placement time.
                            trailing_gap = max(0.05, _round_to_tick(raw_gap))
                            stop_trigger = _round_to_tick(premium * 0.98)
                            entry_trigger = _round_to_tick(premium)

                            gtt_result = place_gtt_order(
                                option["instrument_key"], "BUY", live_quantity, "D",
                                rules=[
                                    {"strategy": "ENTRY", "trigger_type": "IMMEDIATE", "trigger_price": entry_trigger},
                                    {
                                        "strategy": "STOPLOSS", "trigger_type": "IMMEDIATE",
                                        "trigger_price": stop_trigger, "trailing_gap": trailing_gap,
                                    },
                                ],
                                access_token=access_token,
                            )

                            if not gtt_result["ok"]:
                                with get_db() as conn:
                                    conn.execute(
                                        """
                                        UPDATE paper_trades
                                        SET live_status = 'FAILED', live_error = ?, live_quantity = ?,
                                            live_option_label = ?
                                        WHERE id = ?
                                        """,
                                        (f"GTT entry+stop placement failed: {gtt_result['error']}", live_quantity, label, trade_id),
                                    )
                                    conn.commit()
                            else:
                                # The GTT's ENTRY leg fires asynchronously
                                # even with IMMEDIATE trigger - there's
                                # no synchronous fill confirmation the way
                                # a direct order gives one. Best-effort
                                # attempt to read a fill price back from
                                # the GTT's own details; if the response
                                # shape doesn't expose one cleanly (this
                                # hasn't been verified against a real
                                # filled GTT leg yet), fall back to the
                                # reference premium and flag it clearly
                                # rather than silently guess at a wrong
                                # field name.
                                gtt_details = get_gtt_order_details(gtt_result["gtt_order_id"], access_token)
                                live_entry_price = premium
                                gtt_note = (
                                    "GTT entry+trailing-stop placed - fill price not yet independently "
                                    "confirmed from GTT order details (using reference premium until verified); "
                                    "check this trade's actual fill in your Upstox order book."
                                )
                                try:
                                    if gtt_details:
                                        for leg in gtt_details.get("rules", []):
                                            if leg.get("strategy") == "ENTRY" and leg.get("average_price"):
                                                live_entry_price = leg["average_price"]
                                                gtt_note = None
                                except Exception:
                                    pass

                                with get_db() as conn:
                                    conn.execute(
                                        """
                                        UPDATE paper_trades
                                        SET live_status = 'OPEN', live_quantity = ?,
                                            live_instrument_key = ?, live_option_label = ?, live_entry_price = ?,
                                            live_gtt_order_id = ?, live_gtt_trailing_gap = ?, live_error = ?,
                                            live_entry_rsi = ?
                                        WHERE id = ?
                                        """,
                                        (live_quantity, option["instrument_key"], label, live_entry_price,
                                         gtt_result["gtt_order_id"], trailing_gap, gtt_note, entry_rsi_val, trade_id),
                                    )
                                    conn.commit()

                        else:
                            result = place_live_order_checked(
                                option["instrument_key"], "BUY", live_quantity, access_token,
                                tag=f"rtt-{trade_id}-B",
                            )
                            if result["ok"]:
                                # Fetch the REAL fill price - this is what
                                # live P&L must be based on, not the
                                # theoretical premium we used to size the
                                # order (see get_order_average_price).
                                live_entry_price = result.get("fill_price")  # None if still pending: loop retries it

                                # Immediately place a broker-side SL (Stop-
                                # Loss LIMIT) stop at -2% from the real fill
                                # price. This is what actually protects the
                                # position if this app, the server, or the
                                # network goes down - Upstox's own engine
                                # fires it, not our polling loop.
                                #
                                # Deliberately 'SL', not 'SL-M': NSE
                                # rejects Stop-Loss MARKET orders on index
                                # and stock options outright (has since
                                # Sept 2021, NSE circular NSE/FAOP/49677) -
                                # every SL-M attempt on an option contract
                                # fails at the exchange, every time. SL
                                # needs both a trigger price and a limit
                                # price; the limit sits a further 2% out so
                                # the order still fills like a market order
                                # under normal conditions, while capping
                                # the worst case if price truly gaps past
                                # it (SL-M's whole appeal - fire at any
                                # price - is also exactly the freak-trade
                                # risk the exchange banned it over).
                                #
                                # Best-effort: a failure here doesn't fail
                                # the trade (the position is already live
                                # and open), it's just recorded so it's
                                # visible that this position is running
                                # without a broker-side net and needs the
                                # app's own monitoring.
                                #
                                # EXCEPTION - RSI_MOMENTUM: skipped
                                # entirely, by explicit user choice, to
                                # match paper exactly (no fixed floor at
                                # all - see the doc this strategy came
                                # from). This position has NOTHING
                                # resting at the broker; the RSI/EMA
                                # check in run_paper_trade_check is the
                                # only thing that will ever close it. If
                                # this app/server/network goes down,
                                # there is no safety net until it's back
                                # up and this trade's next poll runs.
                                live_sl_order_id = None
                                live_sl_trigger_price = None
                                sl_note = None
                                if not get_live_broker_stop_enabled():
                                    sl_note = (
                                        "Live stop-loss switch is OFF (Settings): no broker-side stop placed, by choice. "
                                        "Only this app's exit rules close this position - no safety net if the app goes down."
                                    )
                                elif entry_strategy == "RSI_MOMENTUM":
                                    sl_note = (
                                        "RSI Momentum Exit: no broker-side stop placed by design (matches "
                                        "paper exactly, per your choice) - the RSI/EMA check is the only "
                                        "thing that closes this position. No safety net if this app goes down."
                                    )
                                elif entry_strategy == "SUPERTREND":
                                    sl_note = (
                                        "SuperTrend exit: no broker-side stop placed by design - the SuperTrend "
                                        "flip on a closed 5-min candle is the stop-loss. No safety net if this app goes down."
                                    )
                                elif entry_strategy in ("LV_STOP", "IB_STOP"):
                                    sl_note = (
                                        "Low Volume / inside-bar trade: no broker-side stop placed - the stop is the signal candle's "
                                        "(low-volume or inside-bar) low (Buy) / high (Sell) on the stock; this app sells at market when a 5-min candle CLOSES beyond it. "
                                        "No safety net if this app goes down."
                                    )
                                elif entry_strategy == "VOL_FADE":
                                    sl_note = (
                                        "Volume leaves Strong (no stop): no broker-side stop placed by design - only the volume "
                                        "exit (or end-of-day) closes this position. No safety net if this app goes down."
                                    )
                                elif entry_strategy == "CAMARILLA_LADDER":
                                    sl_note = (
                                        "Camarilla Ladder: no broker-side stop yet - pre-T1 phase runs on "
                                        "RSI Simple Exit's bare rule (RSI-only, no EMA). A real SL order gets "
                                        "placed automatically the moment spot first reaches T1, then moves up "
                                        "as further tiers are reached. No safety net until that first happens."
                                    )
                                elif entry_strategy == "FIRST5MIN_FIB":
                                    sl_note = (
                                        "1st 5 Min FIB levels strategy: no broker-side stop at all, for this "
                                        "trade's ENTIRE life - pre-T1 runs on RSI Simple Exit's bare rule; "
                                        "once T1 is reached, exit fires purely in software the instant T2 "
                                        "hits or price reverses back through T1. No safety net ever, by design."
                                    )
                                elif isinstance(entry_strategy, str) and entry_strategy.startswith("LAB:"):
                                    _lab = _lab_rule_by_id(entry_strategy)
                                    _lab_stop = _lab["spec"].get("stop") if _lab else None
                                    if live_entry_price and _lab_stop:
                                        live_sl_trigger_price = round(live_entry_price * (1 - _lab_stop / 100), 1)
                                        live_sl_limit_price = round(live_sl_trigger_price * 0.98, 1)
                                        sl_result = place_live_order(
                                            option["instrument_key"], "SELL", live_quantity, access_token,
                                            order_type="SL", trigger_price=live_sl_trigger_price, price=live_sl_limit_price,
                                        )
                                        if sl_result["ok"]:
                                            live_sl_order_id = sl_result["order_id"]
                                        else:
                                            sl_note = f"Entry filled but broker SL stop failed to place: {sl_result['error']}"
                                    else:
                                        sl_note = "Lab rule: no fill price yet - broker SL stop skipped, app-side monitoring only"
                                elif live_entry_price:
                                    live_sl_trigger_price = round(live_entry_price * 0.98, 1)
                                    live_sl_limit_price = round(live_entry_price * 0.96, 1)
                                    sl_result = place_live_order(
                                        option["instrument_key"], "SELL", live_quantity, access_token,
                                        order_type="SL", trigger_price=live_sl_trigger_price, price=live_sl_limit_price,
                                    )
                                    if sl_result["ok"]:
                                        live_sl_order_id = sl_result["order_id"]
                                    else:
                                        sl_note = f"Entry filled but broker SL stop failed to place: {sl_result['error']}"
                                else:
                                    sl_note = "Entry filled but no fill price yet - broker SL stop skipped, app-side monitoring only"

                                with get_db() as conn:
                                    conn.execute(
                                        """
                                        UPDATE paper_trades
                                        SET live_status = 'OPEN', live_entry_order_id = ?, live_quantity = ?,
                                            live_instrument_key = ?, live_option_label = ?, live_entry_price = ?,
                                            live_sl_order_id = ?, live_sl_trigger_price = ?, live_error = ?,
                                            live_entry_rsi = ?
                                        WHERE id = ?
                                        """,
                                        (result["order_id"], live_quantity, option["instrument_key"], label,
                                         live_entry_price, live_sl_order_id, live_sl_trigger_price, sl_note,
                                         entry_rsi_val, trade_id),
                                    )
                                    conn.commit()
                            else:
                                with get_db() as conn:
                                    conn.execute(
                                        """
                                        UPDATE paper_trades
                                        SET live_status = 'FAILED', live_error = ?, live_quantity = ?,
                                            live_option_label = ?
                                        WHERE id = ?
                                        """,
                                        (result["error"], live_quantity, label, trade_id),
                                    )
                                    conn.commit()


def open_trade_for_symbol(symbol: str, category: str, price_val: float, alert_name: str = "", scan_name: str = "",
                          lv_info: dict | None = None) -> tuple[bool, str | None]:
    """Opens exactly one paper trade (and, if live trading is on, a
    matching live order) for a single already-resolved symbol/category/
    price. This is the shared core used by both the normal webhook
    alert flow (create_paper_trades_for_batch) and the manual 'missed
    alert' Buy button on the dashboard (api_manual_enter_alert).
    Callers are responsible for their own already-open-trade / entry-
    time / buy-sell-enabled checks first - this function only applies
    the per-trade qualification checks (sector filter, POC filter).

    Returns (created, skip_reason): created is False when the sector or
    POC filter rejected this alert - no trade was opened, paper or live.
    The automatic webhook flow ignores this (a skip there just means the
    next alert gets a chance, exactly as intended), but the manual Enter
    button needs it: without it, that endpoint always reported
    "Trade opened" even when a filter silently skipped the trade,
    which is exactly what was happening - the button never lied about
    the Buy-vs-Sell classification, it lied about whether anything
    actually got created underneath it."""
    # Paper trading now simulates the actual ATM OPTION this alert would
    # buy live (Call for Buy, Put for Sell) - not the equity - so it's a
    # true preview of the live strategy: premium as entry price, quantity
    # in whole lots sized off the paper capital pool. Falls back to the
    # old equity-based simulation only if option data genuinely isn't
    # available (no token, no chain, no premium), so paper trading never
    # just silently does nothing.
    opt_type = "CE" if category == "Buy" else "PE"
    access_token = get_setting("upstox_access_token")

    # Optional sector-momentum filter: only take this alert if its sector
    # currently ranks strongly enough (Buy needs a top-N sector, Sell needs
    # a bottom-N one). Off by default; when on, a non-qualifying alert is
    # skipped entirely - no paper trade opens, next alert gets a chance.
    if get_sector_filter_enabled() and not sector_qualifies(symbol, category, access_token):
        return False, (f"Sector filter is on ({get_sector_filter_mode()}) and {symbol}'s sector doesn't currently qualify for a {category} entry")

    # Optional first-candle (09:15) volume gate + exit routing. Both are OFF
    # by default. The 09:15 reading is fetched only when one of them is on
    # (it is also cached for the day, so the per-trade log reuses it). An
    # unexpected error here never blocks a trade - it is logged and the
    # entry carries on exactly as it did before this feature existed.
    fc_info = None
    fc_cfg = None
    try:
        fc_cfg = fcv_settings()
        if fc_cfg["gate_enabled"] or fc_cfg["route_enabled"] or fc_cfg["auto_enabled"]:
            fc_info = get_first_candle_info(symbol, access_token)
        if fc_cfg["gate_enabled"]:
            _fc_ok, _fc_why = fcv_gate_decision(fc_info, category, fc_cfg)
            _fcv_log_decision(symbol, category, "ALLOWED" if _fc_ok else "SKIPPED", _fc_why)
            if not _fc_ok:
                return False, _fc_why
    except Exception as e:
        _fcv_log_decision(symbol, category, "error", f"{type(e).__name__}: {e}"[:140])

    # Entry rule (recipe) - Settings. OFF by default. Applies to paper and live alike: both open here. A rule the
    # user switched on is never skipped silently: if it cannot be evaluated, the 'if a reading is missing' choice
    # decides, and the reason is recorded.
    _er_detail = None
    try:
        _er_ok, _er_why, _er_detail = entry_rule_decision(symbol, category, alert_name, scan_name, access_token, price_val)
        if not _er_ok:
            return False, _er_why
    except Exception as e:
        _er_cfg = get_entry_rule()
        _entry_log(symbol, category, "ERROR", f"{type(e).__name__}: {e}"[:140])
        if _er_cfg["enabled"] and _er_cfg["if_missing"] == "skip":
            return False, f"Entry rule: could not be evaluated ({type(e).__name__}) - entry skipped"

    # Index page alert trades: the stop is the low (Buy) / high (Sell) of the 5-min inside bar just before the breakout
    # candle (Settings; ON by default). Worked out BEFORE the option price is read, so paper and live both enter after it.
    # Low Volume trades have their own stop and never come here. None = no inside bar found -> the normal exit strategy.
    ib_info = None
    if not (lv_info and lv_info.get("stop")) and scan_name != "Low Volume Scanner":
        try:
            ib_info = _ib_trade_info(symbol, category, access_token)
        except Exception as e:
            print(f"[ib-stop] {symbol}: {type(e).__name__}: {e}", flush=True)
            ib_info = None

    option = get_atm_option(symbol, opt_type, price_val) if access_token else None
    premium = get_ltp_with_retry(option["instrument_key"], access_token) if option else None

    paper_instrument_key = None
    paper_option_label = None
    fallback_note = None
    entry_reason = None
    if option and premium and premium > 0:
        capital = get_current_capital()
        lot_size = option["lot_size"]
        lots = max(1, int(capital // (premium * lot_size)))
        quantity = lots * lot_size
        entry_price = premium
        paper_instrument_key = option["instrument_key"]
        paper_option_label = f"{symbol} {option['strike']:g} {opt_type} exp {option['expiry']}"

        if get_poc_filter_enabled():
            poc_ok, poc_reason = poc_qualifies(option["instrument_key"], category, premium, access_token)
            if not poc_ok:
                return False, f"POC filter rejected this entry: {poc_reason}"  # doesn't qualify - skip this alert entirely, no paper or live trade
            entry_reason = poc_reason
    else:
        # No equity fallback: if the option can't be traded, the alert is
        # skipped entirely - no paper trade and (because live is only ever
        # placed after a paper trade opens) no live order either.
        if not access_token:
            skip_reason = "No Upstox token saved - entry skipped (equity entries are disabled)"
        elif not option:
            skip_reason = (f"No {opt_type} contract available for {symbol} on the target expiry "
                           f"- entry skipped (equity entries are disabled)")
        else:
            _why = _ltp_last_failure.get(option["instrument_key"]) or "no price"
            skip_reason = (f"Could not fetch option premium for {symbol} {opt_type} ({_why}) "
                           f"- entry skipped (equity entries are disabled)")
        print(f"[entry-skip] {symbol} {category}: {skip_reason}")
        return False, skip_reason

    now = datetime.utcnow().isoformat()
    entry_strategy = get_exit_strategy()
    auto_info, auto_paper_only = None, False
    # Exit routing by 9:15 volume band (optional): if the stock's band has a
    # strategy assigned, that strategy runs this trade - it wins over the
    # default AND over Auto. A band left on "default" changes nothing.
    fcv_route_info = None
    try:
        if fc_cfg and fc_cfg["route_enabled"] and fc_info and fc_info.get("status") == "ok":
            _rb = fcv_band_index(fc_info["ratio"])
            _routed = fc_cfg["route"].get(_rb) or ""
            if _routed:
                entry_strategy = _routed
                fcv_route_info = {"ratio": fc_info["ratio"], "band": _FCV_BANDS[_rb][0], "strategy": _routed}
                _fcv_log_decision(symbol, category, "ROUTED",
                                  f"9:15 volume {fc_info['ratio']}x ({_FCV_BANDS[_rb][0]}) -> {_FCV_STRATEGY_LABELS.get(_routed, _routed)}")
    except Exception as e:
        fcv_route_info = None
        _fcv_log_decision(symbol, category, "error", f"routing: {type(e).__name__}"[:140])
    # Optional exit-strategy ROTATION test: each new trade takes the next strategy
    # in the ticked list, so every strategy gets its own real, comparable trades.
    # Applies to the live leg too (live follows the trade's strategy as usual).
    fcv_rotate_pick = None
    try:
        if fcv_route_info is None and fc_cfg and fc_cfg["rotate_enabled"] and fc_cfg["rotate_list"]:
            _rot = fc_cfg["rotate_list"]
            fcv_rotate_pick = fc_cfg["rotate_next"] % len(_rot)
            entry_strategy = _rot[fcv_rotate_pick]
            _fcv_log_decision(symbol, category, "ROTATED",
                              f"Rotation test -> {_FCV_STRATEGY_LABELS.get(entry_strategy, entry_strategy)}")
    except Exception as e:
        fcv_rotate_pick = None
        _fcv_log_decision(symbol, category, "error", f"rotation: {type(e).__name__}"[:140])
    # Auto-pick by 9:15 band from Exit Compare results (optional). Priority: a band
    # chosen by hand > the rotation test > this > the old Auto > the default.
    try:
        if (fcv_route_info is None and fcv_rotate_pick is None and fc_cfg and fc_cfg["auto_enabled"]
                and fc_info and fc_info.get("status") == "ok"):
            _ab = fcv_band_index(fc_info["ratio"])
            _apick, _ainfo = fcv_auto_pick(_ab, fc_cfg)
            if _apick:
                entry_strategy = _apick
                fcv_route_info = {"ratio": fc_info["ratio"], "band": _FCV_BANDS[_ab][0], "strategy": _apick,
                                  "auto": True, "n": _ainfo.get("n"), "avg": _ainfo.get("avg")}
                _fcv_log_decision(symbol, category, "AUTO-PICKED",
                                  f"9:15 volume {fc_info['ratio']}x ({_FCV_BANDS[_ab][0]}) -> "
                                  f"{_FCV_STRATEGY_LABELS.get(_apick, _apick)} (past {_ainfo.get('n')} trades in this band, "
                                  f"avg {_ainfo.get('avg'):+.2f}%)")
            else:
                _fcv_log_decision(symbol, category, "AUTO-DEFAULT",
                                  f"9:15 volume {fc_info['ratio']}x ({_FCV_BANDS[_ab][0]}): {_ainfo.get('why')} - using the default strategy")
    except Exception as e:
        fcv_route_info = None
        _fcv_log_decision(symbol, category, "error", f"auto-pick: {type(e).__name__}"[:140])
    if fcv_route_info is None and fcv_rotate_pick is None and entry_strategy == "AUTO_VOL":
        entry_strategy, auto_info = _auto_resolve_entry(symbol, category)
        auto_paper_only = get_setting("auto_vol_live_ok", "false") != "true"

    # LOW VOLUME trades (Enter button / auto entry of the Low Volume tab) always run the LV_STOP rule: the stop is the
    # low (Buy) / high (Sell) of the low-volume candle, on the stock. It replaces the default strategy, routing, rotation
    # and Auto for this trade, so the stop is the one that was decided before entry.
    if lv_info and lv_info.get("stop"):
        entry_strategy = "LV_STOP"
        auto_info, auto_paper_only, fcv_route_info, fcv_rotate_pick = None, False, None, None
    elif ib_info:
        entry_strategy = "IB_STOP"          # same rule as LV_STOP, with the inside bar's low / high as the stop
        auto_info, auto_paper_only, fcv_route_info, fcv_rotate_pick = None, False, None, None

    # spot_entry_price is ONLY ever read by the JOAT-inspired spot-based
    # strategies (#9, Test-B, Test-C) - every read of it elsewhere in the
    # codebase is already inside a "strategy in (JOAT_HYBRID, JOAT_TEST_B,
    # JOAT_TEST_C)" check, confirmed by grepping every t["spot_entry_price"]
    # / t.get("spot_entry_price") site. It used to fetch unconditionally
    # for every trade - a real, wasted LTP round-trip sitting directly in
    # the critical path between paper's price capture and live's order
    # placement, on every strategy that doesn't need it (which, per Stats,
    # is everything actually run so far). Gated to only the strategies
    # that use it, the same reasoning as the paper/live quote-fetch dedup.
    # spot_entry_candles stays unconditional - it also feeds entry_rsi_val
    # below, which every trade displays regardless of strategy.
    spot_entry_price = None
    spot_entry_candles = None
    spot_instrument_key = get_instrument_key(symbol) if access_token else None
    if spot_instrument_key:
        if entry_strategy in ("JOAT_HYBRID", "JOAT_TEST_B", "JOAT_TEST_C") or (entry_strategy == "LV_STOP" and _lv_target_cfg()["r"] > 0):
            spot_entry_price = get_ltp(spot_instrument_key, access_token)
        try:
            spot_entry_candles = get_5min_candles_with_warmup(spot_instrument_key, access_token)
        except Exception:
            spot_entry_candles = None

    # Logged on every trade regardless of exit strategy (not just RSI
    # Momentum trades) so every strategy's entries/exits can be compared
    # on the same underlying-momentum footing - see _current_underlying_rsi.
    entry_rsi_val = _current_underlying_rsi(symbol, access_token, spot_entry_candles)
    # Strike of the option paper trading actually bought, if any - needed
    # later by the RSI Momentum Exit's Deep-ITM check (enhancement #2),
    # which compares the current spot price against this strike.
    paper_strike_val = option["strike"] if option else None

    # Camarilla Ladder's target tiers (T1-T4), computed once at entry from
    # the previous day's H/L/C - fixed for the life of this trade, exactly
    # like the reference indicator's own levels. If previous-day data
    # can't be fetched, these stay None and the trade runs as pure RSI
    # Momentum Exit for its whole life (see the exit-check loop) - a
    # missing ladder never blocks the trade, it just never gets to the
    # ratchet phase.
    camarilla_t1 = camarilla_t2 = camarilla_t3 = camarilla_t4 = None
    if entry_strategy == "CAMARILLA_LADDER" and access_token:
        cam_spot_key = get_instrument_key(symbol)
        if cam_spot_key:
            pdh, pdl, pdc = fetch_previous_day_high_low(cam_spot_key, access_token)
            tiers = compute_camarilla_target_ladder(category, pdh, pdl, pdc)
            if tiers:
                camarilla_t1, camarilla_t2, camarilla_t3, camarilla_t4 = tiers

    # First 5-Min Fib Exit's T1/T2, computed once at entry from TODAY's
    # own first 5-min candle (09:15-09:20 IST) - a bigger opening candle
    # produces bigger targets and vice versa, by design. If that first
    # candle hasn't closed yet (an unusually early entry, before ~09:20),
    # these stay None for now and the exit-check loop retries fetching
    # them on a later poll - same graceful-degradation pattern as
    # Camarilla Ladder's own missing-previous-day-data case.
    fib_t1 = fib_t2 = fib_t3 = fib_t4 = fib_t5 = fib_t6 = fib_t7 = fib_t8 = None
    if entry_strategy == "FIRST5MIN_FIB" and access_token:
        fib_spot_key = get_instrument_key(symbol)
        if fib_spot_key:
            first_candle = fetch_first_5min_candle(fib_spot_key, access_token)
            if first_candle:
                fib_t1, fib_t2, fib_t3, fib_t4, fib_t5, fib_t6, fib_t7, fib_t8 = compute_first_5min_fib_targets(category, first_candle[0], first_candle[1])

    # Each strategy's real known-at-entry risk, captured once now so later
    # R-multiple reporting always reflects whichever strategy was actually
    # live for THIS trade, even if the default strategy is switched later -
    # see strategy_planned_risk_pct/strategy_live_planned_risk_pct.
    planned_risk_pct_val = strategy_planned_risk_pct(entry_strategy)
    live_planned_risk_pct_val = strategy_live_planned_risk_pct(entry_strategy)

    with get_db() as conn:
        row = conn.execute(
            """
            INSERT INTO paper_trades
                (symbol, direction, entry_price, entry_time, status, quantity,
                 paper_instrument_key, paper_option_label, last_error,
                 strategy, original_quantity, alert_name, scan_name, spot_entry_price,
                 paper_strike, entry_rsi, camarilla_t1, camarilla_t2, camarilla_t3, camarilla_t4,
                 fib_t1, fib_t2, fib_t3, fib_t4, fib_t5, fib_t6, fib_t7, fib_t8,
                 planned_risk_pct, live_planned_risk_pct)
            VALUES (?, ?, ?, ?, 'OPEN', ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            RETURNING id
            """,
            (symbol, category, entry_price, now, quantity, paper_instrument_key, paper_option_label,
             fallback_note, entry_strategy, quantity, alert_name or None, scan_name or None, spot_entry_price,
             paper_strike_val, entry_rsi_val, camarilla_t1, camarilla_t2, camarilla_t3, camarilla_t4,
             fib_t1, fib_t2, fib_t3, fib_t4, fib_t5, fib_t6, fib_t7, fib_t8,
             planned_risk_pct_val, live_planned_risk_pct_val),
        ).fetchone()
        conn.commit()
    if entry_strategy == "IB_STOP" and ib_info:
        with get_db() as conn:
            conn.execute("UPDATE paper_trades SET lv_stop = ?, lv_level = ?, lv_candle_time = ?, lv_target = ? WHERE id = ?",
                         (float(ib_info["stop"]), ib_info.get("level"), ib_info.get("time"),
                          _ib_target_price(category, ib_info["entry_px"], float(ib_info["stop"])), row["id"]))
            conn.commit()
    if entry_strategy == "LV_STOP" and lv_info:
        with get_db() as conn:
            conn.execute("UPDATE paper_trades SET lv_stop = ?, lv_level = ?, lv_candle_time = ?, lv_target = ? WHERE id = ?",
                         (float(lv_info["stop"]), lv_info.get("level"), lv_info.get("time"),
                          _lv_target_price(category, spot_entry_price, float(lv_info["stop"])), row["id"]))
            conn.commit()
    if auto_info:
        with get_db() as conn:
            conn.execute("UPDATE paper_trades SET lab_state = ? WHERE id = ?",
                         (json.dumps({"auto": auto_info}, separators=(",", ":")), row["id"]))
            conn.commit()
    if fcv_route_info:
        with get_db() as conn:
            conn.execute("UPDATE paper_trades SET lab_state = ? WHERE id = ?",
                         (json.dumps({"fcv": fcv_route_info}, separators=(",", ":")), row["id"]))
            conn.commit()
    if fcv_rotate_pick is not None:
        try:   # advance the rotation only once a trade really opened
            with get_db() as conn:
                conn.execute("UPDATE paper_trades SET lab_state = ? WHERE id = ?",
                             (json.dumps({"fcv": {"rotation": True, "strategy": entry_strategy}}, separators=(",", ":")), row["id"]))
                conn.commit()
            set_setting("fcv_rotate_next", str(fcv_rotate_pick + 1))
        except Exception:
            pass

    if access_token:
        ensure_websocket_started(access_token)
    if paper_instrument_key:
        update_ws_subscriptions(_ws_subscribed_keys | {paper_instrument_key})

    # Live trading buys ATM OPTIONS, never the underlying equity: a Buy
    # alert buys the ATM Call, a Sell alert buys the ATM Put - both are
    # always a BUY transaction (never writes/shorts an option), only the
    # option TYPE differs by alert direction. Any failure here is recorded
    # on the trade and never blocks the paper trade itself.
    if get_live_trading_enabled() and auto_paper_only:
        _mark_live_failed(row["id"], "Auto (volume-driven) is paper-only until you allow it for live trades on the Exit Lab page")
    elif get_live_trading_enabled():
        if get_live_gate_enabled():
            # Live Confirmation Gate ON: do NOT place the live order yet. Park it
            # as PENDING; process_live_gate_pending() (exit-check loop) releases
            # it only if the underlying moves in the trade's direction in time.
            _gate_defer_live_entry(row["id"], symbol, category, price_val, spot_entry_price, premium)
        else:
            _execute_live_entry(row["id"], symbol, category, price_val, entry_strategy,
                                entry_rsi_val, option, premium)
    elif get_live_gate_enabled() and not auto_paper_only:
        # Live trading is OFF but the gate is ON: DRY RUN. Nothing is ever ordered; the gate
        # still watches the stock and records what it WOULD have decided, so it can be tested.
        _gate_defer_live_entry(row["id"], symbol, category, price_val, spot_entry_price, premium, dry=True)

    # Record the directional-volume reading as of this entry on the trade
    # row (for the Stats "by entry volume strength" test). Deliberately the
    # LAST thing this function does and on its own thread - after the live
    # order has already gone out - so it can never add delay to an order.
    _log_entry_volume_async(row["id"], symbol, category, now)
    threading.Thread(target=_log_entry_first_candle, args=(row["id"], symbol, category), daemon=True).start()
    if _er_detail:
        threading.Thread(target=_save_entry_rule_on_trade, args=(row["id"], _er_detail), daemon=True).start()
    return True, None


def calculate_ema(values: list[float], period: int = 5) -> list[float | None]:
    """Seeded with a simple average of the first `period` values, then the
    usual exponential smoothing after that. Same length as `values`, with
    None for the seeding gap at the start."""
    n = len(values)
    if n < period:
        return [None] * n
    k = 2 / (period + 1)
    ema: list[float | None] = [None] * (period - 1)
    seed = sum(values[:period]) / period
    ema.append(seed)
    for price in values[period:]:
        ema.append(price * k + ema[-1] * (1 - k))
    return ema


def calculate_rsi(closes: list[float], period: int = 14) -> list[float | None]:
    """Wilder's RSI (the standard definition - same smoothing style as
    calculate_atr above, for consistency). Same length as `closes`, with
    None for the seeding gap at the start (needs `period` price changes
    before the first reading, i.e. `period + 1` closes minimum)."""
    n = len(closes)
    if n < period + 1:
        return [None] * n

    gains: list[float] = [0.0]
    losses: list[float] = [0.0]
    for i in range(1, n):
        delta = closes[i] - closes[i - 1]
        gains.append(max(delta, 0.0))
        losses.append(max(-delta, 0.0))

    rsi: list[float | None] = [None] * period
    avg_gain = sum(gains[1:period + 1]) / period
    avg_loss = sum(losses[1:period + 1]) / period

    def _rsi_from_avgs(ag: float, al: float) -> float:
        if al == 0:
            return 100.0 if ag > 0 else 50.0
        rs = ag / al
        return 100 - (100 / (1 + rs))

    rsi.append(_rsi_from_avgs(avg_gain, avg_loss))
    for i in range(period + 1, n):
        avg_gain = (avg_gain * (period - 1) + gains[i]) / period
        avg_loss = (avg_loss * (period - 1) + losses[i]) / period
        rsi.append(_rsi_from_avgs(avg_gain, avg_loss))
    return rsi


def calculate_atr(candles: list[tuple[float, float, float, float]], period: int = 10) -> list[float | None]:
    """Average True Range using Wilder's smoothing (the standard
    definition - a plain moving average of True Range understates
    volatility spikes). candles: list of (open, high, low, close), oldest
    first. Same length as `candles`, with None for the seeding gap at the
    start (needs `period` True Range values before the first ATR reading
    exists, which itself needs one prior candle for the first True Range -
    so `period + 1` candles minimum)."""
    n = len(candles)
    if n < period + 1:
        return [None] * n

    true_ranges: list[float | None] = [None]
    for i in range(1, n):
        high, low = candles[i][1], candles[i][2]
        prev_close = candles[i - 1][3]
        true_ranges.append(max(high - low, abs(high - prev_close), abs(low - prev_close)))

    atr: list[float | None] = [None] * period
    seed = sum(true_ranges[1:period + 1]) / period
    atr.append(seed)
    for i in range(period + 1, n):
        atr.append((atr[-1] * (period - 1) + true_ranges[i]) / period)
    return atr


def _floor_to_step(value: float, step: float) -> float:
    """Floor `value` down to the nearest multiple of `step`. Uses a tiny
    epsilon so binary float imprecision doesn't clip a value that should
    land exactly on a step (e.g. 0.6 landing on 2 steps of 0.2 instead of
    3, because 0.6 / 0.2 comes out as 2.9999999999999996 in float math)."""
    return round(math.floor(value / step + 1e-9) * step, 2)


def check_exit(direction: str, candles: list[tuple[float, float, float, float]]):
    """candles: list of (open, high, low, close), oldest first.
    Buy exit: 2 consecutive red candles (close < open) closing below the
              EMA(5) of the LOW price series.
    Sell exit: 2 consecutive green candles (close > open) closing above the
               EMA(5) of the HIGH price series.
    Returns (exited: bool, exit_price: float | None)."""
    if len(candles) < 7:  # EMA(5) needs 5 to seed, plus 2 confirming candles
        return False, None

    opens = [c[0] for c in candles]
    highs = [c[1] for c in candles]
    lows = [c[2] for c in candles]
    closes = [c[3] for c in candles]

    if direction == "Buy":
        ema_line = calculate_ema(lows, 5)
        for i in (-1, -2):
            if ema_line[i] is None:
                return False, None
            if not (closes[i] < opens[i] and closes[i] < ema_line[i]):
                return False, None
        return True, closes[-1]
    else:
        ema_line = calculate_ema(highs, 5)
        for i in (-1, -2):
            if ema_line[i] is None:
                return False, None
            if not (closes[i] > opens[i] and closes[i] > ema_line[i]):
                return False, None
        return True, closes[-1]


def check_rsi_momentum_exit(
    direction: str,
    candles: list[tuple[float, float, float, float]],
    *,
    rsi_period: int,
    ema_period: int,
    call_threshold: float,
    put_warning_threshold: float,
    confirm_candles: int,
) -> tuple[bool, dict]:
    """RSI Momentum Exit (strategy #10) - runs on the UNDERLYING's own
    5-min candles (open, high, low, close), oldest first, per the
    original doc's own worked examples (ITC/Bharti Airtel/Adani Ports/
    Reliance moves), not the option premium.

    Exit fires once BOTH of these hold on the latest candle:
      - Momentum confirmation: the last `confirm_candles` candles ALL
        show RSI < call_threshold (Buy/Call) or RSI > put_warning_threshold
        (Sell/Put) - checked statelessly against the candle series itself
        each call (same style as check_exit's 2-candle rule), so a missed
        poll or app restart can never desync a persisted counter.
      - Structure confirmation: the latest candle's Close is below
        (Call) or above (Put) the EMA(ema_period) of Close.
    Always returns an `info` dict with the current rsi/ema/close reading
    (even when not triggered, or when there isn't enough data yet) so
    callers can log/display it regardless of whether an exit fired."""
    closes = [c[3] for c in candles]
    rsi_line = calculate_rsi(closes, rsi_period)
    ema_line = calculate_ema(closes, ema_period)
    current_rsi = rsi_line[-1] if rsi_line else None
    current_ema = ema_line[-1] if ema_line else None
    current_close = closes[-1] if closes else None
    info = {"rsi": current_rsi, "ema": current_ema, "close": current_close}

    needed = max(confirm_candles, 1)
    if len(candles) < needed or current_rsi is None or current_ema is None:
        return False, info

    for i in range(-1, -needed - 1, -1):
        if rsi_line[i] is None:
            return False, info
        if direction == "Buy":
            if not (rsi_line[i] < call_threshold):
                return False, info
        else:
            if not (rsi_line[i] > put_warning_threshold):
                return False, info

    structure_ok = current_close < current_ema if direction == "Buy" else current_close > current_ema
    return structure_ok, info


def check_rsi_simple_exit(
    direction: str,
    candles: list[tuple[float, float, float, float]],
    *,
    rsi_period: int,
    call_threshold: float,
    put_warning_threshold: float,
    confirm_candles: int,
) -> tuple[bool, dict]:
    """RSI Simple Exit (strategy #12) - the bare momentum-confirmation
    rule with nothing else layered on: exit once the last
    `confirm_candles` CLOSED 5-min candles of the UNDERLYING all show
    RSI past the CALL/PUT threshold. No EMA/structure check, no Deep-ITM
    widening, no mid-day tightening - added after live use of #10 (RSI
    Momentum Exit) and #11 (Camarilla Ladder) found this plain rule
    performing better than either version with more conditions layered
    on top. Deliberately the same stateless last-N-candles style as
    check_rsi_momentum_exit above, just without its EMA leg."""
    closes = [c[3] for c in candles]
    rsi_line = calculate_rsi(closes, rsi_period)
    current_rsi = rsi_line[-1] if rsi_line else None
    info = {"rsi": current_rsi}

    needed = max(confirm_candles, 1)
    if len(candles) < needed or current_rsi is None:
        return False, info

    for i in range(-1, -needed - 1, -1):
        if rsi_line[i] is None:
            return False, info
        if direction == "Buy":
            if not (rsi_line[i] < call_threshold):
                return False, info
        else:
            if not (rsi_line[i] > put_warning_threshold):
                return False, info
    return True, info


def calculate_supertrend(candles: list, length: int = 10, factor: float = 1.3):
    """SuperTrend on (open, high, low, close) candles, oldest first - the
    standard charting definition: ATR by Wilder smoothing (calculate_atr),
    bands at hl2 -/+ factor*ATR that only ratchet in the trend's favour,
    trend flips when the close crosses the opposite band. Returns
    (trend, line): trend[i] is 1 (bullish, line under price), -1 (bearish,
    line over price) or None before ATR exists."""
    n = len(candles)
    atr = calculate_atr(candles, length)
    up: list = [None] * n
    dn: list = [None] * n
    trend: list = [None] * n
    line: list = [None] * n
    cur = 1
    for i in range(n):
        if atr[i] is None:
            continue
        hl2 = (candles[i][1] + candles[i][2]) / 2.0
        b_up = hl2 - factor * atr[i]
        b_dn = hl2 + factor * atr[i]
        close = candles[i][3]
        if i > 0 and up[i - 1] is not None:
            prev_close = candles[i - 1][3]
            if prev_close > up[i - 1]:
                b_up = max(b_up, up[i - 1])
            if prev_close < dn[i - 1]:
                b_dn = min(b_dn, dn[i - 1])
            if cur == -1 and close > dn[i - 1]:
                cur = 1
            elif cur == 1 and close < up[i - 1]:
                cur = -1
        up[i], dn[i] = b_up, b_dn
        trend[i] = cur
        line[i] = b_up if cur == 1 else b_dn
    return trend, line


def check_supertrend_exit(direction: str, candles: list, *, length: int, factor: float) -> tuple[bool, dict]:
    """SuperTrend Exit (strategy #14): on the UNDERLYING's last CLOSED 5-min
    candle, exit a Buy (Call) once SuperTrend is bearish and a Sell (Put)
    once it is bullish. Stateless - reads only the candle series."""
    trend, line = calculate_supertrend(candles, length, factor)
    if not trend or trend[-1] is None:
        return False, {"trend": None, "line": None}
    info = {"trend": trend[-1], "line": line[-1]}
    against = (trend[-1] == -1) if direction == "Buy" else (trend[-1] == 1)
    return against, info


def _is_deep_itm_option(direction: str, strike: float | None, spot_price: float | None, moneyness_pct: float) -> bool:
    """True if the option is far enough in-the-money (spot beyond strike
    by at least moneyness_pct%) to count as 'Deep ITM' for the RSI
    Momentum Exit's enhancement #2. False (never widen) if the strike or
    current spot price isn't available - the standard ATM/OTM threshold
    is the safe default when moneyness can't be determined."""
    if not strike or spot_price is None:
        return False
    if direction == "Buy":  # long Call - ITM as spot rises above strike
        return spot_price >= strike * (1 + moneyness_pct / 100)
    else:  # long Put - ITM as spot falls below strike
        return spot_price <= strike * (1 - moneyness_pct / 100)


def _is_midday_session(midday_start: str, midday_end: str) -> bool:
    """True if the current IST clock time falls in [midday_start,
    midday_end) - the mid-day lull window where the RSI Momentum Exit's
    enhancement #3 applies a tighter (faster) exit trigger."""
    now_hhmm = (datetime.utcnow() + IST_OFFSET).strftime("%H:%M")
    return midday_start <= now_hhmm < midday_end


_instrument_cache: dict[str, str] = {}
_instrument_cache_date: str | None = None
_instrument_debug: dict = {}

# underlying symbol -> list of {"strike", "opt_type", "expiry" (YYYY-MM-DD),
# "instrument_key", "lot_size"} for every CE/PE contract on that underlying.
_option_chain_cache: dict[str, list[dict]] = {}
_option_debug: dict = {}
_futures_cache: dict[str, list] = {}   # SYMBOL -> [(expiry 'YYYY-MM-DD', instrument_key)] for stock futures

UPSTOX_INSTRUMENTS_URL = "https://assets.upstox.com/market-quote/instruments/exchange/complete.csv.gz"
# Upstox deprecated the CSV instrument file (no sunset date announced yet) and recommends the JSON file. JSON is tried
# first; the CSV is kept only as an automatic fallback in case the JSON download or parse ever fails.
UPSTOX_INSTRUMENTS_JSON_URL = "https://assets.upstox.com/market-quote/instruments/exchange/complete.json.gz"


def _iter_json_array(text_stream, chunk: int = 1 << 18):
    """Yields the objects of a huge top-level JSON array one at a time, reading the stream in small chunks, so the
    ~100 MB instrument file is never held in memory (Render has 512 MB). Raises if the stream ends mid-object."""
    dec = json.JSONDecoder()
    buf, pos, eof = "", 0, False
    while True:
        n = len(buf)
        while pos < n and buf[pos] in " \t\r\n,[":
            pos += 1
        if pos < n and buf[pos] == "]":
            return
        if pos >= n:
            if eof:
                return
            more = text_stream.read(chunk)
            if not more:
                eof = True
            buf, pos = more, 0
            continue
        try:
            obj, pos = dec.raw_decode(buf, pos)
        except json.JSONDecodeError:
            if eof:
                raise
            more = text_stream.read(chunk)
            if not more:
                eof = True
            buf, pos = buf[pos:] + more, 0
            continue
        yield obj


def _norm_json_instrument(o: dict) -> dict:
    """Maps one record of Upstox's JSON instrument file onto the column names the CSV loader below already uses
    (JSON: segment/trading_symbol/strike_price/instrument_type EQ|CE|PE|FUT; CSV: exchange/tradingsymbol/strike/...)."""
    seg = (o.get("segment") or "")
    itype = (o.get("instrument_type") or "").upper()
    return {
        "instrument_key": o.get("instrument_key") or "",
        "exchange": seg,
        "tradingsymbol": o.get("trading_symbol") or "",
        "name": o.get("name") or "",
        "expiry": o.get("expiry"),                      # epoch milliseconds; _parse_expiry handles it
        "strike": o.get("strike_price"),
        "lot_size": o.get("lot_size"),
        "instrument_type": "EQUITY" if (seg == "NSE_EQ" and itype == "EQ") else itype,
        "option_type": itype if itype in ("CE", "PE") else "",
        "asset_symbol": o.get("underlying_symbol") or "",
    }


def _parse_expiry(raw) -> str | None:
    """Upstox's CSV has been seen to store expiry either as an epoch-ms
    timestamp or as a plain date string, depending on export version -
    handle both rather than assuming one."""
    if not raw:
        return None
    raw = str(raw).strip()
    if not raw:
        return None
    if raw.isdigit():
        try:
            ms = int(raw)
            # heuristic: 13-digit numbers are ms, 10-digit are seconds
            seconds = ms / 1000 if len(raw) >= 13 else ms
            return datetime.utcfromtimestamp(seconds).strftime("%Y-%m-%d")
        except Exception:
            return None
    # already a date-like string, e.g. "2026-08-27"
    return raw[:10]


_instrument_load_lock = threading.Lock()
_instrument_loaded_at = 0.0
_instrument_fail_at = 0.0


class _CountingReader(io.RawIOBase):
    """Passes bytes through and counts them (so the master file can be parsed as a stream, not held in memory)."""
    def __init__(self, f):
        self._f = f
        self.n = 0

    def readable(self):
        return True

    def readinto(self, b):
        data = self._f.read(len(b))
        if not data:
            return 0
        b[:len(data)] = data
        self.n += len(data)
        return len(data)


def _load_instrument_master() -> None:
    """Only one load at a time. Before this lock, several threads (dashboard polls, background jobs) could each
    download and parse the whole ~100 MB file at once after a restart - the cause of 'ran out of memory (512 MB)'
    restart loops on Render. Callers that waited reuse the copy that just finished."""
    with _instrument_load_lock:
        today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
        if _instrument_cache and _instrument_cache_date == today and time.time() - _instrument_loaded_at < 15:
            return
        if not _instrument_cache and time.time() - _instrument_fail_at < 30:
            return                                   # just failed - do not hammer the download
        _load_instrument_master_impl()


def _load_instrument_master_impl(fmt: str = "json") -> None:
    """Downloads Upstox's public instrument master file and builds two
    lookups in a single pass: a trading-symbol -> instrument_key map for
    NSE equities, and an underlying-symbol -> option-contract-list map for
    NSE F&O options (CE/PE). Cached for the day since it's a large file and
    doesn't change intraday.

    NOTE: the F&O column names (name/strike/expiry/lot_size) are Upstox's
    documented ones but haven't been confirmed against the live file yet -
    check /api/paper-trading/debug-instruments after the first real fetch
    and fix the column names there if option_matched_count is 0."""
    global _instrument_cache, _instrument_cache_date, _instrument_debug
    global _option_chain_cache, _option_debug, _futures_cache
    global _instrument_loaded_at, _instrument_fail_at
    resp = None
    try:
        url = UPSTOX_INSTRUMENTS_JSON_URL if fmt == "json" else UPSTOX_INSTRUMENTS_URL
        req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
        resp = urllib.request.urlopen(req, timeout=30)
        content_type = resp.headers.get("Content-Type", "")
        # Parse as a STREAM (download -> gunzip -> text -> csv row by row) so the file is never held in memory as a
        # whole. Gzip is expected; a plain-text file is handled too.
        compressed = _CountingReader(resp)
        head = resp.peek(2)[:2] if hasattr(resp, "peek") else b""
        source = gzip.GzipFile(fileobj=compressed) if head == b"\x1f\x8b" else compressed
        decompressed = _CountingReader(source)
        text = io.TextIOWrapper(io.BufferedReader(decompressed, buffer_size=1 << 16),
                                encoding="utf-8", errors="replace", newline="")
        if fmt == "json":
            reader = (_norm_json_instrument(o) for o in _iter_json_array(text))
            fieldnames = []                               # filled from the first record below
        else:
            reader = csv.DictReader(text)
            fieldnames = reader.fieldnames or []
        sample_rows = []
        fo_sample_rows = []
        index_sample_rows = []
        mapping = {}
        name_to_ticker: dict[str, str] = {}
        pending_options = []
        pending_futs = []
        row_count = 0
        index_rows_seen = 0
        for i, row in enumerate(reader):
            row_count = i + 1
            if i == 0 and not fieldnames:
                fieldnames = list(row.keys())
            if i < 3:
                sample_rows.append(dict(row))
            exch = (row.get("exchange") or "").upper()
            itype = (row.get("instrument_type") or "").upper()
            opt_type = (row.get("option_type") or "").upper()
            tsym = (row.get("tradingsymbol") or row.get("trading_symbol") or "").upper()
            ikey = row.get("instrument_key") or ""
            if exch == "NSE_EQ" and itype == "EQUITY" and tsym and ikey:
                mapping[tsym] = ikey
                name = (row.get("name") or "").upper()
                if name:
                    name_to_ticker[name] = tsym
            elif exch in ("NSE_INDEX", "BSE_INDEX") and ikey:
                # Indices (BANKNIFTY, NIFTY, etc.) have no NSE_EQ row, so
                # they'd never get an instrument_key from the block above -
                # that gap is what left BANKNIFTY paper/live trades stuck
                # waiting on candle data indefinitely. Upstox keys these
                # under a display name (e.g. "Nifty Bank"), not the
                # tradingsymbol alerts use (e.g. "BANKNIFTY"), so match
                # against both the raw name/tradingsymbol and the known
                # alias for each - whichever the live file actually uses.
                index_rows_seen += 1
                if len(index_sample_rows) < 8:
                    index_sample_rows.append(dict(row))
                raw_name = (row.get("name") or "").upper()
                for alias, upstox_name in INDEX_SYMBOL_ALIASES.items():
                    if upstox_name in (raw_name, tsym):
                        mapping[alias] = ikey
                # Also register under whatever the file literally calls it,
                # in case an alert name happens to match Upstox's own naming.
                if tsym:
                    mapping.setdefault(tsym, ikey)
            elif exch == "NSE_FO" and opt_type not in ("CE", "PE") and itype.startswith("FUT") and ikey:
                pending_futs.append((tsym, (row.get("name") or "").upper(), row.get("expiry"), ikey))
            elif exch == "NSE_FO" and opt_type in ("CE", "PE") and ikey:
                if len(fo_sample_rows) < 3:
                    fo_sample_rows.append(dict(row))
                pending_options.append({
                    "name": (row.get("name") or row.get("asset_symbol") or "").upper(),
                    "strike_raw": row.get("strike") or row.get("strike_price"),
                    "expiry_raw": row.get("expiry"),
                    "lot_raw": row.get("lot_size"),
                    "opt_type": opt_type,
                    "instrument_key": ikey,
                })

        if fmt == "json" and not mapping:
            raise ValueError("JSON instrument file parsed but contained no NSE equities")

        # Option rows store the underlying under its descriptive company
        # name (e.g. "ORACLE FIN SERV SOFT LTD."), not its trading symbol -
        # so resolve each one against the name->ticker map just built from
        # the equity rows. Index options (e.g. "MIDCPNIFTY") won't have a
        # matching equity name, so those fall back to using the raw name
        # as-is, which works as long as it matches how that index is keyed
        # elsewhere (e.g. in SECTOR_MAP).
        option_chains: dict[str, list[dict]] = {}
        option_row_count = 0
        unresolved_names_sample = []
        for opt in pending_options:
            underlying = name_to_ticker.get(opt["name"], opt["name"])
            if opt["name"] and opt["name"] not in name_to_ticker and len(unresolved_names_sample) < 5:
                unresolved_names_sample.append(opt["name"])
            try:
                strike = float(opt["strike_raw"]) if opt["strike_raw"] not in (None, "") else None
            except (TypeError, ValueError):
                strike = None
            try:
                lot_size = int(float(opt["lot_raw"])) if opt["lot_raw"] not in (None, "") else None
            except (TypeError, ValueError):
                lot_size = None
            expiry = _parse_expiry(opt["expiry_raw"])
            if underlying and strike and expiry and lot_size and opt["instrument_key"]:
                option_row_count += 1
                option_chains.setdefault(underlying, []).append({
                    "strike": strike,
                    "opt_type": opt["opt_type"],
                    "expiry": expiry,
                    "instrument_key": opt["instrument_key"],
                    "lot_size": lot_size,
                })

        resp.close()
        futs: dict[str, list] = {}
        for tsym, fname, fexp_raw, fkey in pending_futs:
            fexp = _parse_expiry(fexp_raw)
            first = tsym.split(" ")[0] if tsym else ""
            fsym = first if first in mapping else name_to_ticker.get(fname)
            if fsym and fexp:
                futs.setdefault(fsym, []).append((fexp, fkey))
        for v in futs.values():
            v.sort()
        _futures_cache = futs
        _instrument_cache = mapping
        _option_chain_cache = option_chains
        _instrument_cache_date = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
        _instrument_loaded_at = time.time()
        _instrument_debug = {
            "ok": True,
            "format": fmt,
            "content_type": content_type,
            "raw_bytes_len": compressed.n,
            "decompressed_len": decompressed.n,
            "fieldnames": fieldnames,
            "sample_rows": sample_rows,
            "total_rows_scanned": row_count,
            "matched_count": len(mapping),
            "index_rows_seen": index_rows_seen,
            "index_sample_rows": index_sample_rows,
            "index_aliases_matched": {k: (k in mapping) for k in INDEX_SYMBOL_ALIASES},
            "error": None,
        }
        _option_debug = {
            "ok": True,
            "fo_sample_rows": fo_sample_rows,
            "option_rows_matched": option_row_count,
            "underlyings_with_options": len(option_chains),
            "sample_underlyings": list(option_chains.keys())[:5],
            "name_to_ticker_size": len(name_to_ticker),
            "unresolved_names_sample": unresolved_names_sample,
            "reliance_resolved": "RELIANCE" in option_chains,
        }
    except Exception as e:
        import traceback
        try:
            if resp is not None:
                resp.close()
        except Exception:
            pass
        if fmt == "json":
            print(f"[instruments] JSON file failed ({e}); falling back to the CSV file")
            return _load_instrument_master_impl("csv")
        _instrument_fail_at = time.time()
        _instrument_cache = {}
        _option_chain_cache = {}
        _futures_cache = {}
        _instrument_debug = {
            "ok": False,
            "error": str(e),
            "traceback": traceback.format_exc(),
        }
        _option_debug = {"ok": False, "error": str(e)}


def get_instrument_key(symbol: str) -> str | None:
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    if _instrument_cache_date != today or not _instrument_cache:
        _load_instrument_master()
    return _instrument_cache.get((symbol or "").upper())


def get_theta_switch_enabled() -> bool:
    """On by default - when on, once the nearest monthly expiry crosses
    into the back (higher-decay) half of its own trading-day cycle,
    get_atm_option rolls new trades to the NEXT monthly expiry instead.
    Rationale: theta decay is non-linear - the back half of a monthly
    cycle bleeds extrinsic value far faster than the front half, so
    staying in the current month during that window means theta (not
    just being wrong on direction) eats the position. See the analysis
    that led to this feature for the full reasoning."""
    return get_setting("theta_switch_enabled", "true") == "true"


def _count_weekdays_inclusive(start_date, end_date) -> int:
    """Counts Mon-Fri days in [start_date, end_date], inclusive of both
    ends. Used as a practical stand-in for NSE trading days, since this
    app doesn't maintain a full exchange holiday calendar - this can be
    off by a day or two around a holiday, which matters far less than
    which half of the expiry cycle a trade actually sits in."""
    if end_date < start_date:
        return 0
    days = 0
    d = start_date
    while d <= end_date:
        if d.weekday() < 5:
            days += 1
        d += timedelta(days=1)
    return days


def get_atm_option(symbol: str, opt_type: str, reference_price: float) -> dict | None:
    """Finds the ATM (closest-strike) contract for this underlying's
    nearest MONTHLY expiry - or the NEXT monthly expiry instead, once
    get_theta_switch_enabled() is on and the nearest one has crossed into
    the back (high-decay) half of its own trading-day cycle. A monthly
    expiry is identified as the latest expiry date that falls within a
    given calendar month among all this underlying's expiries (matches
    how NSE's monthly contracts work: the last expiry of the month is
    the monthly one, the rest are weeklies). Returns None if no option
    chain data is available for this symbol."""
    today_str = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    today_date = (datetime.utcnow() + IST_OFFSET).date()
    if _instrument_cache_date != today_str or not _option_chain_cache:
        _load_instrument_master()
    contracts = _option_chain_cache.get((symbol or "").upper())
    if not contracts:
        return None

    # Monthly expiries computed from the FULL contract list (not just
    # expiries >= today) - the cycle-start calculation below needs the
    # PREVIOUS monthly expiry too, which is necessarily in the past.
    monthly_by_month: dict[str, str] = {}
    for c in contracts:
        exp = c["expiry"]
        month_key = exp[:7]  # "YYYY-MM"
        if month_key not in monthly_by_month or exp > monthly_by_month[month_key]:
            monthly_by_month[month_key] = exp
    all_monthlies = sorted(monthly_by_month.values())
    upcoming_monthlies = [m for m in all_monthlies if m >= today_str]
    if not upcoming_monthlies:
        return None

    nearest_monthly = upcoming_monthlies[0]
    target_expiry = nearest_monthly

    if get_theta_switch_enabled():
        idx = all_monthlies.index(nearest_monthly)
        prev_monthly = all_monthlies[idx - 1] if idx > 0 else None
        next_monthly = all_monthlies[idx + 1] if idx + 1 < len(all_monthlies) else None

        if nearest_monthly:
            nearest_date = datetime.strptime(nearest_monthly, "%Y-%m-%d").date()
            if prev_monthly:
                cycle_start = datetime.strptime(prev_monthly, "%Y-%m-%d").date() + timedelta(days=1)
            else:
                # No earlier monthly expiry on record (e.g. right at the
                # start of this instrument's data) - fall back to a
                # ~22-trading-day cycle length assumption (~30 calendar
                # days), rather than skip the check entirely.
                cycle_start = nearest_date - timedelta(days=30)

            total_trading_days = _count_weekdays_inclusive(cycle_start, nearest_date)
            trading_days_remaining = _count_weekdays_inclusive(today_date, nearest_date)

            if total_trading_days > 0 and trading_days_remaining <= total_trading_days / 2:
                if not next_monthly:
                    # The next-month contract is wanted but this stock has none
                    # listed: skip it - never fall back to the near-month.
                    return None
                target_expiry = next_monthly

    candidates = [c for c in contracts if c["expiry"] == target_expiry and c["opt_type"] == opt_type]
    if not candidates:
        return None
    best = min(candidates, key=lambda c: abs(c["strike"] - reference_price))
    return best


_sector_perf_cache: dict = {"data": None, "fetched_at": None}
_sector_perf_debug: dict = {"ok": None, "error": None}
SECTOR_PERF_CACHE_SECONDS = 5

# Upstox's live quote/OHLC endpoints only return TODAY's still-in-progress
# OHLC for a 1d interval (confirmed in their own docs: "For a time interval
# of 1d, the API returns only the live_ohlc... Previous day OHLC data is
# available in Historical Candle Data"). So previous close has to come from
# the separate historical-candle endpoint instead - and since that's one
# call per instrument (not batchable), it's fetched once per calendar day
# in a background thread and cached, not on every poll.
_prev_close_cache: dict = {"date": None, "closes": {}}
_prev_close_loading = False
IST_OFFSET = timedelta(hours=5, minutes=30)


def _ist_today_str() -> str:
    return (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")


def _load_prev_closes_background(access_token: str) -> None:
    """Runs in a background thread: loops every mapped symbol and fetches
    its most recent completed daily candle's close via the Historical
    Candle Data API. This is ~180 sequential calls, so it's kept off the
    request/response path entirely - callers just see stale/partial data
    in _prev_close_cache until this finishes. Each symbol's close is
    written to the DB as soon as it's fetched (not just at the end), so a
    Render cold-start or redeploy mid-load never throws away progress
    already made today."""
    global _prev_close_cache, _prev_close_loading
    today = _ist_today_str()
    from_date = (datetime.utcnow() + IST_OFFSET - timedelta(days=10)).strftime("%Y-%m-%d")
    closes: dict[str, float] = dict(_prev_close_cache["closes"])  # keep anything already loaded today
    for symbol in SECTOR_MAP:
        if symbol in closes:
            continue  # already have it (from DB or an earlier partial run today)
        key = get_instrument_key(symbol)
        if not key:
            continue
        url = (
            f"https://api.upstox.com/v3/historical-candle/"
            f"{urllib.parse.quote(key, safe='|')}/days/1/{today}/{from_date}"
        )
        req = urllib.request.Request(
            url,
            headers={
                "Authorization": f"Bearer {_mkt_token(access_token)}",
                "Accept": "application/json",
                "User-Agent": BROWSER_USER_AGENT,
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=10) as resp:
                payload = json.loads(resp.read().decode())
            candles = (payload.get("data") or {}).get("candles") or []
            # Candles come back newest-first; the first entry is the most
            # recent COMPLETED trading day (today's still-open session
            # isn't included here), so its close is what we want.
            if candles:
                close = candles[0][4]
                closes[symbol] = close
                _prev_close_cache = {"date": today, "closes": dict(closes)}
                with get_db() as conn:
                    conn.execute(
                        "INSERT INTO sector_prev_close (symbol, close, date) VALUES (?, ?, ?) "
                        "ON CONFLICT(symbol) DO UPDATE SET close = excluded.close, date = excluded.date",
                        (symbol, close, today),
                    )
                    conn.commit()
        except Exception:
            continue
    _prev_close_cache = {"date": today, "closes": closes}
    _prev_close_loading = False


def _load_prev_closes_from_db() -> dict[str, float]:
    """Loads today's already-persisted previous closes from Postgres - this
    is what makes the data survive a Render cold-start or redeploy, since
    it doesn't depend on any process having stayed alive since the load."""
    today = _ist_today_str()
    with get_db() as conn:
        rows = conn.execute(
            "SELECT symbol, close FROM sector_prev_close WHERE date = ?", (today,)
        ).fetchall()
    return {row["symbol"]: row["close"] for row in rows}


def _get_prev_closes(access_token: str) -> dict[str, float]:
    """Returns today's previous-close map. Checks the DB first (covers a
    fresh process picking up progress an earlier process already made
    today), then kicks off a background refresh (non-blocking) for
    whatever's still missing."""
    global _prev_close_loading, _prev_close_cache
    today = _ist_today_str()
    if _prev_close_cache["date"] != today:
        # New process, or a new day - seed from whatever's already in the
        # DB from today before deciding whether a background load is needed.
        _prev_close_cache = {"date": today, "closes": _load_prev_closes_from_db()}
    if len(_prev_close_cache["closes"]) < len(SECTOR_MAP) and not _prev_close_loading:
        _prev_close_loading = True
        threading.Thread(target=_load_prev_closes_background, args=(access_token,), daemon=True).start()
    return _prev_close_cache["closes"]


def _fetch_sector_performance(access_token: str) -> dict | None:
    """Computes each sector's today's % change as the average % change of
    its own constituent stocks (from SECTOR_MAP): previous close comes from
    the cached once-daily historical-candle load, current price from one
    batched LTP call. Returns {sector: {"pct_change": float, "count": int}}
    or None on failure/still-loading - callers must treat None as 'unknown
    for now', not zero."""
    global _sector_perf_debug
    prev_closes = _get_prev_closes(access_token)
    if not prev_closes:
        _sector_perf_debug = {"ok": False, "error": "Previous closes still loading in the background - try again shortly"}
        return None

    symbol_to_sector = SECTOR_MAP
    instrument_key_to_symbol: dict[str, str] = {}
    for symbol in prev_closes:
        key = get_instrument_key(symbol)
        if key:
            instrument_key_to_symbol[key] = symbol
    if not instrument_key_to_symbol:
        _sector_perf_debug = {"ok": False, "error": "No instrument keys resolved for symbols with a cached previous close"}
        return None

    instrument_keys = list(instrument_key_to_symbol.keys())
    # v2 LTP supports up to 500 instruments in a single call - our whole
    # F&O universe (~180 symbols) fits in one request.
    url = (
        "https://api.upstox.com/v3/market-quote/ltp?instrument_key="
        + urllib.parse.quote(",".join(instrument_keys), safe=",|")
    )
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            payload = json.loads(resp.read().decode())
    except urllib.error.HTTPError as e:
        try:
            body_text = e.read().decode("utf-8", errors="replace")[:500]
        except Exception:
            body_text = ""
        _sector_perf_debug = {"ok": False, "error": f"HTTP {e.code}: {body_text}"}
        return None
    except Exception as e:
        _sector_perf_debug = {"ok": False, "error": str(e)}
        return None

    data = payload.get("data") or {}
    sector_changes: dict[str, list[float]] = {}
    unmatched_tokens = []
    for entry in data.values():
        instrument_token = entry.get("instrument_token")
        symbol = instrument_key_to_symbol.get(instrument_token)
        if not symbol:
            if len(unmatched_tokens) < 3:
                unmatched_tokens.append(instrument_token)
            continue
        last_price = entry.get("last_price")
        prev_close = prev_closes.get(symbol)
        if not last_price or not prev_close:
            continue
        pct = (last_price - prev_close) / prev_close * 100
        sector = symbol_to_sector.get(symbol, "Unclassified")
        sector_changes.setdefault(sector, []).append(pct)

    result = {
        sector: {"pct_change": round(sum(vals) / len(vals), 2), "count": len(vals)}
        for sector, vals in sector_changes.items()
    }
    _sector_perf_debug = {
        "ok": True,
        "error": None,
        "prev_closes_cached": len(prev_closes),
        "instrument_keys_sent": len(instrument_keys),
        "data_entries_received": len(data),
        "unmatched_instrument_tokens_sample": unmatched_tokens,
        "sectors_matched": len(result),
    }
    return result


def get_sector_performance_cached(access_token: str | None) -> dict | None:
    """Same data as _fetch_sector_performance(), cached for a short window
    since this covers the app's whole ~180-symbol universe in one call and
    the sidebar polls independently of the 5s alert refresh."""
    global _sector_perf_cache
    if not access_token:
        return None
    now = datetime.utcnow()
    fetched_at = _sector_perf_cache["fetched_at"]
    if fetched_at and (now - fetched_at).total_seconds() < SECTOR_PERF_CACHE_SECONDS:
        return _sector_perf_cache["data"]
    value = _fetch_sector_performance(access_token)
    _sector_perf_cache = {"data": value, "fetched_at": now}
    return value


# ---------------------------------------------------------------------------
# Top F&O gainers / losers, refreshed once per 5-minute candle close.
# Uses the same universe, previous-close cache and batched LTP call as the
# sector panel (SECTOR_MAP, ~210 symbols - the F&O stocks; indices excluded),
# so it adds one Upstox call per 5 minutes however many tabs are open.
# % change = latest price vs the previous session's close.
# ---------------------------------------------------------------------------
FNO_MOVERS_TOP_N = 10
_fno_movers_cache: dict = {"slot": None, "data": None, "retry_after": 0.0}
_fno_movers_lock = threading.Lock()


def _fno_movers_slot(now_ist: datetime) -> str:
    """Which 5-minute candle close a snapshot belongs to. The slot flips 3 seconds after each
    boundary (a request at 10:05:01 still belongs to the 10:00 slot) so the snapshot is taken
    once the candle has really closed. Outside market hours there is one slot per day."""
    eff = now_ist - timedelta(seconds=3)
    day = eff.strftime("%Y-%m-%d")
    if not _is_market_hours_ist():
        return day + " closed"
    return f"{day} {eff.hour:02d}:{(eff.minute // 5) * 5:02d}"


def _fetch_fno_movers(access_token: str) -> dict | None:
    """Ranks the F&O stocks by % change vs the previous close. None = couldn't be computed yet."""
    prev_closes = _get_prev_closes(access_token)
    if not prev_closes:
        return None
    key_to_symbol: dict[str, str] = {}
    universe = 0
    for symbol in SECTOR_MAP:
        key = get_instrument_key(symbol)
        if not key or not key.startswith("NSE_EQ|"):    # NIFTY / BANKNIFTY etc. are not stocks
            continue
        universe += 1
        if symbol in prev_closes:
            key_to_symbol[key] = symbol
    if not key_to_symbol:
        return None
    url = ("https://api.upstox.com/v3/market-quote/ltp?instrument_key="
           + urllib.parse.quote(",".join(key_to_symbol), safe=",|"))
    req = urllib.request.Request(url, headers={
        "Authorization": f"Bearer {_mkt_token(access_token)}", "Accept": "application/json", "User-Agent": BROWSER_USER_AGENT})
    with urllib.request.urlopen(req, timeout=20) as resp:
        payload = json.loads(resp.read().decode())
    rows = []
    for entry in (payload.get("data") or {}).values():
        sym = key_to_symbol.get(entry.get("instrument_token"))
        ltp, pc = entry.get("last_price"), prev_closes.get(sym) if sym else None
        if not sym or not ltp or not pc:
            continue
        rows.append({"symbol": sym, "ltp": round(float(ltp), 2), "pct": round((float(ltp) - pc) / pc * 100.0, 2)})
    if not rows:
        return None
    gainers = [dict(r) for r in sorted((r for r in rows if r["pct"] > 0), key=lambda r: -r["pct"])[:FNO_MOVERS_TOP_N]]
    losers = [dict(r) for r in sorted((r for r in rows if r["pct"] < 0), key=lambda r: r["pct"])[:FNO_MOVERS_TOP_N]]
    for i, r in enumerate(gainers, 1):
        r["rank"] = i
    for i, r in enumerate(losers, 1):
        r["rank"] = i
    now_ist = datetime.utcnow() + IST_OFFSET
    return {"status": "ok", "fetched_at": now_ist.strftime("%H:%M:%S"), "count": len(rows), "universe": universe,
            "gainers": gainers, "losers": losers, "pcts": {r["symbol"]: r["pct"] for r in rows}}


def get_fno_movers_cached(access_token: str | None) -> dict | None:
    """The movers snapshot for the current 5-minute slot: served from memory, rebuilt (one Upstox call)
    by the first request after each candle close. If a rebuild fails, the previous snapshot keeps
    being served and the next try waits 20 seconds."""
    c = _fno_movers_cache
    if not access_token:
        return c["data"]
    now_ist = datetime.utcnow() + IST_OFFSET
    slot = _fno_movers_slot(now_ist)
    if c["data"] is not None and c["slot"] == slot:
        return c["data"]
    if time.time() < c["retry_after"]:
        return c["data"]
    with _fno_movers_lock:
        if c["data"] is not None and c["slot"] == slot:
            return c["data"]
        data = None
        try:
            data = _fetch_fno_movers(access_token)
        except Exception as e:
            print(f"[fno-movers] fetch failed: {type(e).__name__}: {e}", flush=True)
        if data:
            data["slot"] = slot
            data["market_open"] = not slot.endswith("closed")
            data["as_of"] = slot[-5:] if data["market_open"] else data["fetched_at"][:5]
            c["slot"], c["data"], c["retry_after"] = slot, data, 0.0
        else:
            c["retry_after"] = time.time() + 20
        return c["data"]


@app.route("/api/fno-movers")
def api_fno_movers():
    """Top 10 F&O gainers and losers (live, today only). Always HTTP 200; look at "status"."""
    token = get_setting("upstox_access_token")
    data = get_fno_movers_cached(token)
    if not data:
        return jsonify({"status": "unavailable",
                        "reason": "No Upstox token saved" if not token else
                                  "Previous closes are still loading, or Upstox could not be reached - retrying"})
    return jsonify(data)


# ---------------------------------------------------------------------------
# F&O daily gainers / losers HISTORY, for the top-movers study. For every F&O stock
# and trading day: close vs previous close, from Upstox daily candles (one call per
# stock covers all days), stored in fno_daily_change. Ranks are computed from that
# table, so past days need no snapshot taken at the time. Same universe as the live
# movers panel (SECTOR_MAP stocks, indices excluded).
# ---------------------------------------------------------------------------
FNO_RANK_KEEP_TOP = 30           # ranks above this are not returned (the study offers Top 10/15/20/30)
FNO_RANK_FINAL_AFTER = (15, 45)  # today's daily candle is only final after this IST time
_fno_rank_state: dict = {"state": "idle", "done": 0, "total": 0, "error": None, "attempted": set(),
                         "ok": 0, "failed": 0, "last_error": None}
_fno_rank_lock = threading.Lock()


def _fno_universe() -> list[tuple[str, str]]:
    out = []
    for symbol in SECTOR_MAP:
        key = get_instrument_key(symbol)
        if key and key.startswith("NSE_EQ|"):
            out.append((symbol, key))
    return out


def _fno_rank_final_cutoff_ok(now_ist: datetime) -> bool:
    return (now_ist.hour, now_ist.minute) >= FNO_RANK_FINAL_AFTER


def _fno_rank_worker(token: str, from_date: str, dates_wanted: list) -> None:
    st = _fno_rank_state
    try:
        now_ist = datetime.utcnow() + IST_OFFSET
        today = now_ist.strftime("%Y-%m-%d")
        today_final = now_ist.weekday() >= 5 or _fno_rank_final_cutoff_ok(now_ist)
        universe = _fno_universe()
        st["total"], st["done"] = len(universe), 0
        st["ok"], st["failed"], st["last_error"] = 0, 0, None
        if not universe:
            st["last_error"] = "no F&O symbols resolved to an Upstox instrument key (instrument master not loaded?)"
        fetch_from = (datetime.strptime(from_date, "%Y-%m-%d") - timedelta(days=10)).strftime("%Y-%m-%d")
        for symbol, key in universe:
            url = (f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}"
                   f"/days/1/{today}/{fetch_from}")
            try:
                req = urllib.request.Request(url, headers={
                    "Authorization": f"Bearer {_mkt_token(token)}", "Accept": "application/json", "User-Agent": BROWSER_USER_AGENT})
                with urllib.request.urlopen(req, timeout=15) as resp:
                    candles = ((json.loads(resp.read().decode()).get("data") or {}).get("candles")) or []
                st["ok"] += 1
                candles = sorted(candles, key=lambda c: c[0])
                rows = []
                for prev, cur in zip(candles, candles[1:]):
                    d = cur[0][:10]
                    pc, cl = float(prev[4] or 0), float(cur[4] or 0)
                    if d < from_date or pc <= 0 or cl <= 0:
                        continue
                    if d == today and not today_final:
                        continue                      # today's candle is still forming
                    rows.append((d, symbol, round((cl - pc) / pc * 100.0, 4), cl, pc))
                if rows:
                    with get_db() as conn:
                        for r in rows:
                            conn.execute(
                                "INSERT INTO fno_daily_change (date, symbol, pct, close, prev_close) VALUES (?, ?, ?, ?, ?) "
                                "ON CONFLICT (date, symbol) DO UPDATE SET pct = excluded.pct, close = excluded.close, "
                                "prev_close = excluded.prev_close", r)
                        conn.commit()
            except urllib.error.HTTPError as e:
                st["failed"] += 1
                try:
                    body = e.read().decode()[:160]
                except Exception:
                    body = ""
                st["last_error"] = f"{symbol}: HTTP {e.code} {body}"
                print(f"[fno-rank] {st['last_error']}", flush=True)
                if e.code == 429:
                    time.sleep(2.0)                   # rate limited - back off a little
            except Exception as e:
                st["failed"] += 1
                st["last_error"] = f"{symbol}: {type(e).__name__}: {e}"
                print(f"[fno-rank] {st['last_error']}", flush=True)
            st["done"] += 1
        if st["ok"] > 0:                              # only remember a day as tried if Upstox actually answered
            st["attempted"].update(dates_wanted)
        st["state"], st["error"] = "done", None
    except Exception as e:
        st["state"], st["error"] = "error", f"{type(e).__name__}: {e}"
        print(f"[fno-rank] job failed: {e}", flush=True)


def _fno_ranks_for_date(date_str: str):
    """(universe_size, {symbol: gain_rank<=30}, {symbol: lose_rank<=30}, {symbol: sector strength}) from the stored table, or None."""
    with get_db() as conn:
        rows = conn.execute("SELECT symbol, pct FROM fno_daily_change WHERE date = ?", (date_str,)).fetchall()
    data = [(r["symbol"], float(r["pct"])) for r in rows if r["pct"] is not None]
    if len(data) < 0.85 * max(len(SECTOR_MAP) - 2, 1):     # too few stocks stored: not a usable ranking
        return None
    by_gain = sorted(data, key=lambda x: -x[1])
    by_lose = sorted(data, key=lambda x: x[1])
    return (len(data),
            {sym: i for i, (sym, _p) in enumerate(by_gain[:FNO_RANK_KEEP_TOP], 1)},
            {sym: i for i, (sym, _p) in enumerate(by_lose[:FNO_RANK_KEEP_TOP], 1)},
            _fno_sector_strength(data))


def _fno_sector_strength(data: list) -> dict:
    """{symbol: sector strength in percentage points} for one day. Strength = the average % change of the stock's
    sector WITHOUT the stock itself (a big mover would otherwise lift its own sector), minus the median % change
    of all F&O stocks that day, so +1.0 means the sector beat the market by one point. Sectors with a single
    stock have no value. Uses the full-day move, so it explains the day after the fact - it is not known at 9:20."""
    pcts = sorted(p for _s, p in data)
    n = len(pcts)
    if not n:
        return {}
    median = pcts[n // 2] if n % 2 else (pcts[n // 2 - 1] + pcts[n // 2]) / 2.0
    tot: dict[str, float] = {}
    cnt: dict[str, int] = {}
    for sym, p in data:
        sec = SECTOR_MAP.get(sym)
        if sec:
            tot[sec] = tot.get(sec, 0.0) + p
            cnt[sec] = cnt.get(sec, 0) + 1
    out = {}
    for sym, p in data:
        sec = SECTOR_MAP.get(sym)
        if sec and cnt.get(sec, 0) > 1:
            out[sym] = round((tot[sec] - p) / (cnt[sec] - 1) - median, 2)
    return out


@app.route("/api/fno-rank-history")
def api_fno_rank_history():
    """?dates=YYYY-MM-DD,YYYY-MM-DD,...  For each date: how every F&O stock ranked that day (top 30 gainers /
    losers, close vs previous close). Days not stored yet are fetched by a background job - poll until
    state != "running". Days that cannot be ranked (today before the close, holidays) come back covered=false."""
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    raw = [d.strip() for d in (request.args.get("dates") or "").split(",") if d.strip()]
    dates = []
    for d in raw[:40]:
        try:
            datetime.strptime(d, "%Y-%m-%d")
            dates.append(d)
        except ValueError:
            pass
    if not dates:
        return jsonify({"error": "dates must be a comma-separated list of YYYY-MM-DD"}), 400
    now_ist = datetime.utcnow() + IST_OFFSET
    today = now_ist.strftime("%Y-%m-%d")
    today_final = now_ist.weekday() >= 5 or _fno_rank_final_cutoff_ok(now_ist)
    st = _fno_rank_state
    try:
        days, missing = {}, []
        for d in dates:
            if d == today and not today_final:
                days[d] = {"covered": False, "reason": "today's ranking is final after 15:45 IST"}
                continue
            got = _fno_ranks_for_date(d)
            if got:
                days[d] = {"covered": True, "universe": got[0], "gain": got[1], "lose": got[2], "sector": got[3]}
            else:
                days[d] = {"covered": False, "reason": "not loaded yet"}
                if d not in st["attempted"]:
                    missing.append(d)
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    with _fno_rank_lock:
        if missing and st["state"] != "running":
            st.update(state="running", done=0, total=0, error=None)
            threading.Thread(target=_fno_rank_worker, args=(token, min(missing), list(missing)), daemon=True).start()
    return jsonify({"state": st["state"], "done": st["done"], "total": st["total"], "error": st["error"], "days": days,
                    "ok": st["ok"], "failed": st["failed"], "last_error": st["last_error"]})


# ---------------------------------------------------------------------------
# Sector % at 09:25 IST - a FIXED snapshot per day. For every F&O stock: close of the 09:20-09:25
# 5-minute candle vs the previous day's close; a sector's value is the average over its stocks.
# It is computed from candles, so past days work too, and it is stored once (it cannot change later).
# Shown next to the stock name on the dashboard and in the First Candle table.
# ---------------------------------------------------------------------------
SECTOR_0925_READY_AFTER = (9, 26)     # today's 09:20 candle is closed (and published) after this IST time
_sector0925_state: dict = {"state": "idle", "done": 0, "total": 0, "ok": 0, "failed": 0, "last_error": None, "attempted": set()}
_sector0925_lock = threading.Lock()
_sector0925_mem: dict = {}            # date -> {sector: pct}, only finished days (values never change)


def _sector0925_date_ready(date_str: str, now_ist: datetime) -> bool:
    today = now_ist.strftime("%Y-%m-%d")
    if date_str > today:
        return False
    return date_str < today or (now_ist.hour, now_ist.minute) >= SECTOR_0925_READY_AFTER


_sector0925_full_mem: dict = {}       # date -> {sector: {...}} once the day has flow figures too
_sector0925_partial: dict = {}        # date -> (time, rows): short-lived copy of days that are empty / still lack flow,
                                      # so dashboard polls do not hit the database every few seconds


def _sector_0925_full(date_str: str) -> dict:
    """{sector: {pct, n, buy_val, sell_val, buy_stocks, sell_stocks}} stored for the day, or {}.
    Cached in memory only when the flow figures are present (older rows get recalculated once)."""
    got = _sector0925_full_mem.get(date_str)
    if got:
        return got
    hit = _sector0925_partial.get(date_str)
    if hit and time.time() - hit[0] < 60:
        return hit[1]
    try:
        with get_db() as conn:
            rows = conn.execute("SELECT sector, pct, n, buy_val, sell_val, buy_stocks, sell_stocks FROM sector_0925 WHERE date = ?",
                                (date_str,)).fetchall()
    except Exception:
        return {}
    out = {r["sector"]: {"pct": float(r["pct"]) if r["pct"] is not None else None, "n": r["n"],
                         "buy_val": r["buy_val"], "sell_val": r["sell_val"],
                         "buy_stocks": r["buy_stocks"], "sell_stocks": r["sell_stocks"]} for r in rows}
    if out and all(v["buy_val"] is not None for v in out.values()):
        _sector0925_full_mem[date_str] = out
    else:
        _sector0925_partial[date_str] = (time.time(), out)
    return out


def _sector_0925_has_flow(date_str: str) -> bool:
    full = _sector_0925_full(date_str)
    return bool(full) and all(v["buy_val"] is not None for v in full.values())


def _sector_0925_load(date_str: str) -> dict:
    """{sector: pct} stored for the day, or {}."""
    return {k: v["pct"] for k, v in _sector_0925_full(date_str).items() if v["pct"] is not None}


# ---------------------------------------------------------------------------
# Sector NET-FLOW LEADERS. The 09:15-09:25 estimated net flow (Market EYE) is turned into a simple signal: the
# top N sectors with the biggest net BUYING (flow IN) and the top N with the biggest net SELLING (flow OUT).
# Alerts / Low Volume rows / Market EYE show it as a badge, it can be sorted on, and the sector filter (Settings)
# can use it as an entry gate (Buy needs a flow-IN sector, Sell needs a flow-OUT sector). Fixed for the day, like
# the 09:25 sector %. Reads only the already-stored sector_0925 rows - no extra Upstox calls.
# ---------------------------------------------------------------------------
FLOW_LEADER_MIN_STOCKS = 3        # a sector needs at least this many F&O stocks to count as a leader
_flow_cfg_cache: dict = {"t": 0.0, "v": None}


def _flow_cfg() -> dict:
    """{top_n, rank_by} from settings, cached 30 s so dashboard polls do not query the database each time."""
    c = _flow_cfg_cache
    if c["v"] is not None and time.time() - c["t"] < 30:
        return c["v"]
    try:
        top_n = max(1, min(5, int(get_setting("flow_leader_top_n", "2") or 2)))
    except (TypeError, ValueError):
        top_n = 2
    rank_by = "pct" if (get_setting("flow_leader_rank_by", "cr") or "cr") == "pct" else "cr"
    c["t"], c["v"] = time.time(), {"top_n": top_n, "rank_by": rank_by}
    return c["v"]


def get_sector_filter_mode() -> str:
    """pct = rank by 09:25-style % change (original), flow = net-flow leaders only, both = must pass both."""
    m = get_setting("sector_filter_mode", "pct") or "pct"
    return m if m in ("pct", "flow", "both") else "pct"


def _flow_leaders_calc(full: dict, top_n: int, rank_by: str) -> dict:
    """{sector: {cr, pct, n, side: in|out|None, rank, top_n}} from {sector: {n, buy_val, sell_val, ...}}.
    Ranked by net flow in rupees (rank_by=cr) or by flow % (rank_by=pct). Sectors with too few stocks are listed
    but never become leaders. Pure function (no database / network)."""
    rows = []
    for name, v in (full or {}).items():
        bv, sv = v.get("buy_val"), v.get("sell_val")
        if bv is None or sv is None:
            continue
        net, tot = bv - sv, bv + sv
        rows.append({"name": name, "n": v.get("n") or 0, "net": net,
                     "cr": round(net / 1e7, 1), "pct": round(net / tot * 100, 1) if tot > 0 else None})
    out = {r["name"]: {"cr": r["cr"], "pct": r["pct"], "n": r["n"], "side": None, "rank": None, "top_n": top_n}
           for r in rows}
    key = (lambda r: r["net"]) if rank_by == "cr" else (lambda r: r["pct"] if r["pct"] is not None else 0.0)
    elig = [r for r in rows if r["n"] >= FLOW_LEADER_MIN_STOCKS]
    ins = sorted((r for r in elig if r["net"] > 0), key=key, reverse=True)[:top_n]
    outs = sorted((r for r in elig if r["net"] < 0), key=key)[:top_n]
    for i, r in enumerate(ins, 1):
        out[r["name"]].update(side="in", rank=i)
    for i, r in enumerate(outs, 1):
        out[r["name"]].update(side="out", rank=i)
    return out


def _sector_flow_for_date(date_str: str) -> dict:
    full = _sector_0925_full(date_str)
    if not full or not all(v.get("buy_val") is not None for v in full.values()):
        return {}
    cfg = _flow_cfg()
    return _flow_leaders_calc(full, cfg["top_n"], cfg["rank_by"])


def _attach_sector_flow(items: list, date_str: str) -> None:
    """Adds 'sector_flow' = {cr, pct, side, rank, top_n} to each alert / row whose sector has flow figures.
    Call AFTER _attach_sector_0925 (that call starts the one-time calculation for a day that is missing)."""
    try:
        fl = _sector_flow_for_date(date_str)
    except Exception:
        fl = {}
    for a in items:
        a["sector_flow"] = fl.get(a.get("sector"))


# ---------------------------------------------------------------------------
# DAILY INSIDE BAR of the previous trading day. A stock whose previous daily candle sat inside the candle before it
# (high <= that high AND low >= that low - the same rule the 5-min chart uses) is coiled; a break of the inside bar's
# high (Buy) / low (Sell) WITH day volume above the average daily volume is the setup. Each alert row gets 'daily_ib'
# (shown as a badge on the Dashboard / Low Volume pages and as a column in First Candle). The daily candles come from
# the same Upstox daily endpoint as PDH/PDL; they are fetched in a background thread, once per stock per day.
# ---------------------------------------------------------------------------
_daily_ib_cache: dict = {}            # (symbol, date) -> ("ok", info | None) or ("err", time)
_daily_ib_lock = threading.Lock()
_daily_ib_busy: set = set()


def _daily_ib_calc(candles: list, date_str: str) -> dict | None:
    """The previous trading day (the newest candle dated before date_str) vs the one before it. Pure function."""
    rows = sorted(({"d": c[0][:10], "h": float(c[2]), "l": float(c[3])} for c in candles if c[0][:10] < date_str),
                  key=lambda r: r["d"], reverse=True)
    if len(rows) < 2:
        return None
    ib, mo = rows[0], rows[1]
    return {"is_ib": ib["h"] <= mo["h"] and ib["l"] >= mo["l"], "date": ib["d"], "ib_high": ib["h"], "ib_low": ib["l"],
            "mother_date": mo["d"], "mother_high": mo["h"], "mother_low": mo["l"]}


def _daily_ib_view(info: dict | None, category: str | None, day_high, day_low, last_px, day_vol_x) -> dict | None:
    """What one alert row shows: the inside-bar facts plus (when the day's prices are known) whether the inside bar's
    high (Buy) / low (Sell) has been broken, whether price is still beyond it, and whether day volume is above the
    average daily volume. Pure function."""
    if not info:
        return None
    out = dict(info)
    if not info["is_ib"] or category not in ("Buy", "Sell"):
        return out
    buy = category == "Buy"
    level = info["ib_high"] if buy else info["ib_low"]
    ext = day_high if buy else day_low
    broke = ext is not None and ((ext > level) if buy else (ext < level))
    out.update({
        "level": level, "broke": bool(broke),
        "holding": (last_px is not None and ((last_px > level) if buy else (last_px < level))) if broke else None,
        "vol_x": day_vol_x, "vol_ok": day_vol_x is not None and day_vol_x >= 1.0,
    })
    return out


def _daily_ib_worker(symbols: list, date_str: str, token: str) -> None:
    try:
        day = datetime.strptime(date_str, "%Y-%m-%d")
        to_d, from_d = (day - timedelta(days=1)).strftime("%Y-%m-%d"), (day - timedelta(days=14)).strftime("%Y-%m-%d")
        for sym in symbols:
            key = get_instrument_key(sym)
            if not key:
                _daily_ib_cache[(sym, date_str)] = ("ok", None)
                continue
            try:
                raw = _vol_fetch_candles(f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}/days/1/{to_d}/{from_d}", token)
                _daily_ib_cache[(sym, date_str)] = ("ok", _daily_ib_calc(raw or [], date_str))
            except Exception:
                _daily_ib_cache[(sym, date_str)] = ("err", time.time())
            time.sleep(0.12)
    finally:
        with _daily_ib_lock:
            _daily_ib_busy.difference_update((s, date_str) for s in symbols)


def _ib_lowest_vol(closed: list, ib_hm: str) -> tuple[bool | None, float | None]:
    """Is the inside-bar candle (start time ib_hm) the LOWEST-volume 5-min candle of the day so far? `closed` = the day's
    candles closed at that moment; the comparison covers the candles from LOWVOL_MIN_START (09:30, same as the Low Volume
    tab) and needs at least 4 of them, otherwise (None, None). Ties count as lowest. Also returns the candle's volume as a
    multiple of the day's average 5-min candle. Pure function."""
    win = [c for c in closed if c["hm"] >= LOWVOL_MIN_START]
    ib = next((c for c in win if c["hm"] == ib_hm), None)
    if ib is None or len(win) < 4 or not any(c["v"] > 0 for c in win):
        return None, None
    avg = sum(c["v"] for c in win) / len(win)
    return ib["v"] <= min(c["v"] for c in win), (round(ib["v"] / avg, 2) if avg else None)


_ib5_candles: dict = {}               # symbol -> (slot, closed candles)   today only
_ib5_busy: set = set()
_ib5_lock = threading.Lock()


def _ib5_view(closed_all: list, side: str, alert_ist: datetime) -> dict | None:
    """The badge data for ONE alert: the 5-min inside bar that the alert's breakout candle closed beyond, when that
    inside bar had the lowest volume of the day so far (as of the alert time). None otherwise. Pure function."""
    amin = alert_ist.hour * 60 + alert_ist.minute + alert_ist.second / 60.0
    closed = [c for c in closed_all if int(c["hm"][:2]) * 60 + int(c["hm"][3:]) + 5 <= amin - 3 / 60]
    lv = _ib_find_levels(closed, side)
    if not lv:
        return None
    low, x = _ib_lowest_vol(closed, lv["time"])
    if not low:
        return None
    return {"time": lv["time"], "bo_time": lv["bo_time"], "vol_x": x, "stop": lv["stop"]}


def _ib5_worker(symbols: list, token: str, slot: str, now_min: int, today: str) -> None:
    try:
        with ThreadPoolExecutor(max_workers=6) as pool:
            for s_, c in zip(symbols, pool.map(lambda s: _lowvol_closed_candles(s, token, slot, now_min, today), symbols)):
                if c is not None:
                    _ib5_candles[s_] = (slot, c)
    except Exception as e:
        print(f"[ib5] worker: {type(e).__name__}: {e}", flush=True)
    finally:
        with _ib5_lock:
            _ib5_busy.difference_update(symbols)


def _attach_ib5_lowvol(items: list, date_str: str, token: str | None) -> None:
    """Adds 'ib_lv' to every alert / row of TODAY: the 5-min inside bar before the breakout candle, when it had the lowest
    volume of the day so far (the badge on the Index page). Candles are fetched in the background (shared 5-minute cache with
    the Low Volume tab), so the badge appears on a following refresh and never slows a page."""
    now_ist = datetime.utcnow() + IST_OFFSET
    if date_str != now_ist.strftime("%Y-%m-%d") or not token:
        for a in items:
            a["ib_lv"] = None
        return
    eff = now_ist - timedelta(seconds=3)
    slot = _fno_movers_slot(now_ist)
    syms = {(a.get("symbol") or "").strip().upper() for a in items if a.get("symbol") and a.get("category") in ("Buy", "Sell")}
    with _ib5_lock:
        todo = [s_ for s_ in syms if (s_ not in _ib5_candles or _ib5_candles[s_][0] != slot) and s_ not in _ib5_busy]
        _ib5_busy.update(todo)
    if todo:
        threading.Thread(target=_ib5_worker, args=(todo, token, slot, eff.hour * 60 + eff.minute, date_str), daemon=True, name="ib5").start()
    for a in items:
        a["ib_lv"] = None
        sym = (a.get("symbol") or "").strip().upper()
        ent = _ib5_candles.get(sym)
        if not ent or a.get("category") not in ("Buy", "Sell"):
            continue
        try:
            t_ist = datetime.fromisoformat(a["created_at"]) + IST_OFFSET
            a["ib_lv"] = _ib5_view(ent[1], a["category"], t_ist)
        except Exception:
            a["ib_lv"] = None


def _attach_daily_ib(items: list, date_str: str, token: str | None) -> None:
    """Adds 'daily_ib' to every alert / row. Call AFTER _attach_volume_readings (it uses the row's fc / day_vol).
    Missing stocks are fetched in the background, so the badge appears on a following refresh, never blocks a page."""
    now_ist_ib = datetime.utcnow() + IST_OFFSET
    syms = {(a.get("symbol") or "").strip().upper() for a in items if a.get("symbol")}
    if token and syms:
        with _daily_ib_lock:
            todo = []
            for s_ in syms:
                ent = _daily_ib_cache.get((s_, date_str))
                if ((ent is None) or (ent[0] == "err" and time.time() - ent[1] > 300)) and (s_, date_str) not in _daily_ib_busy:
                    todo.append(s_)
            if todo:
                _daily_ib_busy.update((s_, date_str) for s_ in todo)
                threading.Thread(target=_daily_ib_worker, args=(todo, date_str, token), daemon=True, name="daily-ib").start()
    for a in items:
        sym = (a.get("symbol") or "").strip().upper()
        ent = _daily_ib_cache.get((sym, date_str))
        info = ent[1] if ent and ent[0] == "ok" else None
        fc = a.get("fc") or {}
        a["daily_ib"] = _daily_ib_view(info, a.get("category"), fc.get("day_high_px"), fc.get("day_low_px"),
                                       fc.get("last_px"), (a.get("day_vol") or {}).get("x_daily"))
        if a["daily_ib"] and a["daily_ib"].get("broke") and date_str == now_ist_ib.strftime("%Y-%m-%d") and fc:
            try:
                _ib_log_note(date_str, sym, a.get("category"), a["daily_ib"], fc, (a.get("day_vol") or {}).get("x_daily"), now_ist_ib)
            except Exception as e:
                print(f"[ib-log] note failed: {type(e).__name__}: {e}", flush=True)


_ib_log_state: dict = {}              # (date, symbol, category) -> live state of one noted break
_ib_log_lock = threading.Lock()


def _ib_log_note(date_str: str, sym: str, cat: str, view: dict, fc: dict, vol_x, now_ist: datetime) -> None:
    """Writes down a previous-day inside-bar break the first time it is seen today: the time, the price and the day volume
    (vs average) at that moment, and later the time / price when volume first reaches the average, plus the high, low and
    last price after the break. Called from _attach_daily_ib for today's rows (Dashboard, Low Volume, background loop).
    The time is when the APP noticed it, so it can be a few minutes after the actual break (it reads 5-min candles)."""
    px = fc.get("last_px")
    if px is None:
        return
    key = (date_str, sym, cat)
    hhmmss = now_ist.strftime("%H:%M:%S")
    vol_ok = bool(view.get("vol_ok"))
    with _ib_log_lock:
        st = _ib_log_state.get(key)
        if st is None:
            st = _ib_log_state[key] = {"new": True, "dirty": True, "flushed": 0.0, "first_seen": hhmmss, "price_seen": px,
                                       "vol_x_seen": vol_x, "vol_ok_seen": 1 if vol_ok else 0,
                                       "vol_ok_time": hhmmss if vol_ok else None, "vol_ok_price": px if vol_ok else None,
                                       "vol_ok_x": vol_x if vol_ok else None, "max_px": px, "min_px": px, "last_px": px,
                                       "last_time": hhmmss, "level": view.get("level"), "ib_date": view.get("date")}
        else:
            if vol_ok and st["vol_ok_time"] is None:
                st.update(vol_ok_time=hhmmss, vol_ok_price=px, vol_ok_x=vol_x, dirty=True)
            if px != st["last_px"] or px > st["max_px"] or px < st["min_px"]:
                st.update(max_px=max(st["max_px"], px), min_px=min(st["min_px"], px), last_px=px, last_time=hhmmss, dirty=True)
        if not st["dirty"] or time.time() - st["flushed"] < 60:
            return
        row = dict(st)
        st["dirty"], st["flushed"], was_new = False, time.time(), st["new"]
        st["new"] = False
    try:
        with get_db() as conn:
            if was_new:
                conn.execute("INSERT INTO ib_break_log (date, symbol, category, ib_date, level, first_seen, price_seen, vol_x_seen, "
                             "vol_ok_seen, vol_ok_time, vol_ok_price, vol_ok_x, max_px, min_px, last_px, last_time) "
                             "VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT (date, symbol, category) DO NOTHING",
                             (date_str, sym, cat, row["ib_date"], row["level"], row["first_seen"], row["price_seen"], row["vol_x_seen"],
                              row["vol_ok_seen"], row["vol_ok_time"], row["vol_ok_price"], row["vol_ok_x"], row["max_px"],
                              row["min_px"], row["last_px"], row["last_time"]))
            # the first note may already exist from before a restart: keep ITS first-seen fields, only move the live ones
            conn.execute("UPDATE ib_break_log SET max_px = GREATEST(COALESCE(max_px, ?), ?), min_px = LEAST(COALESCE(min_px, ?), ?), "
                         "last_px = ?, last_time = ?, "
                         "vol_ok_time = COALESCE(vol_ok_time, ?), vol_ok_price = COALESCE(vol_ok_price, ?), vol_ok_x = COALESCE(vol_ok_x, ?) "
                         "WHERE date = ? AND symbol = ? AND category = ?",
                         (row["max_px"], row["max_px"], row["min_px"], row["min_px"], row["last_px"], row["last_time"],
                          row["vol_ok_time"], row["vol_ok_price"], row["vol_ok_x"], date_str, sym, cat))
    except Exception as e:
        print(f"[ib-log] write failed: {type(e).__name__}: {e}", flush=True)
        with _ib_log_lock:
            st["dirty"], st["new"] = True, was_new


def _ib_log_loop() -> None:
    """Keeps the notes going while the market is open even if no page is open: every minute it runs today's Buy / Sell
    alerts through the same readings the Dashboard uses (which also notes any previous-day inside-bar break)."""
    while True:
        try:
            if _is_market_hours_ist() and (datetime.utcnow() + IST_OFFSET).strftime("%H:%M") >= "09:20":
                token = get_setting("upstox_access_token")
                today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
                if token:
                    items = [{"symbol": (a.get("symbol") or "").strip().upper(), "category": categorize(a)}
                             for a in _alerts_for_ist_date(today)]
                    items = [i for i in items if i["symbol"] and i["category"] in ("Buy", "Sell")]
                    if items:
                        _attach_volume_readings(items, token, True)
                        _attach_daily_ib(items, today, token)
        except Exception as e:
            print(f"[ib-log] loop: {type(e).__name__}: {e}", flush=True)
        time.sleep(60)


_ib_log_thread_started = False


def ensure_ib_log_loop_started() -> None:
    global _ib_log_thread_started
    if _ib_log_thread_started:
        return
    _ib_log_thread_started = True
    threading.Thread(target=_ib_log_loop, daemon=True, name="ib-log").start()


def _flow_qualifies(symbol: str, category: str) -> bool:
    """Entry gate: Buy needs a flow-IN leader sector, Sell a flow-OUT leader sector (today's figures).
    False while the flow is not calculated yet (after 09:26 IST) - never opens a trade blind."""
    sides = get_setting("flow_gate_sides", "both") or "both"       # both | buy | sell: which alerts the flow rule applies to
    if (sides == "buy" and category != "Buy") or (sides == "sell" and category != "Sell"):
        return True
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    fl = _sector_flow_for_date(today).get(get_sector(symbol))
    return bool(fl) and fl["side"] == ("in" if category == "Buy" else "out")


def _flow_history_calc(sec_by_date: dict, pct_by_date: dict, top_n: int, rank_by: str, movers_n: int = 10) -> dict:
    """Does the net-flow signal work? For every day with both the 09:25 flow and a stored full-day F&O ranking:
    the leader sectors' stocks, their average day % and how many ended in the day's top-N gainers (flow IN) /
    losers (flow OUT), against what chance alone would give. Pure function."""
    days = []
    for d in sorted(sec_by_date, reverse=True):
        pcts = pct_by_date.get(d)
        if not pcts or len(pcts) < 100:
            continue
        lead = _flow_leaders_calc(sec_by_date[d], top_n, rank_by)
        ordered = sorted(pcts.items(), key=lambda kv: kv[1])
        losers = {s for s, _ in ordered[:movers_n]}
        gainers = {s for s, _ in ordered[-movers_n:]}
        mkt = sum(pcts.values()) / len(pcts)
        day = {"date": d, "universe": len(pcts), "mkt_avg": round(mkt, 2)}
        for side, top_set in (("in", gainers), ("out", losers)):
            secs = sorted((n for n, v in lead.items() if v["side"] == side), key=lambda n: lead[n]["rank"])
            stocks = [sym for sym, sec in SECTOR_MAP.items() if sec in secs and sym in pcts]
            vals = [pcts[x] for x in stocks]
            day[side] = {"sectors": secs, "stocks": len(stocks),
                         "avg_pct": round(sum(vals) / len(vals), 2) if vals else None,
                         "in_top": sum(1 for x in stocks if x in top_set)}
        days.append(day)
    agg = {}
    for side in ("in", "out"):
        n_st = sum(x[side]["stocks"] for x in days)
        hit = sum(x[side]["in_top"] for x in days)
        exp = sum(x[side]["stocks"] * movers_n / x["universe"] for x in days)
        w = [(x[side]["avg_pct"] - x["mkt_avg"], x[side]["stocks"]) for x in days if x[side]["avg_pct"] is not None]
        beat = (sum(1 for e, _ in w if (e > 0 if side == "in" else e < 0)) / len(w) * 100) if w else None
        agg[side] = {"stocks": n_st, "in_top": hit, "expected": round(exp, 1),
                     "lift": round(hit / exp, 2) if exp > 0 else None,
                     "edge_vs_market_pp": round(sum(e for e, _ in w) / len(w), 2) if w else None,
                     "days_right_pct": round(beat, 0) if beat is not None else None}
    return {"days": days, "summary": agg, "top_n": top_n, "rank_by": rank_by, "movers_n": movers_n}


def _sector_0925_worker(token: str, dates: list) -> None:
    st = _sector0925_state
    try:
        now_ist = datetime.utcnow() + IST_OFFSET
        today = now_ist.strftime("%Y-%m-%d")
        dates = sorted(set(dates))
        past = [d for d in dates if d < today]
        universe = _fno_universe()
        st["total"], st["done"], st["ok"], st["failed"], st["last_error"] = len(universe), 0, 0, 0, None
        if not universe:
            st["last_error"] = "no F&O symbols resolved to an Upstox instrument key"
        sums: dict = {d: {} for d in dates}        # date -> {sector: [total, count]}
        flows: dict = {d: {} for d in dates}       # date -> {sector: [buy_value, sell_value, buy_stocks, sell_stocks]}
        hdr = lambda: {"Accept": "application/json", "User-Agent": BROWSER_USER_AGENT, "Authorization": f"Bearer {_mkt_token(token)}"}

        def get_candles(url: str) -> list:
            req = urllib.request.Request(url, headers=hdr())
            with urllib.request.urlopen(req, timeout=15) as resp:
                return ((json.loads(resp.read().decode()).get("data") or {}).get("candles")) or []

        for symbol, key in universe:
            sector = SECTOR_MAP.get(symbol)
            if not sector:
                st["done"] += 1
                continue
            q = urllib.parse.quote(key, safe="|")
            try:
                daily = sorted(get_candles(f"https://api.upstox.com/v3/historical-candle/{q}/days/1/{dates[-1]}/"
                                           f"{(datetime.strptime(dates[0], '%Y-%m-%d') - timedelta(days=10)).strftime('%Y-%m-%d')}"),
                               key=lambda c: c[0])
                five = []
                if past:
                    five += get_candles(f"https://api.upstox.com/v3/historical-candle/{q}/minutes/5/{past[-1]}/{past[0]}")
                if today in dates:
                    five += get_candles(f"https://api.upstox.com/v3/historical-candle/intraday/{q}/minutes/5")
                st["ok"] += 1
                closes = [(c[0][:10], float(c[4] or 0)) for c in daily]
                at_0920 = {c[0][:10]: float(c[4] or 0) for c in five if c[0][11:16] == "09:20"}
                early: dict = {}
                for c in five:
                    if c[0][11:16] in ("09:15", "09:20"):
                        e = early.setdefault(c[0][:10], [0.0, 0.0, 0.0])
                        b, sv = _directional_pressure(c[2], c[3], c[4], c[5])
                        e[0] += b
                        e[1] += sv
                        e[2] = float(c[4] or 0)          # price of the latest of the two candles
                for d in dates:
                    if d in early and early[d][2] > 0:
                        eb, es, ep = early[d]
                        fl = flows[d].setdefault(sector, [0.0, 0.0, 0, 0])
                        fl[0] += eb * ep
                        fl[1] += es * ep
                        fl[2] += 1 if eb > es else 0
                        fl[3] += 1 if es > eb else 0
                for d in dates:
                    px = at_0920.get(d)
                    prev = next((cl for dd, cl in reversed(closes) if dd < d and cl > 0), None)
                    if px and px > 0 and prev:
                        t = sums[d].setdefault(sector, [0.0, 0])
                        t[0] += (px - prev) / prev * 100.0
                        t[1] += 1
            except urllib.error.HTTPError as e:
                st["failed"] += 1
                st["last_error"] = f"{symbol}: HTTP {e.code}"
                if e.code == 429:
                    time.sleep(2.0)
            except Exception as e:
                st["failed"] += 1
                st["last_error"] = f"{symbol}: {type(e).__name__}: {e}"
            st["done"] += 1
            time.sleep(0.1)
        stored = 0
        with get_db() as conn:
            for d, secs in sums.items():
                for sector, (tot, n) in secs.items():
                    if n > 0:
                        fl = flows[d].get(sector, [0.0, 0.0, 0, 0])
                        conn.execute(
                            "INSERT INTO sector_0925 (date, sector, pct, n, buy_val, sell_val, buy_stocks, sell_stocks) "
                            "VALUES (?, ?, ?, ?, ?, ?, ?, ?) "
                            "ON CONFLICT (date, sector) DO UPDATE SET pct = excluded.pct, n = excluded.n, "
                            "buy_val = excluded.buy_val, sell_val = excluded.sell_val, "
                            "buy_stocks = excluded.buy_stocks, sell_stocks = excluded.sell_stocks",
                            (d, sector, round(tot / n, 2), n, fl[0], fl[1], fl[2], fl[3]))
                        stored += 1
            conn.commit()
        for d in dates:
            _sector0925_mem.pop(d, None)
            _sector0925_full_mem.pop(d, None)
            _sector0925_partial.pop(d, None)
        if st["ok"] > 0:
            st["attempted"].update(dates)           # only remember a day as tried if Upstox answered
        st["state"] = "done"
    except Exception as e:
        st["state"] = "error"
        st["last_error"] = f"{type(e).__name__}: {e}"
        print(f"[sector-0925] job failed: {e}", flush=True)


def _sector_0925_for_dates(dates: list, token: str | None) -> dict:
    """{date: {sector: pct}} for the days already stored; starts one background job for the days that are
    missing and ready (never blocks the request)."""
    now_ist = datetime.utcnow() + IST_OFFSET
    out, missing = {}, []
    for d in dates:
        got = _sector_0925_load(d)
        out[d] = got
        if not _sector_0925_has_flow(d) and _sector0925_date_ready(d, now_ist) and d not in _sector0925_state["attempted"]:
            missing.append(d)
    if missing and token and _feature_on("sector_925"):
        with _sector0925_lock:
            if _sector0925_state["state"] != "running":
                _sector0925_state["state"] = "running"
                threading.Thread(target=_sector_0925_worker, args=(token, missing), daemon=True).start()
    return out


def _attach_fno_rank(items: list, token: str | None, is_today: bool) -> None:
    """Adds 'fno_rank' = {type: gain|lose, rank, pct, as_of} to alerts whose stock is among today's top F&O
    gainers / losers (same snapshot as the First Candle page). Uses the cached snapshot and refreshes it in a
    background thread, so a dashboard poll never waits on Upstox."""
    if not is_today or not _feature_on("fno_rank"):
        return
    c = _fno_movers_cache
    try:
        now_ist = datetime.utcnow() + IST_OFFSET
        if (token and (c["data"] is None or c["slot"] != _fno_movers_slot(now_ist))
                and time.time() >= c["retry_after"] and not _fno_movers_lock.locked()):
            threading.Thread(target=get_fno_movers_cached, args=(token,), daemon=True).start()
    except Exception:
        pass
    data = c["data"]
    if not data or data.get("status") != "ok":
        return
    m = {}
    for g in data.get("gainers") or []:
        m[g["symbol"]] = {"type": "gain", "rank": g["rank"], "pct": g["pct"], "as_of": data.get("as_of")}
    for l in data.get("losers") or []:
        m[l["symbol"]] = {"type": "lose", "rank": l["rank"], "pct": l["pct"], "as_of": data.get("as_of")}
    for a in items:
        a["fno_rank"] = m.get((a.get("symbol") or "").strip().upper())


# ON/OFF switches for the optional background / data features (Market EYE page). Default ON. Cached in memory so
# dashboard polls do not query the database for them; the cache is updated the moment a switch is flipped.
FEATURE_SWITCHES = {
    "oi_trend": "OI trend chips on the dashboard (reads futures OI every ~20 s)",
    "oi_snapshot": "Daily ~09:26 OI snapshot of all F&O futures (writes to the database once a day)",
    "sector_925": "Sector % / flow at 09:25 (calculated from 5-min candles of all F&O stocks)",
    "fno_rank": "Top F&O gainers / losers rank on the dashboard",
    "preopen_context": "Pre-open context: nightly build of sector rotation, stage, breadth and volume spikes (after 16:00 IST)",
}
_feature_flags: dict = {"t": 0.0, "v": {}}


def _feature_on(name: str) -> bool:
    now = time.time()
    if now - _feature_flags["t"] > 120:
        try:
            with get_db() as conn:
                rows = conn.execute("SELECT key, value FROM settings WHERE key LIKE 'feat_%'").fetchall()
            _feature_flags["v"] = {r["key"][5:]: (r["value"] != "off") for r in rows}
        except Exception:
            pass
        _feature_flags["t"] = now
    return _feature_flags["v"].get(name, True)


def _free_feature_memory(name: str) -> None:
    if name == "oi_trend":
        _oi_prev["map"] = {}
        _oi_open["map"] = {}
        _oi_latest["map"] = {}
        _oi_quote_cache["data"] = {}
    elif name == "sector_925":
        _sector0925_mem.clear()
        _sector0925_full_mem.clear()
        _sector0925_partial.clear()
    elif name == "fno_rank":
        _fno_movers_cache["data"] = None
    elif name == "preopen_context":
        _preopen_mem["payload"] = None
    gc.collect()


_oi_open: dict = {"date": None, "map": {}}      # symbol -> OI shown by the 09:15 candle (nearest future)
_oi_latest: dict = {"t": 0.0, "map": {}}        # symbol -> most recent OI
_oi_trend_running = False


def _oi_trend_job(token: str, symbols: list, today: str) -> None:
    """Background: fills previous-day OI and the 09:15 OI once per symbol, then refreshes the latest OI in one batch."""
    global _oi_trend_running
    try:
        if _oi_prev["date"] != today:
            _oi_prev["date"], _oi_prev["map"] = today, {}
        if _oi_open["date"] != today:
            _oi_open["date"], _oi_open["map"] = today, {}
        frm = (datetime.strptime(today, "%Y-%m-%d") - timedelta(days=10)).strftime("%Y-%m-%d")

        def candles(url: str) -> list:
            req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": BROWSER_USER_AGENT,
                                                       "Authorization": f"Bearer {_mkt_token(token)}"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                return ((json.loads(resp.read().decode()).get("data") or {}).get("candles")) or []

        for sym in symbols:
            key = _fut_key(sym, today)
            if not key:
                continue
            q = urllib.parse.quote(key, safe="|")
            try:
                if sym not in _oi_prev["map"]:
                    prev = [c for c in sorted(candles(f"https://api.upstox.com/v3/historical-candle/{q}/days/1/{today}/{frm}"),
                                              key=lambda c: c[0]) if c[0][:10] < today and len(c) >= 7]
                    if prev:
                        _oi_prev["map"][sym] = float(prev[-1][6] or 0)
                    time.sleep(0.1)
                if sym not in _oi_open["map"]:
                    for c in sorted(candles(f"https://api.upstox.com/v3/historical-candle/intraday/{q}/minutes/5"), key=lambda c: c[0]):
                        if c[0][11:16] == "09:15" and len(c) >= 7 and c[6]:
                            _oi_open["map"][sym] = float(c[6])
                            break
                    time.sleep(0.1)
            except urllib.error.HTTPError as e:
                if e.code == 429:
                    time.sleep(2.0)
            except Exception:
                pass
        for sym, qd in _oi_quotes(symbols, token, today, with_spot=True).items():
            if qd.get("oi") is not None:
                _oi_latest["map"][sym] = float(qd["oi"])
            if qd.get("ltp") is not None:
                _fut_spot["map"][sym] = {
                    "fut_ltp": qd.get("ltp"), "fut_pct": qd.get("price_pct"),
                    "spot_ltp": qd.get("spot_ltp"), "spot_pct": qd.get("spot_pct"),
                    "expiry": next((e for e, k in _futures_cache.get(sym, []) if e >= today), None)}
        _fut_spot["t"] = time.time()
        _oi_latest["t"] = time.time()
    except Exception as e:
        print(f"[oi-trend] {type(e).__name__}: {e}", flush=True)
    finally:
        _oi_trend_running = False


def _attach_oi_trend(items: list, token: str | None, is_today: bool) -> None:
    """Adds 'oi_trend' = {open_pct, now_pct, dir} to today's alerts: OI change vs the previous day at the 09:15
    candle and now, and whether it is rising or falling since. Reads memory only; refreshes in a background thread
    every ~20 s during market hours, so a dashboard poll never waits on Upstox."""
    global _oi_trend_running
    if not is_today or not token or not _feature_on("oi_trend"):
        return
    try:
        now_ist = datetime.utcnow() + IST_OFFSET
        today = now_ist.strftime("%Y-%m-%d")
        if not _futures_cache:
            return                      # futures list comes with the instrument master; never start a load from a poll
        syms = sorted({(a.get("symbol") or "").strip().upper() for a in items} & set(_futures_cache))
        in_hours = now_ist.weekday() < 5 and "09:15" <= now_ist.strftime("%H:%M") <= "15:45"
        missing = [x for x in syms if x not in _oi_prev["map"] or x not in _oi_open["map"] or x not in _oi_latest["map"]]
        fresh = time.time() - _oi_latest["t"] < 20
        if syms and not _oi_trend_running and (missing or (in_hours and not fresh)) and (in_hours or missing):
            _oi_trend_running = True
            threading.Thread(target=_oi_trend_job, args=(token, syms, today), daemon=True).start()
    except Exception:
        pass
    for a in items:
        sym = (a.get("symbol") or "").strip().upper()
        prev, op, lt = _oi_prev["map"].get(sym), _oi_open["map"].get(sym), _oi_latest["map"].get(sym)
        if not prev or lt is None:
            continue
        now_pct = round((lt - prev) / prev * 100, 2)
        open_pct = round((op - prev) / prev * 100, 2) if op else None
        d = "flat" if open_pct is None or abs(now_pct - open_pct) < 0.05 else ("up" if now_pct > open_pct else "down")
        a["oi_trend"] = {"open_pct": open_pct, "now_pct": now_pct, "dir": d}


_fut_spot: dict = {"t": 0.0, "map": {}}      # SYMBOL -> nearest future + spot prices, refreshed by _oi_trend_job (~20 s)


# Lot value ("turnover volume" as the user defines it): F&O lot size x price = the notional rupee value of one lot.
# Lot sizes come from the option chain already loaded from the Upstox instrument master (nearest upcoming expiry).
_lot_map_cache: dict = {"src": None, "map": {}}
_lot_master_kick = {"started": False}


def _lot_size_for(symbol: str):
    chains = _option_chain_cache
    if not chains:
        # Instrument master not loaded yet (first minutes after a restart): load it once in the background,
        # never inside a page request.
        if not _lot_master_kick["started"]:
            _lot_master_kick["started"] = True
            threading.Thread(target=_load_instrument_master, daemon=True).start()
        return None
    if _lot_map_cache["src"] is not chains:
        today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
        m = {}
        for sym, contracts in chains.items():
            upcoming = [c for c in contracts if c["expiry"] >= today]
            pool = upcoming or contracts
            if pool:
                nearest = min(c["expiry"] for c in pool)
                m[sym] = next(c["lot_size"] for c in pool if c["expiry"] == nearest)
        _lot_map_cache["map"], _lot_map_cache["src"] = m, chains
    return _lot_map_cache["map"].get((symbol or "").strip().upper())


# ---- "Rule of 16" for stocks: ATM implied volatility / 16 = the expected one-day move in %. ----
# India VIX only describes the Nifty basket; a stock needs its OWN at-the-money IV (one option-chain call per stock,
# cached; fetched in a background thread so no page request ever waits on it).
RANGE16_TTL_SECONDS = 1800
RANGE16_MIN_DAYS_TO_EXPIRY = 6        # an expiry closer than this gives distorted IV prints - use the next one
_range16_cache: dict = {}             # symbol -> {"date", "at", "iv", "expiry"}
_range16_pending: set = set()
_range16_lock = threading.Lock()
_range16_busy = False
_atm_iv_master_lock = threading.Lock()


def _fetch_atm_iv(symbol: str, token: str, today: str) -> dict | None:
    key = get_instrument_key(symbol)
    if not _option_chain_cache:
        with _atm_iv_master_lock:                 # one thread loads the instrument master, the others wait for it
            if not _option_chain_cache:
                _load_instrument_master()
    contracts = _option_chain_cache.get(symbol.upper())
    if not key or not contracts:
        return None
    expiries = sorted({c["expiry"] for c in contracts if c["expiry"] >= today})
    if not expiries:
        return None
    today_d = datetime.strptime(today, "%Y-%m-%d")
    far = [e for e in expiries if (datetime.strptime(e, "%Y-%m-%d") - today_d).days >= RANGE16_MIN_DAYS_TO_EXPIRY]
    expiry = (far or expiries)[0]
    url = "https://api.upstox.com/v2/option/chain?" + urllib.parse.urlencode({"instrument_key": key, "expiry_date": expiry})
    req = urllib.request.Request(url, headers={
        "Authorization": f"Bearer {_mkt_token(token)}", "Accept": "application/json", "User-Agent": BROWSER_USER_AGENT})
    with urllib.request.urlopen(req, timeout=15) as resp:
        data = json.loads(resp.read().decode()).get("data") or []
    return _atm_iv_from_chain(data, expiry)


def _atm_iv_from_chain(data: list, expiry: str) -> dict | None:
    """ATM IV = the average of the call and put IV at the strike nearest the spot (percent, e.g. 31.2)."""
    spot = next((r["underlying_spot_price"] for r in data if r.get("underlying_spot_price")), None)
    if not spot:
        return None
    rows = [r for r in data if r.get("strike_price") is not None]
    for r in sorted(rows, key=lambda r: abs(r["strike_price"] - spot))[:4]:       # nearest strikes first
        ivs = []
        for side in ("call_options", "put_options"):
            iv = ((r.get(side) or {}).get("option_greeks") or {}).get("iv")
            if iv and iv > 0:
                ivs.append(float(iv))
        if ivs:
            iv = sum(ivs) / len(ivs)
            return {"iv": round(iv * 100 if iv < 3 else iv, 2), "expiry": expiry, "spot": float(spot)}
    return None


def _range16_worker(token: str, today: str) -> None:
    global _range16_busy
    try:
        while True:
            with _range16_lock:
                if not _range16_pending:
                    break
                sym = _range16_pending.pop()
            try:
                got = _fetch_atm_iv(sym, token, today)
                if got:
                    _range16_cache[sym] = {"date": today, "at": time.monotonic(), **got}
            except urllib.error.HTTPError as e:
                if e.code == 429:
                    time.sleep(2.0)
            except Exception as e:
                print(f"[range16] {sym}: {type(e).__name__}: {e}", flush=True)
            time.sleep(0.15)
    finally:
        _range16_busy = False


def _range16_for(symbol: str, price, prev_close, token: str, today: str) -> dict | None:
    """The stock's Rule-of-16 range for today (from the previous close), or None while its IV is still loading."""
    global _range16_busy
    sym = (symbol or "").strip().upper()
    hit = _range16_cache.get(sym)
    fresh = hit and hit["date"] == today and time.monotonic() - hit["at"] < RANGE16_TTL_SECONDS
    if not fresh and token:
        with _range16_lock:
            _range16_pending.add(sym)
            if not _range16_busy:
                _range16_busy = True
                threading.Thread(target=_range16_worker, args=(token, today), daemon=True).start()
    if not hit or hit["date"] != today or not prev_close:
        return None
    pct = hit["iv"] / 16.0
    pts = prev_close * pct / 100.0
    out = {"iv": hit["iv"], "pct": round(pct, 2), "pts": round(pts, 2), "prev_close": round(prev_close, 2),
           "lower": round(prev_close - pts, 2), "upper": round(prev_close + pts, 2), "expiry": hit["expiry"]}
    try:
        px = float(price or 0)
    except (TypeError, ValueError):
        px = 0
    if px > 0 and pts > 0:
        out["move_x"] = round((px - prev_close) / pts, 2)       # signed: how many expected-moves from the previous close
    return out


def _attach_range16(items: list, token: str) -> None:
    """Adds 'range16' to each row: ATM IV / 16 as the expected one-day move, its upper/lower levels, and where
    the row's price sits against them (move_x; beyond +-1 = outside the 1-standard-deviation band)."""
    try:
        today = _ist_today_str()
        prev = _get_prev_closes(token) or {}
        for a in items:
            sym = (a.get("symbol") or "").strip().upper()
            r = _range16_for(sym, a.get("trigger_price"), prev.get(sym), token, today)
            if r:
                a["range16"] = r
    except Exception as e:
        print(f"[range16] attach failed: {type(e).__name__}: {e}", flush=True)
    _attach_gamma(items, token)


# ---- "Gamma setup" chip (display only - never gates an entry or an exit) ----
# How close a stock option expiry is to the "gamma blast" regime, and how loaded that expiry looks. Adapted from the
# open-source GammaGEX (aakash-code/GammaGEX; Upstox via OpenAlgo): call/put OI wall concentration and distance of
# price to the wall, plus GAMMA_TERMINAL's idea of gating everything on days to expiry. The weights and thresholds
# below are DEFAULTS, not tested on NSE stock options - judge them against what you see before trusting them.
GAMMA_MAX_DTE = 2                       # calendar days; further from expiry the chip is simply not shown
GAMMA_DTE_GATE = {0: 1.0, 1: 0.6, 2: 0.3}
GAMMA_TTL_SECONDS = 300
GAMMA_LEVEL_CAP = 0.30                  # ATM delta shift per 1% move that counts as "fully loaded"
GAMMA_WALL_NEAR_PCT = 3.0               # a wall this far (or further) from price adds nothing
GAMMA_WALL_SHARE_CAP = 0.30             # one strike holding this share of a side's OI counts as fully concentrated
_gamma_cache: dict = {}                 # symbol -> {"date", "at", "dte", "expiry", "chain": dict | None}
_gamma_pending: set = set()
_gamma_lock = threading.Lock()
_gamma_busy = False


def _gamma_side(r: dict, side: str, field: str):
    return ((r.get(side) or {}).get("option_greeks") or {}).get(field) if field == "gamma" else \
        ((r.get(side) or {}).get("market_data") or {}).get(field)


def _gamma_chain_summary(data: list) -> dict | None:
    """One option-chain response (one expiry) -> the numbers the chip needs. Pure calculation."""
    rows = [r for r in data if r.get("strike_price") is not None]
    spot = next((float(r["underlying_spot_price"]) for r in data if r.get("underlying_spot_price")), None)
    if not rows or not spot:
        return None
    atm = min(rows, key=lambda r: abs(float(r["strike_price"]) - spot))
    gs = []
    for side in ("call_options", "put_options"):
        g = _gamma_side(atm, side, "gamma")
        if g is not None and float(g) > 0:
            gs.append(float(g))
    gamma_atm = (sum(gs) / len(gs)) if gs else None
    call_oi, put_oi = {}, {}
    for r in rows:
        k = float(r["strike_price"])
        co, po = _gamma_side(r, "call_options", "oi"), _gamma_side(r, "put_options", "oi")
        if co:
            call_oi[k] = float(co)
        if po:
            put_oi[k] = float(po)
    tot_c, tot_p = sum(call_oi.values()), sum(put_oi.values())
    up = {k: v for k, v in call_oi.items() if k >= spot}
    dn = {k: v for k, v in put_oi.items() if k <= spot}
    out = {"spot": spot, "atm_strike": float(atm["strike_price"]), "gamma_atm": gamma_atm,
           "delta_shift_1pct": (gamma_atm * spot * 0.01) if gamma_atm else None,
           "pcr": round(tot_p / tot_c, 2) if tot_c > 0 else None}
    if up and tot_c > 0:
        k = max(up, key=up.get)
        out["call_wall"] = {"strike": k, "dist_pct": round((k - spot) / spot * 100.0, 2), "share": round(up[k] / tot_c, 3)}
    if dn and tot_p > 0:
        k = max(dn, key=dn.get)
        out["put_wall"] = {"strike": k, "dist_pct": round((spot - k) / spot * 100.0, 2), "share": round(dn[k] / tot_p, 3)}
    return out


def _gamma_score(chain: dict | None, dte: int, category: str) -> dict | None:
    """The 0-100 setup score for one alert. Buy looks at the call wall above price, Sell at the put wall below it.
    score = days-to-expiry gate x (50% how fast delta moves, 30% how close the wall is, 20% how concentrated it is)."""
    gate = GAMMA_DTE_GATE.get(dte)
    if not chain or not gate or category not in ("Buy", "Sell") or chain.get("delta_shift_1pct") is None:
        return None                                     # no gamma in the chain: do not guess from the wall alone
    wall = chain.get("call_wall" if category == "Buy" else "put_wall")
    level = min(1.0, (chain.get("delta_shift_1pct") or 0.0) / GAMMA_LEVEL_CAP)
    prox = max(0.0, 1.0 - abs(wall["dist_pct"]) / GAMMA_WALL_NEAR_PCT) if wall else 0.0
    conc = min(1.0, wall["share"] / GAMMA_WALL_SHARE_CAP) if wall else 0.0
    raw = 0.5 * level + 0.3 * prox + 0.2 * conc
    return {"score": int(round(100.0 * gate * raw)), "dte": dte,
            "gamma_1pct": round(chain["delta_shift_1pct"], 3) if chain.get("delta_shift_1pct") else None,
            "wall_side": "call" if category == "Buy" else "put",
            "wall_strike": wall["strike"] if wall else None, "wall_dist_pct": wall["dist_pct"] if wall else None,
            "wall_share_pct": round(wall["share"] * 100.0, 1) if wall else None, "pcr": chain.get("pcr")}


def _gamma_nearest_expiry(symbol: str, today: str):
    contracts = _option_chain_cache.get((symbol or "").upper())
    if not contracts:
        return None, None
    ex = sorted({c["expiry"] for c in contracts if c["expiry"] >= today})
    if not ex:
        return None, None
    return ex[0], (datetime.strptime(ex[0], "%Y-%m-%d") - datetime.strptime(today, "%Y-%m-%d")).days


def _gamma_fetch(symbol: str, token: str, today: str, force: bool = False) -> dict:
    if not _option_chain_cache:
        with _atm_iv_master_lock:
            if not _option_chain_cache:
                _load_instrument_master()
    expiry, dte = _gamma_nearest_expiry(symbol, today)
    rec = {"date": today, "at": time.monotonic(), "dte": dte, "expiry": expiry, "chain": None}
    key = get_instrument_key(symbol)
    if not key or expiry is None or (dte > GAMMA_MAX_DTE and not force):
        return rec                                      # too far from expiry: no API call at all
    url = "https://api.upstox.com/v2/option/chain?" + urllib.parse.urlencode({"instrument_key": key, "expiry_date": expiry})
    req = urllib.request.Request(url, headers={
        "Authorization": f"Bearer {_mkt_token(token)}", "Accept": "application/json", "User-Agent": BROWSER_USER_AGENT})
    with urllib.request.urlopen(req, timeout=15) as resp:
        data = json.loads(resp.read().decode()).get("data") or []
    rec["chain"] = _gamma_chain_summary(data)
    return rec


def _gamma_worker(token: str, today: str) -> None:
    global _gamma_busy
    try:
        while True:
            with _gamma_lock:
                if not _gamma_pending:
                    break
                sym = _gamma_pending.pop()
            try:
                _gamma_cache[sym] = _gamma_fetch(sym, token, today)
            except urllib.error.HTTPError as e:
                if e.code == 429:
                    time.sleep(2.0)
            except Exception as e:
                print(f"[gamma] {sym}: {type(e).__name__}: {e}", flush=True)
            time.sleep(0.15)
    finally:
        _gamma_busy = False


def _gamma_for(symbol: str, category: str, token: str, today: str) -> dict | None:
    global _gamma_busy
    sym = (symbol or "").strip().upper()
    hit = _gamma_cache.get(sym)
    far = hit and hit["date"] == today and hit.get("dte") is not None and hit["dte"] > GAMMA_MAX_DTE
    ttl = 1800 if far else GAMMA_TTL_SECONDS
    fresh = hit and hit["date"] == today and time.monotonic() - hit["at"] < ttl
    if not fresh and token:
        with _gamma_lock:
            _gamma_pending.add(sym)
            if not _gamma_busy:
                _gamma_busy = True
                threading.Thread(target=_gamma_worker, args=(token, today), daemon=True).start()
    if not hit or hit["date"] != today or hit.get("dte") is None or hit["dte"] > GAMMA_MAX_DTE:
        return None
    out = _gamma_score(hit.get("chain"), hit["dte"], category)
    if out:
        out["expiry"] = hit["expiry"]
    return out


def _attach_gamma(items: list, token: str) -> None:
    """Adds 'gamma' to each Buy/Sell row whose stock expires within GAMMA_MAX_DTE days (otherwise nothing)."""
    try:
        today = _ist_today_str()
        for a in items:
            if a.get("category") in ("Buy", "Sell") and a.get("symbol"):
                g = _gamma_for(a["symbol"], a["category"], token, today)
                if g:
                    a["gamma"] = g
    except Exception as e:
        print(f"[gamma] attach failed: {type(e).__name__}: {e}", flush=True)


def _attach_lot_value(items: list) -> None:
    """Adds lot_size and lot_value (= lot size x the alert's trigger price) to each alert dict."""
    for a in items:
        try:
            price = float(a.get("trigger_price") or 0)
        except (TypeError, ValueError):
            price = 0
        lot = _lot_size_for(a.get("symbol"))
        if lot and price > 0:
            a["lot_size"] = lot
            a["lot_value"] = round(price * lot)


def _attach_fut_spot(items: list, is_today: bool) -> None:
    """Adds 'fut_spot' to today's alerts: nearest-expiry future and spot price + % vs previous close, the future's
    premium over spot, and 'lead' = future % minus spot % (in percentage points). lead_dir_pp is the lead in the
    alert's own direction (flipped for Sell). Reads memory only - the numbers come from the OI trend job's
    existing batched quote call, so this adds no Upstox requests."""
    if not is_today:
        return
    as_of = (datetime.utcfromtimestamp(_fut_spot["t"]) + IST_OFFSET).strftime("%H:%M:%S") if _fut_spot["t"] else None
    for a in items:
        d = _fut_spot["map"].get((a.get("symbol") or "").strip().upper())
        if not d or d.get("fut_ltp") is None or d.get("spot_ltp") is None:
            continue
        fl, sl, fp, sp = d["fut_ltp"], d["spot_ltp"], d.get("fut_pct"), d.get("spot_pct")
        lead = round(fp - sp, 2) if (fp is not None and sp is not None) else None
        sign = -1.0 if a.get("category") == "Sell" else 1.0
        a["fut_spot"] = {**d, "premium_pct": round((fl - sl) / sl * 100, 2) if sl else None, "lead_pp": lead,
                         "lead_dir_pp": round(lead * sign, 2) if lead is not None else None, "as_of": as_of}


@app.route("/fut-spot")
def fut_spot_page():
    return render_template("fut_spot.html", active_tab="fut_spot", today=(datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d"))


def _attach_sector_0925(items: list, date_str: str, token: str | None) -> None:
    """Adds 'sector_0925' (the sector's fixed % at 09:25 IST) to each alert dict that has a sector."""
    try:
        sec = _sector_0925_for_dates([date_str], token).get(date_str) or {}
    except Exception:
        sec = {}
    for a in items:
        a["sector_0925"] = sec.get(a.get("sector"))


@app.route("/api/sector-0925")
def api_sector_0925():
    """?dates=YYYY-MM-DD,...  -> {state, days: {date: {sector: pct}}, ok, failed, last_error}."""
    token = get_setting("upstox_access_token")
    dates = []
    for d in [x.strip() for x in (request.args.get("dates") or "").split(",") if x.strip()][:40]:
        try:
            datetime.strptime(d, "%Y-%m-%d")
            dates.append(d)
        except ValueError:
            pass
    if not dates:
        return jsonify({"error": "dates must be a comma-separated list of YYYY-MM-DD"}), 400
    st = _sector0925_state
    days = _sector_0925_for_dates(dates, token)
    return jsonify({"state": st["state"], "done": st["done"], "total": st["total"], "ok": st["ok"], "failed": st["failed"],
                    "last_error": st["last_error"], "days": days})


# ---------------------------------------------------------------------------
# Market EYE: sector % at 09:25 and the change in futures open interest (OI) for the day's alerted stocks.
# OI comes from Upstox (nearest stock future): today's OI from one batched quote call, the previous day's OI
# from the daily futures candles (7th value). NSE's own OI-spurts page needs browser cookies and is often
# blocked for cloud servers, so the same idea is built from Upstox data. Live view = no database use;
# the database is touched once a day (the ~09:26 snapshot) and only when a past day is viewed.
# ---------------------------------------------------------------------------
_oi_prev: dict = {"date": None, "map": {}}
_oi_state: dict = {"state": "idle", "done": 0, "total": 0, "ok": 0, "failed": 0, "last_error": None}
_oi_lock = threading.Lock()
_oi_quote_cache: dict = {"t": 0.0, "sig": None, "data": {}}
OI_SNAPSHOT_WINDOW = ("09:26", "09:35")


def _fut_key(symbol: str, today: str) -> str | None:
    for exp, key in _futures_cache.get(symbol, []):
        if exp >= today:
            return key
    return None


def _oi_prev_fill(token: str, symbols: list, today: str) -> None:
    """Previous session's closing OI for each symbol (from daily futures candles), kept in memory for the day."""
    st = _oi_state
    if _oi_prev["date"] != today:
        _oi_prev["date"], _oi_prev["map"] = today, {}
    st["total"], st["done"], st["ok"], st["failed"], st["last_error"] = len(symbols), 0, 0, 0, None
    frm = (datetime.strptime(today, "%Y-%m-%d") - timedelta(days=10)).strftime("%Y-%m-%d")
    for sym in symbols:
        key = _fut_key(sym, today)
        if key and sym not in _oi_prev["map"]:
            try:
                url = f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}/days/1/{today}/{frm}"
                req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": BROWSER_USER_AGENT,
                                                           "Authorization": f"Bearer {_mkt_token(token)}"})
                with urllib.request.urlopen(req, timeout=15) as resp:
                    candles = ((json.loads(resp.read().decode()).get("data") or {}).get("candles")) or []
                prev = [c for c in sorted(candles, key=lambda c: c[0]) if c[0][:10] < today and len(c) >= 7]
                if prev:
                    _oi_prev["map"][sym] = float(prev[-1][6] or 0)
                st["ok"] += 1
            except urllib.error.HTTPError as e:
                st["failed"] += 1
                st["last_error"] = f"{sym}: HTTP {e.code}"
                if e.code == 429:
                    time.sleep(2.0)
            except Exception as e:
                st["failed"] += 1
                st["last_error"] = f"{sym}: {type(e).__name__}: {e}"
            time.sleep(0.1)
        st["done"] += 1


def _oi_prev_job(token: str, symbols: list, today: str) -> None:
    try:
        _oi_prev_fill(token, symbols, today)
        _oi_state["state"] = "done"
    except Exception as e:
        _oi_state["state"] = "error"
        _oi_state["last_error"] = f"{type(e).__name__}: {e}"


def _oi_quotes(symbols: list, token: str, today: str, with_spot: bool = False) -> dict:
    """{symbol: {oi, ltp, price_pct, vwap_pct, buy_qty, sell_qty}} from Upstox full quotes (batches of 100)."""
    key_to_sym = {}
    for sym in symbols:
        k = _fut_key(sym, today)
        if k:
            key_to_sym[k] = sym
    out = {}
    spot_to_sym = {}
    if with_spot:                      # same batched call also carries the spot (cash) instruments: no extra request
        for sym in symbols:
            sk = get_instrument_key(sym)
            if sk and _fut_key(sym, today):
                spot_to_sym[sk] = sym
    keys = list(key_to_sym) + list(spot_to_sym)
    for i in range(0, len(keys), 100):
        batch = keys[i:i + 100]
        url = "https://api.upstox.com/v2/market-quote/quotes?instrument_key=" + ",".join(urllib.parse.quote(k, safe="") for k in batch)
        req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": BROWSER_USER_AGENT,
                                                   "Authorization": f"Bearer {_mkt_token(token)}"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = (json.loads(resp.read().decode()).get("data")) or {}
        for v in data.values():
            tok = v.get("instrument_token")
            if tok in spot_to_sym:
                sltp, snet = v.get("last_price"), v.get("net_change")
                sbase = (sltp - snet) if (sltp is not None and snet is not None) else None
                out.setdefault(spot_to_sym[tok], {}).update(
                    {"spot_ltp": sltp, "spot_pct": round(snet / sbase * 100, 2) if sbase else None})
                continue
            sym = key_to_sym.get(tok)
            if not sym:
                continue
            ltp, net, avg = v.get("last_price"), v.get("net_change"), v.get("average_price")
            base = (ltp - net) if (ltp is not None and net is not None) else None
            out.setdefault(sym, {}).update({
                "oi": v.get("oi"), "ltp": ltp,
                "price_pct": round(net / base * 100, 2) if base else None,
                "vwap_pct": round((ltp - avg) / avg * 100, 2) if (ltp and avg) else None,
                "buy_qty": v.get("total_buy_quantity"), "sell_qty": v.get("total_sell_quantity"),
            })
    return out


def _oi_reading(price_pct, oi_pct) -> str:
    if price_pct is None or oi_pct is None:
        return "-"
    if price_pct >= 0:
        return "Long build-up" if oi_pct >= 0 else "Short covering"
    return "Short build-up" if oi_pct >= 0 else "Long unwinding"


def _oi_row(sym: str, oi, prev_oi, price_pct, vwap_pct, side, buy_qty=None, sell_qty=None) -> dict:
    chg = (oi - prev_oi) if (oi is not None and prev_oi) else None
    pct = round(chg / prev_oi * 100, 2) if (chg is not None and prev_oi) else None
    return {"symbol": sym, "side": side, "sector": SECTOR_MAP.get(sym), "oi": oi, "prev_oi": prev_oi,
            "oi_chg": chg, "oi_chg_pct": pct, "price_pct": price_pct, "vwap_pct": vwap_pct,
            "reading": _oi_reading(price_pct, pct), "buy_qty": buy_qty, "sell_qty": sell_qty}


def _oi_snapshot_loop() -> None:
    """Once per trading day, 09:26-09:35 IST: logs every F&O stock future's OI vs the previous day (one quote batch
    + one database insert). Outside that window it does nothing, so Neon is never kept awake by it."""
    done_date = None
    while True:
        try:
            now = datetime.utcnow() + IST_OFFSET
            today = now.strftime("%Y-%m-%d")
            hm = now.strftime("%H:%M")
            if (now.weekday() < 5 and OI_SNAPSHOT_WINDOW[0] <= hm <= OI_SNAPSHOT_WINDOW[1] and done_date != today
                    and _feature_on("oi_snapshot")):
                token = get_setting("upstox_access_token")
                if token:
                    if not _futures_cache:
                        get_instrument_key("RELIANCE")            # loads the instrument master (and the futures)
                    syms = sorted(_futures_cache)
                    with _oi_lock:
                        _oi_state["state"] = "running"
                    _oi_prev_fill(token, syms, today)
                    quotes = _oi_quotes(syms, token, today)
                    rows = []
                    for sym, q in quotes.items():
                        prev = _oi_prev["map"].get(sym)
                        if q["oi"] is not None and prev:
                            rows.append((today, sym, q["oi"], prev, q["price_pct"], q["vwap_pct"], q["buy_qty"], q["sell_qty"]))
                    if rows:
                        with get_db() as conn:
                            for r in rows:
                                conn.execute(
                                    "INSERT INTO oi_snapshot (date, symbol, oi, prev_oi, price_pct, vwap_pct, buy_qty, sell_qty) "
                                    "VALUES (?, ?, ?, ?, ?, ?, ?, ?) ON CONFLICT (date, symbol) DO NOTHING", r)
                            conn.commit()
                    _oi_state["state"] = "done"
                    done_date = today
        except Exception as e:
            _oi_state["state"] = "error"
            _oi_state["last_error"] = f"{type(e).__name__}: {e}"
            print(f"[oi-snapshot] {e}", flush=True)
        time.sleep(45)



_oi_thread_started = False


def ensure_oi_loop_started() -> None:
    global _oi_thread_started
    if _oi_thread_started:
        return
    _oi_thread_started = True
    threading.Thread(target=_oi_snapshot_loop, daemon=True, name="oi-snapshot").start()


@app.route("/market-eye")
def market_eye_page():
    counts: dict = {}
    for sym, sec in SECTOR_MAP.items():
        if sec and sec != "Unclassified":
            counts[sec] = counts.get(sec, 0) + 1
    sectors = [{"name": k, "n": counts[k]} for k in sorted(counts)]
    return render_template("market_eye.html", active_tab="market_eye", sectors=sectors,
                           today=(datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d"))


# ---------------------------------------------------------------------------
# Pre-open context: sector rotation (RRG), stock stage, daily breadth, yesterday's volume spikes and results flags.
# Built to be light: ONE background job a day (after 16:00 IST, never while the market is open), one Upstox daily-candle
# call per stock at ~3 calls/s that stops at the first rate-limit answer, one stock held in memory at a time (only a
# small record is kept), ONE database row per day (last 45 days), and no database reads except when the page is opened.
# ---------------------------------------------------------------------------
PREOPEN_AUTO_WINDOW = ("16:00", "16:40")
_preopen_state: dict = {"state": "idle", "done": 0, "total": 0, "ok": 0, "failed": 0, "last_error": None, "started": None}
_preopen_lock = threading.Lock()
_preopen_mem: dict = {"t": 0.0, "payload": None}


def _preopen_market_open(now: datetime) -> bool:
    return now.weekday() < 5 and "09:00" <= now.strftime("%H:%M") < "15:45"


def _pct(a, b):
    return round((a / b - 1.0) * 100.0, 2) if (a is not None and b) else None


def _preopen_stock(candles: list, today: str, include_today: bool):
    """(record, [(date, daily_return)...]) from one stock's daily candles, or (None, [])."""
    rows = [c for c in sorted(candles, key=lambda c: c[0]) if len(c) >= 6 and c[4]]
    if rows and rows[-1][0][:10] == today and not include_today:
        rows = rows[:-1]
    if len(rows) < 60:
        return None, []
    dates = [r[0][:10] for r in rows]
    cl = [float(r[4]) for r in rows]
    hi = [float(r[2] or r[4]) for r in rows]
    lo = [float(r[3] or r[4]) for r in rows]
    vo = [float(r[5] or 0) for r in rows]
    last, prev = cl[-1], cl[-2]

    def ma(n):
        return sum(cl[-n:]) / n if len(cl) >= n else None
    ma50, ma150, ma200 = ma(50), ma(150), ma(200)
    ma200_old = sum(cl[-220:-20]) / 200 if len(cl) >= 220 else None
    stage = None
    if ma150 and ma200:
        if last > ma150 and last > ma200 and ma150 > ma200 and ma200_old and ma200 > ma200_old:
            stage = 2
        elif last < ma150 and last < ma200 and ma150 < ma200 and ma200_old and ma200 < ma200_old:
            stage = 4
        else:
            stage = 0
    h252, l252 = max(hi[-252:]), min(lo[-252:])
    new_high = len(hi) > 60 and hi[-1] >= max(hi[-252:-1])
    new_low = len(lo) > 60 and lo[-1] <= min(lo[-252:-1])
    avg20 = sum(vo[-21:-1]) / 20 if len(vo) >= 21 else 0
    vratio = round(vo[-1] / avg20, 2) if avg20 > 0 else None
    spike = None
    if vo[-1] > 0:
        if len(vo) >= 150 and vo[-1] >= max(vo[-253:-1]):
            spike = "year"
        elif len(vo) >= 64 and vo[-1] >= max(vo[-64:-1]):
            spike = "quarter"
    rec = {"c": round(last, 2), "chg": _pct(last, prev), "d50": _pct(last, ma50), "d150": _pct(last, ma150), "d200": _pct(last, ma200),
           "st": stage, "pos": round((last - l252) / (h252 - l252) * 100, 0) if h252 > l252 else None,
           "nh": 1 if new_high else 0, "nl": 1 if new_low else 0, "vr": vratio, "vs": spike,
           "r1m": _pct(last, cl[-22]) if len(cl) >= 22 else None, "r3m": _pct(last, cl[-64]) if len(cl) >= 64 else None,
           "d": dates[-1]}
    rets = [(dates[i], cl[i] / cl[i - 1] - 1.0) for i in range(max(1, len(cl) - 130), len(cl))]
    return rec, rets


def _preopen_rrg(acc: dict, mkt: dict, counts: dict) -> list:
    """Simplified RRG. Equal-weight index per sector and for the F&O universe; RS = sector / market;
    RS-Ratio = 100 x RS / its 50-day average; Momentum = 100 x RS-Ratio / RS-Ratio 10 days ago."""
    if not mkt:
        return []
    maxn = max(v[1] for v in mkt.values())
    dates = sorted(d for d, v in mkt.items() if v[1] >= 0.5 * maxn)
    if len(dates) < 75:
        return []
    mret = {d: mkt[d][0] / mkt[d][1] for d in dates}
    midx, v = [], 1.0
    for d in dates:
        v *= 1.0 + mret[d]
        midx.append(v)
    out = []
    for sec, n_members in counts.items():
        sidx, v = [], 1.0
        for d in dates:
            t = acc.get(d, {}).get(sec)
            v *= 1.0 + ((t[0] / t[1]) if (t and t[1] >= 2) else mret[d])
            sidx.append(v)
        rs = [sidx[i] / midx[i] for i in range(len(dates))]
        rsr = [100.0 * rs[i] / (sum(rs[i - 49:i + 1]) / 50.0) for i in range(49, len(rs))]
        if len(rsr) < 25:
            continue
        mom = [100.0 * rsr[i] / rsr[i - 10] for i in range(10, len(rsr))]
        rs_now, mom_now = rsr[-1], mom[-1]
        tail = [[round(rsr[-1 - k], 2), round(mom[-1 - k], 2)] for k in (12, 9, 6, 3, 0) if len(mom) > k]
        quad = ("Leading" if mom_now >= 100 else "Weakening") if rs_now >= 100 else ("Improving" if mom_now >= 100 else "Lagging")
        out.append({"name": sec, "n": n_members, "rs": round(rs_now, 2), "mom": round(mom_now, 2), "q": quad, "tail": tail,
                    "r1m": round((sidx[-1] / sidx[-22] - 1.0) * 100.0, 2) if len(sidx) > 22 else None})
    out.sort(key=lambda x: -(x["rs"] + x["mom"]))
    return out


def _preopen_fetch_events(symbols: set, today: str) -> tuple[dict, str]:
    """Results dates from NSE's event calendar (best effort: NSE often blocks cloud servers).
    Returns ({SYMBOL: [iso dates]}, note)."""
    try:
        import http.cookiejar
        jar = http.cookiejar.CookieJar()
        opener = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar))
        hdr = {"User-Agent": BROWSER_USER_AGENT, "Accept": "application/json, text/html, */*", "Accept-Language": "en-US,en;q=0.9",
               "Accept-Encoding": "identity", "Referer": "https://www.nseindia.com/"}
        opener.open(urllib.request.Request("https://www.nseindia.com", headers=hdr), timeout=10).read(2048)
        raw = opener.open(urllib.request.Request("https://www.nseindia.com/api/event-calendar", headers=hdr), timeout=15).read()
        if raw[:2] == b"\x1f\x8b":
            raw = gzip.decompress(raw)
        items = json.loads(raw.decode("utf-8", errors="replace"))
        lo = datetime.strptime(today, "%Y-%m-%d") - timedelta(days=4)
        hi = datetime.strptime(today, "%Y-%m-%d") + timedelta(days=7)
        out: dict = {}
        for it in items if isinstance(items, list) else []:
            sym = (it.get("symbol") or "").strip().upper()
            if sym in symbols and "result" in (it.get("purpose") or "").lower():
                try:
                    d = datetime.strptime(it.get("date") or "", "%d-%b-%Y")
                except ValueError:
                    continue
                if lo <= d <= hi:
                    out.setdefault(sym, []).append(d.strftime("%Y-%m-%d"))
        return out, f"NSE event calendar read at {(datetime.utcnow() + IST_OFFSET).strftime('%H:%M')} IST: {len(out)} F&O stocks with results dates"
    except Exception as e:
        return {}, f"NSE event calendar could not be read ({type(e).__name__}) - add today's results stocks by hand below"


def _preopen_job(token: str, today: str) -> None:
    st = _preopen_state
    try:
        universe = _fno_universe()
        st.update(total=len(universe), done=0, ok=0, failed=0, last_error=None,
                  started=(datetime.utcnow() + IST_OFFSET).strftime("%H:%M:%S"))
        if not universe:
            raise RuntimeError("no F&O instrument keys (instrument master not loaded)")
        include_today = (datetime.utcnow() + IST_OFFSET).strftime("%H:%M") >= "15:45"
        frm = (datetime.strptime(today, "%Y-%m-%d") - timedelta(days=420)).strftime("%Y-%m-%d")
        stocks: dict = {}
        acc: dict = {}
        mkt: dict = {}
        counts: dict = {}
        for symbol, key in universe:
            try:
                url = f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}/days/1/{today}/{frm}"
                req = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": BROWSER_USER_AGENT,
                                                           "Authorization": f"Bearer {_mkt_token(token)}"})
                with urllib.request.urlopen(req, timeout=20) as resp:
                    candles = ((json.loads(resp.read().decode()).get("data") or {}).get("candles")) or []
                rec, rets = _preopen_stock(candles, today, include_today)
                del candles
                if rec:
                    stocks[symbol] = rec
                    sec = SECTOR_MAP.get(symbol)
                    if sec and sec != "Unclassified":
                        counts[sec] = counts.get(sec, 0) + 1
                        for d, r in rets:
                            a = acc.setdefault(d, {}).setdefault(sec, [0.0, 0])
                            a[0] += r
                            a[1] += 1
                            m = mkt.setdefault(d, [0.0, 0])
                            m[0] += r
                            m[1] += 1
                st["ok"] += 1
            except urllib.error.HTTPError as e:
                if e.code == 429:
                    raise RuntimeError("Upstox rate limit (429) - stopped to protect trade monitoring; try again later")
                st["failed"] += 1
                st["last_error"] = f"{symbol}: HTTP {e.code}"
            except RuntimeError:
                raise
            except Exception as e:
                st["failed"] += 1
                st["last_error"] = f"{symbol}: {type(e).__name__}"
            st["done"] += 1
            time.sleep(0.35)
        if len(stocks) < 0.6 * len(universe):
            raise RuntimeError(f"only {len(stocks)} of {len(universe)} stocks returned data - not saved")
        vals = list(stocks.values())
        as_of = max(v["d"] for v in vals)
        n = len(vals)
        with50 = [v for v in vals if v["d50"] is not None]
        with200 = [v for v in vals if v["d200"] is not None]
        pct50 = round(100.0 * sum(1 for v in with50 if v["d50"] > 0) / max(len(with50), 1), 1)
        pct200 = round(100.0 * sum(1 for v in with200 if v["d200"] > 0) / max(len(with200), 1), 1)
        adv = sum(1 for v in vals if (v["chg"] or 0) > 0)
        dec = sum(1 for v in vals if (v["chg"] or 0) < 0)
        regime = "Strong" if pct50 >= 60 and adv >= dec else ("Weak" if pct50 <= 40 and dec >= adv else "Mixed")
        events, note = _preopen_fetch_events(set(stocks), today)
        payload = {"as_of": as_of, "built_at": (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d %H:%M"), "n": n,
                   "breadth": {"regime": regime, "pct50": pct50, "pct200": pct200, "adv": adv, "dec": dec,
                               "nh": sum(v["nh"] for v in vals), "nl": sum(v["nl"] for v in vals),
                               "s2": sum(1 for v in vals if v["st"] == 2), "s4": sum(1 for v in vals if v["st"] == 4)},
                   "sectors": _preopen_rrg(acc, mkt, counts), "stocks": stocks, "events": events, "events_note": note}
        with get_db() as conn:
            conn.execute("INSERT INTO preopen_context (date, built_at, payload) VALUES (?, ?, ?) "
                         "ON CONFLICT (date) DO UPDATE SET built_at = excluded.built_at, payload = excluded.payload",
                         (as_of, payload["built_at"], json.dumps(payload, separators=(",", ":"))))
            conn.execute("DELETE FROM preopen_context WHERE date < ?",
                         ((datetime.strptime(as_of, "%Y-%m-%d") - timedelta(days=45)).strftime("%Y-%m-%d"),))
            conn.commit()
        _preopen_mem["payload"], _preopen_mem["t"] = payload, time.time()
        st["state"] = "done"
    except Exception as e:
        st["state"] = "error"
        st["last_error"] = f"{type(e).__name__}: {e}"[:200]
        print(f"[preopen] {st['last_error']}", flush=True)


def _preopen_payload(force_db: bool = False):
    if not force_db and _preopen_mem["payload"] is not None and time.time() - _preopen_mem["t"] < 300:
        return _preopen_mem["payload"]
    try:
        with get_db() as conn:
            row = conn.execute("SELECT payload FROM preopen_context ORDER BY date DESC LIMIT 1").fetchone()
        if row:
            _preopen_mem["payload"], _preopen_mem["t"] = json.loads(row["payload"]), time.time()
    except Exception:
        pass
    return _preopen_mem["payload"]


def _preopen_start(token: str, today: str) -> bool:
    with _preopen_lock:
        if _preopen_state["state"] == "running":
            return False
        _preopen_state["state"] = "running"
    threading.Thread(target=_preopen_job, args=(token, today), daemon=True, name="preopen").start()
    return True


def _preopen_loop() -> None:
    """Nightly auto-build: 16:00-16:40 IST on weekdays, once. Touches the database only inside that window."""
    done_for = None
    while True:
        try:
            now = datetime.utcnow() + IST_OFFSET
            today = now.strftime("%Y-%m-%d")
            if (now.weekday() < 5 and PREOPEN_AUTO_WINDOW[0] <= now.strftime("%H:%M") <= PREOPEN_AUTO_WINDOW[1]
                    and done_for != today and _preopen_state["state"] != "running" and _feature_on("preopen_context")):
                pl = _preopen_payload(force_db=True)
                if pl and pl.get("as_of") == today:
                    done_for = today
                else:
                    token = get_setting("upstox_access_token")
                    if token and _preopen_start(token, today):
                        done_for = today
        except Exception as e:
            print(f"[preopen-loop] {e}", flush=True)
        time.sleep(120)


_preopen_thread_started = False


def ensure_preopen_loop_started() -> None:
    global _preopen_thread_started
    if _preopen_thread_started:
        return
    _preopen_thread_started = True
    threading.Thread(target=_preopen_loop, daemon=True, name="preopen-loop").start()


_preopen_manual_cache: dict = {"t": 0.0, "date": None, "v": []}


def _preopen_manual_list() -> list:
    """Hand-entered results list for today, cached 2 minutes so page polling does not read the database each time."""
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    c = _preopen_manual_cache
    if c["date"] == today and time.time() - c["t"] < 120:
        return c["v"]
    try:
        d = json.loads(get_setting("preopen_results_manual", "") or "{}")
        c["v"] = d.get("symbols", []) if d.get("date") == today else []
        c["t"], c["date"] = time.time(), today
    except Exception:
        pass
    return c["v"]


@app.route("/preopen-context")
def preopen_context_page():
    return render_template("preopen_context.html", active_tab="preopen_context")


@app.route("/api/preopen-context")
def api_preopen_context():
    now = datetime.utcnow() + IST_OFFSET
    today = now.strftime("%Y-%m-%d")
    pl = _preopen_payload()
    st = _preopen_state
    out = {"state": st["state"], "done": st["done"], "total": st["total"], "last_error": st["last_error"],
           "market_open": _preopen_market_open(now), "enabled": _feature_on("preopen_context"), "today": today,
           "manual": list(_preopen_manual_list()), "has_data": bool(pl)}
    if not pl:
        return jsonify(out)
    as_of = pl["as_of"]
    sec_q = {x["name"]: x["q"] for x in pl["sectors"]}
    manual = set(_preopen_manual_list())
    stocks = []
    for sym, v in pl["stocks"].items():
        res = None
        dates = sorted((pl.get("events") or {}).get(sym, []))
        for d in dates:
            if d == today:
                res = {"flag": "today", "date": d}
                break
            if d == as_of and as_of != today:
                res = {"flag": "last session", "date": d}
            elif d > today and res is None:
                res = {"flag": "soon", "date": d}
        if sym in manual:
            res = {"flag": "today", "date": today, "manual": True}
        sec = SECTOR_MAP.get(sym)
        stocks.append(dict(v, symbol=sym, sector=sec, q=sec_q.get(sec), res=res))
    out.update({"as_of": as_of, "built_at": pl["built_at"], "n": pl["n"], "breadth": pl["breadth"], "sectors": pl["sectors"],
                "stocks": stocks, "events_note": pl.get("events_note")})
    return jsonify(out)


@app.route("/api/preopen-context/run", methods=["POST"])
def api_preopen_run():
    now = datetime.utcnow() + IST_OFFSET
    if not _feature_on("preopen_context"):
        return jsonify({"status": "error", "message": "switched OFF (Market EYE > Memory & feature switches)"}), 400
    if _preopen_market_open(now):
        return jsonify({"status": "error", "message": "not while the market is open - it would compete with trade monitoring. Run it after 15:45 IST."}), 400
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"status": "error", "message": "Upstox token missing"}), 400
    started = _preopen_start(token, now.strftime("%Y-%m-%d"))
    return jsonify({"status": "ok", "started": started})


@app.route("/api/preopen-context/results", methods=["POST"])
def api_preopen_results():
    """Saves today's hand-entered results list and/or re-reads NSE's event calendar (one or two requests)."""
    body = request.get_json(silent=True) or {}
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    try:
        if "symbols" in body:
            syms = sorted({x.strip().upper() for x in re.split(r"[,\s]+", str(body["symbols"])) if x.strip()})[:200]
            set_setting("preopen_results_manual", json.dumps({"date": today, "symbols": syms}))
            _preopen_manual_cache.update(t=time.time(), date=today, v=syms)
        note = None
        if body.get("refresh"):
            pl = _preopen_payload(force_db=True)
            if pl:
                events, note = _preopen_fetch_events(set(pl["stocks"]), today)
                if events:
                    pl["events"], pl["events_note"] = events, note
                    with get_db() as conn:
                        conn.execute("UPDATE preopen_context SET payload = ? WHERE date = ?",
                                     (json.dumps(pl, separators=(",", ":")), pl["as_of"]))
                        conn.commit()
                    _preopen_mem["payload"], _preopen_mem["t"] = pl, time.time()
                else:
                    pl["events_note"] = note
        return jsonify({"status": "ok", "note": note})
    except (psycopg2.Error, RuntimeError):
        return jsonify({"status": "error", "message": "database unavailable"}), 503


# ---------------------------------------------------------------------------
# Top movers autopsy: for one day, the biggest F&O gainers and losers with every reading that was known EARLY
# (9:15 volume ratio, buying/selling share, pressure, sector at 09:25, OI) and when each stock's first alert came, so you
# can see which conditions the winners really shared - and how much of the move was already over by the alert.
# On demand only (button), one background job at a time, ~5 Upstox calls per stock at a gentle pace, stops at the
# first rate-limit answer, results kept in memory for a few days (no database writes).
# ---------------------------------------------------------------------------
_autopsy: dict = {}
_autopsy_lock = threading.Lock()


def _autopsy_dates() -> tuple[str | None, str]:
    """(latest day with a usable ranking, today)."""
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    with get_db() as conn:
        row = conn.execute("SELECT date FROM fno_daily_change GROUP BY date HAVING COUNT(*) >= 150 ORDER BY date DESC LIMIT 1").fetchone()
    return (row["date"] if row else None), today


def _floor5(hhmm: str) -> str:
    h, m = int(hhmm[:2]), int(hhmm[3:5])
    return f"{h:02d}:{m // 5 * 5:02d}"


def _autopsy_dayvol(sym, date_str, hist, daily, raw_day, upto):
    """Day volume so far vs the usual at that clock time (same definition as the Entry rule: _daypace)."""
    try:
        return _daypace(_volume_slots_from_raw(hist), [c for c in raw_day if c[0][:10] == date_str], upto)
    except Exception:
        return None


def _autopsy_summary(rows: list, side: str) -> list:
    """How many of the movers passed each condition (the same thresholds as the recipe tester / entry rule)."""
    def cnt(fn):
        return sum(1 for r in rows if fn(r))
    n = len(rows)
    spec = [
        ("Had an alert that day", "any time", lambda r: r["alerts"]["n"] > 0),
        ("First alert by 09:30", "09:30", lambda r: r["alerts"]["first"] is not None and r["alerts"]["first"] <= "09:30"),
        ("9:15 volume ratio >= 3x", "09:20", lambda r: (r["ratio"] or 0) >= 3),
        ("9:15 buying/selling share >= 70%", "09:20", lambda r: (r["share"] or 0) >= 70),
        ("Direction pressure >= 3x", "09:20", lambda r: (r["pressure"] or 0) >= 3),
        ("Sector at 09:25 moving with the move >= 0.5%", "09:26", lambda r: r["sector_pct"] is not None and (r["sector_pct"] if side == "gain" else -r["sector_pct"]) >= 0.5),
        ("OI at alert above OI at 09:15", "at alert", lambda r: r["oi"]["open"] is not None and r["oi"]["alert"] is not None and r["oi"]["alert"] > r["oi"]["open"]),
        ("Day volume >= 1.5x at 09:30", "09:30", lambda r: (r["dayvol"]["0930"] or 0) >= 1.5),
        ("Day volume >= 1.5x at 10:30", "10:30", lambda r: (r["dayvol"]["1030"] or 0) >= 1.5),
        ("Day volume >= 1.5x when the alert came", "at alert", lambda r: (r["dayvol"]["alert"] or 0) >= 1.5),
        ("Day volume >= 1.5x for the whole day", "after close", lambda r: (r["dayvol"]["eod"] or 0) >= 1.5),
    ]
    return [{"label": lab, "known": known, "pass": cnt(fn), "of": n} for lab, known, fn in spec]


def _autopsy_job(date_str: str, n: int, token: str) -> None:
    st = _autopsy[date_str]
    try:
        today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
        day = datetime.strptime(date_str, "%Y-%m-%d")
        def load_ranks():
            with get_db() as conn:
                rows = conn.execute("SELECT symbol, pct, close, prev_close FROM fno_daily_change WHERE date = ? AND pct IS NOT NULL",
                                    (date_str,)).fetchall()
            return [(r["symbol"], float(r["pct"]), r["close"], r["prev_close"]) for r in rows]
        data = load_ranks()
        if len(data) < 150:
            # The day has not been ranked and stored yet (only the Benchmark / Run study stores it). Build it here with the
            # same job those use: one daily-candle call per F&O stock (about a minute), then carry on.
            st["phase"] = "ranking"
            with _fno_rank_lock:
                free = _fno_rank_state["state"] != "running"
                if free:
                    _fno_rank_state.update(state="running", done=0, total=0, error=None)
            if free:
                _fno_rank_worker(token, date_str, [date_str])
            else:
                waited = 0
                while _fno_rank_state["state"] == "running" and waited < 240:
                    time.sleep(3)
                    waited += 3
            data = load_ranks()
            if len(data) < 150:
                raise RuntimeError(f"could not rank {date_str}: " + (_fno_rank_state.get("last_error") or
                                   "Upstox returned no daily data for that date (weekend or holiday?)"))
            st["phase"] = "stocks"
        gain = sorted(data, key=lambda x: -x[1])[:n]
        lose = sorted(data, key=lambda x: x[1])[:n]
        # alerts of the day, per stock and per side
        alerts: dict = {}
        for a in _alerts_for_ist_date(date_str):
            sym = (a.get("symbol") or "").strip().upper()
            cat = categorize(a)
            if not sym or cat not in ("Buy", "Sell"):
                continue
            try:
                t = (datetime.fromisoformat(str(a["created_at"]).replace("Z", "")) + IST_OFFSET).strftime("%H:%M")
            except Exception:
                continue
            e = alerts.setdefault((sym, cat), {"times": [], "names": set(), "price": {}})
            e["times"].append(t)
            nm = (a.get("alert_name") or a.get("scan_name") or "").strip()
            if nm:
                e["names"].add(nm)
            try:
                e["price"].setdefault(t, float(a.get("trigger_price")))
            except (TypeError, ValueError):
                pass
        sec25 = _sector_0925_load(date_str)
        base_url = "https://api.upstox.com/v3/historical-candle/"
        work = [(s, "gain", p, c, pc) for s, p, c, pc in gain] + [(s, "lose", p, c, pc) for s, p, c, pc in lose]
        st["total"] = len(work)
        out = {"gain": [], "lose": []}
        for rank_i, (sym, side, pct, close, prev_close) in enumerate(work):
            rank = rank_i + 1 if side == "gain" else rank_i + 1 - len(gain)
            try:
                key = get_instrument_key(sym)
                if not key:
                    st["last_error"] = f"{sym}: no instrument key"
                    st["done"] += 1
                    continue
                q = urllib.parse.quote(key, safe="|")
                hist = _vol_fetch_candles(f"{base_url}{q}/minutes/5/{(day - timedelta(days=1)).strftime('%Y-%m-%d')}/{(day - timedelta(days=20)).strftime('%Y-%m-%d')}", token)
                time.sleep(0.2)
                daily = _vol_fetch_candles(f"{base_url}{q}/days/1/{(day - timedelta(days=1)).strftime('%Y-%m-%d')}/{(day - timedelta(days=100)).strftime('%Y-%m-%d')}", token)
                time.sleep(0.2)
                raw_day = (_vol_fetch_candles(f"{base_url}{q}/minutes/5/{date_str}/{date_str}", token) if date_str < today
                           else _vol_fetch_candles(f"{base_url}intraday/{q}/minutes/5", token))
                time.sleep(0.2)
                full = _first_candle_stats(sym, date_str, hist, raw_day, daily)
                vs, pr = full.get("volume_strength") or {}, full.get("price") or {}
                is_buy = side == "gain"
                share = vs.get("buy_share_of_candle_pct")
                if share is not None and not is_buy:
                    share = round(100.0 - share, 1)
                pressure = vs.get("buy_pressure_ratio") if is_buy else vs.get("sell_pressure_ratio")
                cat = "Buy" if is_buy else "Sell"
                al = alerts.get((sym, cat))
                first_t = min(al["times"]) if al else None
                p_alert = al["price"].get(first_t) if al else None
                before = after = None
                if p_alert and pr.get("prev_close") and pr.get("last_close"):
                    sign = 1 if is_buy else -1
                    before = round(sign * (p_alert / pr["prev_close"] - 1.0) * 100.0, 2)
                    after = round(sign * (pr["last_close"] / p_alert - 1.0) * 100.0, 2)
                upto_alert = _floor5(first_t) if first_t else None
                dv = {"0930": _autopsy_dayvol(sym, date_str, hist, daily, raw_day, "09:30"),
                      "1030": _autopsy_dayvol(sym, date_str, hist, daily, raw_day, "10:30"),
                      "alert": _autopsy_dayvol(sym, date_str, hist, daily, raw_day, upto_alert) if upto_alert and upto_alert > "09:15" else None,
                      "eod": (full.get("day_volume_so_far") or {}).get("ratio_vs_same_time_average")}
                oi = {"open": None, "alert": None, "close": None}
                fkey = _fut_key(sym, today) if _futures_cache else None
                if fkey:
                    try:
                        fq = urllib.parse.quote(fkey, safe="|")
                        f5 = (_vol_fetch_candles(f"{base_url}{fq}/minutes/5/{date_str}/{date_str}", token) if date_str < today
                              else _vol_fetch_candles(f"{base_url}intraday/{fq}/minutes/5", token))
                        time.sleep(0.2)
                        fd = [c for c in sorted(_vol_fetch_candles(f"{base_url}{fq}/days/1/{(day - timedelta(days=1)).strftime('%Y-%m-%d')}/{(day - timedelta(days=15)).strftime('%Y-%m-%d')}", token), key=lambda c: c[0]) if len(c) >= 7]
                        time.sleep(0.2)
                        prev_oi = float(fd[-1][6] or 0) if fd else 0
                        f5 = sorted([c for c in f5 if c[0][:10] == date_str and len(c) >= 7 and c[6]], key=lambda c: c[0])
                        if prev_oi and f5:
                            def oipct(c):
                                return round((float(c[6]) - prev_oi) / prev_oi * 100.0, 2)
                            oi["open"], oi["close"] = oipct(f5[0]), oipct(f5[-1])
                            if upto_alert:
                                done = [c for c in f5 if c[0][11:16] < upto_alert]
                                oi["alert"] = oipct(done[-1]) if done else None
                    except urllib.error.HTTPError as e:
                        if e.code == 429:
                            raise
                    except Exception:
                        pass
                sec = SECTOR_MAP.get(sym)
                out[side].append({"symbol": sym, "rank": rank, "pct": round(pct, 2), "sector": sec,
                                  "sector_pct": sec25.get(sec) if sec else None,
                                  "alerts": {"n": len(al["names"]) if al else 0, "first": first_t, "names": sorted(al["names"]) if al else []},
                                  "ratio": vs.get("ratio_vs_average"), "share": share, "pressure": pressure, "dayvol": dv, "oi": oi,
                                  "before": before, "after": after, "status": full.get("status")})
            except urllib.error.HTTPError as e:
                if e.code == 429:
                    raise RuntimeError("Upstox rate limit (429) - stopped; try again in a few minutes")
                st["last_error"] = f"{sym}: HTTP {e.code}"
            except RuntimeError:
                raise
            except Exception as e:
                st["last_error"] = f"{sym}: {type(e).__name__}"
            st["done"] += 1
        st["rows"] = out
        st["summary"] = {"gain": _autopsy_summary(out["gain"], "gain"), "lose": _autopsy_summary(out["lose"], "lose")}
        st["state"] = "done"
    except Exception as e:
        st["state"] = "error"
        st["error"] = f"{type(e).__name__}: {e}"[:220]
        print(f"[autopsy] {st['error']}", flush=True)


@app.route("/api/movers-autopsy")
def api_movers_autopsy():
    """?date=YYYY-MM-DD (default: latest ranked day) &n=10 &run=1 (starts the job). Poll until state != running."""
    try:
        latest, today = _autopsy_dates()
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    date_str = (request.args.get("date") or latest or "").strip()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"state": "idle", "default_date": latest, "error": "no ranked day found yet - open the First Candle page once"}), 200
    n = min(max(int(request.args.get("n", 10) or 10), 3), 15)
    now = datetime.utcnow() + IST_OFFSET
    st = _autopsy.get(date_str)
    if st and st.get("n") != n and st["state"] != "running":
        st = None
    if request.args.get("run") and (not st or st["state"] in ("error",)):
        token = get_setting("upstox_access_token")
        if not token:
            return jsonify({"state": "error", "error": "Upstox token missing", "default_date": latest}), 400
        if date_str == today and now.strftime("%H:%M") < "15:45" and now.weekday() < 5:
            return jsonify({"state": "error", "error": "today's ranking is final after 15:45 IST", "default_date": latest}), 400
        with _autopsy_lock:
            if any(v["state"] == "running" for v in _autopsy.values()):
                return jsonify({"state": "error", "error": "another autopsy is still running", "default_date": latest}), 409
            if len(_autopsy) >= 8:
                for k in sorted(_autopsy)[:len(_autopsy) - 7]:
                    _autopsy.pop(k, None)
            st = {"state": "running", "n": n, "done": 0, "total": 0, "rows": None, "summary": None, "error": None, "last_error": None,
                  "date": date_str, "phase": "stocks"}
            _autopsy[date_str] = st
            threading.Thread(target=_autopsy_job, args=(date_str, n, token), daemon=True, name="autopsy").start()
    if not st:
        return jsonify({"state": "idle", "date": date_str, "default_date": latest})
    return jsonify(dict(st, default_date=latest, date=date_str, rank_done=_fno_rank_state["done"], rank_total=_fno_rank_state["total"]))


def _deep_size(obj, seen=None, depth=0) -> int:
    seen = seen if seen is not None else set()
    if id(obj) in seen or depth > 6:
        return 0
    seen.add(id(obj))
    size = sys.getsizeof(obj)
    if isinstance(obj, dict):
        size += sum(_deep_size(k, seen, depth + 1) + _deep_size(v, seen, depth + 1) for k, v in list(obj.items()))
    elif isinstance(obj, (list, tuple, set, frozenset)):
        size += sum(_deep_size(i, seen, depth + 1) for i in list(obj))
    return size


@app.route("/api/memory")
def api_memory():
    """Process memory (Render free plan kills the service above 512 MB) and the approximate size of the big caches."""
    rss = peak = None
    try:
        with open("/proc/self/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    rss = round(int(line.split()[1]) / 1024, 1)
                elif line.startswith("VmHWM:"):
                    peak = round(int(line.split()[1]) / 1024, 1)
    except Exception:
        pass
    g = globals()
    names = ["_instrument_cache", "_option_chain_cache", "_futures_cache", "_alerts_api_cache", "_vol_history_cache",
             "_vol_history_cache_past", "_vol_reading_cache", "_today_candle_cache", "_prev_session_candle_cache",
             "_fcv_cache", "_ws_price_cache", "_exit_lab_cache", "_lab_vol_cache", "_sector0925_full_mem", "_oi_prev",
             "_oi_open", "_oi_latest", "_oi_quote_cache", "_fno_movers_cache", "_fib_close_cache", "_prev_close_cache",
             "_preopen_mem"]
    caches = []
    for n in names:
        if n in g:
            try:
                caches.append({"name": n, "mb": round(_deep_size(g[n]) / 1048576, 2)})
            except Exception:
                pass
    caches.sort(key=lambda c: -c["mb"])
    return jsonify({"rss_mb": rss, "peak_mb": peak, "limit_mb": 512, "threads": threading.active_count(),
                    "caches": caches,
                    "switches": [{"name": k, "label": v, "on": _feature_on(k)} for k, v in FEATURE_SWITCHES.items()]})


@app.route("/api/feature-switch", methods=["POST"])
def api_feature_switch():
    body = request.get_json(silent=True) or {}
    name, on = body.get("name"), bool(body.get("on"))
    if name not in FEATURE_SWITCHES:
        return jsonify({"error": "unknown switch"}), 400
    try:
        set_setting("feat_" + name, "on" if on else "off")
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    _feature_flags["v"][name] = on
    _feature_flags["t"] = time.time()
    if not on:
        _free_feature_memory(name)
    return jsonify({"ok": True, "name": name, "on": on})


@app.route("/api/market-eye-sectors")
def api_market_eye_sectors():
    """?date=YYYY-MM-DD -> each sector's % at 09:25 and the estimated buying/selling flow of its F&O stocks
    over the first two candles (09:15-09:25), plus market breadth (stocks with more buying than selling)."""
    date_str = (request.args.get("date") or "").strip()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "date must be YYYY-MM-DD"}), 400
    token = get_setting("upstox_access_token")
    _sector_0925_for_dates([date_str], token)             # starts the one-time calculation if the day is missing
    full = _sector_0925_full(date_str)
    leaders = _sector_flow_for_date(date_str)
    sectors, tb, ts = [], 0, 0
    for name, v in full.items():
        bv, sv = v.get("buy_val"), v.get("sell_val")
        has = bv is not None and sv is not None
        tot = (bv + sv) if has else 0
        sectors.append({"name": name, "pct": v["pct"], "n": v["n"],
                        "flow_cr": round((bv - sv) / 1e7, 1) if has else None,
                        "flow_pct": round((bv - sv) / tot * 100, 1) if has and tot > 0 else None,
                        "buy_stocks": int(v["buy_stocks"]) if v.get("buy_stocks") is not None else None,
                        "sell_stocks": int(v["sell_stocks"]) if v.get("sell_stocks") is not None else None,
                        "leader": (leaders.get(name) or {}).get("side"), "leader_rank": (leaders.get(name) or {}).get("rank")})
        tb += int(v["buy_stocks"] or 0)
        ts += int(v["sell_stocks"] or 0)
    st = _sector0925_state
    return jsonify({"state": st["state"], "done": st["done"], "total": st["total"], "last_error": st["last_error"],
                    "ready": _sector_0925_has_flow(date_str), "sectors": sectors,
                    "breadth": {"buy": tb, "sell": ts}, "leader_cfg": _flow_cfg()})


# ---------------------------------------------------------------------------
# CSV exports for review. Every page with tables gets a "CSV" button (templates/_csv_export.html, built in the browser
# from what the page shows). The card-based pages and the raw records have server-side exports with EVERY field:
#   /export/alerts.csv?date=YYYY-MM-DD   the Dashboard rows (alert + all computed readings, flattened)
#   /export/lowvol.csv?list=snapshot     the Low Volume rows (gainers and losers)
#   /export/trades.csv?from=&to=         every paper / live trade with all recorded columns
#   /export/settings.csv                 the Settings values (never tokens, secrets or keys)
# ---------------------------------------------------------------------------
_CSV_SECRET_WORDS = ("token", "secret", "password", "passwd", "api_key", "apikey", "client_id", "auth", "cookie", "key_id")


def _csv_flatten(obj, prefix: str = "") -> dict:
    """One row (flat dict) from nested JSON: dicts become dotted columns, lists of plain values are joined with ' ; ',
    other lists are kept as JSON text."""
    out: dict = {}
    if isinstance(obj, dict):
        for k, v in obj.items():
            key = f"{prefix}.{k}" if prefix else str(k)
            if isinstance(v, dict):
                out.update(_csv_flatten(v, key))
            elif isinstance(v, (list, tuple)):
                out[key] = " ; ".join(str(x) for x in v) if all(not isinstance(x, (dict, list)) for x in v) \
                    else json.dumps(v, ensure_ascii=False, separators=(",", ":"))
            else:
                out[key] = v
    else:
        out[prefix or "value"] = obj
    return out


def _csv_response(rows: list, filename: str):
    """UTF-8 CSV (with BOM so Excel shows the rupee sign correctly). Columns = every key seen, first-seen order."""
    import csv, io
    flat = [_csv_flatten(r) for r in rows]
    cols: list = []
    seen: set = set()
    for r in flat:
        for k in r:
            if k not in seen:
                seen.add(k)
                cols.append(k)
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(cols)
    for r in flat:
        w.writerow(["" if r.get(c) is None else r.get(c) for c in cols])
    resp = Response("\ufeff" + buf.getvalue(), mimetype="text/csv; charset=utf-8")
    resp.headers["Content-Disposition"] = f'attachment; filename="{filename}"'
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.route("/export/alerts.csv")
def export_alerts_csv():
    date_str = (request.args.get("date") or (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")).strip()
    resp = api_alerts()
    if isinstance(resp, tuple):
        return resp
    rows = resp.get_json() or []
    return _csv_response(rows if isinstance(rows, list) else [rows], f"RTT-dashboard-alerts-{date_str}.csv")


@app.route("/export/lowvol.csv")
def export_lowvol_csv():
    data = _lowvol_compute(get_setting("upstox_access_token"), request.args.get("list", "snapshot"))
    rows = [{**r, "list": "gainers"} for r in (data.get("gainers") or [])] + \
           [{**r, "list": "losers"} for r in (data.get("losers") or [])]
    if not rows:
        rows = [{"status": data.get("status"), "reason": data.get("reason")}]
    stamp = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d-%H%M")
    return _csv_response(rows, f"RTT-low-volume-{stamp}.csv")


@app.route("/export/trades.csv")
def export_trades_csv():
    frm, to = (request.args.get("from") or "").strip(), (request.args.get("to") or "").strip()
    sql, args = "SELECT * FROM paper_trades", []
    conds = []
    try:
        if frm:
            conds.append("entry_time >= ?")
            args.append((datetime.strptime(frm, "%Y-%m-%d") - IST_OFFSET).isoformat())
        if to:
            conds.append("entry_time < ?")
            args.append((datetime.strptime(to, "%Y-%m-%d") + timedelta(days=1) - IST_OFFSET).isoformat())
    except ValueError:
        return jsonify({"error": "from / to must be YYYY-MM-DD"}), 400
    if conds:
        sql += " WHERE " + " AND ".join(conds)
    sql += " ORDER BY id"
    try:
        with get_db() as conn:
            rows = [dict(r) for r in conn.execute(sql, tuple(args)).fetchall()]
    except Exception:
        return jsonify({"error": "database unavailable"}), 503
    for r in rows:
        # entry / exit times are stored in UTC; add IST copies so a reviewer need not convert
        for col in ("entry_time", "exit_time"):
            v = r.get(col)
            if v:
                try:
                    r[col + "_ist"] = (datetime.fromisoformat(str(v)) + IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S")
                except ValueError:
                    pass
    return _csv_response(rows, f"RTT-trades-{(datetime.utcnow() + IST_OFFSET).strftime('%Y-%m-%d')}.csv")


@app.route("/export/settings.csv")
def export_settings_csv():
    try:
        with get_db() as conn:
            rows = conn.execute("SELECT key, value FROM settings ORDER BY key").fetchall()
    except Exception:
        return jsonify({"error": "database unavailable"}), 503
    out = [{"key": r["key"], "value": r["value"]} for r in rows
           if not any(w in (r["key"] or "").lower() for w in _CSV_SECRET_WORDS)]
    return _csv_response(out, f"RTT-settings-{(datetime.utcnow() + IST_OFFSET).strftime('%Y-%m-%d')}.csv")


# ---------------------------------------------------------------------------
# Previous-day inside-bar BACKTEST (Market EYE). For every Buy / Sell alert stock-day of the last N trading days: was
# the previous day an inside bar, did the day break its level (high for Buy, low for Sell), was the day's volume at or
# above the average, and how did the stock close. The control group is the same break of an ORDINARY previous day's
# high / low - the fair comparison, because "broke the level" is partly just what a rising stock does.
# Uses one daily-candle download per alerted stock (background thread) plus the stored alerts and paper trades.
# ---------------------------------------------------------------------------
IB_BT_GROUPS = [
    ("all", "All alerts"),
    ("noib", "No inside bar yesterday"),
    ("noib_broke", "No inside bar - broke yesterday's high / low (control)"),
    ("noib_broke_vol", "No inside bar - broke it + day volume \u2265 average (control)"),
    ("ib", "Inside bar yesterday"),
    ("ib_nobreak", "Inside bar - its level NOT broken"),
    ("ib_broke", "Inside bar - broke its high / low"),
    ("ib_broke_vol", "Inside bar - broke it + day volume \u2265 average"),
]


def _ib_bt_calc(daily_by_sym: dict, alerts_by_date: dict, trades: list, vol_n: int = 10) -> dict:
    """daily_by_sym: {symbol: raw daily candles}; alerts_by_date: {date: [(symbol, 'Buy'|'Sell')]}; trades: [{d, sym, cat,
    pnl, pnl_pct}]. Pure function."""
    prepared = {}
    for sym, raw in daily_by_sym.items():
        prepared[sym] = sorted(({"d": c[0][:10], "h": float(c[2]), "l": float(c[3]), "c": float(c[4]), "v": float(c[5] or 0)}
                                for c in raw), key=lambda r: r["d"])
    items, by_key = [], {}
    for d, alerts in alerts_by_date.items():
        seen = set()
        for sym, cat in alerts:
            if cat not in ("Buy", "Sell") or (sym, cat) in seen or sym not in prepared:
                continue
            seen.add((sym, cat))
            cs = prepared[sym]
            info = _daily_ib_calc(daily_by_sym[sym], d)
            day = next((c for c in cs if c["d"] == d), None)
            prev = [c for c in cs if c["d"] < d]
            if not info or not day or not prev or prev[-1]["d"] != info["date"] or prev[-1]["c"] <= 0:
                continue
            pc = prev[-1]["c"]
            buy = cat == "Buy"
            sign = 1.0 if buy else -1.0
            level = info["ib_high"] if buy else info["ib_low"]
            vols = [c["v"] for c in prev[-vol_n:]]
            avg = sum(vols) / len(vols) if len(vols) >= 5 else None
            broke = (day["h"] > level) if buy else (day["l"] < level)
            it = {"d": d, "sym": sym, "cat": cat, "is_ib": info["is_ib"], "broke": broke,
                  "vol_ok": (avg is not None and avg > 0 and day["v"] >= avg),
                  "dir_pct": (day["c"] / pc - 1.0) * 100.0 * sign,
                  "best_pct": ((day["h"] / pc - 1.0) if buy else (1.0 - day["l"] / pc)) * 100.0,
                  "beyond": (day["c"] - level) / level * 100.0 * sign if level else None}
            items.append(it)
            by_key[(d, sym, cat)] = it
    preds = {
        "all": lambda r: True,
        "noib": lambda r: not r["is_ib"],
        "noib_broke": lambda r: not r["is_ib"] and r["broke"],
        "noib_broke_vol": lambda r: not r["is_ib"] and r["broke"] and r["vol_ok"],
        "ib": lambda r: r["is_ib"],
        "ib_nobreak": lambda r: r["is_ib"] and not r["broke"],
        "ib_broke": lambda r: r["is_ib"] and r["broke"],
        "ib_broke_vol": lambda r: r["is_ib"] and r["broke"] and r["vol_ok"],
    }

    def avg_of(rows, k):
        v = [r[k] for r in rows if r.get(k) is not None]
        return round(sum(v) / len(v), 2) if v else None

    def agg(rows, broke_group):
        n = len(rows)
        out = {"n": n, "avg_dir_pct": avg_of(rows, "dir_pct"), "avg_best_pct": avg_of(rows, "best_pct"),
               "up_pct": round(sum(1 for r in rows if r["dir_pct"] > 0) / n * 100, 1) if n else None}
        if broke_group:
            held = [r for r in rows if r.get("beyond") is not None]
            out["hold_pct"] = round(sum(1 for r in held if r["beyond"] > 0) / len(held) * 100, 1) if held else None
            out["avg_beyond"] = avg_of(rows, "beyond")
        return out

    def agg_trades(rows):
        n = len(rows)
        pc_ = [r["pnl_pct"] for r in rows if r.get("pnl_pct") is not None]
        return {"n": n, "win_pct": round(sum(1 for r in rows if (r["pnl"] or 0) > 0) / n * 100, 1) if n else None,
                "avg_pnl_pct": round(sum(pc_) / len(pc_), 2) if pc_ else None,
                "total_pnl": round(sum((r["pnl"] or 0) for r in rows), 0) if n else 0}

    trade_rows = []
    for t in trades:
        it = by_key.get((t["d"], t["sym"], t["cat"]))
        if it:
            trade_rows.append({**t, "it": it})
    groups = []
    for key, label in IB_BT_GROUPS:
        g = {"key": key, "label": label}
        for side in ("All", "Buy", "Sell"):
            sel = [r for r in items if (side == "All" or r["cat"] == side) and preds[key](r)]
            tsel = [t for t in trade_rows if (side == "All" or t["cat"] == side) and preds[key](t["it"])]
            g[side] = {"alerts": agg(sel, key in ("noib_broke", "noib_broke_vol", "ib_broke", "ib_broke_vol")),
                       "trades": agg_trades(tsel)}
        groups.append(g)
    return {"groups": groups, "alerts": len(items), "trades": len(trade_rows), "days": len({r["d"] for r in items})}


_ib_bt: dict = {}
_ib_bt_lock = threading.Lock()


def _ib_bt_worker(days: int, token: str) -> None:
    st = _ib_bt[days]
    try:
        d = datetime.strptime(_ist_today_str(), "%Y-%m-%d")
        dates = []
        while len(dates) < days:
            d -= timedelta(days=1)
            if d.weekday() < 5:
                dates.append(d.strftime("%Y-%m-%d"))
        alerts_by_date = {dd: [((a.get("symbol") or "").strip().upper(), categorize(a)) for a in _alerts_for_ist_date(dd)] for dd in dates}
        lo_t = (datetime.strptime(min(dates), "%Y-%m-%d") - IST_OFFSET).isoformat()
        hi_t = (datetime.strptime(max(dates), "%Y-%m-%d") + timedelta(days=1) - IST_OFFSET).isoformat()
        with get_db() as conn:
            trows = conn.execute("SELECT symbol, direction, entry_time, pnl, pnl_pct FROM paper_trades "
                                 "WHERE pnl IS NOT NULL AND entry_time >= ? AND entry_time < ?", (lo_t, hi_t)).fetchall()
        trades = []
        for r in trows:
            try:
                td = (datetime.fromisoformat(r["entry_time"]) + IST_OFFSET).strftime("%Y-%m-%d")
            except (TypeError, ValueError):
                continue
            if r["direction"] in ("Buy", "Sell"):
                trades.append({"d": td, "sym": (r["symbol"] or "").strip().upper(), "cat": r["direction"],
                               "pnl": r["pnl"], "pnl_pct": r["pnl_pct"]})
        syms = sorted({s_ for al in alerts_by_date.values() for s_, c_ in al if s_ and c_ in ("Buy", "Sell")})
        st["total"] = len(syms)
        frm = (datetime.strptime(min(dates), "%Y-%m-%d") - timedelta(days=25)).strftime("%Y-%m-%d")
        daily: dict = {}
        for sym in syms:
            key = get_instrument_key(sym)
            if key:
                try:
                    daily[sym] = _vol_fetch_candles(f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}/days/1/{max(dates)}/{frm}", token) or []
                except Exception:
                    pass
                time.sleep(0.12)
            st["done"] += 1
        st["result"] = _ib_bt_calc(daily, alerts_by_date, trades)
        st["state"] = "done"
    except Exception as e:
        st["state"], st["error"] = "error", f"{type(e).__name__}: {e}"
    finally:
        st["finished"] = time.time()


@app.route("/api/ib-break-log")
def api_ib_break_log():
    """?days=N (default 20) -> the noted previous-day inside-bar breaks with what the stock did after the note, and a
    summary split by whether day volume was already at or above the average when the break was noticed."""
    try:
        n = max(1, min(90, int(request.args.get("days", "20"))))
    except ValueError:
        n = 20
    frm = (datetime.utcnow() + IST_OFFSET - timedelta(days=n * 7 // 5 + 3)).strftime("%Y-%m-%d")
    try:
        with get_db() as conn:
            rows = [dict(r) for r in conn.execute("SELECT * FROM ib_break_log WHERE date >= ? ORDER BY date DESC, first_seen DESC", (frm,)).fetchall()]
    except Exception:
        return jsonify({"error": "database unavailable"}), 503
    return jsonify(_ib_log_summary(rows[:2000]))


def _ib_log_summary(rows: list) -> dict:
    """Pure: adds direction-aware outcomes to each noted break and the two summaries. 'after' = from the price when the
    break was noticed (or, for the +vol view, when volume first reached the average)."""
    out_rows = []
    for r in rows:
        buy = r["category"] == "Buy"
        sg = 1.0 if buy else -1.0

        def pct(base, px):
            return None if (not base or px is None) else round((px - base) / base * 100.0 * sg, 2)
        best_px = r["max_px"] if buy else r["min_px"]
        out_rows.append({**r,
                         "last_after_pct": pct(r["price_seen"], r["last_px"]), "best_after_pct": pct(r["price_seen"], best_px),
                         "vol_last_after_pct": pct(r["vol_ok_price"], r["last_px"]), "vol_best_after_pct": pct(r["vol_ok_price"], best_px)})

    def agg(sel, k_last, k_best):
        v = [x[k_last] for x in sel if x[k_last] is not None]
        b = [x[k_best] for x in sel if x[k_best] is not None]
        return {"n": len(v), "avg_last": round(sum(v) / len(v), 2) if v else None,
                "avg_best": round(sum(b) / len(b), 2) if b else None,
                "up_pct": round(sum(1 for x in v if x > 0) / len(v) * 100, 1) if v else None}
    summary = {
        "vol_ok_when_seen": agg([x for x in out_rows if x["vol_ok_seen"]], "last_after_pct", "best_after_pct"),
        "vol_below_when_seen": agg([x for x in out_rows if not x["vol_ok_seen"]], "last_after_pct", "best_after_pct"),
        "from_vol_ok_moment": agg([x for x in out_rows if x["vol_ok_price"] is not None], "vol_last_after_pct", "vol_best_after_pct"),
    }
    return {"rows": out_rows, "summary": summary, "days": len({x["date"] for x in out_rows})}


@app.route("/export/ib-breaks.csv")
def export_ib_breaks_csv():
    try:
        with get_db() as conn:
            rows = [dict(r) for r in conn.execute("SELECT * FROM ib_break_log ORDER BY date DESC, first_seen DESC").fetchall()]
    except Exception:
        return jsonify({"error": "database unavailable"}), 503
    return _csv_response(_ib_log_summary(rows)["rows"], f"RTT-ib-breaks-{(datetime.utcnow() + IST_OFFSET).strftime('%Y-%m-%d')}.csv")


@app.route("/api/ib-backtest")
def api_ib_backtest():
    """?days=N (5-60, default 20) [&refresh=1] -> {state: running|done|error, done, total, result}. The daily candles are
    downloaded in a background thread (one call per alerted stock), so the page polls this until state is done."""
    try:
        days = max(5, min(60, int(request.args.get("days", "20"))))
    except ValueError:
        days = 20
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    with _ib_bt_lock:
        st = _ib_bt.get(days)
        stale = (st is None or (st["state"] == "running" and time.time() - st["started"] > 900)
                 or (st["state"] != "running" and (request.args.get("refresh") or time.time() - (st.get("finished") or 0) > 1800)))
        if stale:
            st = _ib_bt[days] = {"state": "running", "done": 0, "total": 0, "started": time.time()}
            threading.Thread(target=_ib_bt_worker, args=(days, token), daemon=True, name="ib-backtest").start()
        out = {k: v for k, v in st.items() if k not in ("started", "finished")}
    return jsonify(out)


# ---------------------------------------------------------------------------
# LOW VOLUME RESEARCH (Market EYE): replays every Low Volume setup of past days from the stored 09:30 lists + that day's
# 5-minute candles, exactly as the Low Volume tab reads them (_lowvol_analyze), and measures what the stock did after
# the breakout: how far it ran before the stop (a 5-min close beyond the low-volume candle's low / high) and where a
# target would have worked. All numbers are on the STOCK in %, not on the option.
# ---------------------------------------------------------------------------
LV_TARGETS = [0.3, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]
LV_SIGNAL_CUTOFF = "14:45"        # no entries after this (the breakout candle must close by then)
LV_EOD_HM = "15:15"               # a position still open is closed at the close of the last candle starting before this


def _lv_replay(candles: list, side: str) -> dict | None:
    """candles: one day's 5-min candles [{hm, o, h, l, c, v}] oldest first. Finds the first Low Volume breakout of the
    day for this side, enters at the close of the candle on which it is first seen, and walks the rest of the day.
    Returns None when there was no breakout (or it came after the cutoff). Pure function."""
    buy = side == "Buy"
    for k in range(4, len(candles) + 1):
        a = _lowvol_analyze(candles[:k], side, None)
        if a.get("state") != "breakout":
            continue
        sig = candles[k - 1]
        end_h, end_m = divmod(int(sig["hm"][:2]) * 60 + int(sig["hm"][3:]) + 5, 60)
        sig_hm = f"{end_h:02d}:{end_m:02d}"
        if sig_hm > LV_SIGNAL_CUTOFF:
            return None
        entry, stop, level = sig["c"], a["stop"], a["level"]
        if not entry or entry <= 0:
            return None
        risk = ((entry - stop) if buy else (stop - entry)) / entry * 100.0
        chase = ((entry - level) / level * 100.0) * (1 if buy else -1) if level else None
        best, stop_hit = 0.0, None
        last_close = entry
        for c in candles[k:]:
            if c["hm"] >= LV_EOD_HM:
                break
            fav = ((c["h"] - entry) if buy else (entry - c["l"])) / entry * 100.0
            best = max(best, fav)
            last_close = c["c"]
            if (buy and c["c"] < stop) or ((not buy) and c["c"] > stop):
                stop_hit = {"hm": c["hm"], "pct": round(((c["c"] - entry) if buy else (entry - c["c"])) / entry * 100.0, 2)}
                break
        eod_pct = round(((last_close - entry) if buy else (entry - last_close)) / entry * 100.0, 2)
        return {"side": side, "signal": sig_hm, "lv_time": a.get("lv_time"), "entry": round(entry, 2), "stop": stop,
                "risk_pct": round(risk, 2), "chase_pct": None if chase is None else round(chase, 2),
                "bo_vol_x": a.get("bo_vol_x"), "bo_ago": a.get("bo_ago", 0), "lv_ib": bool(a.get("lv_ib")), "best_pct": round(best, 2),
                "stop_hm": stop_hit["hm"] if stop_hit else None,
                "result_pct": stop_hit["pct"] if stop_hit else eod_pct, "eod_pct": eod_pct}
    return None


def _lv_r_stats(rows: list) -> dict:
    """Risk:reward view. R = the stop distance of each breakout. A target of k R is reached when the best move before
    the stop was at least k x the stop distance; the trade then makes +k R, otherwise it ends as it did with no target
    (stop = about -1 R, or the 15:15 close). Break-even hit rate for k R is 1 / (1 + k). Pure function."""
    n = len(rows)
    if not n:
        return {"n": 0}
    ratios = sorted(r["best_pct"] / r["risk_pct"] for r in rows)
    out = {"n": n, "median_mfe_r": round(ratios[n // 2] if n % 2 else (ratios[n // 2 - 1] + ratios[n // 2]) / 2, 2),
           "avg_r_no_target": round(sum(r["result_pct"] / r["risk_pct"] for r in rows) / n, 2), "rows": []}
    for k in LV_R_TARGETS:
        hit = sum(1 for r in rows if r["best_pct"] >= k * r["risk_pct"])
        avg_r = sum(k if r["best_pct"] >= k * r["risk_pct"] else r["result_pct"] / r["risk_pct"] for r in rows) / n
        avg_pct = sum(k * r["risk_pct"] if r["best_pct"] >= k * r["risk_pct"] else r["result_pct"] for r in rows) / n
        out["rows"].append({"r": k, "hit_pct": round(hit / n * 100, 1), "avg_r": round(avg_r, 2), "avg_pct": round(avg_pct, 3),
                            "breakeven_pct": round(100 / (1 + k), 1)})
    return out


def _lv_research_calc(setups: list, trades: list, cfg: dict) -> dict:
    """setups: [{date, symbol, ...result of _lv_replay}], trades: real Low Volume trades [{d, sym, pnl, pnl_pct}]."""
    traded = {(t["d"], t["sym"]) for t in trades}
    for r in setups:
        r["traded"] = (r["date"], r["symbol"]) in traded
        r["auto_ok"] = (r["bo_ago"] <= cfg["max_age"] and (r["bo_vol_x"] or 0) >= cfg["min_bo_vol_x"]
                        and (r["chase_pct"] is None or r["chase_pct"] <= cfg["max_chase_pct"]))

    def stats(rows: list) -> dict:
        n = len(rows)
        if not n:
            return {"n": 0}
        best = sorted(r["best_pct"] for r in rows)
        out = {"n": n, "stop_hit_pct": round(sum(1 for r in rows if r["stop_hm"]) / n * 100, 1),
               "avg_risk": round(sum(r["risk_pct"] for r in rows) / n, 2),
               "avg_best": round(sum(best) / n, 2), "median_best": round(best[n // 2] if n % 2 else (best[n // 2 - 1] + best[n // 2]) / 2, 2),
               "avg_result": round(sum(r["result_pct"] for r in rows) / n, 2),
               "reach": [round(sum(1 for r in rows if r["best_pct"] >= t) / n * 100, 1) for t in LV_TARGETS],   # same order as LV_TARGETS
               "targets": []}
        out["rr"] = round(out["avg_best"] / out["avg_risk"], 2) if out["avg_risk"] else None
        rr_rows = [r for r in rows if r["risk_pct"] and r["risk_pct"] > 0]
        out["r_targets"] = _lv_r_stats(rr_rows)
        out["r_bands"] = [{"label": ("under %g%%" % hi) if lo == 0 else (("over %g%%" % lo) if hi >= 999 else "%g-%g%%" % (lo, hi)),
                           **_lv_r_stats([r for r in rr_rows if lo <= r["risk_pct"] < hi])} for lo, hi in LV_R_BANDS]
        for t in LV_TARGETS:
            res = [t if r["best_pct"] >= t else r["result_pct"] for r in rows]
            out["targets"].append({"target": t, "hit_pct": round(sum(1 for r in rows if r["best_pct"] >= t) / n * 100, 1),
                                   "avg_result": round(sum(res) / n, 2)})
        return out
    groups = [("All breakouts", setups), ("Buy (top gainers)", [r for r in setups if r["side"] == "Buy"]),
              ("Sell (top losers)", [r for r in setups if r["side"] == "Sell"]),
              ("Passing your auto-entry filters", [r for r in setups if r["auto_ok"]]),
              ("LV candle is also an inside bar", [r for r in setups if r.get("lv_ib")]),
              ("LV candle is not an inside bar", [r for r in setups if not r.get("lv_ib")]),
              ("Flow leader sector, same direction", [r for r in setups if r.get("flow_match")]),
              ("Not a flow leader (days with flow data)", [r for r in setups if r.get("flow_known") and not r.get("flow_match")])]
    tn = len(trades)
    pcts = [t["pnl_pct"] for t in trades if t.get("pnl_pct") is not None]
    return {"groups": [{"label": lbl, **stats(rows)} for lbl, rows in groups], "setups": setups,
            "trades": {"n": tn, "win_pct": round(sum(1 for t in trades if (t["pnl"] or 0) > 0) / tn * 100, 1) if tn else None,
                       "avg_pnl_pct": round(sum(pcts) / len(pcts), 2) if pcts else None,
                       "total_pnl": round(sum((t["pnl"] or 0) for t in trades), 0) if tn else 0},
            "cfg": cfg, "targets": LV_TARGETS, "r_targets": LV_R_TARGETS}


_lv_res: dict = {}
_lv_res_lock = threading.Lock()


def _research_dates(days: int) -> list[str]:
    """The trading days a research run replays, newest first. Today is included once the market has closed (after 15:30
    IST on a weekday); before that the newest day is the previous trading day, because today's candles are not complete."""
    now = datetime.utcnow() + IST_OFFSET
    d = datetime.strptime(now.strftime("%Y-%m-%d"), "%Y-%m-%d")
    dates = []
    if now.weekday() < 5 and now.hour * 60 + now.minute >= 15 * 60 + 30:
        dates.append(d.strftime("%Y-%m-%d"))
    while len(dates) < days:
        d -= timedelta(days=1)
        if d.weekday() < 5:
            dates.append(d.strftime("%Y-%m-%d"))
    return dates


def _research_candle_url(key: str, dd: str) -> str:
    """5-min candles of one day: the intraday endpoint for today, the dated history endpoint for earlier days."""
    q = urllib.parse.quote(key, safe="|")
    if dd == _ist_today_str():
        return f"https://api.upstox.com/v3/historical-candle/intraday/{q}/minutes/5"
    return f"https://api.upstox.com/v3/historical-candle/{q}/minutes/5/{dd}/{dd}"


def _flow_fields(fl_by_date: dict, dd: str, sym: str, side: str) -> dict:
    """Research columns: was this stock's sector one of the day's net-flow leaders (Settings: top N, ranked by Rs cr or %),
    and does the flow direction match the trade (Buy in a flow-IN sector, Sell in a flow-OUT sector)? flow_known is False
    for days with no stored 09:25 flow figures (those setups are left out of the comparison)."""
    fl = fl_by_date.get(dd) or {}
    sec = get_sector(sym)
    info = fl.get(sec) or {}
    fside = info.get("side")
    return {"sector": sec, "flow_known": bool(fl), "flow_side": fside, "flow_rank": info.get("rank"), "flow_cr": info.get("cr"),
            "flow_match": bool(fside) and fside == ("in" if side == "Buy" else "out")}


def _lv_research_worker(days: int, token: str) -> None:
    st = _lv_res[days]
    try:
        dates = _research_dates(days)
        fl_by_date = {}
        for dd in dates:
            try:
                fl_by_date[dd] = _sector_flow_for_date(dd)
            except Exception:
                fl_by_date[dd] = {}
        jobs = []
        for dd in dates:
            snap = _lowvol_load_snapshot(dd)
            if not snap:
                continue
            for r in snap.get("gainers", []):
                jobs.append((dd, r["symbol"], "Buy"))
            for r in snap.get("losers", []):
                jobs.append((dd, r["symbol"], "Sell"))
        st["total"], st["days_with_list"] = len(jobs), len({j[0] for j in jobs})
        setups = []
        for dd, sym, side in jobs:
            key = get_instrument_key(sym)
            if key:
                try:
                    raw = _vol_fetch_candles(_research_candle_url(key, dd), token)
                    candles = [{"hm": str(c[0])[11:16], "o": float(c[1]), "h": float(c[2]), "l": float(c[3]), "c": float(c[4]), "v": float(c[5] or 0)}
                               for c in raw if str(c[0])[:10] == dd]
                    res = _lv_replay(candles, side) if len(candles) >= 5 else None
                    if res:
                        setups.append({"date": dd, "symbol": sym, **res, **_flow_fields(fl_by_date, dd, sym, side)})
                except Exception:
                    pass
                time.sleep(0.12)
            st["done"] += 1
        trades = []
        lo_t = (datetime.strptime(min(dates), "%Y-%m-%d") - IST_OFFSET).isoformat()
        hi_t = (datetime.strptime(max(dates), "%Y-%m-%d") + timedelta(days=1) - IST_OFFSET).isoformat()
        with get_db() as conn:
            for r in conn.execute("SELECT symbol, entry_time, pnl, pnl_pct FROM paper_trades WHERE scan_name = 'Low Volume Scanner' "
                                  "AND pnl IS NOT NULL AND entry_time >= ? AND entry_time < ?", (lo_t, hi_t)).fetchall():
                try:
                    trades.append({"d": (datetime.fromisoformat(r["entry_time"]) + IST_OFFSET).strftime("%Y-%m-%d"),
                                   "sym": (r["symbol"] or "").strip().upper(), "pnl": r["pnl"], "pnl_pct": r["pnl_pct"]})
                except (TypeError, ValueError):
                    pass
        setups.sort(key=lambda r: (r["date"], r["signal"]), reverse=True)
        st["result"] = _lv_research_calc(setups, trades, _lowvol_auto_cfg())
        st["state"] = "done"
    except Exception as e:
        st["state"], st["error"] = "error", f"{type(e).__name__}: {e}"
    finally:
        st["finished"] = time.time()


@app.route("/api/lv-research")
def api_lv_research():
    """?days=N (5-60, default 20) [&refresh=1] -> {state: running|done|error, done, total, result}. Candles are downloaded
    in a background thread (one call per stock-day of the stored 09:30 lists); the page polls until state is done."""
    try:
        days = max(5, min(60, int(request.args.get("days", "20"))))
    except ValueError:
        days = 20
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    with _lv_res_lock:
        st = _lv_res.get(days)
        stale = (st is None or (st["state"] == "running" and time.time() - st["started"] > 1200)
                 or (st["state"] != "running" and (request.args.get("refresh") or time.time() - (st.get("finished") or 0) > 1800)))
        if stale:
            st = _lv_res[days] = {"state": "running", "done": 0, "total": 0, "started": time.time()}
            threading.Thread(target=_lv_research_worker, args=(days, token), daemon=True, name="lv-research").start()
        out = {k: v for k, v in st.items() if k not in ("started", "finished")}
    return jsonify(out)


@app.route("/api/lv-research.csv")
def api_lv_research_csv():
    """?days=N -> every Low Volume setup of the last finished research run for that N (the page lists only the latest 300),
    one row each with the R figures, ready for a spreadsheet. Run the Low Volume research on Market EYE first."""
    try:
        days = max(5, min(60, int(request.args.get("days", "20"))))
    except ValueError:
        days = 20
    st = _lv_res.get(days)
    if not st or st.get("state") != "done":
        return Response("Run the Low Volume research on Market EYE for this number of days first.", status=409, mimetype="text/plain")
    cols = ["date", "symbol", "side", "lv_time", "lv_ib", "signal", "entry", "stop", "risk_pct", "chase_pct", "bo_vol_x", "bo_ago",
            "best_pct", "best_r", "stop_hm", "result_pct", "result_r", "eod_pct", "auto_ok",
            "sector", "flow_known", "flow_side", "flow_rank", "flow_cr", "flow_match"]
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(cols)
    for r in st["result"]["setups"]:
        row = dict(r)
        risk = r.get("risk_pct")
        row["best_r"] = round(r["best_pct"] / risk, 2) if risk and r.get("best_pct") is not None else ""
        row["result_r"] = round(r["result_pct"] / risk, 2) if risk and r.get("result_pct") is not None else ""
        w.writerow([row.get(c, "") if row.get(c) is not None else "" for c in cols])
    return Response("\ufeff" + buf.getvalue(), mimetype="text/csv",
                    headers={"Content-Disposition": f"attachment; filename=RTT-low-volume-setups-{days}d.csv"})


# ---------------------------------------------------------------------------
# INSIDE-BAR RESEARCH (Market EYE): the same question as the Low Volume research, for the Index page alerts. Every stored
# Buy / Sell alert of past days is replayed on that day's 5-minute candles exactly as the live rule reads them
# (_ib_find_levels: an inside bar followed by a breakout candle that closed beyond it, within the last IB_LOOKBACK closed
# candles at alert time). Entry = the alert's price, stop = the inside bar's low (Buy) / high (Sell) closed beyond by a
# 5-min candle, open positions end at 15:15, no entries after 14:45. All numbers are % of the STOCK's price.
# ---------------------------------------------------------------------------
def _ib_replay(candles: list, side: str, alert_min: float, trigger_px: float | None) -> tuple[str, dict | None]:
    """candles: one day's 5-min candles [{hm, o, h, l, c, v}] oldest first; alert_min = the alert's IST time as minutes
    since midnight (with seconds as a fraction). Returns (status, setup): status is 'ok' (setup filled), 'no_ib' (no
    inside bar + breakout at that moment), 'bad_stop' (the stop would sit on the wrong side of the entry) or 'late'
    (after the entry cut-off). Pure function."""
    def start_min(c: dict) -> int:
        return int(c["hm"][:2]) * 60 + int(c["hm"][3:])
    if f"{int(alert_min // 60):02d}:{int(alert_min % 60):02d}" > LV_SIGNAL_CUTOFF:
        return "late", None
    buy = side == "Buy"
    closed = [c for c in candles if start_min(c) + 5 <= alert_min - 3 / 60]
    lv = _ib_find_levels(closed, side)
    if not lv:
        return "no_ib", None
    entry = trigger_px if trigger_px and trigger_px > 0 else closed[-1]["c"]
    stop = lv["stop"]
    risk_abs = (entry - stop) if buy else (stop - entry)
    if risk_abs <= 0:
        return "bad_stop", None
    risk = risk_abs / entry * 100.0
    boundary = int(alert_min // 5) * 5
    ib_low, ib_x = _ib_lowest_vol(closed, lv["time"])
    best, stop_hit, last_close = 0.0, None, entry
    for c in candles:
        if start_min(c) < boundary:
            continue
        if c["hm"] >= LV_EOD_HM:
            break
        fav = ((c["h"] - entry) if buy else (entry - c["l"])) / entry * 100.0
        best = max(best, fav)
        last_close = c["c"]
        if (buy and c["c"] < stop) or ((not buy) and c["c"] > stop):
            stop_hit = {"hm": c["hm"], "pct": round(((c["c"] - entry) if buy else (entry - c["c"])) / entry * 100.0, 2)}
            break
    eod_pct = round(((last_close - entry) if buy else (entry - last_close)) / entry * 100.0, 2)
    h, m = divmod(int(alert_min), 60)
    return "ok", {"side": side, "signal": f"{h:02d}:{m:02d}", "ib_time": lv["time"], "bo_time": lv["bo_time"], "entry": round(entry, 2),
                  "ib_lowest": bool(ib_low), "ib_vol_x": ib_x,
                  "stop": stop, "risk_pct": round(risk, 2), "best_pct": round(best, 2),
                  "best_r": round(best / risk, 2) if risk else None, "stop_hm": stop_hit["hm"] if stop_hit else None,
                  "result_pct": stop_hit["pct"] if stop_hit else eod_pct, "eod_pct": eod_pct}


def _ib_research_calc(setups: list, trades: list, alerts_total: int, alerts_with_ib: int) -> dict:
    def stats(rows: list) -> dict:
        n = len(rows)
        if not n:
            return {"n": 0}
        best = sorted(r["best_pct"] for r in rows)
        return {"n": n, "stop_hit_pct": round(sum(1 for r in rows if r["stop_hm"]) / n * 100, 1),
                "avg_risk": round(sum(r["risk_pct"] for r in rows) / n, 2), "avg_best": round(sum(best) / n, 2),
                "median_best": round(best[n // 2] if n % 2 else (best[n // 2 - 1] + best[n // 2]) / 2, 2),
                "avg_result": round(sum(r["result_pct"] for r in rows) / n, 2),
                "r_targets": _lv_r_stats([r for r in rows if r["risk_pct"] > 0]),
                "r_bands": [{"label": ("under %g%%" % hi) if lo == 0 else (("over %g%%" % lo) if hi >= 999 else "%g-%g%%" % (lo, hi)),
                             **_lv_r_stats([r for r in rows if lo <= r["risk_pct"] < hi])} for lo, hi in LV_R_BANDS]}
    groups = [("All inside-bar alerts", setups), ("Buy", [r for r in setups if r["side"] == "Buy"]),
              ("Sell", [r for r in setups if r["side"] == "Sell"]),
              ("IB candle has the day's lowest volume", [r for r in setups if r.get("ib_lowest")]),
              ("IB candle is not the lowest-volume", [r for r in setups if not r.get("ib_lowest")]),
              ("Flow leader sector, same direction", [r for r in setups if r.get("flow_match")]),
              ("Not a flow leader (days with flow data)", [r for r in setups if r.get("flow_known") and not r.get("flow_match")])]
    tn = len(trades)
    pcts = [t["pnl_pct"] for t in trades if t.get("pnl_pct") is not None]
    return {"groups": [{"label": lbl, **stats(rows)} for lbl, rows in groups], "setups": setups,
            "alerts": {"total": alerts_total, "with_ib": alerts_with_ib},
            "trades": {"n": tn, "win_pct": round(sum(1 for t in trades if (t["pnl"] or 0) > 0) / tn * 100, 1) if tn else None,
                       "avg_pnl_pct": round(sum(pcts) / len(pcts), 2) if pcts else None,
                       "total_pnl": round(sum((t["pnl"] or 0) for t in trades), 0) if tn else 0},
            "r_targets": LV_R_TARGETS}


_ib_res: dict = {}
_ib_res_lock = threading.Lock()


def _ib_research_worker(days: int, token: str) -> None:
    st = _ib_res[days]
    try:
        dates = _research_dates(days)
        fl_by_date = {}
        for dd in dates:
            try:
                fl_by_date[dd] = _sector_flow_for_date(dd)
            except Exception:
                fl_by_date[dd] = {}
        jobs = []        # (date, symbol, [(side, alert_min, price)]) - one candle download per stock-day
        n_alerts = 0
        for dd in dates:
            per_sym: dict = {}
            for a in sorted(_alerts_for_ist_date(dd), key=lambda x: x.get("created_at") or ""):
                text = f"{a.get('scan_name', '')} {a.get('alert_name', '')}".lower()
                side = categorize(a)
                if side not in ("Buy", "Sell") or "low volume" in text:
                    continue
                try:
                    t_ist = datetime.fromisoformat(a["created_at"]) + IST_OFFSET
                    px = float(a.get("trigger_price"))
                except (TypeError, ValueError):
                    px = None
                    try:
                        t_ist = datetime.fromisoformat(a["created_at"]) + IST_OFFSET
                    except (TypeError, ValueError):
                        continue
                sym = (a.get("symbol") or "").strip().upper()
                if sym:
                    per_sym.setdefault(sym, []).append((side, t_ist.hour * 60 + t_ist.minute + t_ist.second / 60.0, px))
            for sym, lst in per_sym.items():
                jobs.append((dd, sym, lst))
                n_alerts += len({x[0] for x in lst})
        st["total"], st["alerts_total"] = len(jobs), n_alerts
        setups, with_ib = [], 0
        for dd, sym, lst in jobs:
            key = get_instrument_key(sym)
            if key:
                try:
                    raw = _vol_fetch_candles(_research_candle_url(key, dd), token)
                    candles = [{"hm": str(c[0])[11:16], "o": float(c[1]), "h": float(c[2]), "l": float(c[3]), "c": float(c[4]), "v": float(c[5] or 0)}
                              for c in raw if str(c[0])[:10] == dd]
                    if len(candles) >= 5:
                        done_sides = set()          # the FIRST alert of a side that has an inside bar counts, one per stock per day
                        for side, amin, px in lst:
                            if side in done_sides:
                                continue
                            status, res = _ib_replay(candles, side, amin, px)
                            if status in ("ok", "bad_stop"):
                                with_ib += 1
                                done_sides.add(side)
                            if status == "ok":
                                setups.append({"date": dd, "symbol": sym, **res, **_flow_fields(fl_by_date, dd, sym, side)})
                except Exception:
                    pass
                time.sleep(0.12)
            st["done"] += 1
        trades = []
        lo_t = (datetime.strptime(min(dates), "%Y-%m-%d") - IST_OFFSET).isoformat()
        hi_t = (datetime.strptime(_ist_today_str(), "%Y-%m-%d") + timedelta(days=1) - IST_OFFSET).isoformat()
        with get_db() as conn:
            for r in conn.execute("SELECT pnl, pnl_pct FROM paper_trades WHERE strategy = 'IB_STOP' AND pnl IS NOT NULL "
                                  "AND entry_time >= ? AND entry_time < ?", (lo_t, hi_t)).fetchall():
                trades.append({"pnl": r["pnl"], "pnl_pct": r["pnl_pct"]})
        setups.sort(key=lambda r: (r["date"], r["signal"]), reverse=True)
        st["result"] = _ib_research_calc(setups, trades, n_alerts, with_ib)
        st["state"] = "done"
    except Exception as e:
        st["state"], st["error"] = "error", f"{type(e).__name__}: {e}"
    finally:
        st["finished"] = time.time()


@app.route("/api/ib-research")
def api_ib_research():
    """?days=N (5-60, default 20) [&refresh=1] -> {state: running|done|error, done, total, result}. Candles are downloaded
    in a background thread (one call per alerted stock-day); the page polls until state is done."""
    try:
        days = max(5, min(60, int(request.args.get("days", "20"))))
    except ValueError:
        days = 20
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    with _ib_res_lock:
        st = _ib_res.get(days)
        stale = (st is None or (st["state"] == "running" and time.time() - st["started"] > 1800)
                 or (st["state"] != "running" and (request.args.get("refresh") or time.time() - (st.get("finished") or 0) > 1800)))
        if stale:
            st = _ib_res[days] = {"state": "running", "done": 0, "total": 0, "started": time.time()}
            threading.Thread(target=_ib_research_worker, args=(days, token), daemon=True, name="ib-research").start()
        out = {k: v for k, v in st.items() if k not in ("started", "finished")}
    return jsonify(out)


@app.route("/api/ib-research.csv")
def api_ib_research_csv():
    """?days=N -> every inside-bar setup of the last finished research run for that N (the page itself lists only the
    latest 300), one row each with the R figures, ready for a spreadsheet. Run the research on Market EYE first."""
    try:
        days = max(5, min(60, int(request.args.get("days", "20"))))
    except ValueError:
        days = 20
    st = _ib_res.get(days)
    if not st or st.get("state") != "done":
        return Response("Run the inside-bar research on Market EYE for this number of days first.", status=409, mimetype="text/plain")
    cols = ["date", "symbol", "side", "ib_time", "bo_time", "signal", "entry", "stop", "risk_pct", "best_pct", "best_r",
            "stop_hm", "result_pct", "result_r", "eod_pct", "ib_lowest", "ib_vol_x",
            "sector", "flow_known", "flow_side", "flow_rank", "flow_cr", "flow_match"]
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(cols)
    for r in st["result"]["setups"]:
        row = dict(r)
        row["result_r"] = round(r["result_pct"] / r["risk_pct"], 2) if r.get("risk_pct") else ""
        w.writerow([row.get(c, "") if row.get(c) is not None else "" for c in cols])
    return Response("\ufeff" + buf.getvalue(), mimetype="text/csv",
                    headers={"Content-Disposition": f"attachment; filename=RTT-inside-bar-setups-{days}d.csv"})


@app.route("/api/flow-leaders")
def api_flow_leaders():
    """?date=YYYY-MM-DD -> the flow-IN / flow-OUT leader sectors and their F&O stocks, each with its % change
    (live for today, end-of-day for past days), Top-10 gainer / loser rank, and whether it had a Buy / Sell alert."""
    date_str = (request.args.get("date") or "").strip()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "date must be YYYY-MM-DD"}), 400
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    token = get_setting("upstox_access_token")
    _sector_0925_for_dates([date_str], token)
    lead = _sector_flow_for_date(date_str)
    cfg = _flow_cfg()
    if not lead:
        return jsonify({"ready": False, "groups": [], "leader_cfg": cfg})
    pcts, as_of, source = {}, None, "none"
    if date_str == today:
        data = get_fno_movers_cached(token) if token else None
        if data and data.get("pcts"):
            pcts, as_of, source = data["pcts"], data.get("as_of"), "live"
    if not pcts:
        try:
            with get_db() as conn:
                rows = conn.execute("SELECT symbol, pct FROM fno_daily_change WHERE date = ? AND pct IS NOT NULL",
                                    (date_str,)).fetchall()
            pcts = {r["symbol"]: float(r["pct"]) for r in rows}
            source = "end-of-day" if pcts else "none"
        except Exception:
            pcts = {}
    order = sorted(pcts.items(), key=lambda kv: kv[1])
    lose_rank = {s: i for i, (s, _p) in enumerate(order[:FNO_MOVERS_TOP_N], 1)}
    gain_rank = {s: i for i, (s, _p) in enumerate(reversed(order[-FNO_MOVERS_TOP_N:]), 1)}
    alert_side: dict = {}
    try:
        for a in _alerts_for_ist_date(date_str):
            sym = (a.get("symbol") or "").strip().upper()
            cat = categorize(a)
            if sym and cat in ("Buy", "Sell") and sym not in alert_side:
                alert_side[sym] = cat
    except Exception:
        pass
    groups = []
    for side in ("in", "out"):
        for name, v in sorted(((n, x) for n, x in lead.items() if x["side"] == side), key=lambda kv: kv[1]["rank"]):
            stocks = [{"symbol": sym, "pct": pcts.get(sym), "gain_rank": gain_rank.get(sym),
                       "lose_rank": lose_rank.get(sym), "alert": alert_side.get(sym)}
                      for sym, sec in SECTOR_MAP.items() if sec == name]
            stocks.sort(key=lambda x: (x["pct"] is None, -(x["pct"] or 0) if side == "in" else (x["pct"] or 0)))
            groups.append({"side": side, "sector": name, "rank": v["rank"], "flow_cr": v["cr"], "flow_pct": v["pct"],
                           "stocks": stocks})
    return jsonify({"ready": True, "groups": groups, "as_of": as_of, "source": source, "leader_cfg": cfg,
                    "movers_n": FNO_MOVERS_TOP_N})


@app.route("/api/flow-leaders-history")
def api_flow_leaders_history():
    """?days=N (default 20, max 60) -> day by day: did the flow-IN sectors' stocks end up among the day's top
    gainers and the flow-OUT sectors' among the losers? Only days that have BOTH the stored 09:25 sector flow and
    a stored full-day F&O ranking (First Candle > Top movers study fills the latter) are included."""
    try:
        n = max(1, min(60, int(request.args.get("days", "20"))))
    except ValueError:
        n = 20
    try:
        with get_db() as conn:
            drows = conn.execute("SELECT DISTINCT date FROM sector_0925 WHERE buy_val IS NOT NULL ORDER BY date DESC LIMIT ?", (n,)).fetchall()
            dates = [r["date"] for r in drows]
            if not dates:
                return jsonify({"days": [], "summary": {}, "available": 0})
            ph = ",".join("?" for _ in dates)
            srows = conn.execute(f"SELECT date, sector, pct, n, buy_val, sell_val FROM sector_0925 WHERE date IN ({ph})", tuple(dates)).fetchall()
            prows = conn.execute(f"SELECT date, symbol, pct FROM fno_daily_change WHERE date IN ({ph}) AND pct IS NOT NULL", tuple(dates)).fetchall()
    except Exception:
        return jsonify({"error": "database unavailable"}), 503
    sec_by_date: dict = {}
    for r in srows:
        sec_by_date.setdefault(r["date"], {})[r["sector"]] = {"n": r["n"], "buy_val": r["buy_val"], "sell_val": r["sell_val"]}
    pct_by_date: dict = {}
    for r in prows:
        pct_by_date.setdefault(r["date"], {})[r["symbol"]] = float(r["pct"])
    cfg = _flow_cfg()
    out = _flow_history_calc(sec_by_date, pct_by_date, cfg["top_n"], cfg["rank_by"], FNO_MOVERS_TOP_N)
    out["available"] = len(dates)
    return jsonify(out)


GATE_MODES = [("none", "No sector filter"), ("pct", "By % change (top N)"), ("flow", "Net flow - Buy and Sell"),
              ("flow_buy", "Net flow - Buy only"), ("flow_sell", "Net flow - Sell only"), ("both", "% change AND net flow")]


def _gate_mode_passes(mode: str, cat: str, sector: str, pct_top: set, pct_bottom: set, flow: dict) -> bool:
    """Would the sector filter in this mode have let a Buy / Sell on this sector through? Mirrors sector_qualifies."""
    side = (flow.get(sector) or {}).get("side")
    flow_ok = side == ("in" if cat == "Buy" else "out")
    pct_ok = sector in (pct_top if cat == "Buy" else pct_bottom)
    if mode == "none":
        return True
    if mode == "pct":
        return pct_ok
    if mode == "flow":
        return flow_ok
    if mode == "flow_buy":
        return flow_ok if cat == "Buy" else True
    if mode == "flow_sell":
        return flow_ok if cat == "Sell" else True
    return pct_ok and flow_ok            # both


def _flow_backtest_calc(sec_by_date: dict, alerts_by_date: dict, pcts_by_date: dict, trades: list,
                        top_n_flow: int, rank_by: str, top_n_pct: int, movers_n: int = 10) -> dict:
    """Replays the sector filter modes over stored history. For every mode: how many Buy / Sell alerts (stock-days)
    and closed paper trades it would have KEPT vs SKIPPED, and how those finished (the stock's day % in the alert's
    direction, whether it ended in the day's top-N movers in that direction, and the trades' recorded P&L).
    Pure function."""
    items = []                                # one per alert stock-day: date, cat, sector, dir_pct, hit
    for d, alerts in alerts_by_date.items():
        full, pcts = sec_by_date.get(d), pcts_by_date.get(d)
        if not full or not pcts or len(pcts) < 100:
            continue
        flow = _flow_leaders_calc(full, top_n_flow, rank_by)
        ranked = sorted(((n, v["pct"]) for n, v in full.items() if v.get("pct") is not None), key=lambda kv: kv[1], reverse=True)
        pct_top = {n for n, _ in ranked[:top_n_pct]}
        pct_bottom = {n for n, _ in ranked[-top_n_pct:]}
        order = sorted(pcts.items(), key=lambda kv: kv[1])
        losers, gainers = {s for s, _ in order[:movers_n]}, {s for s, _ in order[-movers_n:]}
        seen = set()
        for sym, cat in alerts:
            if (sym, cat) in seen or sym not in pcts or cat not in ("Buy", "Sell"):
                continue
            seen.add((sym, cat))
            sec = SECTOR_MAP.get(sym)
            items.append({"d": d, "cat": cat, "sym": sym, "sec": sec, "ctx": (flow, pct_top, pct_bottom),
                          "dir_pct": pcts[sym] if cat == "Buy" else -pcts[sym],
                          "hit": sym in (gainers if cat == "Buy" else losers)})
    ctx_by_date = {}
    for it in items:
        ctx_by_date[it["d"]] = it["ctx"]
    trade_rows = []
    for t in trades:
        ctx = ctx_by_date.get(t["d"])
        if ctx is None:
            continue
        trade_rows.append({**t, "sec": SECTOR_MAP.get(t["sym"]), "ctx": ctx})

    def agg_alerts(rows):
        n = len(rows)
        return {"n": n, "avg_dir_pct": round(sum(r["dir_pct"] for r in rows) / n, 2) if n else None,
                "hit_pct": round(sum(1 for r in rows if r["hit"]) / n * 100, 1) if n else None,
                "up_pct": round(sum(1 for r in rows if r["dir_pct"] > 0) / n * 100, 1) if n else None}

    def agg_trades(rows):
        n = len(rows)
        pc = [r["pnl_pct"] for r in rows if r.get("pnl_pct") is not None]
        return {"n": n, "win_pct": round(sum(1 for r in rows if (r["pnl"] or 0) > 0) / n * 100, 1) if n else None,
                "avg_pnl_pct": round(sum(pc) / len(pc), 2) if pc else None,
                "total_pnl": round(sum((r["pnl"] or 0) for r in rows), 0) if n else 0}

    modes = []
    for key, label in GATE_MODES:
        row = {"mode": key, "label": label}
        for side in ("Buy", "Sell", "All"):
            sel = (lambda r: True) if side == "All" else (lambda r, s=side: r["cat"] == s)
            ok_a, no_a, ok_t, no_t = [], [], [], []
            for r in items:
                if sel(r):
                    (ok_a if _gate_mode_passes(key, r["cat"], r["sec"], r["ctx"][1], r["ctx"][2], r["ctx"][0]) else no_a).append(r)
            for r in trade_rows:
                if sel(r):
                    (ok_t if _gate_mode_passes(key, r["cat"], r["sec"], r["ctx"][1], r["ctx"][2], r["ctx"][0]) else no_t).append(r)
            row[side] = {"kept": agg_alerts(ok_a), "skipped": agg_alerts(no_a),
                         "trades_kept": agg_trades(ok_t), "trades_skipped": agg_trades(no_t)}
        modes.append(row)
    return {"modes": modes, "days": len({it["d"] for it in items}), "alerts": len(items), "trades": len(trade_rows),
            "top_n_flow": top_n_flow, "top_n_pct": top_n_pct, "rank_by": rank_by, "movers_n": movers_n}


@app.route("/api/flow-gate-backtest")
def api_flow_gate_backtest():
    """?days=N (default 20, max 60) -> every sector-filter mode replayed on the stored history (see
    _flow_backtest_calc). Uses only stored data: sector_0925, alerts, fno_daily_change, paper_trades."""
    try:
        n = max(1, min(60, int(request.args.get("days", "20"))))
    except ValueError:
        n = 20
    try:
        with get_db() as conn:
            dates = [r["date"] for r in conn.execute(
                "SELECT DISTINCT date FROM sector_0925 WHERE buy_val IS NOT NULL ORDER BY date DESC LIMIT ?", (n,)).fetchall()]
            if not dates:
                return jsonify({"modes": [], "days": 0, "alerts": 0, "trades": 0})
            ph = ",".join("?" for _ in dates)
            srows = conn.execute(f"SELECT date, sector, pct, n, buy_val, sell_val FROM sector_0925 WHERE date IN ({ph})", tuple(dates)).fetchall()
            prows = conn.execute(f"SELECT date, symbol, pct FROM fno_daily_change WHERE date IN ({ph}) AND pct IS NOT NULL", tuple(dates)).fetchall()
            lo = (datetime.strptime(min(dates), "%Y-%m-%d") - IST_OFFSET).isoformat()
            hi = (datetime.strptime(max(dates), "%Y-%m-%d") + timedelta(days=1) - IST_OFFSET).isoformat()
            trows = conn.execute("SELECT symbol, direction, entry_time, pnl, pnl_pct FROM paper_trades "
                                 "WHERE pnl IS NOT NULL AND entry_time >= ? AND entry_time < ?", (lo, hi)).fetchall()
        alerts_by_date = {}
        for d in dates:
            alerts_by_date[d] = [((a.get("symbol") or "").strip().upper(), categorize(a)) for a in _alerts_for_ist_date(d)]
    except Exception:
        return jsonify({"error": "database unavailable"}), 503
    sec_by_date: dict = {}
    for r in srows:
        sec_by_date.setdefault(r["date"], {})[r["sector"]] = {"n": r["n"], "pct": r["pct"], "buy_val": r["buy_val"], "sell_val": r["sell_val"]}
    pct_by_date: dict = {}
    for r in prows:
        pct_by_date.setdefault(r["date"], {})[r["symbol"]] = float(r["pct"])
    trades = []
    for r in trows:
        try:
            d = (datetime.fromisoformat(r["entry_time"]) + IST_OFFSET).strftime("%Y-%m-%d")
        except (TypeError, ValueError):
            continue
        if r["direction"] in ("Buy", "Sell"):
            trades.append({"d": d, "sym": (r["symbol"] or "").strip().upper(), "cat": r["direction"],
                           "pnl": r["pnl"], "pnl_pct": r["pnl_pct"]})
    cfg = _flow_cfg()
    out = _flow_backtest_calc(sec_by_date, alerts_by_date, pct_by_date, trades, cfg["top_n"], cfg["rank_by"],
                              get_sector_filter_top_n(), FNO_MOVERS_TOP_N)
    out["available"] = len(dates)
    return jsonify(out)


@app.route("/api/market-oi")
def api_market_oi():
    """?date=YYYY-MM-DD -> change in OI for that day's alerted stocks. Today = live; past days = the logged 09:26 snapshot."""
    date_str = (request.args.get("date") or "").strip()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "date must be YYYY-MM-DD"}), 400
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    try:
        sides: dict = {}
        for a in _alerts_for_ist_date(date_str):
            sym = (a.get("symbol") or "").strip().upper()
            cat = categorize(a)
            if sym and sym not in sides and cat in ("Buy", "Sell"):
                sides[sym] = cat
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    if not sides:
        return jsonify({"state": "done", "source": "none", "rows": [], "message": "no alerts on this date"})
    if date_str < today:
        try:
            with get_db() as conn:
                snap = conn.execute("SELECT * FROM oi_snapshot WHERE date = ?", (date_str,)).fetchall()
        except (psycopg2.Error, RuntimeError):
            return jsonify({"error": "database unavailable"}), 503
        by = {r["symbol"]: r for r in snap}
        rows = [_oi_row(sym, by[sym]["oi"], by[sym]["prev_oi"], by[sym]["price_pct"], by[sym]["vwap_pct"], side,
                        by[sym]["buy_qty"], by[sym]["sell_qty"]) for sym, side in sides.items() if sym in by]
        return jsonify({"state": "done", "source": "snapshot", "rows": rows, "alerted": len(sides),
                        "message": None if rows else "no ~09:26 OI snapshot was logged for this day (it cannot be backfilled)"})
    if date_str > today:
        return jsonify({"state": "done", "source": "none", "rows": [], "message": "future date"})
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "Upstox token missing"}), 400
    if not _futures_cache:
        get_instrument_key("RELIANCE")
    syms = [s for s in sides if _fut_key(s, today)]
    if _oi_prev["date"] != today:
        _oi_prev["date"], _oi_prev["map"] = today, {}
    missing = [s for s in syms if s not in _oi_prev["map"]]
    if missing:
        with _oi_lock:
            if _oi_state["state"] != "running":
                _oi_state["state"] = "running"
                threading.Thread(target=_oi_prev_job, args=(token, missing, today), daemon=True).start()
    sig = tuple(sorted(syms))
    c = _oi_quote_cache
    if c["sig"] != sig or time.time() - c["t"] > 20:
        try:
            c["data"], c["sig"], c["t"] = _oi_quotes(syms, token, today), sig, time.time()
        except Exception as e:
            return jsonify({"error": f"Upstox quote failed: {type(e).__name__}: {e}"}), 502
    q = c["data"]
    rows = [_oi_row(s, q[s]["oi"], _oi_prev["map"].get(s), q[s]["price_pct"], q[s]["vwap_pct"], sides[s],
                    q[s]["buy_qty"], q[s]["sell_qty"]) for s in syms if s in q and s in _oi_prev["map"]]
    return jsonify({"state": _oi_state["state"] if missing else "done", "source": "live", "rows": rows,
                    "alerted": len(sides), "no_future": [s for s in sides if not _fut_key(s, today)],
                    "done": _oi_state["done"], "total": _oi_state["total"], "failed": _oi_state["failed"],
                    "last_error": _oi_state["last_error"], "as_of": (datetime.utcnow() + IST_OFFSET).strftime("%H:%M:%S")})


def resample_1min_to_5min(candles_1min: list) -> list[tuple[float, float, float, float]]:
    """candles_1min: list of (timestamp_str, open, high, low, close, volume, oi),
    oldest first. Groups consecutive 1-min candles into 5-min buckets aligned
    to the clock (e.g. 09:15-09:19), the way real 5-min candles work.

    The most recent bucket is dropped unless it has collected a full 5
    one-minute candles. Upstox's intraday endpoint returns the
    currently-forming minute as its last row, so without this the final
    "5-min candle" here would really just be a partial bar whose close is
    the live price at the moment of the API call - not a settled close.
    Every exit rule that reads closes[-1] as "the latest candle's close"
    (RSI Momentum's EMA9 structure check, the 5-EMA reversal check, ATR
    trail peak tracking) was treating that live in-progress tick as a
    confirmed candle close, which could fire an exit on a brief intra-bar
    dip that reverses before the candle actually finishes forming."""
    buckets: dict = {}
    counts: dict = {}
    order = []
    for c in candles_1min:
        ts_str, o, h, l, cl = c[0], c[1], c[2], c[3], c[4]
        dt = datetime.fromisoformat(ts_str)
        bucket_minute = (dt.minute // 5) * 5
        bucket_key = dt.replace(minute=bucket_minute, second=0, microsecond=0)
        if bucket_key not in buckets:
            buckets[bucket_key] = [o, h, l, cl]
            counts[bucket_key] = 1
            order.append(bucket_key)
        else:
            b = buckets[bucket_key]
            b[1] = max(b[1], h)
            b[2] = min(b[2], l)
            b[3] = cl
            counts[bucket_key] += 1
    if order and counts[order[-1]] < 5:
        order = order[:-1]
    return [tuple(buckets[k]) for k in order]


def resample_1min_to_5min_with_time(candles_1min: list) -> list[tuple[str, float, float, float, float]]:
    """Same bucketing as resample_1min_to_5min, but keeps each bucket's
    start time (as 'HH:MM') - needed for charting, where the plain OHLC
    tuples elsewhere in this file don't carry enough to label an x-axis."""
    buckets: dict = {}
    order = []
    for c in candles_1min:
        ts_str, o, h, l, cl = c[0], c[1], c[2], c[3], c[4]
        dt = datetime.fromisoformat(ts_str)
        bucket_minute = (dt.minute // 5) * 5
        bucket_key = dt.replace(minute=bucket_minute, second=0, microsecond=0)
        if bucket_key not in buckets:
            buckets[bucket_key] = [o, h, l, cl]
            order.append(bucket_key)
        else:
            b = buckets[bucket_key]
            b[1] = max(b[1], h)
            b[2] = min(b[2], l)
            b[3] = cl
    return [(k.strftime("%H:%M"), *buckets[k]) for k in order]


def fetch_previous_day_high_low(instrument_key: str, access_token: str) -> tuple[float | None, float | None, float | None]:
    """The most recent COMPLETED trading day's high, low, and close - used
    for the dashboard's per-alert PDH/PDL reference lines, and (close
    included, added for this) as the basis for Camarilla Ladder's pivot
    levels. Same day-candle endpoint the sector prev-close loader already
    uses."""
    today = _ist_today_str()
    from_date = (datetime.utcnow() + IST_OFFSET - timedelta(days=10)).strftime("%Y-%m-%d")
    url = (
        f"https://api.upstox.com/v3/historical-candle/"
        f"{urllib.parse.quote(instrument_key, safe='|')}/days/1/{today}/{from_date}"
    )
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode())
        candles = (payload.get("data") or {}).get("candles") or []
        # Newest-first; the first entry is the most recent COMPLETED day.
        if candles:
            return candles[0][2], candles[0][3], candles[0][4]
    except Exception:
        pass
    return None, None, None


def compute_camarilla_target_ladder(direction: str, pdh: float, pdl: float, pdc: float) -> list[float] | None:
    """Standard Camarilla pivot formula (Nick Scott, publicly documented -
    not a guess at anyone's proprietary indicator). Range = previous day's
    High - Low; each tier is previous day's Close plus/minus a fraction of
    that range:
        R1 = PDC + Range*1.1/12   R2 = PDC + Range*1.1/6
        R3 = PDC + Range*1.1/4    R4 = PDC + Range*1.1/2
        S1..S4 mirror these below PDC.
    Returns [T1, T2, T3, T4] in the direction relevant to this trade - the
    resistance ladder (R1-R4) for a Buy, the support ladder (S1-S4,
    ascending order so T1 is nearest first) for a Sell. None if any input
    is missing (previous-day data unavailable)."""
    if pdh is None or pdl is None or pdc is None:
        return None
    day_range = pdh - pdl
    if direction == "Buy":
        return [
            pdc + day_range * 1.1 / 12,
            pdc + day_range * 1.1 / 6,
            pdc + day_range * 1.1 / 4,
            pdc + day_range * 1.1 / 2,
        ]
    else:
        return [
            pdc - day_range * 1.1 / 12,
            pdc - day_range * 1.1 / 6,
            pdc - day_range * 1.1 / 4,
            pdc - day_range * 1.1 / 2,
        ]


def camarilla_ratchet_stage_reached(direction: str, spot_price: float, tiers: list[float], current_stage: int) -> int:
    """How many Camarilla tiers spot_price has reached, starting from
    current_stage (ratchet is one-directional - never reports a LOWER
    stage than what's already been locked in, even if price pulls back
    below a tier it already touched)."""
    stage = current_stage
    for i, tier in enumerate(tiers, start=1):
        if i <= stage:
            continue
        reached = (spot_price >= tier) if direction == "Buy" else (spot_price <= tier)
        if reached:
            stage = i
        else:
            break
    return stage


def fetch_first_5min_candle(instrument_key: str, access_token: str) -> tuple[float, float] | None:
    """Today's first 5-min candle (09:15-09:20 IST) High/Low, for First
    5-Min Fib Exit (strategy #13). Uses the same cached today-only fetch
    everything else uses (fetch_5min_candles_cached) - candles[0] is the
    oldest, i.e. the first one of the day, once it exists. Returns None
    before that first candle has actually closed (~09:20) - by far the
    common case in practice since the earliest-entry-time setting
    defaults to 09:30, already past that point, but a trade opened
    unusually early (or with that setting changed) may need a few extra
    polls before this becomes available. Callers should treat None the
    same as "not computed yet, retry" rather than a hard failure."""
    candles = fetch_5min_candles_cached(instrument_key, access_token)
    if not candles:
        return None
    o, h, l, c = candles[0]
    return h, l


def compute_first_5min_fib_targets(direction: str, first_high: float, first_low: float) -> tuple[float, float, float, float, float, float, float, float]:
    """Fibonacci-extension-style targets off today's first 5-min candle,
    per Rajaram's own worked levels: candle High = the 1.00 level, Low =
    the 0.00 level, Range = High - Low. Extended from 4 tiers to 8, same
    0.5-range-per-step pattern continued further - real trades (NMDC,
    PHOENIXLTD, JSWSTEEL) showed entries already priced above the old T4
    on a fast-moving day, forcing an immediate near-zero-profit exit
    right at entry while the underlying kept running well past it
    afterward. More headroom fixes that without changing the rule
    itself - it's still "exit at whichever tier is the final one
    reached, or on reversal through the current floor," just with more
    room before "final" is reached:
        Buy:  T1=High+Range*0.5 (1.50) ... T8=High+Range*4.0 (5.00)
        Sell: T1=Low-Range*0.5 (-0.50) ... T8=Low-Range*4.0 (-4.00)
    A bigger first candle produces bigger target distances and vice
    versa, by design - the whole point of basing it on that candle's own
    range rather than a fixed point distance."""
    rng = first_high - first_low
    steps = (0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0)
    if direction == "Buy":
        return tuple(first_high + rng * s for s in steps)
    else:
        return tuple(first_low - rng * s for s in steps)


def fib_stage_transition(direction: str, current_stage: int, tiers: list[float], spot_price: float) -> tuple[int, str | None]:
    """The whole T1-T4 ratchet state machine for 1st 5-Min FIB levels
    strategy (#13), as one pure function - called ONCE for paper's own
    stage and ONCE for live's own stage, each poll, so paper and live are
    always judged independently and can never end up silently riding
    each other's progress (a real bug found and fixed earlier: computing
    this only against paper's stage meant a trade where paper had
    already closed but live was still open would stop evaluating further
    tiers/reversal for live entirely).

    Rule, per tier N (1-4): once tier N is reached, the "floor" becomes
    tier N. If price advances to tier N+1, the floor ratchets forward to
    N+1 and watching continues. If price instead falls back through the
    CURRENT floor before reaching the next tier, exit now, booked near
    that floor. Reaching T4 (the last tier) is an immediate full exit -
    there's nothing further to ratchet to.

    Handles a fast move clearing more than one tier within a single poll
    correctly in both directions: advancing through several tiers at
    once still lands on the correct (highest reached) stage, and if that
    multi-tier jump reaches T4 directly, it resolves to "target" (exit)
    rather than silently arming and waiting - the same class of bug
    fixed for the original 2-tier version, now handled generally for any
    number of tiers.

    Returns (new_stage, outcome) where outcome is None (nothing to do
    yet), "target" (a tier was reached that triggers an exit - always
    true for T4, since it's the final tier), or "reversed" (fell back
    through the current floor without reaching the next tier)."""
    n = len(tiers)
    if current_stage >= n:
        return current_stage, None  # already fully resolved (T4 exit already fired when it happened)

    # Check how far forward price has advanced from wherever it
    # currently stands, handling a multi-tier jump in one poll.
    new_stage = current_stage
    for i in range(current_stage + 1, n + 1):
        tier = tiers[i - 1]
        reached = (spot_price >= tier) if direction == "Buy" else (spot_price <= tier)
        if reached:
            new_stage = i
        else:
            break

    if new_stage > current_stage:
        if new_stage == n:
            return new_stage, "target"  # reached T4 (directly or via a multi-tier jump) - exit
        return new_stage, None  # advanced to an intermediate tier - ratchet the floor, keep watching

    if current_stage == 0:
        return 0, None  # still pre-T1, nothing to reverse against yet

    # No further tier reached this pass - check reversal against the
    # CURRENT floor (the last tier already reached). Tightest possible
    # trigger, by explicit choice: fires the moment spot is AT or back
    # through the floor, not only once confirmed clearly past it - a
    # 5-second poll still can't catch the exact instant price equals the
    # floor, so this avoids adding any extra confirmation margin on top
    # of that unavoidable polling gap.
    floor = tiers[current_stage - 1]
    reversed_ = (spot_price <= floor) if direction == "Buy" else (spot_price >= floor)
    return current_stage, ("reversed" if reversed_ else None)


def get_fib_reversal_mode() -> str:
    """How the 1st 5 Min FIB strategy decides a reversal through its floor.
    'candle_close' (default): touching the floor only ARMS the check - the
    trade exits only once a COMPLETE 5-min candle of the underlying has
    CLOSED at/through the floor (Buy: close <= floor, Sell: close >= floor).
    If the candle closes back on the right side, the trade carries on.
    'touch': the older behaviour - exit the moment the live price touches
    the floor. Switch with the setting key fib_reversal_mode."""
    return "touch" if get_setting("fib_reversal_mode", "candle_close") == "touch" else "candle_close"


_fib_close_cache: dict = {}   # (trade id, side, stage) -> (5-min boundary checked, confirmed, info)
_fib_reach_seen: dict = {}    # fallback "first seen" time for trades that were already at a stage before this rule existed


def fib_floor_closed_through(trade_id: int, side: str, direction: str, floor: float, stage: int,
                             reach_iso: str | None, spot_key: str, access_token: str) -> tuple[bool, dict]:
    """True once a COMPLETE 5-min candle of the underlying - one that ENDED
    after the floor tier was reached (the candle in which it was reached
    counts) - has closed at or through that floor. Evaluated once per
    5-min boundary per trade/side/stage (cached), from 1-minute candles so
    each candle's timestamp is known. If candles can't be fetched or the
    newest minute isn't in yet, returns False (no exit this pass; the next
    poll retries) - it never exits on missing data."""
    now_ist = datetime.utcnow() + IST_OFFSET
    if reach_iso:
        try:
            reach_ist = datetime.fromisoformat(reach_iso) + IST_OFFSET
        except ValueError:
            reach_ist = _fib_reach_seen.setdefault((trade_id, side, stage), now_ist)
    else:
        reach_ist = _fib_reach_seen.setdefault((trade_id, side, stage), now_ist)
    boundary = now_ist.replace(minute=(now_ist.minute // 5) * 5, second=0, microsecond=0)
    key = (trade_id, side, stage)
    cached = _fib_close_cache.get(key)
    if cached and cached[0] == boundary:
        return cached[1], cached[2]
    try:
        rows = _fetch_1min_raw(spot_key, access_token)
    except Exception:
        return False, {}
    if not rows:
        return False, {}
    data_through = _to_naive_ist(rows[-1][0]) + timedelta(minutes=1)   # end of the newest 1-min candle we have
    hit, info = False, {}
    for k, (_o, _h, _l, c) in _spot_5min_buckets(rows, now_ist):
        end = k + timedelta(minutes=5)
        if end <= reach_ist or end > data_through:
            continue
        if (c <= floor) if direction == "Buy" else (c >= floor):
            hit, info = True, {"candle": k.strftime("%H:%M"), "close": c}
            break
    if data_through >= boundary:   # the newest finished candle was covered - safe to reuse until the next boundary
        _fib_close_cache[key] = (boundary, hit, info)
    return hit, info


def fetch_5min_candles_with_time(instrument_key: str, access_token: str) -> list[tuple[str, float, float, float, float]]:
    """Same data source as fetch_5min_candles, but keeps each candle's
    time label - used only by the dashboard's on-demand per-alert chart
    (see /api/chart/<symbol>), fetched lazily on click, never for the
    whole alert list at once."""
    url = f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(instrument_key, safe='|')}/minutes/1"
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        payload = json.loads(resp.read().decode())
    raw_candles = payload.get("data", {}).get("candles", [])
    raw_candles = sorted(raw_candles, key=lambda c: c[0])
    return resample_1min_to_5min_with_time(raw_candles)


def fetch_5min_candles(instrument_key: str, access_token: str) -> list[tuple[float, float, float, float]]:
    """Fetches today's 1-minute candles from Upstox (their intraday API only
    supports 1minute or 30minute - not 5minute directly) and combines them
    into 5-minute candles ourselves. Returns (open, high, low, close),
    oldest first."""
    url = f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(instrument_key, safe='|')}/minutes/1"
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
        },
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        payload = json.loads(resp.read().decode())
    raw_candles = payload.get("data", {}).get("candles", [])
    # Upstox candle format: [timestamp, open, high, low, close, volume, oi]
    raw_candles = sorted(raw_candles, key=lambda c: c[0])
    return resample_1min_to_5min(raw_candles)


_prev_session_candle_cache: dict[str, list] = {}


def fetch_prev_session_5min_candles(instrument_key: str, access_token: str) -> list[tuple[float, float, float, float]]:
    """Backfills the tail end of the LAST COMPLETED trading session's
    5-min candles, so RSI/EMA/ATR aren't blind for the first 70+ minutes
    of every single trading day waiting on today's candles alone.
    Upstox's historical-candle endpoint (the non-'intraday' one) supports
    up to a month of 1-minute data per their own docs, so this asks for
    the last 7 calendar days ending yesterday (covers weekends/holidays)
    and keeps only the single most recent day actually present in the
    response. Cached per instrument+day - one extra Upstox call per
    symbol per day, not one per exit-check poll. Never raises; an empty
    list just means the caller falls back to today-only data."""
    cache_key = f"{instrument_key}:{_ist_today_str()}"
    if cache_key in _prev_session_candle_cache:
        return _prev_session_candle_cache[cache_key]
    # Prune entries from any earlier day before adding today's - this
    # cache previously grew by one entry per traded instrument PER DAY
    # forever, with nothing ever removing old ones. Small individually
    # (~60 candle tuples each) but unbounded over weeks/months of runtime
    # is still a genuine slow leak worth closing.
    today_str = _ist_today_str()
    stale_keys = [k for k in _prev_session_candle_cache if not k.endswith(f":{today_str}")]
    for k in stale_keys:
        del _prev_session_candle_cache[k]
    from_date = (datetime.utcnow() + IST_OFFSET - timedelta(days=7)).strftime("%Y-%m-%d")
    to_date = (datetime.utcnow() + IST_OFFSET - timedelta(days=1)).strftime("%Y-%m-%d")
    url = (
        f"https://api.upstox.com/v3/historical-candle/"
        f"{urllib.parse.quote(instrument_key, safe='|')}/minutes/1/{to_date}/{from_date}"
    )
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    result: list = []
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            payload = json.loads(resp.read().decode())
        raw_candles = payload.get("data", {}).get("candles", [])
        raw_candles = sorted(raw_candles, key=lambda c: c[0])
        if raw_candles:
            # Keep only the most recent calendar day present, so a warmup
            # fetch spanning a long weekend/holiday doesn't bridge two
            # sessions together with a misleading overnight gap.
            last_day = raw_candles[-1][0][:10]
            raw_candles = [c for c in raw_candles if c[0][:10] == last_day]
        result = resample_1min_to_5min(raw_candles)[-60:]
    except Exception:
        result = []
    _prev_session_candle_cache[cache_key] = result
    return result


_today_candle_cache: dict[str, tuple[float, list]] = {}  # instrument_key -> (fetched_at_monotonic, candles)
_CANDLE_CACHE_TTL_SECONDS = 30
_candle_cooldown_until: dict[str, float] = {}   # instrument_key -> monotonic time before which we don't retry after a 429
_CANDLE_429_COOLDOWN_SECONDS = 30
_CANDLE_STALE_MAX_SECONDS = 600           # last good candles may be reused this long while Upstox is rate-limiting us


def fetch_5min_candles_cached(instrument_key: str, access_token: str) -> list[tuple[float, float, float, float]]:
    """fetch_5min_candles, but only actually re-hits Upstox at most once
    every _CANDLE_CACHE_TTL_SECONDS instead of on every exit-check poll
    (every 5s, see EXIT_CHECK_INTERVAL_SECONDS) - polling Upstox every 5
    seconds for data that mostly hadn't changed was pure waste, and the
    main reason 'Check Exits Now' / last_checked_price felt slow.

    This used to cache by wall-clock 5-min bucket instead of a TTL, on
    the assumption a fresh 5-min candle can only appear once the clock
    crosses a bucket boundary - true in principle, but Upstox's intraday
    endpoint has its own ~1-2 minute publish lag (confirmed on their
    developer forum), so the FIRST fetch inside a new bucket could catch
    it before the just-completed candle was actually available yet. That
    stale snapshot then got locked in for the full 5 minutes, letting RSI
    trail the live chart by up to a whole extra candle. A short TTL
    bounds the staleness window tightly (worst case ~30s + Upstox's own
    lag) regardless of where that lag falls relative to a bucket edge,
    while still cutting call volume by roughly 6x."""
    cached = _today_candle_cache.get(instrument_key)
    now = time.monotonic()
    if cached and (now - cached[0]) < _CANDLE_CACHE_TTL_SECONDS:
        return cached[1]
    # Upstox answered 429 recently: don't re-hit it every 5s from the exit loop (that keeps the block alive).
    # Serve the last good candles (up to 10 min old) if we have them, otherwise fail fast as before.
    if now < _candle_cooldown_until.get(instrument_key, 0.0):
        if cached and (now - cached[0]) < _CANDLE_STALE_MAX_SECONDS:
            return cached[1]
        raise RuntimeError("Upstox candle fetch paused briefly after a rate-limit (429) error")
    try:
        result = fetch_5min_candles(instrument_key, access_token)
    except urllib.error.HTTPError as e:
        if e.code == 429:
            _candle_cooldown_until[instrument_key] = now + _CANDLE_429_COOLDOWN_SECONDS
            print(f"[candles] Upstox 429 for {instrument_key} - pausing its fetches {_CANDLE_429_COOLDOWN_SECONDS}s", flush=True)
            if cached and (now - cached[0]) < _CANDLE_STALE_MAX_SECONDS:
                return cached[1]
        raise
    _today_candle_cache[instrument_key] = (now, result)
    return result



def get_5min_candles_with_warmup(
    instrument_key: str, access_token: str, min_candles: int = 30
) -> list[tuple[float, float, float, float]]:
    """Same as fetch_5min_candles, but prepends the tail of the previous
    session when today alone doesn't have min_candles yet - this is the
    fix for RSI/EMA/ATR reading as unavailable for the first hour-plus of
    every trading day (a 14-period RSI needs 14 candles = 70 minutes of
    TODAY-only data before it can compute anything at all). Falls back to
    today-only data if the warmup fetch fails for any reason. Today's leg
    is served from fetch_5min_candles_cached, not a fresh fetch each call."""
    today_candles = fetch_5min_candles_cached(instrument_key, access_token)
    if len(today_candles) >= min_candles:
        return today_candles
    try:
        prev = fetch_prev_session_5min_candles(instrument_key, access_token)
    except Exception:
        prev = []
    if not prev:
        return today_candles
    needed = min_candles - len(today_candles)
    return prev[-needed:] + today_candles


def _current_underlying_rsi(symbol: str, access_token: str | None, existing_candles: list | None = None) -> float | None:
    """Current RSI of the UNDERLYING's 5-min candles - the value logged
    as entry_rsi/exit_rsi (and their live_ counterparts) on every trade
    regardless of exit strategy, so all strategies can be compared on
    the same underlying-momentum footing. Reuses `existing_candles` when
    the caller already fetched the underlying's spot_candles this pass
    (RSI Momentum / JOAT-family strategies always do) - only strategies
    that don't otherwise need spot candles cause an extra Upstox call
    here, and even then only at the moment a trade actually opens or
    closes, never on every poll."""
    if not access_token:
        return None
    try:
        candles = existing_candles
        if not candles:
            spot_key = get_instrument_key(symbol)
            if not spot_key:
                return None
            candles = get_5min_candles_with_warmup(spot_key, access_token)
        if not candles:
            return None
        rsi_line = calculate_rsi([c[3] for c in candles], get_rsi_period())
        current = rsi_line[-1] if rsi_line else None
        return round(current, 2) if current is not None else None
    except Exception:
        return None


def fetch_intraday_candles_with_volume(instrument_key: str, access_token: str) -> list[tuple[float, float, float, float, float]]:
    """Same endpoint as fetch_5min_candles, but keeps volume and returns
    raw 1-minute candles (not resampled) - needed for the Volume Profile
    POC calculation, which fetch_5min_candles' OHLC-only tuples don't
    carry. Returns (open, high, low, close, volume), oldest first."""
    url = f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(instrument_key, safe='|')}/minutes/1"
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        payload = json.loads(resp.read().decode())
    raw_candles = payload.get("data", {}).get("candles", [])
    # Upstox candle format: [timestamp, open, high, low, close, volume, oi]
    raw_candles = sorted(raw_candles, key=lambda c: c[0])
    return [(c[1], c[2], c[3], c[4], c[5]) for c in raw_candles]


def get_poc_price(instrument_key: str, access_token: str) -> float | None:
    """Computes the Point of Control (the price level with the highest
    traded volume) for this option contract's own price action, over
    today's session so far - a simplified Volume Profile Fixed Range: each
    1-minute candle's full volume is attributed to the bucket containing
    its close price (not split across the candle's high-low range), across
    20 buckets spanning today's close-price range. Returns None if there's
    not enough data yet to compute a meaningful profile."""
    try:
        candles = fetch_intraday_candles_with_volume(instrument_key, access_token)
    except Exception:
        return None
    if not candles or len(candles) < 3:
        return None
    closes = [c[3] for c in candles]
    lo, hi = min(closes), max(closes)
    if hi <= lo:
        return closes[-1]
    bucket_count = 20
    bucket_size = (hi - lo) / bucket_count
    volume_by_bucket: dict[int, float] = {}
    for _, _, _, close, volume in candles:
        idx = min(int((close - lo) / bucket_size), bucket_count - 1)
        volume_by_bucket[idx] = volume_by_bucket.get(idx, 0) + (volume or 0)
    if not volume_by_bucket:
        return None
    poc_bucket = max(volume_by_bucket, key=volume_by_bucket.get)
    poc_price = lo + (poc_bucket + 0.5) * bucket_size
    return round(poc_price, 2)


# ---------------------------------------------------------------------------
# Directional volume strength - the badge on each Buy/Sell dashboard card,
# and the reading logged on every trade at entry.
# ---------------------------------------------------------------------------
# What it measures, and what it deliberately does NOT claim: NSE candle
# data carries total traded volume only, never how much of it was buying vs
# selling. So this ESTIMATES "directional volume" from where each 5-min
# candle closed inside its own high-low range (the Chaikin-style
# close-location split): a candle closing near its high credits most of
# its volume to buyers, near its low to sellers. It is an estimate, and is
# always labeled "directional volume" - never literal buy/sell volume.
#
# It uses the UNDERLYING STOCK's volume, not the option contract's: the
# alerts are about the stock, and option volume on mid-caps is too thin
# and noisy to read.
#
# It compares against the SAME TIME OF DAY over the last ~10 sessions, not
# a plain 20-bar moving average. Intraday volume has a built-in shape
# (heavy open, quiet midday, busier close); a 20-bar average lags that
# shape, so "above the average" would be nearly always true just after the
# open and nearly always false at midday on every stock - it would track
# the clock, not the trade.
#
# Display + logging only. It never filters or blocks a trade.
_VOL_HISTORY_SESSIONS = 10
_VOL_MIN_HISTORY_SESSIONS = 3     # fewer than this for a time slot -> no reading, not a guess
_VOL_REFRESH_PACING_SECONDS = 0.2  # gap between per-symbol fetches in the background worker
_VOL_MAX_SYMBOLS_PER_RUN = 80
_VOL_RETRY_AFTER_SECONDS = 60      # how soon a failed/empty reading is retried (market hours)
# Since 3 Aug 2026 (NSE Closing Auction Session), F&O stocks - the only stocks
# RTT trades - stop CONTINUOUS trading at 15:15; a closing auction then runs
# to 15:35. Candles starting at/after 15:15 hold almost no real volume (a
# stray auction print can land in one), which produced readings like 0x and
# 38x. Only candles that START before this minute-of-day count, so the badge
# freezes at "as of 15:15" (the last genuine candle) instead of measuring
# the auction.
_VOL_CONTINUOUS_END_MINUTES = 15 * 60 + 15

_vol_history_cache: dict[str, dict] = {}   # instrument_key -> {"date", "slots", "failed_at"}
_vol_reading_cache: dict[str, dict] = {}   # SYMBOL -> reading (see _build_volume_reading)
_vol_refresh_lock = threading.Lock()
_vol_refresh_running = False


_mkt_tok_cache: dict = {"t": 0.0, "v": None}


def _jwt_exp(tok: str | None) -> float | None:
    """The 'exp' (expiry, epoch seconds) of a JWT token, or None. Reads the payload only; never validates or logs it."""
    try:
        import base64
        payload = tok.split(".")[1]
        payload += "=" * (-len(payload) % 4)
        return float(json.loads(base64.urlsafe_b64decode(payload.encode())).get("exp"))
    except Exception:
        return None


def _analytics_cfg() -> dict:
    """Settings state for the Upstox Analytics token (read-only, one-year token for market data and live feeds):
    token (or None), enabled flag, expiry epoch. Cached for 20 s because it is read on every market-data request."""
    now = time.time()
    if now - _mkt_tok_cache["t"] > 20 or _mkt_tok_cache["v"] is None:
        tok = (get_setting("upstox_analytics_token") or "").strip() or None
        _mkt_tok_cache["v"] = {"token": tok, "enabled": (get_setting("use_analytics_token", "false") or "false") == "true",
                               "funds": (get_setting("use_analytics_funds", "false") or "false") == "true",
                               "exp": _jwt_exp(tok) if tok else None}
        _mkt_tok_cache["t"] = now
    return _mkt_tok_cache["v"]


def _mkt_token(token: str | None) -> str | None:
    """The bearer token to use for MARKET-DATA calls (candles, LTP / quotes, option chain, the live feed). The saved
    Analytics token when it is switched on in Settings, saved and not about to expire; otherwise the normal daily access
    token passed in. Orders, funds, positions and the profile NEVER use this - they keep the daily access token."""
    cfg = _analytics_cfg()
    if cfg["enabled"] and cfg["token"] and not (cfg["exp"] and cfg["exp"] < time.time() + 60):
        return cfg["token"]
    return token


def _vol_fetch_candles(url: str, access_token: str) -> list[list]:
    """Upstox candle format: [timestamp, open, high, low, close, volume, oi],
    timestamps like '2026-10-05T09:15:00+05:30' (already IST wall-clock)."""
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        payload = json.loads(resp.read().decode())
    return sorted(payload.get("data", {}).get("candles", []), key=lambda c: c[0])


def _directional_pressure(high, low, close, volume) -> tuple[float, float]:
    """(buy_pressure, sell_pressure) for one candle - volume split by where
    the close sits in the high-low range. A zero-range candle (high == low)
    has no directional information, so it splits 50/50."""
    vol = float(volume or 0)
    if vol <= 0:
        return 0.0, 0.0
    rng = float(high or 0) - float(low or 0)
    if rng <= 0:
        return vol / 2.0, vol / 2.0
    buy = vol * (float(close) - float(low)) / rng
    return buy, vol - buy


def _volume_slots_from_raw(raw: list) -> dict:
    """Per 5-min time slot, the average volume / buy / sell over the most
    recent _VOL_HISTORY_SESSIONS sessions found in `raw`."""
    slots: dict[str, dict] = {}
    by_session: dict[str, dict[str, list]] = {}
    for c in raw:
        by_session.setdefault(c[0][:10], {})[c[0][11:16]] = c
    acc: dict[str, dict[str, list[float]]] = {}
    for day in sorted(by_session, reverse=True)[:_VOL_HISTORY_SESSIONS]:
        for slot, c in by_session[day].items():
            buy, sell = _directional_pressure(c[2], c[3], c[4], c[5])
            a = acc.setdefault(slot, {"vol": [], "buy": [], "sell": []})
            a["vol"].append(float(c[5] or 0))
            a["buy"].append(buy)
            a["sell"].append(sell)
    for slot, a in acc.items():
        n = len(a["vol"])
        slots[slot] = {
            "vol": sum(a["vol"]) / n, "buy": sum(a["buy"]) / n,
            "sell": sum(a["sell"]) / n, "n": n,
        }
    return slots


_vol_history_cache_past: dict = {}
_vol_prev_close_cache: dict = {}   # instrument_key -> (IST date, previous session's last close)


def _prev_close_from_raw(raw: list, before_date: str):
    """Close of the last candle of the most recent session earlier than before_date."""
    last = None
    for c in raw:
        if c[0][:10] < before_date:
            last = c
    return float(last[4]) if last else None


def _get_volume_history_before(instrument_key: str, access_token: str, as_of_date: str) -> dict:
    """Baseline for reconstructing a PAST day's reading: only sessions before
    that day count, exactly as the live reading on that day would have used."""
    ck = (instrument_key, as_of_date)
    if ck in _vol_history_cache_past:
        return _vol_history_cache_past[ck]
    day = datetime.strptime(as_of_date, "%Y-%m-%d")
    url = (f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(instrument_key, safe='|')}"
           f"/minutes/5/{(day - timedelta(days=1)).strftime('%Y-%m-%d')}/{(day - timedelta(days=16)).strftime('%Y-%m-%d')}")
    try:
        slots = _volume_slots_from_raw(_vol_fetch_candles(url, access_token))
    except Exception:
        slots = {}
    if slots:
        _vol_history_cache_past[ck] = slots
    return slots


def _get_volume_history(instrument_key: str, access_token: str) -> dict:
    """Per 5-min time slot ('09:15', '09:20', ...), the average total volume
    and average buy/sell directional volume over the last
    _VOL_HISTORY_SESSIONS sessions. One historical call per stock per day,
    cached for the day; an empty result (failed fetch) is only cached for
    5 minutes so a transient error doesn't blank the badge all day."""
    today = _ist_today_str()
    cached = _vol_history_cache.get(instrument_key)
    if cached and cached["date"] == today:
        if cached["slots"]:
            return cached["slots"]
        if cached.get("failed_at") and (time.monotonic() - cached["failed_at"]) < 300:
            return {}
    slots: dict[str, dict] = {}
    try:
        now_ist = datetime.utcnow() + IST_OFFSET
        to_date = (now_ist - timedelta(days=1)).strftime("%Y-%m-%d")
        from_date = (now_ist - timedelta(days=16)).strftime("%Y-%m-%d")  # ~10-11 trading days
        url = (
            f"https://api.upstox.com/v3/historical-candle/"
            f"{urllib.parse.quote(instrument_key, safe='|')}/minutes/5/{to_date}/{from_date}"
        )
        raw = _vol_fetch_candles(url, access_token)
        slots = _volume_slots_from_raw(raw)
        pc = _prev_close_from_raw(raw, today)
        if pc:
            _vol_prev_close_cache[instrument_key] = (today, pc)
    except Exception:
        slots = {}
    _vol_history_cache[instrument_key] = {
        "date": today, "slots": slots,
        "failed_at": None if slots else time.monotonic(),
    }
    return slots


def _volume_strength_label(ratio: float | None, prev_ratio: float | None) -> str | None:
    """Strong: directional volume at/above its usual level for this time of
    day AND not falling vs the previous candle (both normalized by their own
    time slot, so the intraday volume shape can't fake a trend).
    Moderate: above usual but not rising, or rising while within 80-100% of
    usual. Weak: everything else."""
    if ratio is None:
        return None
    rising = prev_ratio is not None and ratio >= prev_ratio
    if ratio >= 1.0 and rising:
        return "Strong"
    if ratio >= 1.0 or (ratio >= 0.8 and rising):
        return "Moderate"
    return "Weak"


# Session CVD (cumulative volume delta) PROXY. Display + logging only - it never gates an entry or an exit.
_CVD_RECENT_CANDLES = 6       # 6 x 5 min = the last 30 minutes
_CVD_DIV_PRICE_PCT = 0.10     # price must have moved at least this % over the recent window to call a divergence
_CVD_DIV_DELTA_PCT = 10.0     # and the recent delta must be at least this % of the recent volume, the other way


def _session_cvd(closed: list) -> dict | None:
    """closed = [(candle_start_datetime, [ts, o, h, l, c, v, ...]), ...] for today's closed continuous-session 5-min
    candles, in time order. Each candle's volume is split buy/sell by where the close sits in its high-low range (the
    same estimate the Strong/Moderate volume badge uses), so this is an ESTIMATE of real aggressor-based CVD, not the
    exchange's buyer/seller flags. Returns the whole-session cumulative delta as a % of volume, the same for the
    last _CVD_RECENT_CANDLES candles, and a divergence flag (price one way, delta the other)."""
    if not closed:
        return None
    deltas, vols = [], []
    for _st, c in closed:
        buy, sell = _directional_pressure(c[2], c[3], c[4], c[5])
        deltas.append(buy - sell)
        vols.append(float(c[5] or 0))
    tot_v = sum(vols)
    if tot_v <= 0:
        return None
    cum = sum(deltas)
    k = min(_CVD_RECENT_CANDLES, len(closed))
    rec_v = sum(vols[-k:])
    rec_d = sum(deltas[-k:])
    rec_pct = (rec_d / rec_v * 100.0) if rec_v > 0 else 0.0
    first_open = float(closed[-k][1][1] or 0)
    last_close = float(closed[-1][1][4] or 0)
    price_chg = ((last_close - first_open) / first_open * 100.0) if first_open > 0 else 0.0
    div = None
    if k >= 3:
        if price_chg >= _CVD_DIV_PRICE_PCT and rec_pct <= -_CVD_DIV_DELTA_PCT:
            div = "bearish"      # price rising while the recent delta is selling
        elif price_chg <= -_CVD_DIV_PRICE_PCT and rec_pct >= _CVD_DIV_DELTA_PCT:
            div = "bullish"      # price falling while the recent delta is buying
    start = closed[-1][0]
    return {
        "cum": int(round(cum)), "pct": round(cum / tot_v * 100.0, 1),
        "recent_pct": round(rec_pct, 1), "price_chg": round(price_chg, 2), "div": div,
        "n": len(closed), "through": (start + timedelta(minutes=5)).strftime("%H:%M"),
    }


def _build_volume_reading(symbol: str, access_token: str, as_of_ist: datetime | None = None) -> dict:
    """The full reading for one stock, both sides. `as_of_ist` lets the
    entry logger ask 'what did this look like at the moment of entry'
    (only candles already closed by then count); the dashboard just uses
    now. Returns a dict with status 'ok' or a short reason it isn't."""
    wall_now = datetime.utcnow() + IST_OFFSET
    now_ist = as_of_ist or wall_now
    base = {"fetched_at_ist": wall_now}
    key = get_instrument_key(symbol)
    if not key:
        return {**base, "status": "no_instrument"}
    as_of_day = now_ist.strftime("%Y-%m-%d")
    is_past = as_of_ist is not None and as_of_day < _ist_today_str()
    slots = (_get_volume_history_before(key, access_token, as_of_day) if is_past
             else _get_volume_history(key, access_token))
    if not slots:
        return {**base, "status": "no_history"}
    if is_past:
        # an earlier day: the intraday endpoint only serves the current session
        url = (f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}"
               f"/minutes/5/{as_of_day}/{as_of_day}")
    else:
        url = (
            f"https://api.upstox.com/v3/historical-candle/intraday/"
            f"{urllib.parse.quote(key, safe='|')}/minutes/5"
        )
    raw = _vol_fetch_candles(url, access_token)
    today = now_ist.strftime("%Y-%m-%d")
    closed = []
    for c in raw:
        if c[0][:10] != today:
            continue
        start = datetime.strptime(c[0][:19], "%Y-%m-%dT%H:%M:%S")
        if start.hour * 60 + start.minute >= _VOL_CONTINUOUS_END_MINUTES:
            continue   # closing-auction window, not continuous trading
        if start + timedelta(minutes=5) <= now_ist:   # still-forming candle excluded
            closed.append((start, c))
    if not closed:
        return {**base, "status": "no_candles"}

    def side_ratio(c, side: str) -> float | None:
        slot_base = slots.get(c[0][11:16])
        if not slot_base or slot_base["n"] < _VOL_MIN_HISTORY_SESSIONS or slot_base[side] <= 0:
            return None
        buy, sell = _directional_pressure(c[2], c[3], c[4], c[5])
        return (buy if side == "buy" else sell) / slot_base[side]

    latest_start, latest = closed[-1]
    prev = closed[-2][1] if len(closed) >= 2 else None
    out: dict = {
        **base, "status": "ok",
        "candle_start_ist": latest_start,
        "asof": (latest_start + timedelta(minutes=5)).strftime("%H:%M"),
    }
    for side in ("buy", "sell"):
        r = side_ratio(latest, side)
        pr = side_ratio(prev, side) if prev else None
        out[side] = {
            "ratio": round(r, 2) if r is not None else None,
            "prev_ratio": round(pr, 2) if pr is not None else None,
            "label": _volume_strength_label(r, pr),
        }
    if out["buy"]["label"] is None and out["sell"]["label"] is None:
        out["status"] = "no_baseline"
    try:
        _cvd = _session_cvd(closed)
        if _cvd:
            out["cvd"] = _cvd
    except Exception:
        pass
    # The 09:15 candle vs the same candle of earlier sessions (total volume).
    first_c = next((c for st, c in closed if c[0][11:16] == "09:15"), None)
    base_first = slots.get("09:15")
    if (first_c is not None and base_first and base_first["n"] >= _VOL_MIN_HISTORY_SESSIONS
            and base_first["vol"] > 0):
        out["first_candle"] = {"ratio": round(float(first_c[5] or 0) / base_first["vol"], 2)}
    try:   # today's volume so far vs the average DAILY volume (10-session average of whole days) and vs the same time
        _today_cum = sum(float(c[5] or 0) for _st, c in closed)
        _through = (latest_start + timedelta(minutes=5)).strftime("%H:%M")
        _avg_full = sum(sb["vol"] for sb in slots.values())
        _avg_same = sum(sb["vol"] for sl, sb in slots.items() if sl < _through)
        if _avg_full > 0:
            out["day_volume"] = {
                "today": int(_today_cum), "avg_daily": int(_avg_full), "x_daily": round(_today_cum / _avg_full, 2),
                "avg_same": int(_avg_same) if _avg_same > 0 else None,
                "x_same": round(_today_cum / _avg_same, 2) if _avg_same > 0 else None, "through": _through,
            }
    except Exception:
        pass
    if as_of_ist is None:      # the dashboard's live reading, not the entry logger's as-of replay
        try:
            pc = _vol_prev_close_cache.get(key)
            prev_close = pc[1] if pc and pc[0] == _ist_today_str() else None
            today_all = [c for c in raw if c[0][:10] == today]
            info = _fc_dashboard_info(prev_close, today_all, first_c)
            if info:
                # Dir. pressure: the 09:15 candle's estimated buying (selling) volume vs its 10-session average
                b0 = slots.get("09:15")
                if b0 and b0["n"] >= _VOL_MIN_HISTORY_SESSIONS:
                    fb, fs = _directional_pressure(first_c[2], first_c[3], first_c[4], float(first_c[5] or 0))
                    info["pressure_buy"] = round(fb / b0["buy"], 2) if b0["buy"] > 0 else None
                    info["pressure_sell"] = round(fs / b0["sell"], 2) if b0["sell"] > 0 else None
                out["fc_info"] = info
        except Exception:
            pass
    return out


def _fc_dashboard_info(prev_close, today_candles: list, first_c) -> dict | None:
    """What the dashboard's first-candle line shows for one stock. Pure calculation.
    today_candles = today's 5-min candles in time order (the forming one included, so
    'last' is as current as the data); first_c = the closed 09:15 candle."""
    if first_c is None or not today_candles:
        return None
    vol = float(first_c[5] or 0)
    buy, _sell = _directional_pressure(first_c[2], first_c[3], first_c[4], vol)
    last = float(today_candles[-1][4])
    out = {
        "buy_share": round(buy / vol * 100.0, 1) if vol > 0 else None,
        "after_pct": _fc_pct(last, first_c[4]),
        "last_at": today_candles[-1][0][11:16],
        # absolute prices, used by the dashboard's OI ceiling/floor breakout chip
        "last_px": last,
        "day_high_px": max(float(x[2]) for x in today_candles),
        "day_low_px": min(float(x[3]) for x in today_candles),
    }
    if prev_close:
        out["day_high_pct"] = _fc_pct(max(float(x[2]) for x in today_candles), prev_close)
        out["day_low_pct"] = _fc_pct(min(float(x[3]) for x in today_candles), prev_close)
        out["last_pct"] = _fc_pct(last, prev_close)
    return out


def _vol_market_open(now_ist: datetime) -> bool:
    return now_ist.weekday() < 5 and (9, 15) <= (now_ist.hour, now_ist.minute) <= (15, 20)


def _volume_reading_is_stale(symbol: str, now_ist: datetime) -> bool:
    r = _vol_reading_cache.get(symbol)
    if r is None:
        return True
    if not _vol_market_open(now_ist):
        return False  # after hours / weekend: what we have is as fresh as it will get
    fetched = r["fetched_at_ist"]
    if r.get("status") != "ok":
        return (now_ist - fetched).total_seconds() >= _VOL_RETRY_AFTER_SECONDS
    boundary = now_ist.replace(minute=now_ist.minute - now_ist.minute % 5, second=0, microsecond=0)
    # A new 5-min candle closed since the last fetch (+15s grace for Upstox to finalize it)
    if fetched < boundary + timedelta(seconds=15) <= now_ist:
        return True
    # Upstox's intraday feed lags a minute or two behind the clock: if the
    # candle that should have closed still isn't in our data, keep retrying
    # every 30s until it lands instead of waiting out a whole extra candle.
    last_real_start = now_ist.replace(hour=15, minute=10, second=0, microsecond=0)
    expected_start = min(boundary - timedelta(minutes=5), last_real_start)
    cached_start = r.get("candle_start_ist")
    if cached_start is not None and cached_start < expected_start and (now_ist - fetched).total_seconds() >= 30:
        return True
    return False


def _volume_refresh_worker(symbols: list[str], access_token: str) -> None:
    global _vol_refresh_running
    try:
        for sym in symbols[:_VOL_MAX_SYMBOLS_PER_RUN]:
            try:
                _vol_reading_cache[sym] = _build_volume_reading(sym, access_token)
            except Exception as e:
                _vol_reading_cache[sym] = {
                    "status": "error", "reason": str(e)[:120],
                    "fetched_at_ist": datetime.utcnow() + IST_OFFSET,
                }
            time.sleep(_VOL_REFRESH_PACING_SECONDS)
    finally:
        with _vol_refresh_lock:
            _vol_refresh_running = False


def _kick_volume_refresh(symbols: set[str], access_token: str | None) -> None:
    """Non-blocking, same pattern as _get_prev_closes: the dashboard request
    never waits on candle fetches (it makes zero per-alert API calls by
    design) - it just kicks a background worker for whatever's stale and
    reads whatever's cached right now."""
    global _vol_refresh_running
    if not access_token or not symbols:
        return
    now_ist = datetime.utcnow() + IST_OFFSET
    stale = sorted(s for s in symbols if _volume_reading_is_stale(s, now_ist))
    if not stale:
        return
    with _vol_refresh_lock:
        if _vol_refresh_running:
            return
        _vol_refresh_running = True
    threading.Thread(target=_volume_refresh_worker, args=(stale, access_token), daemon=True).start()


def _volume_for_alert(symbol: str | None, category: str) -> dict | None:
    r = _vol_reading_cache.get((symbol or "").strip().upper())
    if not r or r.get("status") != "ok":
        return None
    side = r.get("buy" if category == "Buy" else "sell")
    if not side or side.get("label") is None:
        return None
    return {"label": side["label"], "ratio": side["ratio"], "prev_ratio": side["prev_ratio"], "asof": r["asof"],
            "first_ratio": (r.get("first_candle") or {}).get("ratio")}


def _cvd_for_alert(symbol: str | None, category: str) -> dict | None:
    """Session CVD for one Buy/Sell alert. Signs are flipped for a Sell so that a POSITIVE number always means the
    delta agrees with the alert's own direction; 'div' is 'against' when price and delta disagree in a way that
    works against the alert (bearish divergence on a Buy, bullish on a Sell)."""
    r = _vol_reading_cache.get((symbol or "").strip().upper())
    if not r or r.get("status") not in ("ok", "no_baseline"):
        return None
    c = r.get("cvd")
    if not c:
        return None
    sg = 1.0 if category == "Buy" else -1.0
    div = c.get("div")
    against = (div == "bearish" and category == "Buy") or (div == "bullish" and category == "Sell")
    return {"pct": round(c["pct"] * sg, 1), "recent_pct": round(c["recent_pct"] * sg, 1),
            "price_chg": c["price_chg"], "div": ("against" if against else ("with" if div else None)),
            "through": c["through"], "n": c["n"]}


def _day_vol_for_alert(symbol: str | None) -> dict | None:
    r = _vol_reading_cache.get((symbol or "").strip().upper())
    return (r or {}).get("day_volume") if r and r.get("status") in ("ok", "no_baseline") else None


def _fc_for_alert(symbol: str | None, category: str) -> dict | None:
    """The first-candle line for one Buy/Sell alert. The share is the side that matches
    the alert (buying for Buy, selling for Sell), so a high number always means the 9:15
    candle agreed with the alert. Moves keep their real sign."""
    r = _vol_reading_cache.get((symbol or "").strip().upper())
    if not r or r.get("status") not in ("ok", "no_baseline"):
        return None
    info = r.get("fc_info")
    if not info or info.get("buy_share") is None:
        return None
    is_buy = category == "Buy"
    return {
        "side": "buy" if is_buy else "sell",
        "share": info["buy_share"] if is_buy else round(100.0 - info["buy_share"], 1),
        "after_pct": info.get("after_pct"),
        "pressure": info.get("pressure_buy") if is_buy else info.get("pressure_sell"),
        "extreme_label": "Day high" if is_buy else "Day low",
        "extreme_pct": info.get("day_high_pct") if is_buy else info.get("day_low_pct"),
        "last_pct": info.get("last_pct"),
        "last_at": info.get("last_at"),
        "last_px": info.get("last_px"),
        "day_high_px": info.get("day_high_px"),
        "day_low_px": info.get("day_low_px"),
    }


def _attach_volume_readings(items: list[dict], access_token: str | None, is_today: bool) -> None:
    """Adds a 'volume' key to each Buy/Sell alert dict. Today's alerts only -
    a past day's dashboard has no live candles to compare against."""
    if not is_today or not access_token:
        return
    _kick_volume_refresh(
        {(a.get("symbol") or "").strip().upper() for a in items
         if a.get("category") in ("Buy", "Sell") and a.get("symbol")},
        access_token,
    )
    for a in items:
        if a.get("category") in ("Buy", "Sell"):
            a["volume"] = _volume_for_alert(a.get("symbol"), a["category"])
            a["fc"] = _fc_for_alert(a.get("symbol"), a["category"])
            a["day_vol"] = _day_vol_for_alert(a.get("symbol"))
            a["cvd"] = _cvd_for_alert(a.get("symbol"), a["category"])


def _volume_rank(a: dict) -> tuple:
    """Dashboard sort key: Strong first, then Moderate, then alerts with no
    reading yet, and known-Weak last. Within the same label the HIGHER volume
    ratio comes first. Python's sort is stable, so equal ratios keep the
    existing newest-first order."""
    v = a.get("volume") or {}
    rank = {"Strong": 0, "Moderate": 1, "Weak": 3}.get(v.get("label"), 2)
    try:
        ratio = float(v.get("ratio") or 0)
    except (TypeError, ValueError):
        ratio = 0.0
    return (rank, -ratio)


def _attach_volume_to_trades(trades: list[dict]) -> None:
    """Adds 'volume' - the CURRENT reading for each open trade's own
    direction - so the Paper/Live pages can show it without switching to the
    dashboard. Same cache the dashboard uses (zero extra API calls here); also
    kicks a refresh for these symbols so a position's reading stays fresh
    even when the dashboard isn't open."""
    access_token = get_setting("upstox_access_token")
    mine = [t for t in trades if t.get("direction") in ("Buy", "Sell") and t.get("symbol")]
    if access_token and mine:
        _kick_volume_refresh({(t["symbol"] or "").strip().upper() for t in mine}, access_token)
    for t in trades:
        t["volume"] = (
            _volume_for_alert(t.get("symbol"), t["direction"])
            if access_token and t.get("direction") in ("Buy", "Sell") else None
        )


def _volume_reading_after_entry(symbol: str, direction: str, entry_iso_utc: str) -> dict | None:
    """The current {label, ratio, asof} for a trade's direction - but only if
    it comes from a candle that closed AFTER the trade opened (a candle that
    closed before entry says nothing about what happened since)."""
    r = _vol_reading_cache.get((symbol or "").strip().upper())
    if not r or r.get("status") != "ok" or r.get("candle_start_ist") is None:
        return None
    side = r.get("buy" if direction == "Buy" else "sell")
    if not side or side.get("label") is None:
        return None
    entry_ist = datetime.fromisoformat(entry_iso_utc) + IST_OFFSET
    if r["candle_start_ist"] + timedelta(minutes=5) <= entry_ist:
        return None
    return {"label": side["label"], "ratio": side["ratio"], "asof": r["asof"]}


def _volume_label_after_entry(symbol: str, direction: str, entry_iso_utc: str) -> str | None:
    rd = _volume_reading_after_entry(symbol, direction, entry_iso_utc)
    return rd["label"] if rd else None


def _volume_exit_reason(symbol: str, direction: str, entry_iso_utc: str) -> str | None:
    """Reason string if this open trade's volume has turned Weak since entry
    (the exit rule), else None."""
    rd = _volume_reading_after_entry(symbol, direction, entry_iso_utc)
    if rd and rd["label"] == "Weak":
        return f"Volume exit (Weak volume: {rd['ratio']}x usual, as of {rd['asof']})"
    return None


def _volume_fade_exit_reason(symbol: str, direction: str, entry_iso_utc: str) -> str | None:
    """Exit rule of the 'Volume leaves Strong' strategies (VOL_FADE_STOP with a -2% stop, VOL_FADE without): reason string once the volume reads
    anything other than Strong on a candle that closed after entry, else None. Same Strong / Moderate / Weak reading
    as the dashboard badge and the Exit Compare replay (Strong needs ratio >= 1.0 AND not below the previous candle)."""
    rd = _volume_reading_after_entry(symbol, direction, entry_iso_utc)
    if rd and rd["label"] != "Strong":
        return f"Volume left Strong ({rd['label']}: {rd['ratio']}x usual, as of {rd['asof']})"
    return None


def _log_entry_volume(trade_id: int, symbol: str, category: str, entry_iso_utc: str) -> None:
    """Records the volume reading AS OF ENTRY on the trade row, so Stats can
    later answer whether Strong-volume entries actually do better. Runs on
    its own thread AFTER the live-order path, so it adds no latency to the
    order; best-effort - any failure just leaves the columns empty."""
    try:
        if category not in ("Buy", "Sell"):
            return
        # Mark this trade as part of the shadow test FIRST (see the hook in
        # _run_paper_trade_check_impl): only trades opened after this
        # tracking existed can be fairly included, whether or not an entry
        # reading turns out to be available below.
        with get_db() as conn:
            conn.execute("UPDATE paper_trades SET shadow_tracked = 1 WHERE id = ?", (trade_id,))
            conn.commit()
        access_token = get_setting("upstox_access_token")
        if not access_token:
            return
        entry_ist = datetime.fromisoformat(entry_iso_utc) + IST_OFFSET
        reading = _build_volume_reading((symbol or "").strip().upper(), access_token, as_of_ist=entry_ist)
        if reading.get("status") != "ok":
            return
        side = reading["buy" if category == "Buy" else "sell"]
        if side.get("label") is None:
            return
        _cvd = reading.get("cvd")
        _cvd_pct = (_cvd["pct"] * (1.0 if category == "Buy" else -1.0)) if _cvd else None   # + = agrees with the trade
        with get_db() as conn:
            conn.execute(
                "UPDATE paper_trades SET entry_volume_label = ?, entry_volume_ratio = ?, entry_cvd_pct = ? WHERE id = ?",
                (side["label"], side["ratio"], _cvd_pct, trade_id),
            )
            conn.commit()
    except Exception:
        pass


def _log_exit_volume(trade_id: int, symbol: str, direction: str, exit_iso_utc: str) -> None:
    """Records the volume reading AS OF EXIT on the trade row (same definition
    as the entry reading), so the trade history can show how volume strength
    changed between entry and exit. Own thread, best-effort: a failure just
    leaves the columns empty. Waits a moment so the close has been committed."""
    try:
        time.sleep(1.5)
        if direction not in ("Buy", "Sell"):
            return
        access_token = get_setting("upstox_access_token")
        if not access_token:
            return
        exit_ist = datetime.fromisoformat(exit_iso_utc) + IST_OFFSET
        reading = _build_volume_reading((symbol or "").strip().upper(), access_token, as_of_ist=exit_ist)
        if reading.get("status") != "ok":
            return
        side = reading["buy" if direction == "Buy" else "sell"]
        if side.get("label") is None:
            return
        with get_db() as conn:
            conn.execute(
                "UPDATE paper_trades SET exit_volume_label = ?, exit_volume_ratio = ? WHERE id = ?",
                (side["label"], side["ratio"], trade_id),
            )
            conn.commit()
    except Exception:
        pass


def _log_exit_volume_async(trade_id: int, symbol: str, direction: str, exit_iso_utc: str) -> None:
    threading.Thread(
        target=_log_exit_volume, args=(trade_id, symbol, direction, exit_iso_utc), daemon=True
    ).start()


def _log_entry_volume_async(trade_id: int, symbol: str, category: str, entry_iso_utc: str) -> None:
    threading.Thread(
        target=_log_entry_volume, args=(trade_id, symbol, category, entry_iso_utc), daemon=True
    ).start()


# ---------------------------------------------------------------------------
# Volume-rule trading (Settings; both switches OFF by default)
#   ENTRY: a Chartink alert only opens a trade if that stock's volume reads
#          "Strong" (for the alert's own direction) at the moment it arrives.
#          Weak / Moderate / no reading -> skipped, nothing opened.
#   EXIT:  once a trade is open, it is closed the first time its volume reads
#          "Weak" on a candle that closed after entry. This is ADDED to the
#          selected strategy's own exits (whichever fires first), so any
#          protective stop that strategy has keeps working.
# ---------------------------------------------------------------------------
_VOL_ENTRY_MAX_READING_AGE_MINUTES = 8   # a reading older than this isn't "right now"
_VOLUME_ENTRY_LOG_MAX = 60
_volume_entry_log: list[dict] = []        # recent entry decisions (memory only; resets on restart)
_entry_lock = threading.Lock()            # one entry path at a time (webhook thread / manual Enter)


def get_volume_entry_enabled() -> bool:
    return get_setting("volume_entry_enabled", "false") == "true"


def get_volume_exit_enabled() -> bool:
    return get_setting("volume_exit_enabled", "false") == "true"


def _log_volume_entry_decision(symbol: str, category: str, outcome: str, detail: str = "") -> None:
    _volume_entry_log.append({
        "at": (datetime.utcnow() + IST_OFFSET).strftime("%H:%M:%S"),
        "symbol": symbol, "category": category, "outcome": outcome, "detail": detail,
    })
    del _volume_entry_log[:-_VOLUME_ENTRY_LOG_MAX]
    if outcome in ("skipped", "error"):
        _record_alert_decision(symbol, category, "SKIPPED" if outcome == "skipped" else "ERROR",
                               f"Volume entry rule: {detail}")


# ---------------------------------------------------------------------------
# Permanent record of what happened to EVERY alerted stock (traded, or skipped
# and why). Best-effort: a failure here is swallowed and can never touch the
# entry path. Shown as the "Decision" column on the First Candle page.
# ---------------------------------------------------------------------------
def _record_alert_decision(symbol: str, category: str, decision: str, reason: str = "", price=None) -> None:
    try:
        sym = (symbol or "").strip().upper()
        if not sym or sym == "UNKNOWN" or category not in ("Buy", "Sell"):
            return
        now_utc = datetime.utcnow()
        with get_db() as conn:
            conn.execute(
                "INSERT INTO alert_decisions (created_at, ist_date, symbol, category, decision, reason, price) "
                "VALUES (?,?,?,?,?,?,?)",
                (now_utc.isoformat(), (now_utc + IST_OFFSET).strftime("%Y-%m-%d"), sym, category,
                 decision, (reason or "")[:300], price),
            )
            conn.commit()
    except Exception:
        pass


def _batch_symbols(data: dict) -> list:
    """[(symbol, price or None), ...] for every stock in one Chartink alert payload."""
    stocks = [x.strip() for x in str(data.get("stocks", "")).split(",") if x.strip()]
    prices = [x.strip() for x in str(data.get("trigger_prices", "")).split(",") if x.strip()]
    if not stocks:
        stocks = [data.get("symbol", "UNKNOWN")]
        prices = [str(data.get("price", ""))]
    out = []
    for i, sym in enumerate(stocks):
        try:
            price = float(prices[i]) if i < len(prices) else None
        except (ValueError, TypeError):
            price = None
        out.append((sym, price))
    return out


def _record_batch_skip(data: dict, category: str, reason: str) -> None:
    """Every stock of an alert that never reached the entry step, with the reason."""
    for sym, price in _batch_symbols(data):
        _record_alert_decision(sym, category, "SKIPPED", reason, price)


def _decisions_by_symbol(date_str: str) -> dict:
    """One decision per stock for the day: a trade beats everything; otherwise the
    first real reason (gate / filter) beats the generic 'trade already open' or
    'not tried' notes."""
    try:
        with get_db() as conn:
            rs = conn.execute(
                "SELECT symbol, decision, reason FROM alert_decisions WHERE ist_date = ? ORDER BY id",
                (date_str,),
            ).fetchall()
    except Exception:
        return {}

    def rank(decision, reason):
        if decision == "TRADED":
            return 0
        if (reason or "").startswith(("A trade is already open", "Not tried")):
            return 2
        return 1

    best: dict = {}
    for r in rs:
        k = rank(r["decision"], r["reason"])
        if r["symbol"] not in best or k < best[r["symbol"]][0]:
            best[r["symbol"]] = (k, {"decision": r["decision"], "reason": r["reason"]})
    return {sym: v[1] for sym, v in best.items()}


@app.route("/api/alert-decisions")
def api_alert_decisions():
    """?date=YYYY-MM-DD (default today IST): every recorded decision, oldest first."""
    date_str = request.args.get("date") or _ist_today_str()
    try:
        with get_db() as conn:
            rs = conn.execute(
                "SELECT created_at, symbol, category, decision, reason, price FROM alert_decisions "
                "WHERE ist_date = ? ORDER BY id", (date_str,)).fetchall()
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    return jsonify({"date": date_str, "count": len(rs), "decisions": [dict(r) for r in rs]})


def _open_trade_if_free(symbol: str, category: str, price_val: float,
                        alert_name: str = "", scan_name: str = "", lv_info: dict | None = None) -> tuple[bool, str | None]:
    """The single-position check AND the open, together under one lock, so
    two entry paths can never both decide 'nothing is open' and both open."""
    with _entry_lock:
        with get_db() as conn:
            already_open = conn.execute(
                "SELECT id FROM paper_trades WHERE status = 'OPEN' OR live_status IN ('OPEN', 'PENDING', 'ENTERING') LIMIT 1"
            ).fetchone()
        if already_open:
            _record_alert_decision(symbol, category, "SKIPPED", "A trade is already open", price_val)
            return False, "A trade is already open"
        created, why = open_trade_for_symbol(symbol, category, price_val, alert_name=alert_name, scan_name=scan_name,
                                             lv_info=lv_info)
        _record_alert_decision(symbol, category, "TRADED" if created else "SKIPPED",
                               "Trade opened" if created else (why or "Entry was skipped"), price_val)
        return created, why


def _log_volume_alert(sym: str, category: str, price_val: float, label, ratio, asof: str, decision: str) -> None:
    """Persists one volume-judged alert (taken OR skipped) so that, after the
    close, what its option did next can be measured for every group alike.
    Record-only and best-effort: any failure is swallowed so it can never
    touch the entry path. Skipped alerts repeating within 15 min are ignored."""
    try:
        option = get_atm_option(sym, "CE" if category == "Buy" else "PE", price_val)
        if not option:
            return
        now_utc = datetime.utcnow()
        with get_db() as conn:
            if decision != "ENTERED":
                dup = conn.execute(
                    "SELECT 1 AS x FROM volume_alert_log WHERE symbol = ? AND category = ? AND alert_time >= ? LIMIT 1",
                    (sym, category, (now_utc - timedelta(minutes=15)).isoformat()),
                ).fetchone()
                if dup:
                    return
            conn.execute(
                "INSERT INTO volume_alert_log (alert_time, ist_date, symbol, category, decision, vol_label, vol_ratio, "
                "vol_asof, spot_price, option_key, option_label) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                (now_utc.isoformat(), (now_utc + IST_OFFSET).strftime("%Y-%m-%d"), sym, category, decision,
                 label or "None", ratio, asof, price_val, option["instrument_key"],
                 f"{sym} {option['strike']:g} {'CE' if category == 'Buy' else 'PE'} exp {option['expiry']}"),
            )
            conn.commit()
    except Exception:
        pass


def _volume_gated_entry(symbol: str, category: str, price_val: float,
                        alert_name: str = "", scan_name: str = "") -> None:
    """Runs on its own thread so the webhook returns immediately. Judges ONE
    alert at the moment it arrives, using a freshly built reading (the same
    one the dashboard badge shows). Enters only on Strong; every outcome is
    logged so a skipped alert is never a mystery."""
    sym = (symbol or "").strip().upper()
    try:
        access_token = get_setting("upstox_access_token")
        if not access_token:
            _log_volume_entry_decision(sym, category, "skipped", "no Upstox token saved")
            return
        reading = _build_volume_reading(sym, access_token)
        _vol_reading_cache[sym] = reading   # so the dashboard shows what the rule saw
        if reading.get("status") != "ok":
            _log_volume_entry_decision(sym, category, "skipped", f"no usable volume reading ({reading.get('status')})")
            return
        side = reading["buy" if category == "Buy" else "sell"]
        label, ratio = side.get("label"), side.get("ratio")
        candle_end = reading["candle_start_ist"] + timedelta(minutes=5)
        age_min = ((datetime.utcnow() + IST_OFFSET) - candle_end).total_seconds() / 60.0
        if age_min > _VOL_ENTRY_MAX_READING_AGE_MINUTES:
            _log_volume_entry_decision(sym, category, "skipped", f"volume reading is stale (as of {reading['asof']})")
            return
        if label != "Strong":
            _log_volume_entry_decision(sym, category, "skipped", f"volume {label} ({ratio}x), not Strong")
            _log_volume_alert(sym, category, price_val, label, ratio, reading["asof"], "SKIPPED")
            return
        _auto_pick_context[(sym.upper(), category)] = (time.time(), label, ratio)   # read by the Auto picker at entry
        created, reason = _open_trade_if_free(sym, category, price_val, alert_name=alert_name, scan_name=scan_name)
        _log_volume_alert(sym, category, price_val, label, ratio, reading["asof"],
                          "ENTERED" if created else "STRONG_NOT_TAKEN")
        if created:
            _log_volume_entry_decision(sym, category, "ENTERED", f"Strong {ratio}x as of {reading['asof']}")
        else:
            _log_volume_entry_decision(sym, category, "skipped", f"Strong {ratio}x but {reason or 'entry was skipped'}")
    except Exception as e:
        _log_volume_entry_decision(sym, category, "error", str(e)[:120])


# ---------------------------------------------------------------------------
# First-candle (09:15) volume: per-trade log, optional entry gate, optional
# exit routing. Everything here is OFF by default. "Ratio" = the 09:15 5-min
# candle's volume divided by its average over the previous 10 sessions - the
# same number the /first-candle page ranks stocks by.
# ---------------------------------------------------------------------------
_FCV_BANDS = (
    ("Under 1.5x", 0.0, 1.5),
    ("1.5x to 3x", 1.5, 3.0),
    ("3x to 5x", 3.0, 5.0),
    ("5x and above", 5.0, float("inf")),
)
_FCV_LOG_MAX = 60
_fcv_log: list[dict] = []        # recent gate / routing decisions (memory only; resets on restart)
_fcv_cache: dict = {}            # (SYMBOL, ist_date) -> a finished, successful 09:15 reading
_FCV_KEYS = ("fcv_gate_enabled", "fcv_gate_bands", "fcv_dir_enabled", "fcv_dir_min_pct",
             "fcv_allow_unknown", "fcv_route_enabled",
             "fcv_route_0", "fcv_route_1", "fcv_route_2", "fcv_route_3",
             "fcv_rotate_enabled", "fcv_rotate_list", "fcv_rotate_next",
             "fcv_auto_enabled", "fcv_auto_min_n", "fcv_auto_margin", "fcv_auto_conf")
# Strategies compared by the optional rotation test (a new trade takes the next one in turn).
_FCV_ROTATE_DEFAULT = ("RSI_SIMPLE", "RSI_MOMENTUM", "FIRST5MIN_FIB", "EMA_SPOT_TRAIL")
_FCV_STRATEGY_LABELS = {
    "HALF_HALF_HARD4": "2) -2% SL, 2% half book, 4% full exit",
    "TRAIL_FROM_2": "3) -2% SL, trail 100% qty from 2%",
    "FULL_AT_2": "4) -2% SL, full exit at 2%",
    "FULL_AT_4": "5) -2% SL, full exit at 4%",
    "ATR_TRAIL": "6) ATR stop until +2%, then trail",
    "EMA_SPOT_TRAIL": "7) 5-EMA (spot) trail, -2% floor",
    "EMA_SPOT_PURE": "8) Pure 5-EMA (spot) trail, no floor",
    "JOAT_HYBRID": "9) JOAT Hybrid",
    "JOAT_TEST_B": "Test-B: spot ATR -> 5-EMA trail",
    "JOAT_TEST_C": "Test-C: spot ATR (own period) -> 5-EMA trail",
    "RSI_MOMENTUM": "10) RSI Momentum Exit",
    "CAMARILLA_LADDER": "11) Camarilla Ladder Exit",
    "RSI_SIMPLE": "12) RSI Simple Exit",
    "FIRST5MIN_FIB": "13) 1st 5 Min FIB levels",
    "SUPERTREND": "14) SuperTrend exit",
    "VOL_FADE_STOP": "15) Volume leaves Strong, -2% stop",
    "VOL_FADE": "16) Volume leaves Strong (no stop)",
    "LV_STOP": "Low Volume candle stop",
    "IB_STOP": "Inside-bar candle stop",
}


def fcv_band_index(ratio) -> int | None:
    """0 = under 1.5x, 1 = 1.5-3x, 2 = 3-5x, 3 = 5x and above (same cut-offs as the /first-candle benchmark)."""
    if ratio is None:
        return None
    for i, (_name, _lo, hi) in enumerate(_FCV_BANDS):
        if ratio < hi:
            return i
    return len(_FCV_BANDS) - 1


def fcv_settings() -> dict:
    """All first-candle-volume settings in ONE query (the entry path calls this on every alert)."""
    with get_db() as conn:
        rows = conn.execute(
            "SELECT key, value FROM settings WHERE key IN (%s)" % ",".join(["?"] * len(_FCV_KEYS)),
            tuple(_FCV_KEYS),
        ).fetchall()
    vals = {r["key"]: r["value"] for r in rows}

    def flag(k: str) -> bool:
        return vals.get(k, "false") == "true"

    bands: set[int] = set()
    for part in str(vals.get("fcv_gate_bands", "2,3") or "").split(","):
        part = part.strip()
        if part.isdigit() and int(part) < len(_FCV_BANDS):
            bands.add(int(part))
    try:
        min_pct = float(vals.get("fcv_dir_min_pct", "55"))
    except (TypeError, ValueError):
        min_pct = 55.0
    min_pct = min(max(min_pct, 50.0), 100.0)
    route = {}
    for i in range(len(_FCV_BANDS)):
        v = vals.get(f"fcv_route_{i}", "") or ""
        route[i] = v if v in VALID_STRATEGIES else ""
    rot_raw = vals.get("fcv_rotate_list")
    if rot_raw is None:
        rotate_list = list(_FCV_ROTATE_DEFAULT)
    else:
        rotate_list = [x for x in (p.strip() for p in str(rot_raw).split(",")) if x in VALID_STRATEGIES]
    try:
        rotate_next = max(int(vals.get("fcv_rotate_next", "0") or 0), 0)
    except (TypeError, ValueError):
        rotate_next = 0
    try:
        auto_min_n = max(int(float(vals.get("fcv_auto_min_n", "10") or 10)), 3)
    except (TypeError, ValueError):
        auto_min_n = 10
    try:
        auto_margin = max(float(vals.get("fcv_auto_margin", "0.5") or 0.5), 0.0)
    except (TypeError, ValueError):
        auto_margin = 0.5
    try:   # how clearly the best rule must lead the runner-up (0 = guard off)
        auto_conf = max(float(vals.get("fcv_auto_conf", "2") if vals.get("fcv_auto_conf") not in (None, "") else 2.0), 0.0)
    except (TypeError, ValueError):
        auto_conf = 2.0
    return {
        "auto_enabled": flag("fcv_auto_enabled"), "auto_min_n": auto_min_n, "auto_margin": auto_margin, "auto_conf": auto_conf,
        "rotate_enabled": flag("fcv_rotate_enabled"), "rotate_list": rotate_list, "rotate_next": rotate_next,
        "gate_enabled": flag("fcv_gate_enabled"), "bands": sorted(bands),
        "dir_enabled": flag("fcv_dir_enabled"), "dir_min_pct": min_pct,
        "allow_unknown": flag("fcv_allow_unknown"),
        "route_enabled": flag("fcv_route_enabled"), "route": route,
    }


# ---------------------------------------------------------------------------
# Auto-pick the best exit strategy per 9:15 volume band, from Exit Compare.
# Exit Compare replays every closed trade through each exit rule, so within a
# band EVERY rule has a result for the SAME trades - a much bigger and fairer
# sample than the Stats table, where a strategy only has trades it actually ran.
# Only rules that are also real, selectable strategies can be picked (the
# "+ -2% stop" replay variants have nothing to run, so they are left out).
# ---------------------------------------------------------------------------
_FCV_AUTO_RULES = (("RSI_SIMPLE", "RSI Simple"), ("RSI_MOMENTUM", "RSI Momentum"),
                   ("FIRST5MIN_FIB", "1st 5 Min FIB"), ("EMA_SPOT_TRAIL", "5-EMA trail"))
_fcv_auto_lock = threading.Lock()


def _fcv_pct_stats(vals: list) -> dict:
    wins = [v for v in vals if v > 0]
    losses = [v for v in vals if v < 0]
    return {"n": len(vals), "avg": round(sum(vals) / len(vals), 2), "win": round(len(wins) / len(vals) * 100.0, 1),
            "pf": round(sum(wins) / abs(sum(losses)), 2) if losses else None}


def fcv_auto_build(min_n: int, margin: float, conf: float = 0.0) -> dict:
    """Scores every selectable exit rule inside each 9:15 volume band and decides which band gets which rule.
    A band gets a pick only if (a) it has at least min_n replayed trades, and (b) the best rule's average %
    beats what actually ran on those same trades by at least `margin` points, and (c) when conf > 0, the best
    rule leads the runner-up CLEARLY: a paired t-score over the same trades (mean lead / its standard error) must
    be at least `conf`, so a lead that rests on one or two big trades is treated as luck. Otherwise pick is None
    and the band keeps the normal default strategy."""
    with get_db() as conn:
        rs = conn.execute(
            "SELECT r.results, t.entry_fc_ratio, t.pnl_pct FROM exit_replay r JOIN paper_trades t ON t.id = r.trade_id "
            "WHERE r.status = 'ok' AND t.entry_fc_ratio IS NOT NULL").fetchall()
    per = {i: {"rules": {rid: [] for rid, _n in _FCV_AUTO_RULES}, "actual": []} for i in range(len(_FCV_BANDS))}
    used = 0
    for r in rs:
        try:
            res = json.loads(r["results"])
        except Exception:
            continue
        got = {}
        for rid, _name in _FCV_AUTO_RULES:
            v = (res.get(rid) or {}).get("pct")
            if v is None:
                got = None
                break
            got[rid] = float(v)
        if got is None:          # compare rules only on trades where every rule has a result
            continue
        b = fcv_band_index(r["entry_fc_ratio"])
        for rid, v in got.items():
            per[b]["rules"][rid].append(v)
        if r["pnl_pct"] is not None:
            per[b]["actual"].append(float(r["pnl_pct"]))
        used += 1
    ist = datetime.utcnow() + IST_OFFSET
    out = {"built_at": ist.strftime("%Y-%m-%d %H:%M"), "built_date": ist.strftime("%Y-%m-%d"),
           "min_n": min_n, "margin": margin, "conf": conf, "trades": used, "bands": {}}
    for i, (band_name, _lo, _hi) in enumerate(_FCV_BANDS):
        rules = {}
        for rid, name in _FCV_AUTO_RULES:
            vals = per[i]["rules"][rid]
            if vals:
                rules[rid] = {"name": name, **_fcv_pct_stats(vals)}
        n = len(per[i]["rules"][_FCV_AUTO_RULES[0][0]])
        actual_avg = round(sum(per[i]["actual"]) / len(per[i]["actual"]), 2) if per[i]["actual"] else None
        pick, why, t_out, second_name = None, "", None, None
        if n < min_n:
            why = f"only {n} replayed trades (needs {min_n})"
        elif rules:
            best = max(rules, key=lambda k: rules[k]["avg"])
            base = actual_avg if actual_avg is not None else 0.0
            if rules[best]["avg"] >= base + margin:
                pick = best
                why = f"best average of the rules ({rules[best]['avg']:+.2f}% vs {base:+.2f}% actually ran)"
                ranked = sorted(rules, key=lambda k: -rules[k]["avg"])
                if len(ranked) > 1:
                    second = ranked[1]
                    second_name = rules[second]["name"]
                    diffs = [x - y for x, y in zip(per[i]["rules"][best], per[i]["rules"][second])]
                    m = sum(diffs) / len(diffs)
                    sd = (sum((x - m) ** 2 for x in diffs) / (len(diffs) - 1)) ** 0.5 if len(diffs) > 1 else 0.0
                    t_stat = (m / (sd / len(diffs) ** 0.5)) if sd > 0 else (99.0 if m > 0 else 0.0)
                    t_out = round(min(t_stat, 99.0), 2)
                    if conf > 0 and t_stat < conf:
                        pick = None
                        why = (f"{rules[best]['name']} leads {second_name} by {m:+.2f}% on average, but not clearly enough "
                               f"(confidence {t_out:g}, needs {conf:g}) - the lead may be luck")
            else:
                why = (f"best rule {rules[best]['name']} {rules[best]['avg']:+.2f}% doesn't beat what actually "
                       f"ran ({base:+.2f}%) by {margin:g}")
        out["bands"][str(i)] = {"band": band_name, "n": n, "pick": pick, "t": t_out, "runner_up": second_name,
                                "pick_name": _FCV_STRATEGY_LABELS.get(pick, pick) if pick else None,
                                "actual_avg": actual_avg, "why": why, "rules": rules}
    return out


def fcv_auto_table(cfg: dict, force: bool = False):
    """The saved band->rule table, rebuilt (DB only, no Upstox calls) once per IST day, whenever the min-trades /
    margin settings change, or on demand. If a rebuild fails, the previous table keeps being used."""
    tbl = None
    try:
        raw = get_setting("fcv_auto_table", "")
        tbl = json.loads(raw) if raw else None
    except Exception:
        tbl = None
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    stale = (tbl is None or tbl.get("built_date") != today
             or tbl.get("min_n") != cfg["auto_min_n"] or tbl.get("margin") != cfg["auto_margin"]
             or tbl.get("conf") != cfg["auto_conf"])
    if force or stale:
        with _fcv_auto_lock:
            try:
                tbl = fcv_auto_build(cfg["auto_min_n"], cfg["auto_margin"], cfg["auto_conf"])
                set_setting("fcv_auto_table", json.dumps(tbl, separators=(",", ":")))
            except Exception as e:
                print(f"[fcv-auto] rebuild failed: {type(e).__name__}: {e}", flush=True)
    return tbl


def fcv_auto_pick(band_idx: int, cfg: dict) -> tuple:
    """(strategy id or "", info dict) for a stock in this 9:15 band."""
    tbl = fcv_auto_table(cfg)
    b = ((tbl or {}).get("bands") or {}).get(str(band_idx))
    if not b:
        return "", {"why": "no Exit Compare data yet"}
    pick = b.get("pick")
    if pick and pick in VALID_STRATEGIES:
        st = (b.get("rules") or {}).get(pick) or {}
        return pick, {"n": b.get("n"), "avg": st.get("avg"), "win": st.get("win"), "why": b.get("why", "")}
    return "", {"why": b.get("why", "no clear winner")}


def _fcv_log_decision(symbol: str, category: str, outcome: str, detail: str = "") -> None:
    _fcv_log.append({
        "at": (datetime.utcnow() + IST_OFFSET).strftime("%H:%M:%S"),
        "symbol": (symbol or "").strip().upper(), "category": category, "outcome": outcome, "detail": detail,
    })
    del _fcv_log[:-_FCV_LOG_MAX]


def get_first_candle_info(symbol: str, access_token: str | None) -> dict:
    """Today's 09:15 candle for one stock: volume ratio vs its own previous
    sessions, and how its volume splits buy/sell by where the candle closed in
    its range (an estimate from candle structure, same method as the rest of
    the volume tools). Returns {"status": "ok", "ratio", "buy_share",
    "sell_share", "buy_ratio", "sell_ratio"}, or {"status": <reason>} when it
    can't be known yet (before the 09:15 candle has closed and been published,
    no history, API error). Only successful readings are cached - the 09:15
    candle never changes once closed."""
    sym = (symbol or "").strip().upper()
    now_ist = datetime.utcnow() + IST_OFFSET
    today = now_ist.strftime("%Y-%m-%d")
    hit = _fcv_cache.get((sym, today))
    if hit is not None:
        return hit
    if not access_token:
        return {"status": "no_token"}
    if now_ist.hour * 60 + now_ist.minute < 9 * 60 + 20:
        return {"status": "candle_not_closed"}
    key = get_instrument_key(sym)
    if not key:
        return {"status": "no_instrument"}
    try:
        base = (_get_volume_history(key, access_token) or {}).get("09:15")
        if not base or base["n"] < _VOL_MIN_HISTORY_SESSIONS or base["vol"] <= 0:
            return {"status": "no_baseline"}
        raw = _vol_fetch_candles(
            f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(key, safe='|')}/minutes/5",
            access_token)
    except Exception as e:
        return {"status": "error", "reason": type(e).__name__}
    first = next((c for c in raw if c[0][:10] == today and c[0][11:16] == "09:15"), None)
    vol = float(first[5] or 0) if first else 0.0
    if first is None or vol <= 0:
        return {"status": "no_first_candle"}   # Upstox publishes a minute or two late - retried on the next alert
    buy, sell = _directional_pressure(first[2], first[3], first[4], first[5])
    info = {
        "status": "ok", "ratio": round(vol / base["vol"], 2),
        "buy_share": round(buy / vol * 100.0, 1), "sell_share": round(sell / vol * 100.0, 1),
        "buy_ratio": round(buy / base["buy"], 2) if base.get("buy", 0) > 0 else None,
        "sell_ratio": round(sell / base["sell"], 2) if base.get("sell", 0) > 0 else None,
    }
    if len(_fcv_cache) > 600:
        _fcv_cache.clear()
    _fcv_cache[(sym, today)] = info
    return info


def fcv_gate_decision(info: dict | None, category: str, cfg: dict) -> tuple[bool, str]:
    """(allowed, reason) for one alert under the current gate settings."""
    if not info or info.get("status") != "ok":
        why = (info or {}).get("status", "unavailable")
        if cfg["allow_unknown"]:
            return True, f"9:15 volume not available ({why}) - allowed because 'allow when unavailable' is on"
        return False, f"First-candle volume gate: 9:15 volume not available yet ({why}) - entry skipped"
    ratio = info["ratio"]
    band = fcv_band_index(ratio)
    if band not in cfg["bands"]:
        return False, (f"First-candle volume gate: 9:15 volume {ratio}x ({_FCV_BANDS[band][0]}) "
                       f"is not in the allowed bands - entry skipped")
    if cfg["dir_enabled"]:
        share = info.get("buy_share") if category == "Buy" else info.get("sell_share")
        if share is None or share < cfg["dir_min_pct"]:
            word = "buying" if category == "Buy" else "selling"
            return False, (f"First-candle volume gate: 9:15 candle was only {share}% {word} "
                           f"(needs at least {cfg['dir_min_pct']:g}%) - entry skipped")
    return True, f"9:15 volume {ratio}x ({_FCV_BANDS[band][0]}) passed"


def _log_entry_first_candle(trade_id: int, symbol: str, category: str) -> None:
    """Writes the 9:15 reading onto the trade row so results can later be sliced by volume band.
    Own thread, best-effort: entries made before the 09:15 candle has closed simply stay empty."""
    try:
        if category not in ("Buy", "Sell"):
            return
        token = get_setting("upstox_access_token")
        if not token:
            return
        info = get_first_candle_info(symbol, token)
        if not info or info.get("status") != "ok":
            return
        share = info["buy_share"] if category == "Buy" else info["sell_share"]
        with get_db() as conn:
            conn.execute("UPDATE paper_trades SET entry_fc_ratio = ?, entry_fc_dir_share = ? WHERE id = ?",
                         (info["ratio"], share, trade_id))
            conn.commit()
    except Exception:
        pass


@app.route("/api/first-candle-gate", methods=["GET", "POST"])
def api_first_candle_gate():
    """GET returns the settings + recent decisions. POST updates whichever fields are sent."""
    try:
        if request.method == "POST":
            d = request.get_json(silent=True) or {}
            for src, dst in (("gate_enabled", "fcv_gate_enabled"), ("dir_enabled", "fcv_dir_enabled"),
                             ("allow_unknown", "fcv_allow_unknown"), ("route_enabled", "fcv_route_enabled")):
                if src in d:
                    set_setting(dst, "true" if d[src] else "false")
            if "bands" in d:
                ok_bands = sorted({int(b) for b in (d["bands"] or []) if str(b).isdigit() and int(b) < len(_FCV_BANDS)})
                set_setting("fcv_gate_bands", ",".join(str(b) for b in ok_bands))
            if "dir_min_pct" in d:
                try:
                    set_setting("fcv_dir_min_pct", str(min(max(float(d["dir_min_pct"]), 50.0), 100.0)))
                except (TypeError, ValueError):
                    pass
            if "auto_enabled" in d:
                set_setting("fcv_auto_enabled", "true" if d["auto_enabled"] else "false")
            for src, dst in (("auto_min_n", "fcv_auto_min_n"), ("auto_margin", "fcv_auto_margin"), ("auto_conf", "fcv_auto_conf")):
                if src in d:
                    try:
                        set_setting(dst, str(max(float(d[src]), 0.0)))
                    except (TypeError, ValueError):
                        pass
            if "rotate_enabled" in d:
                set_setting("fcv_rotate_enabled", "true" if d["rotate_enabled"] else "false")
            if isinstance(d.get("rotate_list"), list):
                ok_rot = [x for x in d["rotate_list"] if x in VALID_STRATEGIES]
                set_setting("fcv_rotate_list", ",".join(ok_rot))
            if isinstance(d.get("route"), dict):
                for i in range(len(_FCV_BANDS)):
                    v = str(d["route"].get(str(i), d["route"].get(i, "")) or "")
                    set_setting(f"fcv_route_{i}", v if v in VALID_STRATEGIES else "")
        cfg = fcv_settings()
        rebuild = request.method == "POST" and bool((request.get_json(silent=True) or {}).get("auto_rebuild"))
        if cfg["auto_enabled"] or rebuild:
            auto_table = fcv_auto_table(cfg, force=rebuild)
        else:   # off: just show whatever was built last, never rebuild behind your back
            try:
                raw = get_setting("fcv_auto_table", "")
                auto_table = json.loads(raw) if raw else None
            except Exception:
                auto_table = None
    except (psycopg2.Error, RuntimeError):
        return jsonify({"status": "error", "message": "database unavailable"}), 503
    return jsonify({"status": "ok", **cfg, "route": {str(k): v for k, v in cfg["route"].items()},
                    "band_names": [b[0] for b in _FCV_BANDS], "log": list(reversed(_fcv_log)),
                    "auto_table": auto_table})


@app.route("/api/volume-entry/log")
def api_volume_entry_log():
    return jsonify({
        "entry_enabled": get_volume_entry_enabled(),
        "exit_enabled": get_volume_exit_enabled(),
        "decisions": list(reversed(_volume_entry_log)),   # newest first
    })


def _entry_bar_state() -> dict:
    """Everything the Entry recipes bar (top of Dashboard / Low Volume) shows: the real state of the gates in Settings."""
    cfg = get_entry_rule()
    sf_on, mode = get_sector_filter_enabled(), get_sector_filter_mode()
    flow_n = _flow_cfg()["top_n"]

    def rec(key, label, tip):
        return {"key": key, "group": "recipe", "label": label, "on": bool(cfg[key]["on"]), "tip": tip}
    items = [
        {"key": "vol_strong", "group": "gate", "label": "Volume Strong", "on": get_volume_entry_enabled(),
         "tip": "Volume entry rule: only open a trade when the stock's directional volume reads Strong at that moment."},
        {"key": "sector_pct", "group": "gate", "label": f"Sector top-{get_sector_filter_top_n()} % change",
         "on": sf_on and mode in ("pct", "both"),
         "tip": "Sector filter: a Buy needs a top-performing sector, a Sell a bottom-performing one (by % change)."},
        {"key": "sector_flow", "group": "gate", "label": f"Sector net flow (top {flow_n})",
         "on": sf_on and mode in ("flow", "both"),
         "tip": "Sector filter by net flow of the first two candles: a Buy needs a Flow IN sector, a Sell a Flow OUT sector (which side it applies to: Settings). Waits until 09:26."},
        rec("ratio", f"9:15 volume \u2265 {cfg['ratio']['min']:g}\u00d7", "9:15 candle volume vs usual. Known after 09:20; earlier alerts are skipped unless Settings says to allow when a reading is missing."),
        rec("share", f"Buy/Sell share \u2265 {cfg['share']['min']:g}%", "Share of the 9:15 candle's volume that was buying (Buy) / selling (Sell). Known after 09:20."),
        rec("pressure", f"Pressure \u2265 {cfg['pressure']['min']:g}\u00d7", "9:15 directional pressure vs its average. Known after 09:20."),
        rec("sector25", f"Sector % with alert \u2265 {cfg['sector25']['min']:g}%", "Sector % at 09:25 moving WITH the alert by at least this much. Known after 09:26."),
        rec("oi", "OI rising", "Latest open-interest % is above its 09:15 value. Known after 09:20."),
        rec("dv0930", f"Day vol 09:30 \u2265 {cfg['dv0930']['min']:g}\u00d7", "Day volume so far vs usual by 09:30. Known after 09:32 - earlier alerts are skipped by default."),
        rec("dv1030", f"Day vol 10:30 \u2265 {cfg['dv1030']['min']:g}\u00d7", "Day volume so far vs usual by 10:30. Known after 10:32 - every alert before then is skipped by default."),
        rec("dvavg", f"Day vol \u2265 {cfg['dvavg']['min']:g}\u00d7 avg day", "Volume traded so far today vs the stock's average WHOLE-DAY volume (the dashboard's 'Today / avg day'). Read live at entry; it grows through the day, so early alerts rarely pass a high number."),
        rec("opt_volume", f"Option \u2265 {cfg['opt_volume']['min']:g} lots", "The option to be bought has traded at least this many lots today."),
        rec("opt_active", f"Option active \u2265 {cfg['opt_active']['min']:g}/10 min", "The option traded in at least this many of the last 10 minutes."),
    ]
    return {"status": "ok", "master": cfg["enabled"], "items": items, "live": get_live_trading_enabled()}


@app.route("/api/entry-bar", methods=["GET", "POST"])
def api_entry_bar():
    """GET: state of the entry gates for the Entry recipes bar. POST {key, on}: switches one of them. Uses the same
    stored settings as the Settings page (volume_entry_enabled, entry_rule, sector filter), nothing new is stored."""
    try:
        if request.method == "POST":
            d = request.get_json(silent=True) or {}
            key, on = d.get("key"), bool(d.get("on"))
            if key == "vol_strong":
                set_setting("volume_entry_enabled", "true" if on else "false")
            elif key == "master" or key in _ENTRY_RULE_LIMITS:
                cfg = get_entry_rule()
                if key == "master":
                    cfg["enabled"] = on
                else:
                    cfg[key]["on"] = on
                    if on:
                        cfg["enabled"] = True        # ticking a condition makes the recipe active
                set_setting("entry_rule", json.dumps(cfg, separators=(",", ":")))
            elif key in ("sector_pct", "sector_flow"):
                mode = get_sector_filter_mode() if get_sector_filter_enabled() else "none"
                pct_on = mode in ("pct", "both") if key != "sector_pct" else on
                flow_on = mode in ("flow", "both") if key != "sector_flow" else on
                if not pct_on and not flow_on:
                    set_setting("sector_filter_enabled", "false")
                else:
                    set_setting("sector_filter_enabled", "true")
                    set_setting("sector_filter_mode", "both" if (pct_on and flow_on) else ("pct" if pct_on else "flow"))
            else:
                return jsonify({"status": "error", "message": "unknown key"}), 400
        return jsonify(_entry_bar_state())
    except (psycopg2.Error, RuntimeError):
        return jsonify({"status": "error", "message": "database unavailable"}), 503


@app.route("/api/paper-trading/volume-entry-toggle", methods=["POST"])
def paper_trading_volume_entry_toggle():
    enabled = bool((request.get_json(silent=True) or {}).get("enabled"))
    set_setting("volume_entry_enabled", "true" if enabled else "false")
    return jsonify({"status": "ok", "volume_entry_enabled": enabled})


@app.route("/api/paper-trading/volume-exit-toggle", methods=["POST"])
def paper_trading_volume_exit_toggle():
    enabled = bool((request.get_json(silent=True) or {}).get("enabled"))
    set_setting("volume_exit_enabled", "true" if enabled else "false")
    return jsonify({"status": "ok", "volume_exit_enabled": enabled})


@app.route("/api/volume-strength/debug")
def api_volume_strength_debug():
    """What the volume badge currently has cached per symbol, and why any
    symbol has no reading (status: no_history / no_candles / no_baseline /
    no_instrument / error + reason). Exists so a missing badge is
    diagnosable without guessing."""
    out = {}
    for sym, r in sorted(_vol_reading_cache.items()):
        out[sym] = {k: (v.isoformat() if isinstance(v, datetime) else v) for k, v in r.items()}
    return jsonify({
        "refresh_running": _vol_refresh_running,
        "cached_symbols": len(out),
        "readings": out,
    })


def poc_qualifies(instrument_key: str, category: str, current_price: float, access_token: str) -> tuple[bool, str]:
    """Entry filter: a Buy alert (buying a Call) needs that Call's own
    price to have closed ABOVE its Point of Control; a Sell alert (buying
    a Put) needs that Put's own price to have closed BELOW its own POC.
    Returns (qualifies, reason) - reason is stored as the trade's entry
    reason on success, or used for debugging on failure."""
    poc = get_poc_price(instrument_key, access_token)
    if poc is None:
        return False, "POC unavailable (not enough intraday data yet)"
    if category == "Buy":
        if current_price > poc:
            return True, "Price close above POC line"
        return False, f"Price {current_price} not above POC {poc}"
    else:
        if current_price < poc:
            return True, "Price close below POC line"
        return False, f"Price {current_price} not below POC {poc}"


UPSTOX_FUNDS_URL = "https://api.upstox.com/v3/user/get-funds-and-margin"

# Upstox's API sits behind Cloudflare, which blocks requests without a
# browser-like User-Agent - this bit us on the candle-fetching code earlier,
# so every Upstox call here uses the same header to avoid it happening again.
BROWSER_USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
)


_funds_debug: dict = {"ok": None, "error": None, "raw": None}


def get_upstox_available_funds(access_token: str) -> float | None:
    """Fetches the user's actual available-to-trade balance from Upstox, so
    live order quantity is sized off real account funds rather than the
    paper-trading capital setting. Returns None (never raises) if the call
    fails for any reason - callers must treat that as 'funds unknown' and
    skip placing the live order rather than guessing. The failure reason is
    saved to _funds_debug (see /api/paper-trading/debug-funds) instead of
    just disappearing, since a silent '-' on the page isn't debuggable."""
    global _funds_debug
    req = urllib.request.Request(
        UPSTOX_FUNDS_URL,
        headers={
            "Authorization": f"Bearer {access_token}",
            "Accept": "application/json",
            "Api-Version": "3.0",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            payload = json.loads(resp.read().decode())
        available = (payload.get("data") or {}).get("available_to_trade") or {}
        total = available.get("total")
        if total is None:
            # fall back to the cash-only breakdown if 'total' isn't present
            total = (available.get("cash_available_to_trade") or {}).get("total")
        if total is None:
            _funds_debug = {"ok": False, "error": f"No 'total' field in response: {payload}", "raw": payload}
            return None
        _funds_debug = {"ok": True, "error": None, "raw": payload}
        return float(total)
    except urllib.error.HTTPError as e:
        try:
            body_text = e.read().decode("utf-8", errors="replace")[:500]
        except Exception:
            body_text = ""
        _funds_debug = {"ok": False, "error": f"HTTP {e.code}: {body_text}", "raw": None}
        return None
    except Exception as e:
        _funds_debug = {"ok": False, "error": str(e), "raw": None}
        return None


_funds_display_cache: dict = {"value": None, "fetched_at": None}
FUNDS_DISPLAY_CACHE_SECONDS = 20


def get_upstox_available_funds_for_display(access_token: str) -> float | None:
    """Same data as get_upstox_available_funds(), but cached for a short
    window - this is only for showing a number on the page (which polls
    every 60s and can have multiple tabs open), not for sizing a live order.
    Order placement always calls get_upstox_available_funds() directly so
    it never uses a stale balance."""
    global _funds_display_cache
    now = datetime.utcnow()
    fetched_at = _funds_display_cache["fetched_at"]
    if fetched_at and (now - fetched_at).total_seconds() < FUNDS_DISPLAY_CACHE_SECONDS:
        return _funds_display_cache["value"]
    value = None
    an_tok = _mkt_token(None) if _analytics_cfg()["funds"] else None     # display only: order sizing always uses the daily token
    if an_tok:
        value = get_upstox_available_funds(an_tok)
    if value is None:
        value = get_upstox_available_funds(access_token)                 # Analytics call refused (e.g. static IP mismatch) -> daily token
    _funds_display_cache = {"value": value, "fetched_at": now}
    return value


def compute_live_stats(open_trades: list[dict], closed_trades: list[dict]) -> dict:
    """Live trading runs its own exit rule now, fully decoupled from the
    paper trade's strategy - so P&L uses live_entry_price/live_exit_price
    (the REAL order fill prices), not the paper trade's theoretical
    entry_price/exit_price, since a market order can fill meaningfully
    differently from whatever price we used to decide to place it."""
    live_open = sum(1 for t in open_trades if t.get("live_status") == "OPEN")
    live_closed_trades = [t for t in closed_trades if t.get("live_status") == "CLOSED"]
    live_pnl = 0.0
    live_unverified = 0
    for t in live_closed_trades:
        qty = t.get("live_quantity") or 0
        # Real fills only: a missing live fill price is NOT replaced by the
        # paper price (that would show paper numbers as real money).
        if t.get("live_entry_price") is None or t.get("live_exit_price") is None:
            live_unverified += 1
            continue
        live_pnl += (t["live_exit_price"] - t["live_entry_price"]) * qty
    return {
        "live_open": live_open,
        "live_closed": len(live_closed_trades),
        "live_pnl": round(live_pnl, 2),
        "live_unverified": live_unverified,
    }


# Place/Modify/Cancel Order deliberately go through Upstox's dedicated
# low-latency endpoint (api-hft.upstox.com, <45ms per Upstox's own docs)
# instead of the regular api.upstox.com used for everything else -
# same bearer token works on both, only the host differs. GTT orders
# stay on the standard endpoint on purpose (Upstox's own GTT
# announcement explicitly keeps GTT off the HFT host), so only the
# entry/exit MARKET and SL-Limit order calls benefit from this, which is
# exactly where execution speed matters most for slippage.
# CAVEAT (seen on Upstox's own developer community forum): some
# accounts/apps have hit 401 UDAPI100050 "Invalid token used to access
# API" specifically on api-hft while the same token works fine on
# api.upstox.com. Verify with a real small live order after deploying
# this before trusting it in a real exit-critical moment - if it 401s,
# revert this one constant back to api.upstox.com/v3/order/place (and
# the cancel-order URL below back to api.upstox.com) as a safe fallback.
UPSTOX_ORDER_URL = "https://api-hft.upstox.com/v3/order/place"


# Why the most recent quote for each instrument failed (overwritten on each
# failure; read when a trade falls back to the stock, so the trade row can say
# WHY instead of just "premium fetch failed"). Memory only.
_ltp_last_failure: dict[str, str] = {}


def get_ltp(instrument_key: str, access_token: str) -> float | None:
    """Fetches the current last-traded price for a single instrument (used
    to price an option's premium before sizing lots). Returns None (never
    raises) on any failure."""
    url = "https://api.upstox.com/v3/market-quote/ltp?instrument_key=" + urllib.parse.quote(instrument_key, safe="|")
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {_mkt_token(access_token)}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode())
        data = payload.get("data") or {}
        for entry in data.values():
            if entry.get("instrument_token") == instrument_key:
                price = entry.get("last_price")
                if not price:
                    _ltp_last_failure[instrument_key] = "no price returned (last_price empty/0)"
                return price
        _ltp_last_failure[instrument_key] = "instrument missing from quote response"
        return None
    except urllib.error.HTTPError as e:
        _ltp_last_failure[instrument_key] = f"HTTP {e.code}"
        return None
    except Exception as e:
        _ltp_last_failure[instrument_key] = f"{type(e).__name__}"
        return None


def get_ltp_with_retry(instrument_key: str, access_token: str, retries: int = 2, delay: float = 0.6) -> float | None:
    """Same as get_ltp, but retried a couple of times with a short pause
    before giving up - used ONLY at the two entry-time premium-fetch call
    sites (paper AND live), where a single transient blip (a momentary
    Upstox rate-limit or timeout during a burst of many alerts firing
    together - the likely cause, confirmed against real trades: isolated
    failures scattered across otherwise-successful batches, not the same
    symbol failing every time) was permanently sending an otherwise-fine
    trade down the equity-fallback path, or for live, blocking a real
    order from ever being placed. get_ltp() itself is deliberately left
    untouched everywhere else it's called (the exit-check loop's own
    polling already self-heals within a few seconds on its own, so
    adding a blocking retry there would only slow down every poll for no
    benefit)."""
    for attempt in range(retries + 1):
        price = get_ltp(instrument_key, access_token)
        if price:
            return price
        if attempt < retries:
            time.sleep(delay)
    return None


# ---------------------------------------------------------------------------
# Real-time price feed via Upstox's V3 WebSocket (MarketDataStreamerV3 from
# the official upstox-python-sdk package). This exists purely for SPEED:
# the exit-check loop can react to price-LEVEL triggers (Target %
# thresholds, trailing-stop pullbacks) using the latest streamed tick
# instead of waiting on a REST candle fetch. The 5-EMA rule still uses
# fetch_5min_candles (it needs actual OHLC history, not a single current
# price) - this doesn't replace that, it only supplements the current
# price used for percentage-based decisions.
#
# This is a SOFT dependency end to end: if upstox-python-sdk isn't
# installed, or the connection can't be established, or a message doesn't
# parse - everything falls back to the existing REST-only behavior. The
# app must never crash or block because of anything in this section.
# ---------------------------------------------------------------------------
_ws_price_cache: dict[str, dict] = {}  # instrument_key -> {"ltp": float, "updated_at": datetime}
_ws_lock = threading.Lock()
_ws_streamer = None
_ws_subscribed_keys: set[str] = set()
_ws_thread_started = False
# Guards the check-then-set on _ws_thread_started in ensure_websocket_started.
# That function is called from several independent threads - every HTTP
# request handler that touches live trades AND the always-running
# _exit_check_loop background thread (separate from gunicorn's own
# request thread) - so without this lock, two of them could both read
# _ws_thread_started as False before either sets it True, each spawning
# its OWN _ws_run + _ws_watchdog_loop pair. Two streamers sharing one
# access token (Upstox allows only one real connection per token - see
# the 403 troubleshooting this app has already hit once) then fight over
# the same _ws_debug dict: one's "open"/"message" callbacks can keep
# painting over the other's "error"/"close" ones, which would show up as
# exactly what was seen live - status stuck on "streaming" with ticks
# frozen, for minutes, with the watchdog seemingly never acting.
_ws_start_lock = threading.Lock()
_ws_generation = 0  # bumped each time a new _ws_run thread is started (main or watchdog-triggered)
_ws_debug: dict = {
    "status": "not_started", "error": None, "last_message_at": None,
    "sdk_available": None, "connect_attempts": 0,
    "connected_since": None, "reconnect_count": 0, "stale_reconnect_count": 0,
    "total_ticks": 0, "fail_streak": 0,
}
# Rolling tick-timing history for the WebSocket Speed Statistics page -
# kept separate from _ws_debug since these are lists, not simple values.
# maxlen bounds memory automatically; 300 entries is several minutes of
# history at a typical multi-tick-per-second rate, more than enough for
# the avg/min/max/ticks-per-min stats without growing unbounded.
_ws_tick_history: deque = deque(maxlen=300)  # tick arrival unix timestamps
_ws_tick_gaps: deque = deque(maxlen=300)  # inter-tick gaps, in seconds

WS_PRICE_MAX_AGE_SECONDS = 5  # a cached tick older than this is treated as stale, not used


def get_ws_price(instrument_key: str) -> float | None:
    """Returns the latest WebSocket-streamed LTP for this instrument, or
    None if we don't have a fresh one (not subscribed yet, feed not
    connected, or the last tick is too old to trust). Callers must fall
    back to a REST fetch in that case - None here means 'use REST', not
    'price is unavailable'."""
    with _ws_lock:
        entry = _ws_price_cache.get(instrument_key)
    if not entry:
        return None
    age = (datetime.utcnow() - entry["updated_at"]).total_seconds()
    if age > WS_PRICE_MAX_AGE_SECONDS:
        return None
    return entry["ltp"]


def _ws_on_message(message) -> None:
    """Callback registered with MarketDataStreamerV3 - fires on the
    streamer's own thread for every tick. Handles both the plain 'ltpc'
    mode shape and the 'full' mode's nested marketFF.ltpc shape, since the
    exact shape returned by the SDK's decoded message wasn't verifiable
    from this build environment (no live connection was possible here) -
    kept defensive so an unexpected shape just gets skipped, never crashes
    the feed thread."""
    global _ws_debug
    try:
        feeds = message.get("feeds") if isinstance(message, dict) else None
        if not feeds:
            return
        now = datetime.utcnow()
        with _ws_lock:
            for instrument_key, feed in feeds.items():
                if not isinstance(feed, dict):
                    continue
                ltpc = feed.get("ltpc")
                if not ltpc:
                    full = feed.get("fullFeed") or {}
                    market_ff = full.get("marketFF") or full.get("indexFF") or {}
                    ltpc = market_ff.get("ltpc")
                if not ltpc:
                    continue
                ltp = ltpc.get("ltp")
                if ltp:
                    _ws_price_cache[instrument_key] = {"ltp": float(ltp), "updated_at": now}
            # Tick-level timing stats, once per message (not per
            # instrument within it) - feeds the WebSocket Speed
            # Statistics page's avg/min/max gap and ticks-per-min numbers,
            # instead of only ever showing a single current age_seconds.
            prev_last = _ws_debug.get("last_message_at")
            if prev_last:
                gap = (now - datetime.fromisoformat(prev_last)).total_seconds()
                if 0 < gap < 300:  # skip the huge gap that spans a reconnect
                    _ws_tick_gaps.append(gap)
            _ws_tick_history.append(now.timestamp())
            _ws_debug["total_ticks"] = _ws_debug.get("total_ticks", 0) + 1
        _ws_debug["last_message_at"] = now.isoformat()
        _ws_debug["status"] = "streaming"
        _ws_debug["error"] = None
        _ws_debug["fail_streak"] = 0      # a real tick: the back-off starts over
        # A successfully received tick is definitive proof the connection
        # is healthy right now, regardless of what a PRIOR attempt did -
        # without this, an error from an earlier failed reconnect (or a
        # transient 403/401 that resolved itself on the next try) would
        # sit displayed forever even while ticks are actively flowing,
        # which is exactly backwards for a page meant to show live health.
        # Also covers connected_since, since the "open" SDK event this
        # would otherwise rely on doesn't fire reliably on every version -
        # first tick after a (re)connect is a safe substitute signal.
        if not _ws_debug.get("connected_since"):
            _ws_debug["connected_since"] = now.isoformat()
    except Exception as e:
        _ws_debug["error"] = f"on_message error: {e}"


def _ws_run(access_token: str) -> None:
    """Runs for the lifetime of the process on a background thread -
    connects to Upstox's V3 feed and automatically reconnects (after a
    pause) if the connection drops for any reason: network blip, Render
    spinning the app down and back up, Upstox-side restart, etc.

    Captures the generation counter at the moment it starts. If a call
    into this function's own try/except ever returns control after a
    NEWER generation has already been started elsewhere (by the
    watchdog), it exits quietly instead of reconnecting itself too -
    without this, an old "wedged" thread that unexpectedly comes back to
    life could start competing with the current connection, fighting
    over the shared _ws_streamer global and doubling up subscriptions."""
    global _ws_streamer, _ws_debug, _ws_generation
    my_generation = _ws_generation
    try:
        import upstox_client
        _ws_debug["sdk_available"] = True
    except ImportError:
        _ws_debug["sdk_available"] = False
        _ws_debug["status"] = "sdk_not_installed"
        _ws_debug["error"] = "upstox-python-sdk not installed - add it to requirements.txt"
        return

    while True:
        if _ws_generation != my_generation:
            return  # superseded by a newer connection attempt - stop here, don't reconnect
        try:
            # Always use the freshest saved token, not the one this
            # thread happened to be started with. If the DB already had
            # a stale/expired token when this process booted (e.g. it
            # spun up before today's token was pasted in), the token
            # passed into this function at thread-start is permanently
            # wrong - updating Settings afterward otherwise wouldn't do
            # anything, since the process itself doesn't restart just
            # because a setting changed. Re-reading on every reconnect
            # attempt is what makes a fresh token actually take effect
            # without needing a manual redeploy.
            current_token = get_setting("upstox_access_token") or access_token
            configuration = upstox_client.Configuration()
            configuration.access_token = _mkt_token(current_token)      # the feed only needs market-data access
            initial_keys = list(_ws_subscribed_keys) or ["NSE_INDEX|Nifty 50"]
            streamer = upstox_client.MarketDataStreamerV3(
                upstox_client.ApiClient(configuration), initial_keys, "ltpc"
            )
            streamer.on("message", _ws_on_message)
            # Best-effort: register open/close/error events too, if the
            # SDK exposes them - wrapped individually since it's unverified
            # which events this particular SDK version supports.
            try:
                streamer.on("open", lambda *a: _ws_debug.update({
                    "status": "streaming", "error": None,
                    "connected_since": datetime.utcnow().isoformat(),
                }))
            except Exception:
                pass
            try:
                streamer.on("error", lambda *a: _ws_debug.update({"status": "error", "error": f"ws error event: {a}"}))
            except Exception:
                pass
            try:
                streamer.on("close", lambda *a: _ws_debug.update({"status": "disconnected"}))
            except Exception:
                pass
            try:
                # Confirmed in Upstox's own SDK docs (PHP SDK README, same
                # event naming shared across their SDKs): fires when the
                # SDK's OWN auto_reconnect below exhausts its 50 retries
                # and gives up internally. Without this, a dead
                # auto-reconnect never tells the app - status stays frozen
                # on whatever it was before (often "streaming", from
                # before the drop), which is very likely the real root
                # cause of the "stuck on Streaming, zero ticks, watchdog
                # never acts" bug this app spent a long time patching
                # around with _ws_check_and_heal. Marking status "error"
                # here feeds straight into that same healing path instead
                # of requiring a bug hunt each time it happens.
                streamer.on("autoReconnectStopped", lambda *a: _ws_debug.update({
                    "status": "error",
                    "error": f"sdk auto-reconnect exhausted its retries: {a}",
                }))
            except Exception:
                pass
            # Use the SDK's own reconnect handling for ordinary drops
            # (network blips, Upstox-side restarts) - this keeps the SAME
            # connection object/thread alive and reconnecting internally,
            # instead of every drop requiring _ws_watchdog_loop to spawn a
            # brand new thread + streamer object. That matters because if
            # connect() truly blocks for the life of the connection (see
            # the note below), a thread-replacing reconnect can never be
            # fully cleaned up if the old one stays wedged - each one
            # leaks its stack and everything the old streamer object
            # holds, since Python can't garbage-collect memory still
            # referenced by a live thread. Native auto-reconnect handles
            # the common case without ever needing a replacement thread;
            # the watchdog is now only a backstop for the rarer case of a
            # connection that LOOKS alive but has gone silent, which
            # auto-reconnect alone won't detect.
            try:
                streamer.auto_reconnect(True, 10, 50)
            except Exception:
                pass  # older/different SDK version without this method - fine, watchdog covers it
            _ws_streamer = streamer
            _ws_debug["status"] = "connecting"
            _ws_debug["connect_attempts"] += 1
            if _ws_debug["connect_attempts"] > 1:
                _ws_debug["reconnect_count"] = _ws_debug.get("reconnect_count", 0) + 1
            streamer.connect()
            # connect() may block for the life of the connection (a
            # typical run_forever pattern), or may return quickly after
            # starting the feed on its own internal thread - handled
            # either way below via a staleness monitor, instead of
            # treating "connect() returned" as "it disconnected" and
            # immediately retrying in a tight loop (which is what produced
            # a connect/reconnect flap in testing - status kept landing on
            # 'disconnected' with no actual error).
        except Exception as e:
            _ws_debug["status"] = "error"
            _ws_debug["error"] = str(e)
            _ws_streamer = None
            # Wait longer after every consecutive failure instead of retrying every 5s
            # forever - hammering Upstox is what turns one refused handshake (403) into
            # "429 Too Many Requests" that then lasts for as long as the retries continue.
            _ws_debug["fail_streak"] = _ws_debug.get("fail_streak", 0) + 1
            wait = min(5 * 2 ** min(_ws_debug["fail_streak"] - 1, 6), _WS_MAX_BACKOFF_SECONDS)
            if "429" in str(e):
                wait = max(wait, _WS_429_BACKOFF_SECONDS)
            time.sleep(wait)
            continue

        # NOTE: the staleness watchdog used to live here, as a loop right
        # after streamer.connect() - but that only ever runs if connect()
        # actually returns. In production this SDK's connect() blocks for
        # the life of the connection (run_forever-style), so that in-loop
        # watchdog was dead code the whole time a connection was open: a
        # feed that went silent (13 ticks then nothing for 45+ minutes)
        # sat there forever showing "streaming" with connect_attempts/
        # reconnect_count frozen, because the code that would have caught
        # it never got a turn to run. See _ws_watchdog_loop below, which
        # runs on its own always-alive thread instead, independent of
        # whether this thread is currently stuck inside connect().
        while True:
            time.sleep(30)
            if _ws_generation != my_generation:
                return  # a newer connection took over - let this thread end here


_WS_STALE_AFTER_SECONDS = 90
_WS_MIN_SECONDS_BETWEEN_KICKS = 15  # debounce for _ws_check_and_heal being called from request threads
_WS_MAX_BACKOFF_SECONDS = 600        # the wait between reconnect tries never grows beyond this
_WS_429_BACKOFF_SECONDS = 300        # "Too Many Requests": stay quiet at least this long


def _ws_check_and_heal() -> None:
    """The actual staleness check + forced-reconnect logic. Used to live
    only inside _ws_watchdog_loop's own sleep-then-check thread - but on
    Render's free tier, a background thread that isn't directly servicing
    an inbound request can apparently go uncheduled for minutes at a time
    even while the process keeps answering HTTP requests normally (seen
    live: WATCHDOG LAST RAN read 589s - thread may be dead - while
    /api/paper-trading/websocket-stats kept returning 200 every ~2s the
    whole time, per Render's own request logs). A free/sleeping
    background thread's wake-up isn't something this app can guarantee on
    that tier, so this check now also rides along on something Render
    DOES keep responsive - an actual inbound request - by being called
    from api_websocket_stats() on every poll, not just from the
    dedicated watchdog thread. The watchdog thread still calls this too,
    as a backstop for whenever nobody has the WS Speed page open."""
    global _ws_generation
    try:
        status = _ws_debug.get("status")
        if status in ("stale_reconnecting", "connecting", "not_started", "sdk_not_installed"):
            return  # already mid-reconnect, or nothing to watch yet
        last_msg = _ws_debug.get("last_message_at")
        connected_since = _ws_debug.get("connected_since")
        now = datetime.utcnow()
        age = None
        if last_msg:
            age = (now - datetime.fromisoformat(last_msg)).total_seconds()
        elif connected_since:
            # "streaming" but not a single tick received yet
            age = (now - datetime.fromisoformat(connected_since)).total_seconds()
        # An "error" or "disconnected" event fired but the blocked
        # connect() call never returned to let _ws_run's own loop react -
        # force a reconnect right away, don't wait out the staleness
        # window in that case.
        is_stale = (age is not None and age > _WS_STALE_AFTER_SECONDS)
        needs_kick = status in ("error", "disconnected") or is_stale
        if not needs_kick:
            return
        # Debounce: several request threads could all call this within
        # the same couple of seconds (every WS Speed poll, every exit
        # check) - without this, they'd all see needs_kick=True before
        # any of them finishes starting a replacement thread, and each
        # would spawn its own, right back into the multiple-streamers
        # problem _ws_start_lock was added to prevent.
        # Back-off: the wait before the next forced reconnect doubles with every
        # consecutive failure (15s, 30s, 60s ... up to 10 minutes) and is at
        # least 5 minutes after a 429. Without this the watchdog opened a new
        # connection every ~15s all day, which kept Upstox refusing us.
        streak = _ws_debug.get("fail_streak", 0)
        min_gap = min(_WS_MIN_SECONDS_BETWEEN_KICKS * (2 ** min(streak, 6)), _WS_MAX_BACKOFF_SECONDS)
        if "429" in str(_ws_debug.get("error") or ""):
            min_gap = max(min_gap, _WS_429_BACKOFF_SECONDS)
        last_kick = _ws_debug.get("last_kick_at")
        if last_kick:
            since_kick = (now - datetime.fromisoformat(last_kick)).total_seconds()
            if since_kick < min_gap:
                return
        _ws_debug["fail_streak"] = streak + 1
        _ws_debug["last_kick_at"] = now.isoformat()
        _ws_debug["status"] = "stale_reconnecting"
        _ws_debug["stale_reconnect_count"] = _ws_debug.get("stale_reconnect_count", 0) + 1
        _ws_debug["error"] = (
            f"watchdog: no tick for {int(age)}s, forcing reconnect" if age is not None
            else f"watchdog: status={status}, forcing reconnect"
        )
        try:
            if _ws_streamer is not None:
                try:   # stop the old streamer's own auto-reconnect so it cannot keep retrying behind our back
                    _ws_streamer.auto_reconnect(False, 10, 0)
                except Exception:
                    pass
                _ws_streamer.disconnect()
        except Exception:
            pass
        # Bump the generation BEFORE starting the replacement thread, so
        # the new thread's _ws_run immediately sees itself as the current
        # generation and any old wedged thread that later regains control
        # (if disconnect() above didn't fully work) recognizes it's stale
        # and exits instead of reconnecting itself too and fighting over
        # _ws_streamer.
        _ws_generation += 1
        token = get_setting("upstox_access_token")
        if token:
            threading.Thread(target=_ws_run, args=(token,), daemon=True).start()
    except Exception:
        pass


def _ws_watchdog_loop() -> None:
    """Independent of _ws_run's own thread on purpose - see the note left
    in place of the old in-loop monitor above. Runs for the life of the
    process, checking _ws_debug regardless of whether _ws_run's thread is
    currently blocked inside streamer.connect(). Belt-and-suspenders
    alongside the same check now also triggered from api_websocket_stats
    on every page poll - see _ws_check_and_heal's docstring for why
    relying on this thread ALONE wasn't enough on Render's free tier."""
    while True:
        time.sleep(20)
        # Written on every single iteration, pass or fail, needs_kick or
        # not - proof the watchdog thread itself is actually alive and
        # looping, as distinct from the feed it's watching. If this ever
        # stops advancing while the feed is stale, the watchdog thread
        # itself has gone unscheduled - if it keeps advancing but the
        # feed is still stale, the bug is in needs_kick itself, not the
        # thread's liveness.
        _ws_debug["watchdog_last_run"] = datetime.utcnow().isoformat()
        _ws_check_and_heal()


def ensure_websocket_started(access_token: str) -> None:
    """Starts the background WebSocket thread once per process. Safe to
    call from any request handler - a no-op if it's already running or if
    there's no token yet."""
    global _ws_thread_started, _ws_generation
    if not access_token:
        return
    with _ws_start_lock:
        if _ws_thread_started:
            return
        _ws_thread_started = True
        _ws_generation += 1
        threading.Thread(target=_ws_run, args=(access_token,), daemon=True).start()
        threading.Thread(target=_ws_watchdog_loop, daemon=True).start()


def update_ws_subscriptions(instrument_keys: set[str]) -> None:
    """Keeps the WebSocket subscription list in sync with whatever
    instruments currently matter (every open trade's option contract).
    Safe to call even before the streamer connects - the next connect
    picks up the current _ws_subscribed_keys set from scratch."""
    global _ws_subscribed_keys, _ws_streamer
    added = instrument_keys - _ws_subscribed_keys
    removed = _ws_subscribed_keys - instrument_keys
    _ws_subscribed_keys = set(instrument_keys)
    if _ws_streamer is None or (not added and not removed):
        return
    try:
        if added:
            _ws_streamer.subscribe(list(added), "ltpc")
        if removed:
            _ws_streamer.unsubscribe(list(removed))
    except Exception as e:
        # The streamer object can outlive its actual socket: if the
        # underlying connection dies without the SDK firing a "close"/
        # "error" event (unverified whether this SDK version always does -
        # see the comment where those are registered), _ws_debug["status"]
        # is left stuck on "streaming" forever with no ticks arriving, and
        # every subsequent subscribe just repeats this same failure. Mark
        # it dead ourselves so _ws_watchdog_loop's immediate-kick branch
        # (status in ("error","disconnected")) fires on its very next
        # 20s check instead of only catching this via the slower 90s
        # staleness timer - and null the reference so we don't keep
        # calling into a socket we now know is gone.
        _ws_debug["status"] = "error"
        _ws_debug["error"] = f"subscribe error: {e}"
        _ws_streamer = None


def _get_order_proxy_opener():
    """Builds a urllib opener routed through the static-IP proxy (StaticIP.in
    or similar), used ONLY for order placement since Upstox's static-IP
    requirement applies to order APIs, not quotes/funds/candles. Credentials
    come from environment variables (set in Render's dashboard) - NEVER
    hardcoded here, since this repo is public. Returns None if the env vars
    aren't set, so order placement falls back to a direct connection
    (which Upstox will then reject with a static-IP error, surfaced as a
    normal order failure - not a crash) until they're configured."""
    host = os.environ.get("STATICIP_HOST")
    port = os.environ.get("STATICIP_PORT")
    user = os.environ.get("STATICIP_USER")
    password = os.environ.get("STATICIP_PASS")
    if not all([host, port, user, password]):
        return None
    proxy_url = f"https://{urllib.parse.quote(user)}:{urllib.parse.quote(password)}@{host}:{port}"
    proxy_handler = urllib.request.ProxyHandler({"http": proxy_url, "https": proxy_url})
    return urllib.request.build_opener(proxy_handler)


def place_live_order(
    instrument_key: str,
    transaction_type: str,
    quantity: int,
    access_token: str,
    order_type: str = "MARKET",
    trigger_price: float = 0.0,
    price: float = 0.0,
    tag: str = "chartink-auto",
) -> dict:
    """Places a real order on Upstox: CNC (Delivery) product, DAY validity -
    matching the decisions for this app (live trading only ever goes long,
    so transaction_type is effectively always 'BUY' to open and 'SELL' to
    close the same delivery position). order_type defaults to 'MARKET' (the
    original behavior).

    For the protective stop, pass order_type='SL' (Stop-Loss LIMIT) with
    both trigger_price and price - NOT 'SL-M'. NSE discontinued Stop-Loss
    MARKET orders for index and stock options back in Sept 2021 (NSE
    circular NSE/FAOP/49677) - any SL-M order on an option contract gets
    rejected outright by the exchange, every time, with no partial
    protection at all. 'SL' still fires from the exchange/broker side even
    if this app/server is down (the whole point), it just needs a limit
    price alongside the trigger - conventionally set a bit further out
    than the trigger so the order still behaves like a market fill under
    normal conditions, while capping the worst case if price truly gaps
    past it.

    Never raises - a live-order failure must not be able to crash paper
    trade creation or the exit-check loop. Returns:
      {"ok": True, "order_id": "..."} on success
      {"ok": False, "error": "..."} on failure
    """
    body = {
        "quantity": quantity,
        "product": "D",  # CNC / Delivery
        "validity": "DAY",
        "price": price,  # ignored by Upstox for MARKET orders; required for SL/LIMIT
        "tag": tag,
        "instrument_token": instrument_key,
        "order_type": order_type,
        "transaction_type": transaction_type,  # "BUY" or "SELL"
        "disclosed_quantity": 0,
        "trigger_price": trigger_price,
        "is_amo": False,
    }
    data = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(
        UPSTOX_ORDER_URL,
        data=data,
        method="POST",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json",
            "Accept": "application/json",
            "Api-Version": "3.0",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=15) as resp:
            payload = json.loads(resp.read().decode())
        order_ids = (payload.get("data") or {}).get("order_ids") or []
        order_id = order_ids[0] if order_ids else None
        if not order_id:
            return {"ok": False, "error": f"No order_id in response: {payload}"}
        return {"ok": True, "order_id": order_id}
    except urllib.error.HTTPError as e:
        try:
            body_text = e.read().decode("utf-8", errors="replace")[:500]
        except Exception:
            body_text = ""
        # A 4xx is a definite rejection (broker answered, nothing placed). A
        # 5xx may have been processed before the error - treat as ambiguous.
        return {"ok": False, "error": f"HTTP {e.code}: {body_text}", "ambiguous": e.code >= 500}
    except Exception as e:
        # Timeout / dropped connection: the order may or may not exist at the
        # broker. Callers must NOT assume it failed - see place_live_order_checked.
        return {"ok": False, "error": str(e), "ambiguous": True}


def modify_order(
    order_id: str,
    quantity: int,
    order_type: str,
    trigger_price: float,
    price: float,
    access_token: str,
) -> dict:
    """Modifies an existing order in place (PUT, not a new order) - used by
    Camarilla Ladder to move its SL order's trigger/limit price up as each
    tier is reached, instead of cancel+replace. Confirmed against Upstox's
    own Modify Order V3 docs: same host as place_order
    (api-hft.upstox.com), PUT method, body needs quantity/validity/price/
    order_id/order_type/disclosed_quantity/trigger_price together - Upstox
    treats this as replacing those fields, not patching just the one that
    changed, so all of them are sent every time even though only
    trigger_price/price actually move here.

    CAVEAT (same one noted on UPSTOX_ORDER_URL above): api-hft.upstox.com
    has been reported to occasionally 401 with UDAPI100050 on some
    accounts even with a token that works fine on api.upstox.com. Same
    advice applies - verify this actually succeeds on a real order before
    trusting the ratchet in a live-money moment.

    Never raises. Returns {"ok": True} on success, {"ok": False, "error": "..."} on failure."""
    body = {
        "quantity": quantity,
        "validity": "DAY",
        "price": price,
        "order_id": order_id,
        "order_type": order_type,
        "disclosed_quantity": 0,
        "trigger_price": trigger_price,
    }
    req = urllib.request.Request(
        "https://api-hft.upstox.com/v3/order/modify",
        data=json.dumps(body).encode(),
        method="PUT",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=10) as resp:
            json.loads(resp.read().decode())
        return {"ok": True}
    except urllib.error.HTTPError as e:
        try:
            body_text = e.read().decode("utf-8", errors="replace")[:500]
        except Exception:
            body_text = ""
        return {"ok": False, "error": f"HTTP {e.code}: {body_text}"}
    except Exception as e:
        return {"ok": False, "error": str(e)}


def get_order_average_price(order_id: str, access_token: str) -> float | None:
    """Fetches the REAL average fill price for a placed order via Upstox's
    Order Details API. This is what live P&L must be computed from -
    a market order can fill meaningfully differently from whatever candle
    price we used to decide to place it (illiquid option, wide bid-ask
    spread, fast-moving price) - using our own theoretical price instead of
    the actual fill was silently producing wrong (sometimes even
    wrong-signed) live P&L. Retries briefly since a market order may take a
    moment to settle to 'complete' status. Returns None (never raises) if
    it can't get a real fill price - callers must NOT fall back to a
    theoretical price in that case, since that's the exact bug this fixes."""
    url = "https://api.upstox.com/v2/order/details?order_id=" + urllib.parse.quote(order_id)
    for attempt in range(4):
        req = urllib.request.Request(
            url,
            headers={
                "Authorization": f"Bearer {access_token}",
                "Accept": "application/json",
                "User-Agent": BROWSER_USER_AGENT,
            },
        )
        try:
            opener = _get_order_proxy_opener()
            opener_fn = opener.open if opener else urllib.request.urlopen
            with opener_fn(req, timeout=10) as resp:
                payload = json.loads(resp.read().decode())
            data = payload.get("data") or {}
            status = data.get("status")
            avg_price = data.get("average_price")
            if status == "complete" and avg_price:
                return float(avg_price)
        except Exception:
            pass
        if attempt < 3:
            time.sleep(1.5)
    return None


def get_order_status(order_id: str, access_token: str) -> dict | None:
    """Fetches an order's current status/fields from Upstox (status,
    average_price, filled_quantity, trigger_price, etc.) without the
    retry-and-wait behavior of get_order_average_price - used to poll
    whether a resting SL stop order has fired on its own. Returns None
    (never raises) on any failure."""
    url = "https://api.upstox.com/v2/order/details?order_id=" + urllib.parse.quote(order_id)
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {access_token}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode())
        return payload.get("data") or None
    except Exception:
        return None


def cancel_order(order_id: str, access_token: str) -> bool:
    """Cancels a resting order on Upstox (used to pull the protective SL
    stop the moment software decides to exit the position some other way -
    a trailing stop firing, a target hit, etc. - so the two exit paths can
    never both fill and double-sell the position). Returns True on a
    successful cancel request; never raises. Treats 'already
    filled/cancelled' errors as a non-fatal no-op, since that's exactly
    what happens when the SL itself already fired first."""
    url = "https://api-hft.upstox.com/v3/order/cancel?order_id=" + urllib.parse.quote(order_id)
    req = urllib.request.Request(
        url,
        method="DELETE",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=10) as resp:
            resp.read()
        return True
    except Exception:
        return False


def _round_to_tick(price: float, tick_size: float = 0.05) -> float:
    """Rounds a price to the nearest valid exchange tick - required for
    GTT trigger prices. NSE options trade in 0.05 ticks, and a GTT
    stoploss trigger that isn't an exact multiple gets rejected outright
    (confirmed: 'stoploss trigger must be multiple of tick size: 0.05',
    UDAPI100500) - plain 2-decimal rounding isn't enough, since e.g.
    92.83 rounds fine to 2 decimals but still isn't a multiple of 0.05."""
    return round(round(price / tick_size) * tick_size, 2)


def place_gtt_order(
    instrument_key: str,
    transaction_type: str,
    quantity: int,
    product: str,
    rules: list[dict],
    access_token: str,
) -> dict:
    """Places a GTT (Good Till Triggered) order via the v3 endpoint - used
    for the GTT live-entry mode, where the position's own entry AND its
    trailing stop-loss are one combined order instead of two separate
    ones. rules is a list of 2-3 dicts, each with 'strategy'
    (ENTRY/TARGET/STOPLOSS), 'trigger_type', 'trigger_price', and
    optionally 'trailing_gap' (STOPLOSS leg only). Exactly one ENTRY rule
    is required by the API even when protecting an existing intent to
    enter immediately - TARGET/STOPLOSS legs only activate once ENTRY
    itself has been triggered and filled.

    Never raises. Returns {"ok": True, "gtt_order_id": "..."} on success,
    {"ok": False, "error": "..."} on failure."""
    body = {
        "type": "MULTIPLE" if len(rules) > 1 else "SINGLE",
        "quantity": quantity,
        "product": product,
        "instrument_token": instrument_key,
        "transaction_type": transaction_type,
        "rules": rules,
    }
    req = urllib.request.Request(
        "https://api.upstox.com/v3/order/gtt/place",
        data=json.dumps(body).encode(),
        method="POST",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode())
        gtt_ids = (payload.get("data") or {}).get("gtt_order_ids") or []
        if gtt_ids:
            return {"ok": True, "gtt_order_id": gtt_ids[0]}
        return {"ok": False, "error": f"No gtt_order_id in response: {payload}"}
    except urllib.error.HTTPError as e:
        try:
            body_text = e.read().decode()
        except Exception:
            body_text = ""
        return {"ok": False, "error": f"HTTP {e.code}: {body_text}"}
    except Exception as e:
        return {"ok": False, "error": str(e)}


def get_gtt_order_details(gtt_order_id: str, access_token: str) -> dict | None:
    """Fetches a GTT order's current status and legs (v3). Used to detect
    whether the STOPLOSS or TARGET leg has fired on its own since the
    last check, so the app can reconcile status instead of treating the
    position as still open. Returns None on any failure - never raises."""
    url = "https://api.upstox.com/v3/order/gtt?gtt_order_id=" + urllib.parse.quote(gtt_order_id)
    req = urllib.request.Request(
        url,
        headers={
            "Authorization": f"Bearer {access_token}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode())
        return payload.get("data")
    except Exception:
        return None


def cancel_gtt_order(gtt_order_id: str, access_token: str) -> bool:
    """Cancels a resting GTT order before a software-driven exit (EMA
    reversal, +2% handoff to %-trailing, etc.), so the GTT's own
    STOPLOSS/TARGET legs can never also fire and double-sell the
    position. Returns True on success; never raises."""
    req = urllib.request.Request(
        "https://api.upstox.com/v3/order/gtt/cancel",
        data=json.dumps({"gtt_order_id": gtt_order_id}).encode(),
        method="DELETE",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=10) as resp:
            resp.read()
        return True
    except Exception:
        return False


_DEAD_ORDER_STATES = ("rejected", "cancelled")


def _order_dict(data) -> dict:
    if isinstance(data, list):
        data = data[-1] if data else None
    return data if isinstance(data, dict) else {}


def _order_state(data) -> str:
    return str(_order_dict(data).get("status") or "").lower()


def _fetch_order_book(access_token: str) -> list | None:
    """Today's Upstox order book, or None if it could not be read."""
    req = urllib.request.Request(
        "https://api.upstox.com/v2/order/retrieve-all",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        opener = _get_order_proxy_opener()
        opener_fn = opener.open if opener else urllib.request.urlopen
        with opener_fn(req, timeout=10) as resp:
            payload = json.loads(resp.read().decode())
        data = payload.get("data")
        return data if isinstance(data, list) else None
    except Exception:
        return None


def _find_live_order(access_token: str, tag: str, side: str) -> tuple[bool, dict | None]:
    """Looks for a not-rejected/cancelled order with this unique tag + side.
    Returns (book_readable, order_or_None). book_readable False means we
    could NOT tell - callers must not resend in that case."""
    book = _fetch_order_book(access_token)
    if book is None:
        return False, None
    live = [
        o for o in book
        if o.get("tag") == tag
        and str(o.get("transaction_type", "")).upper() == side
        and str(o.get("status", "")).lower() not in _DEAD_ORDER_STATES
    ]
    complete = [o for o in live if str(o.get("status", "")).lower() == "complete"]
    return True, (complete[-1] if complete else (live[-1] if live else None))


def _save_live_exit_order_id(trade_id: int, order_id: str | None) -> None:
    if not order_id:
        return
    with get_db() as conn:
        conn.execute("UPDATE paper_trades SET live_exit_order_id = ? WHERE id = ?", (order_id, trade_id))
        conn.commit()


def place_live_order_checked(instrument_key: str, side: str, quantity: int, access_token: str, tag: str) -> dict:
    """place_live_order + the three safety checks a real-money order needs:
      1. A timeout/5xx is reconciled against the order book by unique tag, so a
         timed-out order that actually went through is found, not forgotten
         (entry) or duplicated (exit).
      2. After placement, the order status is polled; an order the broker
         accepted and then rejected/cancelled returns ok=False.
      3. If the book can't be read, returns unverified=True - never guesses.
    Returns {"ok", "order_id", "fill_price", "complete", "pending", "unverified", "error"}."""
    r = place_live_order(instrument_key, side, quantity, access_token, tag=tag)
    order_id = r.get("order_id")
    if not r["ok"]:
        if not r.get("ambiguous"):
            return {"ok": False, "error": r["error"]}
        time.sleep(2)
        readable, found = _find_live_order(access_token, tag, side)
        if not readable:
            return {"ok": False, "unverified": True,
                    "error": f"{r['error']} - UNVERIFIED: could not read Upstox order book; "
                             f"check it manually before retrying"}
        if not found:
            return {"ok": False, "error": f"{r['error']} (order book checked: no order was placed)"}
        order_id = found.get("order_id")
    for _ in range(5):
        st = get_order_status(order_id, access_token)
        d = _order_dict(st)
        state = _order_state(st)
        if state == "complete":
            avg = d.get("average_price")
            return {"ok": True, "order_id": order_id, "complete": True,
                    "fill_price": float(avg) if avg else None}
        if state in _DEAD_ORDER_STATES:
            msg = d.get("status_message") or d.get("status_message_raw") or state
            return {"ok": False, "order_id": order_id, "error": f"Order {order_id} {state} by broker: {msg}"}
        time.sleep(1.2)
    return {"ok": True, "order_id": order_id, "fill_price": None, "pending": True}


def _close_live_position_if_any(trade: dict, access_token: str | None) -> tuple[str | None, str | None, float | None]:
    """Same as _close_live_position_if_any_unlocked, but only one caller at a
    time: the check-order-book-then-place-SELL step must not run twice in
    parallel (background exit check + a manual exit), or both could place a
    SELL before either shows up in the order book."""
    with _live_close_lock:
        return _close_live_position_if_any_unlocked(trade, access_token)


def _close_live_position_if_any_unlocked(trade: dict, access_token: str | None) -> tuple[str | None, str | None, float | None]:
    """Closes this trade's live option position with ONE SELL, safely.
    Returns (order_id, error, fill_price). order_id is returned ONLY when the
    SELL is confirmed complete at Upstox - callers mark the trade CLOSED on a
    non-None order_id, so a pending/rejected SELL must come back as
    (None, reason, None) and the trade stays OPEN.

    Never double-sells: before sending, the order book is checked (by this
    trade's unique SELL tag) for an exit order already working or filled -
    including one from a timed-out earlier attempt or a previous process. If
    the book can't be read, nothing is sent."""
    if trade.get("live_status") != "OPEN":
        return None, None, None
    if not access_token:
        return None, "Live position open but no Upstox access token saved - could not close it", None

    instrument_key = trade.get("live_instrument_key")
    if not instrument_key:
        return None, "No live_instrument_key recorded on this trade - could not close live position", None

    tag = f"rtt-{trade['id']}-S"

    readable, existing = _find_live_order(access_token, tag, "SELL")
    if not readable:
        return None, "Could not read Upstox order book to confirm no exit order is already working - not resending, will retry", None
    if existing:
        oid = existing.get("order_id")
        if str(existing.get("status", "")).lower() == "complete":
            avg = existing.get("average_price")
            return oid, None, (float(avg) if avg else None)
        _save_live_exit_order_id(trade["id"], oid)
        return None, f"Exit order {oid} is still '{existing.get('status')}' at Upstox - not resending", None

    # Pull the resting broker-side SL / GTT first so the two exit paths can
    # never both fill. If the SL had already fired, that IS the exit.
    sl_order_id = trade.get("live_sl_order_id")
    if sl_order_id:
        cancel_order(sl_order_id, access_token)
        sl_st = get_order_status(sl_order_id, access_token)
        if _order_state(sl_st) == "complete":
            avg = _order_dict(sl_st).get("average_price")
            return sl_order_id, None, (float(avg) if avg else None)

    gtt_order_id = trade.get("live_gtt_order_id")
    if gtt_order_id:
        cancel_gtt_order(gtt_order_id, access_token)

    qty = trade.get("live_quantity") or 1
    r = place_live_order_checked(instrument_key, "SELL", qty, access_token, tag)
    _save_live_exit_order_id(trade["id"], r.get("order_id"))
    if r["ok"] and (r.get("complete") or r.get("fill_price")):
        return r["order_id"], None, r.get("fill_price")
    if r["ok"]:
        return None, f"Exit order {r['order_id']} placed but fill not confirmed yet - will re-check", None
    return None, f"Failed to close live position: {r['error']}", None


EXIT_CHECK_INTERVAL_SECONDS = 5
_exit_check_thread_started = False
_exit_check_lock = threading.Lock()
# Serialises the "look for an exit order, otherwise place one" step of closing a
# live position, so the background check and a manual exit can never both SELL.
_live_close_lock = threading.Lock()
# Manual exits get priority over the background check: while one is waiting, no
# new background pass starts. If a pass is still running after
# MANUAL_EXIT_LOCK_WAIT_SECONDS (slow/hung Upstox call), the manual exit goes
# ahead without the lock instead of failing - see paper_trading_manual_exit.
_manual_exit_waiting = 0
_manual_exit_waiting_lock = threading.Lock()
MANUAL_EXIT_LOCK_WAIT_SECONDS = 12
_pass_info = {"started": None, "stage": ""}   # what the running exit check is doing (diagnostics only)


def _is_market_hours_ist() -> bool:
    """NSE trading hours, weekdays only. The exit-check loop and other
    background polling only need to run while the market is actually
    open - outside this window there are no new candles/ticks to react
    to anyway. This is the other half of the Neon fix: the UptimeRobot
    keep-alive now keeps the process running 24/7, so without this gate
    the 5s loop below would hit Postgres all night and all weekend for
    no reason."""
    now_ist = datetime.utcnow() + IST_OFFSET
    if now_ist.weekday() >= 5:  # Saturday=5, Sunday=6
        return False
    market_open = now_ist.replace(hour=9, minute=15, second=0, microsecond=0)
    market_close = now_ist.replace(hour=15, minute=30, second=0, microsecond=0)
    return market_open <= now_ist <= market_close


def _exit_check_loop() -> None:
    """Runs for the life of the process on its own background thread,
    calling run_paper_trade_check() on a short fixed cadence DURING
    MARKET HOURS ONLY - this is what makes every % based exit (the -2%
    stoploss included) a real stop instead of one that only gets
    evaluated once a minute, and only when a browser tab happens to be
    open. The frontend's own 60s poll (in paper_trading.html /
    live_trading.html) still runs too, purely to refresh what's on
    screen - this loop is what keeps the actual checking tight in
    between, tab or no tab, as long as the server process is alive.
    Outside market hours (nights, weekends) it sleeps in long intervals
    instead of hammering the DB every 5s for nothing - this plus the
    connection-pool fix together address the Neon free-tier
    data-transfer cap being hit. Never lets one bad check kill the loop."""
    OFF_HOURS_SLEEP_SECONDS = 300  # check back every 5 min outside market hours
    while True:
        if not _is_market_hours_ist():
            time.sleep(OFF_HOURS_SLEEP_SECONDS)
            continue
        try:
            run_paper_trade_check()
        except Exception as e:
            print(f"[exit-check-loop] error: {e}")
        time.sleep(EXIT_CHECK_INTERVAL_SECONDS)


_gate_thread_started = False


def _gate_loop() -> None:
    """The Live Confirmation Gate's own loop, independent of the exit check so a slow exit pass
    can no longer delay a gate decision. process_live_gate_pending() has exactly ONE caller (this
    loop) - never call it from anywhere else, or one trade could be released twice."""
    while True:
        if not _is_market_hours_ist():
            time.sleep(60)
            continue
        try:
            process_live_gate_pending()
        except Exception as e:
            print(f"[live-gate] loop error: {e}")
        time.sleep(3)


def ensure_gate_loop_started() -> None:
    global _gate_thread_started
    if _gate_thread_started:
        return
    _gate_thread_started = True
    threading.Thread(target=_gate_loop, daemon=True, name="live-gate").start()


def ensure_exit_check_loop_started() -> None:
    """Starts the background exit-check thread once per process. Safe to
    call from anywhere - a no-op if it's already running. Unlike the
    WebSocket starter, this doesn't need a token up front: it's called
    once at import time (see bottom of file) and run_paper_trade_check()
    itself already handles the no-token case cleanly every pass."""
    global _exit_check_thread_started
    if _exit_check_thread_started:
        return
    _exit_check_thread_started = True
    threading.Thread(target=_exit_check_loop, daemon=True).start()


def run_paper_trade_check() -> dict:
    """Thin wrapper around _run_paper_trade_check_impl() that prevents two
    checks from ever running at once. Without this, the background loop
    (every 5s, see _exit_check_loop) and a manual "Check Exits Now" click
    (same function, different thread) could overlap - each doing its own
    round of Upstox REST calls at the same time, competing for the same
    DB rows.

    Waits up to 3s for an in-progress check to finish, rather than
    skipping instantly - a plain non-blocking skip meant a manual click
    landing mid-poll did NOTHING at all (silently), which is exactly
    what made repeated clicking feel broken: a single trade's own poll
    normally finishes well inside 3s, so this makes a manual click
    actually run in the near-totality of cases instead of routinely
    bouncing off an in-flight background poll. Still gives up (rather
    than queuing indefinitely) if something is genuinely stuck."""
    if _manual_exit_waiting > 0:
        return {"checked": 0, "closed": 0, "note": "A manual exit is in progress - this check was skipped."}
    if not _exit_check_lock.acquire(timeout=3):
        return {"checked": 0, "closed": 0, "note": "A check was already running and didn't finish in time - try again."}
    try:
        _pass_info["started"] = time.monotonic()
        _pass_info["stage"] = "starting"
        return _run_paper_trade_check_impl()
    finally:
        _pass_info["started"] = None
        _exit_check_lock.release()


def _run_paper_trade_check_impl() -> dict:
    """Checks every open paper trade against its exit strategy, closing
    any that qualify. Returns a summary dict for the UI. Runs both from
    the frontend's periodic poll AND continuously from the background
    _exit_check_loop thread (see above) - the latter is what keeps this
    from only firing once a minute with a tab open."""
    access_token = get_setting("upstox_access_token")
    if not access_token:
        return {"checked": 0, "closed": 0, "error": "No Upstox access token saved yet."}

    with get_db() as conn:
        open_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE status = 'OPEN' OR live_status = 'OPEN'"
        ).fetchall()

    _pass_info["stage"] = "websocket setup"
    ensure_websocket_started(access_token)
    # Same staleness/reconnect check api_websocket_stats now runs on its
    # own poll - see _ws_check_and_heal's docstring. This function fires
    # from both the frontend's own poll AND the always-on background
    # _exit_check_loop thread, so piggybacking here covers anyone with
    # Paper/Live Trading open too, not just the WS Speed page, and adds a
    # second independent trigger path in case Render is starving THIS
    # background thread specifically rather than the websocket one.
    _ws_check_and_heal()
    active_keys = {
        t["paper_instrument_key"] for t in open_trades if t["paper_instrument_key"]
    } | {
        t["live_instrument_key"] for t in open_trades if t["live_instrument_key"]
    } | {
        # The underlying itself was never subscribed before - every
        # spot-price-driven strategy (RSI Momentum/Simple, Camarilla
        # Ladder, 1st 5-Min FIB, EMA-spot family) only ever saw the
        # underlying's price once every 5 minutes, at the CLOSE of the
        # last completed candle - completely blind to anything that
        # happened and reversed within that candle. Confirmed on a real
        # HINDZINC trade: price wicked up through T2 toward T3 and
        # reversed, all before that candle closed, so the ratchet never
        # advanced past T1 - the touch was real, but nothing was ever
        # watching for it in real time. Subscribing the underlying here
        # too gives get_spot_ws_price() (see below) a live tick to use
        # for tier-crossing/ratchet checks specifically, falling back to
        # the candle close only when a live tick isn't available.
        key for key in (get_instrument_key(t["symbol"]) for t in open_trades) if key
    }
    update_ws_subscriptions(active_keys)

    # Keep each open position's volume reading fresh (non-blocking; same
    # background worker the dashboard uses) - the shadow test below and
    # the Paper/Live pages both read it.
    _kick_volume_refresh(
        {(t["symbol"] or "").strip().upper() for t in open_trades
         if t["direction"] in ("Buy", "Sell") and t["symbol"]},
        access_token,
    )

    checked = 0
    closed = 0
    errors = []
    now = datetime.utcnow().isoformat()

    # End-of-day auto-exit (Settings; off unless a time is set). Evaluated
    # once per pass so every open trade sees the same answer.
    auto_exit_due = is_auto_exit_due()
    auto_exit_label = get_auto_exit_time() or ""
    volume_exit_enabled = get_volume_exit_enabled()

    for trade in open_trades:
        checked += 1
        symbol = trade["symbol"]
        _pass_info["stage"] = f"checking {symbol}"
        try:
            instrument_key = trade["paper_instrument_key"] or get_instrument_key(symbol)
            if not instrument_key:
                with get_db() as conn:
                    conn.execute(
                        "UPDATE paper_trades SET last_error = ?, last_checked_time = ? WHERE id = ?",
                        (f"No instrument_key found for {symbol}", now, trade["id"]),
                    )
                    conn.commit()
                continue

            strategy = trade["strategy"] or "EMA"
            # Candles are only fetched when actually needed: strategies
            # 2-5 (the current ones) decide purely off a % move against
            # entry, using the WebSocket tick price - no candle series
            # required. Only the legacy EMA/TARGETS paths (kept for
            # backward compatibility on trades opened before the strategy
            # picklist changed) need the 5-min candle series for the
            # 5-EMA rule. Skipping the fetch for the common case is what
            # makes it safe to run this check every few seconds instead of
            # once a minute, without hammering Upstox's candle endpoint.
            needs_candles = strategy in ("EMA", "TARGETS", "ATR_TRAIL")
            ws_price = get_ws_price(instrument_key)
            candles = get_5min_candles_with_warmup(instrument_key, access_token) if (needs_candles or ws_price is None) else None
            # last_price used to fall straight to the candle close here
            # whenever the WS tick wasn't available - which, for an
            # option, can be up to 5 minutes stale and materially wrong
            # (options move fast; a few minutes is a lot). Falls to a
            # genuinely LIVE quote fetch instead now, only dropping to
            # the candle close as a true last resort if that live call
            # itself also fails. This directly targets "last checked
            # price should be live" - the candle-close path was the
            # actual reason it sometimes wasn't.
            if ws_price is not None:
                last_price = ws_price
            else:
                last_price = get_ltp(instrument_key, access_token)
                if last_price is None and candles:
                    last_price = candles[-1][3]
            entry_price = trade["entry_price"]

            # SHADOW TEST of a "weak-volume exit" rule - RECORDS ONLY, never
            # exits anything. The first time this trade's volume reads Weak
            # (on a candle that closed after entry), note the option price
            # and time, once. Stats then compares "what if we'd exited right
            # there" against what actually happened, on every tracked trade,
            # with no change to any real exit. Wrapped on its own so it can
            # never interfere with the exit logic below.
            try:
                if (trade["status"] == "OPEN" and trade["shadow_tracked"] == 1
                        and trade["shadow_weak_price"] is None and last_price):
                    if _volume_label_after_entry(symbol, trade["direction"], trade["entry_time"]) == "Weak":
                        with get_db() as _shadow_conn:
                            _shadow_conn.execute(
                                "UPDATE paper_trades SET shadow_weak_price = ?, shadow_weak_time = ? "
                                "WHERE id = ? AND shadow_weak_price IS NULL",
                                (last_price, now, trade["id"]),
                            )
                            _shadow_conn.commit()
            except Exception:
                pass

            # Volume exit rule (Settings; off by default): close the trade the
            # first time its volume reads Weak on a candle that closed after
            # entry. Computed here so the paper and live branches below see
            # the same answer. Wrapped so a bad reading can't break the loop.
            volume_exit_reason = None
            try:
                if volume_exit_enabled:
                    volume_exit_reason = _volume_exit_reason(symbol, trade["direction"], trade["entry_time"])
            except Exception:
                volume_exit_reason = None
            # VOL_FADE_STOP carries its own volume exit (leaves Strong); it travels through the same
            # volume_exit_reason path below, so paper and live close the same way as the Settings volume rule.
            if volume_exit_reason is None and strategy in ("VOL_FADE_STOP", "VOL_FADE"):
                try:
                    volume_exit_reason = _volume_fade_exit_reason(symbol, trade["direction"], trade["entry_time"])
                except Exception:
                    volume_exit_reason = None

            # LV_STOP (Low Volume trades): the stop is a price on the STOCK, the low of the low-volume candle (Buy) / its
            # high (Sell), fixed at entry; it triggers when a 5-min candle CLOSES beyond it. Computed once here so the
            # paper and the live branches below agree.
            lv_stop_reason = None
            if strategy in ("LV_STOP", "IB_STOP") and trade["lv_stop"]:
                try:
                    _ib_trade = strategy == "IB_STOP"
                    lv_stop_reason = _lv_stop_hit_reason(symbol, trade["direction"], float(trade["lv_stop"]),
                                                         trade["lv_candle_time"], access_token,
                                                         datetime.fromisoformat(trade["entry_time"]) + IST_OFFSET,
                                                         what="inside-bar candle" if _ib_trade else "low-volume candle",
                                                         tag="Inside-bar stop" if _ib_trade else "Low Volume stop")
                except Exception:
                    lv_stop_reason = None
            # Optional Low Volume target (a multiple of the stop distance, fixed at entry; Settings). The stop wins a tie.
            lv_target_reason = None
            if strategy in ("LV_STOP", "IB_STOP") and trade["lv_target"] and not lv_stop_reason:
                try:
                    lv_target_reason = _lv_target_hit_reason(symbol, trade["direction"], float(trade["lv_target"]), access_token,
                                                             tag="Inside-bar target" if strategy == "IB_STOP" else "Low Volume target")
                except Exception:
                    lv_target_reason = None

            # EMA_SPOT_TRAIL is the one strategy that needs a candle
            # series from the UNDERLYING stock, not the option premium -
            # the whole point of it is trailing the same clean 5-EMA
            # pattern a trader would watch on the spot chart, since
            # option premiums are far noisier than the stock itself.
            # Fetched lazily, only for trades actually running this
            # strategy - it's a second Upstox call on top of the option's
            # own, so no reason to pay for it otherwise.
            spot_candles = None
            if strategy in ("EMA_SPOT_TRAIL", "EMA_SPOT_PURE", "JOAT_HYBRID", "JOAT_TEST_B", "JOAT_TEST_C", "RSI_MOMENTUM", "CAMARILLA_LADDER", "RSI_SIMPLE", "FIRST5MIN_FIB", "SUPERTREND"):
                spot_key = get_instrument_key(symbol)
                if spot_key:
                    spot_candles = get_5min_candles_with_warmup(spot_key, access_token, min_candles=(75 if strategy == "SUPERTREND" else 30))
            # Current spot price - only the JOAT-inspired strategies need
            # this as a standalone value (for their spot-%-change and ATR
            # peak-tracking math); #7/#8 only ever needed the candle
            # series itself (check_exit reads closes directly), so this
            # didn't exist as a variable until now.
            spot_last_price = spot_candles[-1][3] if spot_candles else None

            # Live-tick-aware spot price, for Camarilla Ladder/1st 5-Min
            # FIB's tier-crossing and reversal checks specifically - NOT
            # used for RSI (RSI stays candle-close-only, matching standard
            # methodology and avoiding wick-driven noise in that
            # calculation). Falls back to the candle close above when a
            # live tick isn't available or has gone stale (same
            # ws_price-or-candle-fallback pattern the option's own price
            # already uses) - never blocks on this, just uses whatever's
            # freshest. This is what actually catches a genuine intrabar
            # touch of a target that reverses before that candle closes.
            spot_live_price = spot_last_price
            if strategy in ("CAMARILLA_LADDER", "FIRST5MIN_FIB") and spot_key:
                spot_tick = get_ws_price(spot_key)
                if spot_tick is not None:
                    spot_live_price = spot_tick

            # RSI Momentum Exit's trigger, computed ONCE here (rather than
            # separately in the paper branch below and the live section
            # further down) specifically so it stays correct even when
            # paper has already closed but live is still open (they can
            # diverge - see the note on live_instrument_key below) - this
            # runs unconditionally off trade["strategy"], not paper's own
            # OPEN/CLOSED status, so live can always find it.
            rsi_momentum_triggered = False
            rsi_momentum_info: dict = {}
            if strategy == "RSI_MOMENTUM" and spot_candles:
                rsi_confirm_candles = get_rsi_confirm_candles()
                rsi_midday_active = _is_midday_session(get_rsi_midday_start(), get_rsi_midday_end())
                if rsi_midday_active:
                    rsi_confirm_candles = get_rsi_midday_confirm_candles()
                rsi_call_threshold = get_rsi_call_threshold()
                rsi_put_warning_threshold = get_rsi_put_warning_threshold()
                rsi_deep_itm = _is_deep_itm_option(trade["direction"], trade["paper_strike"], spot_last_price, get_rsi_deep_itm_moneyness_pct())
                if rsi_deep_itm:
                    rsi_call_threshold = get_rsi_deep_itm_call_threshold()
                    rsi_put_warning_threshold = get_rsi_deep_itm_put_warning_threshold()
                rsi_momentum_triggered, rsi_momentum_info = check_rsi_momentum_exit(
                    trade["direction"], spot_candles,
                    rsi_period=get_rsi_period(), ema_period=get_rsi_ema_period(),
                    call_threshold=rsi_call_threshold, put_warning_threshold=rsi_put_warning_threshold,
                    confirm_candles=rsi_confirm_candles,
                )

            # Camarilla Ladder's pre-T1 trigger, computed ONCE here for the
            # same shared-between-paper-and-live reason as above. Originally
            # reused RSI Momentum's own EMA-gated check, but a live example
            # (FEDERALBNK, entry 9:25, RSI already <70 by the 9:35 candle,
            # EMA9 didn't turn down until 9:55 - 6 candles later) showed
            # requiring EMA confirmation here made this exit fire too late.
            # Switched to RSI Simple Exit's bare rule instead - no EMA leg,
            # no Deep-ITM widening (matching check_rsi_simple_exit's own
            # design choice, made for the same reason: fewer conditions
            # layered on performed better in live use). Still shares #10's
            # core period/threshold/confirm-candles settings, just not its
            # EMA period or Deep-ITM settings.
            camarilla_rsi_triggered = False
            camarilla_rsi_info: dict = {}
            if strategy == "CAMARILLA_LADDER" and spot_candles:
                cam_confirm_candles = get_rsi_confirm_candles()
                cam_midday_active = _is_midday_session(get_rsi_midday_start(), get_rsi_midday_end())
                if cam_midday_active:
                    cam_confirm_candles = get_rsi_midday_confirm_candles()
                camarilla_rsi_triggered, camarilla_rsi_info = check_rsi_simple_exit(
                    trade["direction"], spot_candles,
                    rsi_period=get_rsi_period(),
                    call_threshold=get_rsi_call_threshold(),
                    put_warning_threshold=get_rsi_put_warning_threshold(),
                    confirm_candles=cam_confirm_candles,
                )

            # Camarilla Ladder's own tier-ratchet, computed ONCE here for
            # the same reason as the RSI trigger above - shared between
            # paper and live so they never disagree on which tier has
            # been reached. Only actually does anything once the trade
            # has valid ladder levels (entry-time fetch of previous-day
            # data can fail - see open_trade_for_symbol) and a current
            # spot price to compare against them.
            camarilla_new_stage = None
            live_camarilla_new_stage = None
            camarilla_tiers = None
            if strategy == "CAMARILLA_LADDER" and trade["camarilla_t1"] is not None and spot_live_price is not None:
                camarilla_tiers = [trade["camarilla_t1"], trade["camarilla_t2"], trade["camarilla_t3"], trade["camarilla_t4"]]
                camarilla_current_stage = trade["camarilla_ratchet_stage"] or 0
                camarilla_new_stage = camarilla_ratchet_stage_reached(
                    trade["direction"], spot_live_price, camarilla_tiers, camarilla_current_stage
                )
                # Live's own independent pass, against live's OWN
                # live_camarilla_ratchet_stage column - NOT a reuse of
                # camarilla_new_stage above. That was a real bug: a trade
                # where paper had already closed or ratcheted further
                # than live would silently stop live's own ratchet/SL-
                # modify decisions from progressing correctly, since they
                # were riding paper's stage instead of live's own. Same
                # root cause and same fix pattern as 1st 5-Min FIB's
                # paper/live decoupling.
                live_camarilla_current_stage = trade["live_camarilla_ratchet_stage"] or 0
                live_camarilla_new_stage = camarilla_ratchet_stage_reached(
                    trade["direction"], spot_live_price, camarilla_tiers, live_camarilla_current_stage
                )

            # SuperTrend Exit's trigger (#14), computed once here so paper and
            # live read the same answer (live can outlive paper).
            supertrend_triggered = False
            supertrend_info: dict = {}
            if strategy == "SUPERTREND" and spot_candles:
                supertrend_triggered, supertrend_info = check_supertrend_exit(
                    trade["direction"], spot_candles,
                    length=get_supertrend_length(), factor=get_supertrend_factor(),
                )

            # RSI Simple Exit's trigger (#12), computed once here for the
            # same reason as RSI Momentum's above. Deliberately does NOT
            # include the EMA/structure check, Deep-ITM widening, or
            # mid-day tightening - added after live use of #10/#11 found
            # the plain rule outperforming the versions with more
            # conditions layered on. Shares #10's own RSI period/
            # threshold/confirm-candles settings, just without the extra
            # machinery on top of them.
            rsi_simple_triggered = False
            rsi_simple_info: dict = {}
            if strategy == "RSI_SIMPLE" and spot_candles:
                rsi_simple_triggered, rsi_simple_info = check_rsi_simple_exit(
                    trade["direction"], spot_candles,
                    rsi_period=get_rsi_period(),
                    call_threshold=get_rsi_call_threshold(),
                    put_warning_threshold=get_rsi_put_warning_threshold(),
                    confirm_candles=get_rsi_confirm_candles(),
                )

            # 1st 5 Min FIB levels strategy's trigger (#13) - separate from
            # both #11 and #12, though its pre-T1 phase reuses the exact
            # same RSI-only rule as #12 (see check_rsi_simple_exit). Once
            # T1 has been reached this pass or on a previous one, RSI is
            # no longer consulted for THAT side - fib_reversed_or_t2 /
            # live_fib_reversed_or_t2 are what matter from that point.
            #
            # RSI is computed unconditionally (whenever spot_candles exist
            # at all), NOT gated on paper's own stage - each side (paper,
            # live) independently decides below whether to actually USE
            # it, based on ITS OWN stage. Originally this was gated on
            # paper's stage only, which meant a trade where paper had
            # already reached T1 (or closed) while live was still pre-T1
            # would stop computing RSI entirely - live's own pre-T1
            # protection would silently go dark. Same root cause as the
            # stage-transition fix below: paper and live must never be
            # able to affect each other's exit decision.
            fib_rsi_triggered = False
            fib_rsi_info: dict = {}
            fib_stage_now = None
            fib_reversed_or_t2 = None
            live_fib_stage_now = None
            live_fib_reversed_or_t2 = None
            fib_close_info: dict = {}
            live_fib_close_info: dict = {}
            if strategy == "FIRST5MIN_FIB" and spot_candles:
                fib_rsi_triggered, fib_rsi_info = check_rsi_simple_exit(
                    trade["direction"], spot_candles,
                    rsi_period=get_rsi_period(),
                    call_threshold=get_rsi_call_threshold(),
                    put_warning_threshold=get_rsi_put_warning_threshold(),
                    confirm_candles=get_rsi_confirm_candles(),
                )
            if strategy == "FIRST5MIN_FIB" and trade["fib_t1"] is not None and spot_live_price is not None:
                fib_tiers = [trade["fib_t1"], trade["fib_t2"], trade["fib_t3"], trade["fib_t4"],
                             trade["fib_t5"], trade["fib_t6"], trade["fib_t7"], trade["fib_t8"]]
                fib_current_stage = trade["fib_stage"] or 0
                fib_stage_now, fib_reversed_or_t2 = fib_stage_transition(
                    trade["direction"], fib_current_stage, fib_tiers, spot_live_price
                )
                # Live's own independent pass - same spot price/targets,
                # but gated on live's OWN stage, never paper's. Computed
                # even if paper has already closed (live_status can still
                # be OPEN on a trade whose paper side is CLOSED).
                live_fib_current_stage = trade["live_fib_stage"] or 0
                live_fib_stage_now, live_fib_reversed_or_t2 = fib_stage_transition(
                    trade["direction"], live_fib_current_stage, fib_tiers, spot_live_price
                )
                # Candle-close confirmation (default). fib_stage_transition
                # above is the plain touch rule; here a "reversed" is
                # replaced by the real test - has a complete 5-min candle
                # CLOSED at/through the floor since the floor was reached?
                # Touches of T(N+1) and the final target still act at once;
                # only the reversal waits for the candle. Paper and live are
                # judged separately, each against its own stage/floor.
                if get_fib_reversal_mode() == "candle_close" and spot_key:
                    if (fib_current_stage >= 1 and fib_stage_now == fib_current_stage
                            and fib_reversed_or_t2 in (None, "reversed") and trade["status"] == "OPEN"):
                        _ok, fib_close_info = fib_floor_closed_through(
                            trade["id"], "paper", trade["direction"], fib_tiers[fib_current_stage - 1],
                            fib_current_stage, trade["fib_stage_at"], spot_key, access_token)
                        fib_reversed_or_t2 = "reversed" if _ok else None
                    if (live_fib_current_stage >= 1 and live_fib_stage_now == live_fib_current_stage
                            and live_fib_reversed_or_t2 in (None, "reversed") and trade["live_status"] == "OPEN"):
                        _lok, live_fib_close_info = fib_floor_closed_through(
                            trade["id"], "live", trade["direction"], fib_tiers[live_fib_current_stage - 1],
                            live_fib_current_stage, trade["live_fib_stage_at"], spot_key, access_token)
                        live_fib_reversed_or_t2 = "reversed" if _lok else None
            elif strategy == "FIRST5MIN_FIB" and trade["fib_t1"] is None and access_token:
                # First candle wasn't available yet at entry (rare - only
                # happens if a trade opened before ~09:20 IST) - retry
                # fetching it here so this doesn't stay stuck pre-T1
                # forever with no targets to check against. RSI is
                # already computed above unconditionally, so nothing
                # further needed here for the exit-check itself once
                # fib_t1 is still None this pass.
                fib_retry_key = get_instrument_key(trade["symbol"])
                if fib_retry_key:
                    fib_retry_candle = fetch_first_5min_candle(fib_retry_key, access_token)
                    if fib_retry_candle:
                        new_t1, new_t2, new_t3, new_t4, new_t5, new_t6, new_t7, new_t8 = compute_first_5min_fib_targets(trade["direction"], fib_retry_candle[0], fib_retry_candle[1])
                        with get_db() as conn:
                            conn.execute(
                                "UPDATE paper_trades SET fib_t1 = ?, fib_t2 = ?, fib_t3 = ?, fib_t4 = ?, "
                                "fib_t5 = ?, fib_t6 = ?, fib_t7 = ?, fib_t8 = ? WHERE id = ?",
                                (new_t1, new_t2, new_t3, new_t4, new_t5, new_t6, new_t7, new_t8, trade["id"]),
                            )
                            conn.commit()



            # Paper and live each resolve their own ATM contract at entry
            # time (both from the same alert price, moments apart) - in
            # practice that's almost always the same strike, but if it
            # ever isn't, live's own price checks must use live's own
            # contract, not paper's. Only does the extra work when they
            # actually differ - the common case reuses last_price with no
            # extra call. Live no longer needs a candle series at all
            # (its downside is now a broker-side SL order, not a
            # software 5-EMA check - see run_paper_trade_check's live
            # section below), so this is just a price lookup.
            live_instrument_key = trade["live_instrument_key"]
            if live_instrument_key and live_instrument_key != instrument_key:
                live_ws_price = get_ws_price(live_instrument_key)
                if live_ws_price is not None:
                    live_last_price = live_ws_price
                else:
                    # Same fix as last_price above: a genuinely live
                    # quote instead of falling straight to a candle close
                    # that can be minutes stale - matters even more here
                    # since this is real money, not paper.
                    live_last_price = get_ltp(live_instrument_key, access_token)
                    if live_last_price is None:
                        live_candles_fallback = fetch_5min_candles(live_instrument_key, access_token)
                        live_last_price = live_candles_fallback[-1][3] if live_candles_fallback else None
            else:
                live_last_price = last_price

            exited = False
            exit_price = None
            exit_reason = None
            partial = None  # set if a half-booking target books this pass, without fully closing
            trail_update = None  # set if the trailing stop advances this pass, without closing
            lab_live_reason = None  # a Lab rule's exit verdict this pass; the live leg follows it

            pct_change = None
            if last_price is not None and entry_price:
                pct_change = (last_price - entry_price) / entry_price * 100

            # Running Max Adverse Excursion (MAE) - the worst % this trade
            # has been down since entry, tracked regardless of which
            # strategy/branch runs below. This is what powers the R:R
            # (risk:reward) figure shown next to P&L% - most strategies
            # here don't use one single fixed stop-loss, so the realized
            # MAE is used as the stand-in for "risk" (a standard practice
            # for post-hoc R-multiples). Persisted near the end of this
            # loop iteration, deliberately as its own small update rather
            # than threaded into every branch below, so it can never
            # change what any exit/trail/partial decision actually does.
            new_mae_pct = trade["mae_pct"]
            if pct_change is not None:
                new_mae_pct = pct_change if new_mae_pct is None else min(new_mae_pct, pct_change)

            if trade["status"] != "OPEN":
                pass  # paper side already closed - only live-side logic below applies

            elif auto_exit_due and last_price is not None:
                # End-of-day auto-exit: takes precedence over every
                # strategy's own rule. Needs a price to book against - if
                # none is available this pass, falls through to the normal
                # branches below and simply tries again on the next pass.
                exited, exit_price = True, last_price
                exit_reason = f"End-of-day auto-exit ({auto_exit_label})"

            elif volume_exit_reason and last_price is not None:
                # Volume exit rule: layered ON TOP of the strategy's own
                # exits (whichever fires first), so any stop the strategy
                # has still applies. Same price-needed fallthrough as above.
                exited, exit_price = True, last_price
                exit_reason = volume_exit_reason

            elif strategy == "EMA":
                # #1: 5-EMA only, let it run - kept only for backward
                # compatibility with any trade that opened under this
                # strategy before it was retired from the picklist (5-EMA
                # alone let losses run too deep - see strategies below).
                exited, exit_price = check_exit("Buy", candles or [])
                if exited:
                    exit_reason = "5-EMA exit rule"

            elif strategy == "HALF_HALF_HARD4" and pct_change is not None:
                # #2: hard -2% stop-loss protects until +2% (immediate,
                # not pattern-based - the 5-EMA rule let losses run too
                # deep waiting for a reversal to confirm). At +2%, book
                # half the qty (Target-1). The remaining half is protected
                # at breakeven until +4%, where it exits in full
                # (Target-2) - a hard target, no trailing beyond it.
                if trade["target1_hit_time"] is None:
                    if pct_change >= 2.0:
                        original_qty = trade["original_quantity"] or trade["quantity"] or 1
                        half_qty = max(1, original_qty // 2)
                        remaining_qty = max(0, original_qty - half_qty)
                        partial = {
                            "exit_price": last_price,
                            "qty": half_qty,
                            "pnl": round((last_price - entry_price) * half_qty, 2),
                            "remaining_qty": remaining_qty,
                        }
                    elif pct_change <= -2.0:
                        exited, exit_price = True, last_price
                        exit_reason = "Stop-loss (-2%)"
                else:
                    if pct_change >= 4.0:
                        exited, exit_price = True, last_price
                        exit_reason = "Target-2 (4%) - full exit"
                    elif last_price <= entry_price:
                        exited, exit_price = True, last_price
                        exit_reason = "Breakeven stop after Target-1"

            elif strategy == "TRAIL_FROM_2" and pct_change is not None:
                # #3: hard -2% stop-loss protects until +2% (immediate,
                # not pattern-based). No half-booking - the FULL quantity
                # starts trailing from +2%, ratcheting up in 0.2% steps as
                # price climbs, always sitting one step behind the peak.
                if trade["trail_high_pct"] is None:
                    if pct_change >= 2.0:
                        trail_update = {"trail_high_pct": round(int(pct_change / 0.2) * 0.2, 2)}
                    elif pct_change <= -2.0:
                        exited, exit_price = True, last_price
                        exit_reason = "Stop-loss (-2%)"
                else:
                    trail_high = trade["trail_high_pct"]
                    current_milestone = round(int(pct_change / 0.2) * 0.2, 2)
                    if current_milestone > trail_high:
                        trail_update = {"trail_high_pct": current_milestone}
                    else:
                        stop_pct = round(trail_high - 0.2, 2)
                        if pct_change <= stop_pct:
                            exited, exit_price = True, last_price
                            exit_reason = f"Trailing stop ({stop_pct:g}%)"

            elif strategy == "FULL_AT_2" and pct_change is not None:
                # #4: hard -2% stop-loss protects until +2%, then the FULL
                # quantity exits at +2% - a single fixed target, no
                # trailing, symmetric 1:1 risk-reward.
                if pct_change >= 2.0:
                    exited, exit_price = True, last_price
                    exit_reason = "Target (2%) - full exit"
                elif pct_change <= -2.0:
                    exited, exit_price = True, last_price
                    exit_reason = "Stop-loss (-2%)"

            elif strategy == "FULL_AT_4" and pct_change is not None:
                # #5: hard -2% stop-loss protects until +4%, then the FULL
                # quantity exits at +4% - a single fixed target, no
                # trailing, 1:2 risk-reward.
                if pct_change >= 4.0:
                    exited, exit_price = True, last_price
                    exit_reason = "Target (4%) - full exit"
                elif pct_change <= -2.0:
                    exited, exit_price = True, last_price
                    exit_reason = "Stop-loss (-2%)"

            elif strategy == "ATR_TRAIL" and pct_change is not None:
                # #6 (hybrid): ATR (Chandelier-style) protects the
                # downside only until +2% profit - stop distance scales
                # with how much the premium is actually moving, so it
                # sits wider in choppy/volatile stretches and tighter once
                # things calm down, instead of a fixed %. A -2% floor
                # covers the trade until there's enough candle history for
                # the first ATR reading. Once +2% is reached, ATR hands
                # off entirely to a plain 0.5%-step trailing stop on the %
                # gain (same mechanism as strategy #3, wider steps) - this
                # is what actually locks in profit mechanically, rather
                # than risk ATR suddenly going quiet on a winning trade
                # and loosening the stop right when it should be tightest.
                if trade["trail_high_pct"] is None:
                    if pct_change >= 2.0:
                        trail_update = {"trail_high_pct": _floor_to_step(pct_change, 0.5)}
                    else:
                        atr_period = get_atr_period()
                        atr_multiplier = get_atr_multiplier()
                        atr_series = calculate_atr(candles or [], atr_period)
                        current_atr = atr_series[-1] if atr_series else None
                        if current_atr is None:
                            if pct_change <= -2.0:
                                exited, exit_price = True, last_price
                                exit_reason = "Stop-loss (-2%, ATR not ready yet)"
                        else:
                            peak_price = trade["atr_trail_peak_price"]
                            peak_price = max(peak_price, last_price) if peak_price is not None else max(entry_price, last_price)
                            stop_price = peak_price - (current_atr * atr_multiplier)
                            # Never let the ATR stop sit LOOSER than the
                            # -2% floor - thin/illiquid option premiums
                            # can produce 5-min candles with huge true
                            # range relative to price (bid-ask noise, not
                            # real movement), which can otherwise make the
                            # ATR stop far wider than intended. ATR can
                            # only tighten the stop below -2%, never widen
                            # it past that.
                            stop_price = max(stop_price, entry_price * 0.98)
                            if last_price <= stop_price:
                                exited, exit_price = True, last_price
                                exit_reason = f"ATR stop ({atr_period}p x{atr_multiplier:g}, stop {stop_price:.2f})"
                            else:
                                trail_update = {"atr_trail_peak_price": peak_price}
                else:
                    trail_high = trade["trail_high_pct"]
                    current_milestone = _floor_to_step(pct_change, 0.5)
                    if current_milestone > trail_high:
                        trail_update = {"trail_high_pct": current_milestone}
                    else:
                        stop_pct = round(trail_high - 0.5, 2)
                        if pct_change <= stop_pct:
                            exited, exit_price = True, last_price
                            exit_reason = f"Trailing stop ({stop_pct:g}%) after ATR phase"

            elif strategy in ("LV_STOP", "IB_STOP"):
                # Low Volume / inside-bar trade: the only price stop is the low-volume candle's low (Buy) / high (Sell) on the STOCK,
                # hit when a 5-min candle closes beyond it.
                # Other exits: the Settings volume exit if it is on, the end-of-day exit, or you closing it by hand.
                if lv_stop_reason:
                    exited, exit_price = True, last_price
                    exit_reason = lv_stop_reason
                elif lv_target_reason:
                    exited, exit_price = True, last_price
                    exit_reason = lv_target_reason

            elif strategy == "VOL_FADE":
                # #16: no stop-loss and no price rule - the only exits are the volume rule (volume_exit_reason, handled
                # above) and the end-of-day auto-exit. Explicit so it never falls into the 5-EMA fallback at the end.
                pass

            elif strategy == "VOL_FADE_STOP" and pct_change is not None:
                # #15: hard -2% stop-loss throughout; the other exit is the volume rule (volume_exit_reason, above).
                if pct_change <= -2.0:
                    exited, exit_price = True, last_price
                    exit_reason = "Stop-loss (-2%)"

            elif strategy == "EMA_SPOT_TRAIL" and pct_change is not None:
                # #7: a hard -2% stop-loss protects the trade throughout.
                # On top of that, the full quantity exits the moment the
                # UNDERLYING stock (not the option premium) confirms a
                # reversal against the position - 2 consecutive candles
                # closing beyond its own 5-EMA:
                #   Buy:  2 red candles closing below EMA(5) of the LOWS
                #   Sell: 2 green candles closing above EMA(5) of the HIGHS
                # This trails the same clean pattern a trader would watch
                # on the spot chart, rather than the option premium's own
                # noisier candles.
                if pct_change <= -2.0:
                    exited, exit_price = True, last_price
                    exit_reason = "Stop-loss (-2%)"
                else:
                    spot_exited, _ = check_exit(trade["direction"], spot_candles or [])
                    if spot_exited:
                        exited, exit_price = True, last_price
                        exit_reason = "5-EMA (spot) reversal"

            elif strategy == "EMA_SPOT_PURE" and last_price is not None:
                # #8: pure 5-EMA (spot) trail - NO -2% floor, no fixed
                # target. The full quantity only exits when the
                # UNDERLYING stock confirms a reversal against the
                # position (same rule as #7, just without a stop
                # underneath it):
                #   Buy:  2 red candles closing below EMA(5) of the LOWS
                #   Sell: 2 green candles closing above EMA(5) of the HIGHS
                # Deliberately unprotected on the downside - the whole
                # point is to never cut a trade off before the EMA itself
                # ever gets a chance to trail it. A losing trade can run
                # further than any other strategy here before this fires.
                spot_exited, _ = check_exit(trade["direction"], spot_candles or [])
                if spot_exited:
                    exited, exit_price = True, last_price
                    exit_reason = "5-EMA (spot) reversal"

            elif strategy == "JOAT_HYBRID" and last_price is not None:
                # #9 (JOAT-inspired Adaptive Hybrid Runner): every trigger
                # here runs off the UNDERLYING's own price move, not the
                # option premium - option premium is noisy (theta, IV,
                # spread) where the actual trend/reversal signal lives in
                # the stock itself. Thresholds are spot-scaled
                # (SPOT_FLOOR_PCT/SPOT_BOOK_PCT), not the old -2%/+2%/+4%
                # option-premium numbers - a 2% move in the underlying is
                # a much bigger deal than a 2% move in a leveraged option.
                #
                # Stage 1 (pre-book): a spot ATR (Chandelier-style)
                # structural stop protects the trade, floored at
                # SPOT_FLOOR_PCT before there's enough candle history for
                # the first ATR reading. At SPOT_BOOK_PCT, book half the
                # qty (Target-1).
                # Stage 2 (post-book): the remaining half is protected at
                # spot breakeven, then trailed via the underlying's own
                # 5-EMA reversal pattern (same rule as #7/#8) rather than
                # a further ATR/percentage trail - this is the "let the
                # runner run using structure, not a fixed number" piece.
                spot_pct = get_spot_pct_change(trade["direction"], trade["spot_entry_price"], spot_last_price)
                if spot_pct is not None:
                    if trade["target1_hit_time"] is None:
                        if spot_pct >= SPOT_BOOK_PCT:
                            original_qty = trade["original_quantity"] or trade["quantity"] or 1
                            half_qty = max(1, original_qty // 2)
                            remaining_qty = max(0, original_qty - half_qty)
                            partial = {
                                "exit_price": last_price,
                                "qty": half_qty,
                                "pnl": round((last_price - entry_price) * half_qty, 2),
                                "remaining_qty": remaining_qty,
                            }
                        else:
                            atr_series = calculate_atr(spot_candles or [], get_atr_period())
                            current_atr = atr_series[-1] if atr_series else None
                            if current_atr is None:
                                if spot_pct <= SPOT_FLOOR_PCT:
                                    exited, exit_price = True, last_price
                                    exit_reason = f"Stop-loss ({SPOT_FLOOR_PCT:g}% spot, ATR not ready yet)"
                            else:
                                atr_mult = get_atr_multiplier()
                                prev_peak = trade["spot_atr_trail_peak_price"]
                                if trade["direction"] == "Buy":
                                    peak = max(prev_peak, spot_last_price) if prev_peak is not None else max(trade["spot_entry_price"], spot_last_price)
                                    spot_stop = peak - (current_atr * atr_mult)
                                    spot_hit_stop = spot_last_price <= spot_stop
                                else:
                                    peak = min(prev_peak, spot_last_price) if prev_peak is not None else min(trade["spot_entry_price"], spot_last_price)
                                    spot_stop = peak + (current_atr * atr_mult)
                                    spot_hit_stop = spot_last_price >= spot_stop
                                if spot_hit_stop:
                                    exited, exit_price = True, last_price
                                    exit_reason = f"ATR structural stop (spot, {get_atr_period()}p x{atr_mult:g})"
                                else:
                                    trail_update = {"spot_atr_trail_peak_price": peak}
                    else:
                        if spot_pct <= 0:
                            exited, exit_price = True, last_price
                            exit_reason = "Breakeven protection (spot) after Target-1"
                        else:
                            spot_exited, _ = check_exit(trade["direction"], spot_candles or [])
                            if spot_exited:
                                exited, exit_price = True, last_price
                                exit_reason = "5-EMA (spot) reversal after Target-1"

            elif strategy in ("JOAT_TEST_B", "JOAT_TEST_C") and last_price is not None:
                # Test-B / Test-C: simpler 2-stage spot-based comparison
                # variants (no half-booking) - both use a spot ATR
                # structural stop until SPOT_BOOK_PCT, then hand off
                # entirely to the underlying's 5-EMA reversal trail. The
                # ONLY difference between B and C is which ATR
                # period/multiplier they read (shared global settings for
                # B, a separate dedicated pair for C) - kept as two
                # distinctly-named strategies specifically so their
                # results never get mixed together in the Stats
                # breakdown, even if the shared ATR settings get changed
                # later for some other test.
                spot_pct = get_spot_pct_change(trade["direction"], trade["spot_entry_price"], spot_last_price)
                if spot_pct is not None:
                    if trade["trail_high_pct"] is None:
                        if spot_pct >= SPOT_BOOK_PCT:
                            trail_update = {"trail_high_pct": 1.0}  # sentinel: phase switch to spot-EMA trail
                        else:
                            atr_period = get_atr_period_c() if strategy == "JOAT_TEST_C" else get_atr_period()
                            atr_mult = get_atr_multiplier_c() if strategy == "JOAT_TEST_C" else get_atr_multiplier()
                            atr_series = calculate_atr(spot_candles or [], atr_period)
                            current_atr = atr_series[-1] if atr_series else None
                            if current_atr is None:
                                if spot_pct <= SPOT_FLOOR_PCT:
                                    exited, exit_price = True, last_price
                                    exit_reason = f"Stop-loss ({SPOT_FLOOR_PCT:g}% spot, ATR not ready yet)"
                            else:
                                prev_peak = trade["spot_atr_trail_peak_price"]
                                if trade["direction"] == "Buy":
                                    peak = max(prev_peak, spot_last_price) if prev_peak is not None else max(trade["spot_entry_price"], spot_last_price)
                                    spot_stop = peak - (current_atr * atr_mult)
                                    spot_hit_stop = spot_last_price <= spot_stop
                                else:
                                    peak = min(prev_peak, spot_last_price) if prev_peak is not None else min(trade["spot_entry_price"], spot_last_price)
                                    spot_stop = peak + (current_atr * atr_mult)
                                    spot_hit_stop = spot_last_price >= spot_stop
                                if spot_hit_stop:
                                    exited, exit_price = True, last_price
                                    exit_reason = f"ATR structural stop (spot, {atr_period}p x{atr_mult:g})"
                                else:
                                    trail_update = {"spot_atr_trail_peak_price": peak}
                    else:
                        spot_exited, _ = check_exit(trade["direction"], spot_candles or [])
                        if spot_exited:
                            exited, exit_price = True, last_price
                            exit_reason = "5-EMA (spot) reversal after ATR phase"

            elif strategy == "RSI_MOMENTUM" and last_price is not None:
                # #10 (RSI Momentum Exit - Rajaram's method): runs off the
                # UNDERLYING's RSI and EMA-of-Close, not the option
                # premium (same reasoning as the JOAT family above - the
                # doc's own worked examples analyze how ITC/Bharti
                # Airtel/Adani Ports/Reliance themselves moved). No fixed
                # stop-loss floor - purely momentum/structure driven, per
                # the original method ("very simple and very effective").
                # Trigger itself is computed once, above, shared with
                # live's own exit check further below (see
                # rsi_momentum_triggered) so both sides agree exactly.
                if rsi_momentum_triggered:
                    exited, exit_price = True, last_price
                    rsi_disp = f"{rsi_momentum_info['rsi']:.1f}" if rsi_momentum_info.get("rsi") is not None else "?"
                    exit_reason = (
                        f"RSI momentum exit (RSI {rsi_disp} on last closed 5m candle, close "
                        f"{'<' if trade['direction'] == 'Buy' else '>'} EMA{get_rsi_ema_period()})"
                    )

            elif strategy == "CAMARILLA_LADDER" and last_price is not None:
                # Hybrid (see strategy description in EXIT_STRATEGY_INFO):
                # before spot ever reaches T1, pre-T1 protection is RSI
                # Simple Exit's bare rule (see camarilla_rsi_triggered
                # above - no EMA leg, switched from RSI Momentum's EMA-
                # gated check after live use showed EMA confirmation firing
                # too late). The moment spot first reaches T1, that RSI
                # check stops being consulted and a ratcheting stop in
                # OPTION PREMIUM terms takes over. Camarilla's own T1-T4
                # levels are in SPOT price terms and don't translate
                # cleanly into option premium (depends on delta/theta/IV,
                # not a fixed ratio) - so rather than projecting a spot
                # price into premium space, this locks in whatever the
                # OPTION was actually trading at the moment each tier was
                # crossed, and uses THAT captured value as the next stop.
                camarilla_current_stage = trade["camarilla_ratchet_stage"] or 0
                if camarilla_current_stage == 0:
                    if camarilla_new_stage and camarilla_new_stage >= 1:
                        trail_update = {"camarilla": {
                            "stage": camarilla_new_stage, "stop_premium": entry_price,
                            "captured": [last_price] * camarilla_new_stage,
                        }}
                    elif camarilla_rsi_triggered:
                        exited, exit_price = True, last_price
                        rsi_disp = f"{camarilla_rsi_info['rsi']:.1f}" if camarilla_rsi_info.get("rsi") is not None else "?"
                        exit_reason = f"Camarilla Ladder: RSI simple exit before T1 (RSI {rsi_disp} on last closed 5m candle)"
                else:
                    # Ratchet already active - RSI is no longer consulted,
                    # the ladder stop is the only exit condition from here.
                    try:
                        captured = json.loads(trade["camarilla_captured_json"] or "[]")
                    except Exception:
                        captured = []
                    if camarilla_new_stage and camarilla_new_stage > camarilla_current_stage:
                        new_stop = captured[camarilla_current_stage - 1] if captured else entry_price
                        while len(captured) < camarilla_new_stage:
                            captured.append(last_price)
                        trail_update = {"camarilla": {
                            "stage": camarilla_new_stage, "stop_premium": new_stop, "captured": captured,
                        }}
                    else:
                        stop_premium = trade["camarilla_stop_premium"]
                        if stop_premium is not None:
                            hit = (last_price <= stop_premium) if trade["direction"] == "Buy" else (last_price >= stop_premium)
                            if hit:
                                exited, exit_price = True, last_price
                                exit_reason = f"Camarilla Ladder stop hit (T{camarilla_current_stage} ratchet, stop {stop_premium:.2f})"

            elif strategy == "SUPERTREND" and last_price is not None:
                # #14 (SuperTrend Exit): spot 5-min SuperTrend flips against
                # the trade on a CLOSED candle. No paper stop-loss, same as
                # the RSI strategies.
                if supertrend_triggered:
                    exited, exit_price = True, last_price
                    st_line = supertrend_info.get("line")
                    st_disp = f"{st_line:.2f}" if st_line is not None else "?"
                    exit_reason = (
                        f"SuperTrend exit ({get_supertrend_length()}/{get_supertrend_factor():g}) - "
                        f"turned {'bearish' if trade['direction'] == 'Buy' else 'bullish'} (line {st_disp}) on last closed 5m candle"
                    )

            elif strategy == "RSI_SIMPLE" and last_price is not None:
                # #12 (RSI Simple Exit): the bare 2-candle RSI-confirmation
                # rule and nothing else - no EMA/structure check, no
                # Deep-ITM widening, no mid-day tightening. Added after
                # live testing of #10 and #11 found this plain version
                # performing better than either more elaborate one.
                if rsi_simple_triggered:
                    exited, exit_price = True, last_price
                    rsi_disp = f"{rsi_simple_info['rsi']:.1f}" if rsi_simple_info.get("rsi") is not None else "?"
                    exit_reason = (
                        f"RSI simple exit (RSI {rsi_disp} on last closed 5m candle, "
                        f"{get_rsi_confirm_candles()}x candle)"
                    )

            elif strategy == "FIRST5MIN_FIB" and last_price is not None:
                # #13 (1st 5 Min FIB levels strategy), 4-tier ratchet:
                # T1 reached -> floor=T1, watching for T2 or reversal below T1
                # T2 reached -> floor=T2 (ratchets forward), watching T3 or reversal below T2
                # T3 reached -> floor=T3, watching T4 or reversal below T3
                # T4 reached -> immediate 100% exit, no further tiers
                # Outcome checked BEFORE the plain stage-record branch (not
                # after) - fib_stage_transition can return a "target"/
                # "reversed" outcome on the very same pass a stage first
                # advances (a fast move clearing multiple tiers in one
                # poll), and that must still win over "just record the new
                # stage and wait" or the real outcome would be silently
                # lost to a worse exit later.
                fib_old_stage = trade["fib_stage"] or 0
                if fib_reversed_or_t2 == "target":
                    exited, exit_price = True, last_price
                    final_n = fib_stage_now
                    final_val = trade[f"fib_t{final_n}"]
                    exit_reason = f"1st 5 Min FIB: Target {final_n} hit ({final_val:.2f} on the underlying)"
                elif fib_reversed_or_t2 == "reversed":
                    exited, exit_price = True, last_price
                    floor_n = fib_stage_now
                    floor_val = trade[f"fib_t{floor_n}"]
                    exit_reason = f"1st 5 Min FIB: reversed back through T{floor_n} ({floor_val:.2f}) - booked near T{floor_n}"
                    if fib_close_info:
                        exit_reason += f" (5m candle {fib_close_info['candle']} closed {fib_close_info['close']:.2f})"
                elif fib_stage_now is not None and fib_stage_now > fib_old_stage:
                    # Advanced to an intermediate tier (T1-T3), no exit
                    # outcome yet - record the ratcheted stage, keep going.
                    trail_update = {"fib_stage": fib_stage_now}
                elif fib_old_stage == 0 and fib_rsi_triggered:
                    exited, exit_price = True, last_price
                    rsi_disp = f"{fib_rsi_info['rsi']:.1f}" if fib_rsi_info.get("rsi") is not None else "?"
                    exit_reason = f"1st 5 Min FIB: RSI stoploss before T1 (RSI {rsi_disp} on last closed 5m candle)"

            elif isinstance(strategy, str) and strategy.startswith("LAB:") and last_price is not None and trade["status"] == "OPEN":
                # An Exit Lab rule chosen for this trade (see /exit-lab). Its
                # verdict also drives the live leg below, exactly like the
                # RSI Momentum trigger does.
                lab_reason, lab_state_new = _lab_decide(trade, access_token, symbol, last_price, now)
                if lab_reason:
                    exited, exit_price, exit_reason = True, last_price, lab_reason
                    lab_live_reason = lab_reason
                elif lab_state_new is not None:
                    trail_update = {"lab_state": lab_state_new}

            elif strategy == "TARGETS" and pct_change is not None:
                # Legacy hybrid (half at 2%, breakeven, trail from 4%) -
                # kept only so trades that opened under the old single
                # "TARGETS" option (before this 5-way split) keep working
                # correctly. Not offered as a choice for new trades anymore.
                if trade["target1_hit_time"] is None:
                    if pct_change >= 2.0:
                        original_qty = trade["original_quantity"] or trade["quantity"] or 1
                        half_qty = max(1, original_qty // 2)
                        remaining_qty = max(0, original_qty - half_qty)
                        partial = {
                            "exit_price": last_price,
                            "qty": half_qty,
                            "pnl": round((last_price - entry_price) * half_qty, 2),
                            "remaining_qty": remaining_qty,
                        }
                    else:
                        exited, exit_price = check_exit("Buy", candles or [])
                        if exited:
                            exit_reason = "5-EMA exit (before Target-1)"
                elif trade["trail_high_pct"] is None:
                    if pct_change >= 4.0:
                        trail_update = {"trail_high_pct": int(pct_change // 0.5) * 0.5}
                    elif last_price <= entry_price:
                        exited, exit_price = True, last_price
                        exit_reason = "Breakeven stop after Target-1"
                else:
                    trail_high = trade["trail_high_pct"]
                    current_milestone = int(pct_change // 0.5) * 0.5
                    if current_milestone > trail_high:
                        trail_update = {"trail_high_pct": current_milestone}
                    else:
                        stop_pct = round(trail_high - 0.5, 2)
                        if pct_change <= stop_pct:
                            exited, exit_price = True, last_price
                            exit_reason = f"Trailing stop ({stop_pct:g}%) after Target-2"

            elif trade["status"] == "OPEN":
                # Both Buy and Sell alerts result in BUYING an option (Call
                # or Put respectively) - the position is always long the
                # premium, so the exit rule always uses the "Buy" (long)
                # logic here, regardless of trade["direction"] (which only
                # reflects which alert category triggered entry, not the
                # position's own side). Fallback for an unrecognized
                # strategy value or missing price data.
                exited, exit_price = check_exit("Buy", candles or [])
                if exited:
                    exit_reason = "5-EMA exit rule"

            # Live trading runs its OWN, independent exit rule from the
            # paper strategy chosen in Settings - full quantity, no half
            # booking. Downside is now protected by a REAL broker-side
            # SL stop order placed at entry (see place_live_order call
            # above) instead of a software-checked rule, so it fires from
            # Upstox's own engine even if this app/server is down. This
            # loop's job on the downside is just to notice when that SL
            # has already fired and reconcile our own status - never to
            # place a second closing order on top of it. From +2%, the
            # stop trails the whole position in 0.5% steps, closed via a
            # normal software-driven market SELL when it's hit (which also
            # cancels the now-unneeded SL first, see
            # _close_live_position_if_any).

            # Retry a still-missing fill price / SL stop. The initial
            # attempt at entry time only retries for ~4.5 seconds
            # (get_order_average_price) before giving up and falling back
            # to app-side-only monitoring - if Upstox's order-details API
            # is slower than that under real load, the position could sit
            # with NO broker-side stop for its entire lifetime, which is
            # exactly the gap this closes: every pass, if a live position
            # is open but still missing its real fill price, try again.
            # Once it succeeds, place the SL stop retroactively - this
            # runs far more times (minutes, not seconds) than the initial
            # attempt ever could.
            if trade["live_status"] == "OPEN" and trade["live_entry_price"] is None and trade["live_entry_order_id"]:
                retry_fill = get_order_average_price(trade["live_entry_order_id"], access_token)
                if retry_fill:
                    retry_sl_order_id = None
                    retry_sl_trigger_price = round(retry_fill * 0.98, 1)
                    retry_sl_limit_price = round(retry_fill * 0.96, 1)
                    retry_sl_note = None
                    if not get_live_broker_stop_enabled() or strategy in ("VOL_FADE", "LV_STOP", "IB_STOP"):
                        sl_result = {"ok": False, "skipped": True}
                    else:
                        sl_result = place_live_order(
                            trade["live_instrument_key"], "SELL", trade["live_quantity"] or 1, access_token,
                            order_type="SL", trigger_price=retry_sl_trigger_price, price=retry_sl_limit_price,
                        )
                    if sl_result["ok"]:
                        retry_sl_order_id = sl_result["order_id"]
                    elif sl_result.get("skipped"):
                        retry_sl_trigger_price = None
                        retry_sl_note = "Fill price recovered; no broker stop placed (stop-loss switched OFF / strategy has none)."
                    else:
                        retry_sl_note = f"Fill price recovered but broker SL stop failed to place: {sl_result['error']}"
                    with get_db() as conn:
                        conn.execute(
                            """
                            UPDATE paper_trades
                            SET live_entry_price = ?, live_sl_order_id = ?, live_sl_trigger_price = ?, live_error = ?
                            WHERE id = ?
                            """,
                            (retry_fill, retry_sl_order_id, retry_sl_trigger_price, retry_sl_note, trade["id"]),
                        )
                        conn.commit()
                    # Use the freshly-recovered price for the REST of this
                    # same pass too, not just future ones.
                    trade["live_entry_price"] = retry_fill
                    trade["live_sl_order_id"] = retry_sl_order_id

            live_exited = False
            live_exit_reason_val = None
            live_trail_update = None
            live_sl_fired_price = None
            live_camarilla_update = None
            live_fib_stage_update = None

            # A SELL from an earlier pass may have been accepted but not yet
            # filled when that pass ended. If it has filled since, record the
            # close now (even if the exit rule no longer fires). If it is still
            # working, never send another - _close_live_position_if_any refuses.
            if trade["live_status"] == "OPEN" and trade["live_exit_order_id"]:
                _px = get_order_status(trade["live_exit_order_id"], access_token)
                if _order_state(_px) == "complete":
                    live_exited = True
                    live_exit_reason_val = trade["live_exit_reason"] or "Exit order filled (reconciled)"
                    live_sl_fired_price = _order_dict(_px).get("average_price") or None

            # Check whether the resting SL stop already fired on its own
            # since the last pass - if so, the broker closed the position
            # for us; reconcile status instead of treating it as still open.
            if trade["live_status"] == "OPEN" and trade["live_sl_order_id"]:
                sl_status = get_order_status(trade["live_sl_order_id"], access_token)
                if sl_status and sl_status.get("status") == "complete":
                    live_exited = True
                    live_exit_reason_val = "Stoploss (-2%, broker SL order)"
                    live_sl_fired_price = sl_status.get("average_price")

            # Same check for GTT mode - has the GTT's own STOPLOSS
            # (trailing) leg fired on its own? Written defensively: the
            # exact response shape for a fired leg hasn't been verified
            # against a real triggered GTT order yet, so this tries a
            # couple of plausible status values and does nothing (leaves
            # live_exited False, retries next pass) rather than risk a
            # false positive - wrongly marking a still-open real position
            # as closed would be a much worse failure than checking again
            # in 5 seconds.
            elif trade["live_status"] == "OPEN" and trade["live_gtt_order_id"]:
                gtt_status = get_gtt_order_details(trade["live_gtt_order_id"], access_token)
                if gtt_status:
                    try:
                        for leg in gtt_status.get("rules", []):
                            leg_status = str(leg.get("status", "")).lower()
                            if leg.get("strategy") == "STOPLOSS" and leg_status in ("triggered", "complete", "executed"):
                                live_exited = True
                                live_exit_reason_val = "Stoploss (GTT trailing stop)"
                                live_sl_fired_price = leg.get("average_price") or leg.get("trigger_price")
                                break
                    except Exception:
                        pass

            # Must use the REAL fill price (live_entry_price), not the
            # paper trade's theoretical entry_price - a market order can
            # fill at a genuinely different price, so using paper's number
            # here would make live's own +2%/trailing checkpoints wrong
            # relative to what was actually paid.
            live_entry_ref = trade["live_entry_price"] if trade["live_entry_price"] is not None else entry_price
            # Live's own running MAE (Max Adverse Excursion) - same idea
            # as new_mae_pct above but sized off the real fill price, for
            # live's own R:R figure. Computed unconditionally (not only
            # inside the trailing-check block below) so it stays current
            # even while live is just holding, between threshold crossings.
            new_live_mae_pct = trade["live_mae_pct"]
            if live_last_price is not None and live_entry_ref:
                live_pct_now = (live_last_price - live_entry_ref) / live_entry_ref * 100
                new_live_mae_pct = live_pct_now if new_live_mae_pct is None else min(new_live_mae_pct, live_pct_now)
            if strategy == "RSI_MOMENTUM":
                # Pure RSI Momentum for live, by explicit user choice - no
                # broker floor, no percentage trail. The SAME trigger
                # computed once above (rsi_momentum_triggered) that
                # decides paper's exit also closes live - both sides
                # agree exactly, since there's nothing else to check.
                if not live_exited and trade["live_status"] == "OPEN" and rsi_momentum_triggered:
                    live_exited = True
                    rsi_disp = f"{rsi_momentum_info['rsi']:.1f}" if rsi_momentum_info.get("rsi") is not None else "?"
                    live_exit_reason_val = f"RSI momentum exit (RSI {rsi_disp} on last closed 5m candle) - no broker floor, by design"
            elif strategy == "CAMARILLA_LADDER":
                # Hybrid, live side. Pre-T1 (stage 0): RSI Simple Exit's
                # bare rule (camarilla_rsi_triggered above - no EMA leg,
                # switched from RSI Momentum's EMA-gated check after live
                # use showed EMA confirmation firing too late), no broker-
                # side stop exists yet. The moment spot first reaches T1,
                # a REAL SL order gets placed for the first time (there
                # was none before) at breakeven; every further tier
                # crossing MODIFIES that same order in place (see
                # modify_order) rather than replacing it. The existing
                # generic SL-fired check earlier in this function
                # (trade["live_sl_order_id"] polling) picks up this order
                # automatically once it exists - nothing strategy-specific
                # needed there.
                live_camarilla_current_stage = trade["live_camarilla_ratchet_stage"] or 0
                if live_camarilla_current_stage == 0:
                    if not live_exited and trade["live_status"] == "OPEN" and camarilla_rsi_triggered:
                        live_exited = True
                        rsi_disp = f"{camarilla_rsi_info['rsi']:.1f}" if camarilla_rsi_info.get("rsi") is not None else "?"
                        live_exit_reason_val = (
                            f"Camarilla Ladder: RSI simple exit before T1 (RSI {rsi_disp}) "
                            "- no broker floor yet, by design"
                        )
                    elif (trade["live_status"] == "OPEN" and live_camarilla_new_stage and live_camarilla_new_stage >= 1
                          and live_entry_ref and trade["live_instrument_key"] and trade["live_quantity"]):
                        live_stop_trigger = _round_to_tick(live_entry_ref)
                        live_stop_limit = _round_to_tick(live_entry_ref * 0.98)
                        cam_sl_result = place_live_order(
                            trade["live_instrument_key"], "SELL", trade["live_quantity"], access_token,
                            order_type="SL", trigger_price=live_stop_trigger, price=live_stop_limit,
                        )
                        if cam_sl_result["ok"]:
                            cam_capture_val = live_last_price if live_last_price is not None else live_entry_ref
                            live_camarilla_update = {
                                "stage": live_camarilla_new_stage, "stop_premium": live_entry_ref,
                                "captured": [cam_capture_val] * live_camarilla_new_stage,
                                "sl_order_id": cam_sl_result["order_id"], "sl_trigger": live_stop_trigger,
                            }
                        # else: stop failed to place - stage stays 0,
                        # retries next pass rather than losing protection
                        # silently. This trade has no broker floor until
                        # a retry succeeds - same exposure window as RSI
                        # Momentum's own by-design gap.
                else:
                    try:
                        live_captured = json.loads(trade["live_camarilla_captured_json"] or "[]")
                    except Exception:
                        live_captured = []
                    if (trade["live_status"] == "OPEN" and live_camarilla_new_stage
                            and live_camarilla_new_stage > live_camarilla_current_stage and trade["live_sl_order_id"]):
                        new_live_stop = live_captured[live_camarilla_current_stage - 1] if live_captured else live_entry_ref
                        new_live_trigger = _round_to_tick(new_live_stop)
                        new_live_limit = _round_to_tick(new_live_stop * 0.98)
                        cam_mod_result = modify_order(
                            trade["live_sl_order_id"], trade["live_quantity"], "SL",
                            new_live_trigger, new_live_limit, access_token,
                        )
                        if cam_mod_result["ok"]:
                            cam_capture_val = live_last_price if live_last_price is not None else new_live_stop
                            while len(live_captured) < live_camarilla_new_stage:
                                live_captured.append(cam_capture_val)
                            live_camarilla_update = {
                                "stage": live_camarilla_new_stage, "stop_premium": new_live_stop,
                                "captured": live_captured,
                                "sl_order_id": trade["live_sl_order_id"], "sl_trigger": new_live_trigger,
                            }
                        # else: modify failed - stage stays as-is, retry
                        # next pass. The OLD stop is still resting at the
                        # broker in the meantime (real protection, just
                        # not yet moved up to the new tier).
            elif strategy == "FIRST5MIN_FIB":
                # #13, live side - independent of paper's own stage (see
                # live_fib_stage_now/live_fib_reversed_or_t2 above, each
                # computed against live's OWN live_fib_stage column, not
                # paper's fib_stage - a trade where paper has already
                # closed or progressed further must not silently stop
                # live's own exit checks). No order placement/
                # modification at all (unlike #11): pre-T1 is RSI-only
                # with no broker floor; once T1 is reached, the floor
                # ratchets forward through T2/T3 as each is reached, and
                # exit fires the moment EITHER T4 is reached (final
                # target) or spot reverses back through whichever tier is
                # the current floor - a single plain market exit via the
                # generic live_exited mechanism. Same outcome-before-
                # stage-record ordering as paper, for the same reason (a
                # same-pass multi-tier move must resolve to its real
                # outcome, not get swallowed by the stage-record branch).
                live_fib_current_stage = trade["live_fib_stage"] or 0
                if live_fib_reversed_or_t2 == "target":
                    live_exited = True
                    live_final_n = live_fib_stage_now
                    live_final_val = trade[f"fib_t{live_final_n}"]
                    live_exit_reason_val = f"1st 5 Min FIB: Target {live_final_n} hit ({live_final_val:.2f} on the underlying)"
                elif live_fib_reversed_or_t2 == "reversed":
                    live_exited = True
                    live_floor_n = live_fib_stage_now
                    live_floor_val = trade[f"fib_t{live_floor_n}"]
                    live_exit_reason_val = f"1st 5 Min FIB: reversed back through T{live_floor_n} ({live_floor_val:.2f}) - booked near T{live_floor_n}"
                    if live_fib_close_info:
                        live_exit_reason_val += f" (5m candle {live_fib_close_info['candle']} closed {live_fib_close_info['close']:.2f})"
                elif live_fib_stage_now is not None and live_fib_stage_now > live_fib_current_stage:
                    live_fib_stage_update = live_fib_stage_now
                elif live_fib_current_stage == 0 and not live_exited and trade["live_status"] == "OPEN" and fib_rsi_triggered:
                    live_exited = True
                    rsi_disp = f"{fib_rsi_info['rsi']:.1f}" if fib_rsi_info.get("rsi") is not None else "?"
                    live_exit_reason_val = f"1st 5 Min FIB: RSI stoploss before T1 (RSI {rsi_disp}) - no broker floor, by design"
            elif strategy == "SUPERTREND":
                # #14, live side: the same trigger that decides paper's exit
                # also closes live. No broker-side stop and no trail - the
                # SuperTrend flip is the stop-loss, by explicit user choice.
                if not live_exited and trade["live_status"] == "OPEN" and supertrend_triggered:
                    live_exited = True
                    st_line = supertrend_info.get("line")
                    st_disp = f"{st_line:.2f}" if st_line is not None else "?"
                    live_exit_reason_val = (
                        f"SuperTrend exit ({get_supertrend_length()}/{get_supertrend_factor():g}) - "
                        f"turned {'bearish' if trade['direction'] == 'Buy' else 'bullish'} (line {st_disp}) on last closed 5m candle"
                    )
            elif isinstance(strategy, str) and strategy.startswith("LAB:"):
                # Live follows the Lab rule's verdict (paper and live agree).
                # The broker-side SL placed at entry sits at the rule's own
                # hard stop; no default +2% / 0.5% trail is applied on top.
                if lab_live_reason and not live_exited and trade["live_status"] == "OPEN":
                    live_exited = True
                    live_exit_reason_val = f"{lab_live_reason} (live)"
            elif strategy in ("LV_STOP", "IB_STOP"):
                # Low Volume / inside-bar trade, live side: the same 5-min-close stop closes the real position (market sell). No broker
                # stop order is placed for it and no default +2% trail is applied.
                if lv_stop_reason and not live_exited and trade["live_status"] == "OPEN":
                    live_exited = True
                    live_exit_reason_val = lv_stop_reason + " (live)"
                elif lv_target_reason and not live_exited and trade["live_status"] == "OPEN":
                    live_exited = True
                    live_exit_reason_val = lv_target_reason + " (live)"
            elif strategy in ("VOL_FADE_STOP", "VOL_FADE"):
                # The volume exit (volume_exit_reason) and the end-of-day exit are handled below; no default +2% / 0.5%
                # trail is applied on top, so live closes the same way the rule was tested. VOL_FADE_STOP's -2% floor
                # is the real broker stop placed at entry; VOL_FADE has no stop at all.
                pass
            elif not live_exited and trade["live_status"] == "OPEN" and live_last_price is not None and live_entry_ref:
                live_pct_change = (live_last_price - live_entry_ref) / live_entry_ref * 100
                if trade["live_trail_high_pct"] is None:
                    if live_pct_change >= 2.0:
                        live_trail_update = int(live_pct_change // 0.5) * 0.5
                else:
                    live_trail_high = trade["live_trail_high_pct"]
                    live_milestone = int(live_pct_change // 0.5) * 0.5
                    if live_milestone > live_trail_high:
                        live_trail_update = live_milestone
                    else:
                        live_stop_pct = round(live_trail_high - 0.5, 2)
                        if live_pct_change <= live_stop_pct:
                            live_exited = True
                            live_exit_reason_val = f"Trailing stop ({live_stop_pct:g}%) after +2%"

            # End-of-day auto-exit for the live position: real market SELL,
            # resting SL/GTT cancelled first (all inside
            # _close_live_position_if_any, same path every other software-
            # driven live exit uses). Skipped if the broker SL already
            # fired this pass (live_sl_fired_price set) - that position is
            # already closed and just needs recording below.
            if auto_exit_due and trade["live_status"] == "OPEN" and not live_exited:
                live_exited = True
                live_exit_reason_val = f"End-of-day auto-exit ({auto_exit_label})"

            # Volume exit rule for the live position (same close routine as
            # every other software-driven live exit).
            if volume_exit_reason and trade["live_status"] == "OPEN" and not live_exited:
                live_exited = True
                live_exit_reason_val = volume_exit_reason

            if live_exited and live_sl_fired_price is not None:
                # The SL already filled at the broker - nothing left to
                # place, just record it. Skip _close_live_position_if_any
                # entirely (it would try to cancel/sell an already-closed
                # position).
                live_exit_rsi_val = _current_underlying_rsi(symbol, access_token, spot_candles)
                with get_db() as conn:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET live_status = 'CLOSED', live_exit_reason = ?,
                            live_exit_price = ?, live_exit_time = ?, live_exit_rsi = ?, live_mae_pct = ?
                        WHERE id = ?
                        """,
                        (live_exit_reason_val, live_sl_fired_price, now, live_exit_rsi_val, new_live_mae_pct, trade["id"]),
                    )
                    conn.commit()
            elif live_exited:
                live_exit_order_id, live_exit_error, live_fill_price = _close_live_position_if_any(trade, access_token)
                live_exit_rsi_val = _current_underlying_rsi(symbol, access_token, spot_candles)
                with get_db() as conn:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET live_status = CASE WHEN ? THEN 'CLOSED' ELSE live_status END,
                            live_exit_order_id = COALESCE(?, live_exit_order_id),
                            live_error = COALESCE(?, live_error),
                            live_exit_reason = ?,
                            live_exit_price = COALESCE(?, live_exit_price),
                            live_exit_time = CASE WHEN ? THEN ? ELSE live_exit_time END,
                            live_exit_rsi = ?, live_mae_pct = ?
                        WHERE id = ?
                        """,
                        (live_exit_order_id is not None, live_exit_order_id, live_exit_error,
                         live_exit_reason_val, live_fill_price,
                         live_exit_order_id is not None, now, live_exit_rsi_val, new_live_mae_pct, trade["id"]),
                    )
                    conn.commit()
            elif live_trail_update is not None:
                with get_db() as conn:
                    conn.execute(
                        "UPDATE paper_trades SET live_trail_high_pct = ?, live_mae_pct = ? WHERE id = ?",
                        (live_trail_update, new_live_mae_pct, trade["id"]),
                    )
                    conn.commit()
            elif live_camarilla_update is not None:
                with get_db() as conn:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET live_camarilla_ratchet_stage = ?, live_camarilla_stop_premium = ?,
                            live_camarilla_captured_json = ?, live_sl_order_id = ?,
                            live_sl_trigger_price = ?, live_mae_pct = ?
                        WHERE id = ?
                        """,
                        (live_camarilla_update["stage"], live_camarilla_update["stop_premium"],
                         json.dumps(live_camarilla_update["captured"]), live_camarilla_update["sl_order_id"],
                         live_camarilla_update["sl_trigger"], new_live_mae_pct, trade["id"]),
                    )
                    conn.commit()
            elif live_fib_stage_update is not None:
                with get_db() as conn:
                    conn.execute(
                        "UPDATE paper_trades SET live_fib_stage = ?, live_fib_stage_at = ?, live_mae_pct = ? WHERE id = ?",
                        (live_fib_stage_update, now, new_live_mae_pct, trade["id"]),
                    )
                    conn.commit()
            elif trade["live_status"] == "OPEN" and new_live_mae_pct != trade["live_mae_pct"]:
                # Live is open and simply holding this pass (no trail
                # advance, no exit) - still worth persisting the running
                # MAE so it doesn't go stale for the whole "holding"
                # portion of the trade's life, which is most of it.
                with get_db() as conn:
                    conn.execute(
                        "UPDATE paper_trades SET live_mae_pct = ? WHERE id = ?",
                        (new_live_mae_pct, trade["id"]),
                    )
                    conn.commit()

            with get_db() as conn:
                if partial:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET target1_hit_time = ?, target1_exit_price = ?, target1_qty = ?,
                            target1_pnl = ?, quantity = ?, last_checked_price = ?,
                            last_checked_time = ?, last_error = NULL
                        WHERE id = ?
                        """,
                        (now, partial["exit_price"], partial["qty"], partial["pnl"],
                         partial["remaining_qty"], last_price, now, trade["id"]),
                    )
                elif trail_update and "trail_high_pct" in trail_update:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET trail_high_pct = ?, last_checked_price = ?,
                            last_checked_time = ?, last_error = NULL
                        WHERE id = ?
                        """,
                        (trail_update["trail_high_pct"], last_price, now, trade["id"]),
                    )
                elif trail_update and "lab_state" in trail_update:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET lab_state = ?, last_checked_price = ?,
                            last_checked_time = ?, last_error = NULL
                        WHERE id = ?
                        """,
                        (trail_update["lab_state"], last_price, now, trade["id"]),
                    )
                elif trail_update and "atr_trail_peak_price" in trail_update:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET atr_trail_peak_price = ?, last_checked_price = ?,
                            last_checked_time = ?, last_error = NULL
                        WHERE id = ?
                        """,
                        (trail_update["atr_trail_peak_price"], last_price, now, trade["id"]),
                    )
                elif trail_update and "spot_atr_trail_peak_price" in trail_update:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET spot_atr_trail_peak_price = ?, last_checked_price = ?,
                            last_checked_time = ?, last_error = NULL
                        WHERE id = ?
                        """,
                        (trail_update["spot_atr_trail_peak_price"], last_price, now, trade["id"]),
                    )
                elif trail_update and "camarilla" in trail_update:
                    cam = trail_update["camarilla"]
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET camarilla_ratchet_stage = ?, camarilla_stop_premium = ?,
                            camarilla_captured_json = ?, last_checked_price = ?,
                            last_checked_time = ?, last_error = NULL
                        WHERE id = ?
                        """,
                        (cam["stage"], cam["stop_premium"], json.dumps(cam["captured"]),
                         last_price, now, trade["id"]),
                    )
                elif trail_update and "fib_stage" in trail_update:
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET fib_stage = ?, fib_stage_at = ?, last_checked_price = ?, last_checked_time = ?, last_error = NULL
                        WHERE id = ?
                        """,
                        (trail_update["fib_stage"], now, last_price, now, trade["id"]),
                    )
                elif exited:
                    qty = trade["quantity"] or 1
                    # Always a long option position (Call or Put bought,
                    # never written) - profit is always exit minus entry,
                    # regardless of alert direction. Combines this final
                    # leg with whatever Target-1 already booked, if any.
                    leg_pnl = round((exit_price - entry_price) * qty, 2)
                    total_pnl = round(leg_pnl + (trade["target1_pnl"] or 0), 2)
                    original_qty = trade["original_quantity"] or qty
                    capital_used = entry_price * original_qty
                    pnl_pct = round((total_pnl / capital_used) * 100, 2) if capital_used else 0
                    # Logged on every closing trade regardless of exit
                    # strategy (see _current_underlying_rsi) - reuses
                    # spot_candles when this pass already fetched them
                    # (RSI Momentum/JOAT strategies), else one extra
                    # Upstox call right now, only because this trade is
                    # actually closing this pass.
                    exit_rsi_val = _current_underlying_rsi(symbol, access_token, spot_candles)
                    conn.execute(
                        """
                        UPDATE paper_trades
                        SET status = 'CLOSED', exit_price = ?, exit_time = ?,
                            pnl = ?, pnl_pct = ?, exit_reason = ?, last_checked_price = ?,
                            last_checked_time = ?, last_error = NULL, exit_rsi = ?, mae_pct = ?
                        WHERE id = ? AND status = 'OPEN'
                        """,
                        (exit_price, now, total_pnl, pnl_pct, exit_reason, last_price, now,
                         exit_rsi_val, new_mae_pct, trade["id"]),
                    )
                    closed += 1
                    _log_exit_volume_async(trade["id"], symbol, trade["direction"], now)
                elif trade["status"] == "OPEN":
                    conn.execute(
                        "UPDATE paper_trades SET last_checked_price = ?, last_checked_time = ?, last_error = NULL WHERE id = ?",
                        (last_price, now, trade["id"]),
                    )
                elif trade["live_status"] == "OPEN":
                    # Paper side already closed - none of the branches
                    # above apply (they're all paper-side outcomes), but
                    # live is still open and being actively priced every
                    # pass via live_last_price above. Without this,
                    # last_checked_price/last_checked_time would freeze
                    # forever the moment paper closes, leaving the
                    # dashboard showing blank "Last checked price" and
                    # "Unrealized P&L" for a live position that's actually
                    # still being monitored correctly underneath - exactly
                    # what was happening before this fix.
                    conn.execute(
                        "UPDATE paper_trades SET last_checked_price = ?, last_checked_time = ?, last_error = NULL WHERE id = ?",
                        (live_last_price, now, trade["id"]),
                    )
                conn.commit()
        except urllib.error.HTTPError as e:
            try:
                body = e.read().decode("utf-8", errors="replace")[:300]
            except Exception:
                body = ""
            msg = f"Upstox API error {e.code} for {symbol}: {body}"
            errors.append(msg)
            with get_db() as conn:
                conn.execute(
                    "UPDATE paper_trades SET last_error = ?, last_checked_time = ? WHERE id = ?",
                    (msg, now, trade["id"]),
                )
                conn.commit()
        except Exception as e:
            msg = f"{symbol}: {e}"
            errors.append(msg)
            with get_db() as conn:
                conn.execute(
                    "UPDATE paper_trades SET last_error = ?, last_checked_time = ? WHERE id = ?",
                    (msg, now, trade["id"]),
                )
                conn.commit()

    return {"checked": checked, "closed": closed, "errors": errors}


@app.route("/api/sectors")
def api_sectors():
    """Full sector list with today's % change (average of that sector's own
    constituent stocks). % change is null for any sector where it couldn't
    be computed (no token saved, or the batch quote call failed) - the
    sidebar still shows every sector name in that case, just without a
    number yet."""
    access_token = get_setting("upstox_access_token")
    perf = get_sector_performance_cached(access_token)
    result = [
        {
            "sector": sector,
            "pct_change": (perf or {}).get(sector, {}).get("pct_change"),
        }
        for sector in ALL_SECTOR_NAMES
    ]
    return jsonify(result)


@app.route("/api/paper-trading/debug-sector-perf")
def debug_sector_perf():
    """Diagnostic-only: forces a fresh sector performance fetch and shows
    the real error if it fails, instead of the sidebar just showing '-'.
    Note: previous closes load once per day in the background (~180 calls),
    so right after a redeploy or at the start of a new day this may show
    'still loading' for up to a minute or two before real numbers appear."""
    access_token = get_setting("upstox_access_token")
    if not access_token:
        return jsonify({"ok": False, "error": "No Upstox access token saved"})
    global _sector_perf_cache
    _sector_perf_cache = {"data": None, "fetched_at": None}  # force a fresh fetch
    value = get_sector_performance_cached(access_token)
    return jsonify({
        "value": value,
        "prev_close_cache_date": _prev_close_cache["date"],
        "prev_closes_loaded": len(_prev_close_cache["closes"]),
        "prev_close_still_loading": _prev_close_loading,
        **_sector_perf_debug,
    })


@app.route("/")
def index():
    try:
        selected_date = request.args.get("date", "")
        today_str = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
        if not selected_date:
            selected_date = today_str

        # Date picker: distinct UTC hours (tiny) mapped to IST calendar dates,
        # instead of downloading thousands of full alert rows.
        with get_db() as conn:
            hour_rows = conn.execute(
                "SELECT DISTINCT SUBSTR(created_at, 1, 13) AS h FROM alerts ORDER BY h DESC LIMIT 800"
            ).fetchall()
        available_dates = sorted(
            # An hour bucket can straddle IST midnight (UTC+5:30), so map both ends.
            {ist_date_str(r["h"] + sfx) for r in hour_rows if r["h"] for sfx in (":00:00", ":59:59")} - {""},
            reverse=True,
        )
        if selected_date not in available_dates and available_dates:
            selected_date = available_dates[0]

        alerts = _alerts_for_ist_date(selected_date)
        access_token = get_setting("upstox_access_token")
        prev_closes = _get_prev_closes(access_token) if access_token else {}
        for a in alerts:
            a["category"] = categorize(a)
            a["sector"] = get_sector(a.get("symbol", ""))
            prev_close = prev_closes.get((a.get("symbol") or "").strip().upper())
            try:
                trigger_price = float(a.get("trigger_price") or 0)
            except (TypeError, ValueError):
                trigger_price = 0
            a["pct_change_today"] = (
                round((trigger_price - prev_close) / prev_close * 100, 2)
                if prev_close and trigger_price else None
            )
        all_sectors = sorted({a["sector"] for a in alerts})
        grouped = group_by_category(alerts)
        merged_count = sum(len(items) for _, items in grouped)
        for _, _items in grouped:
            _attach_volume_readings(_items, access_token, selected_date == today_str)
            _attach_sector_0925(_items, selected_date, access_token)
            _attach_sector_flow(_items, selected_date)
            _attach_daily_ib(_items, selected_date, access_token)
            _attach_ib5_lowvol(_items, selected_date, access_token)
            _attach_fno_rank(_items, access_token, selected_date == today_str)
            _attach_oi_trend(_items, access_token, selected_date == today_str)
            _attach_fut_spot(_items, selected_date == today_str)
            _attach_lot_value(_items)
            _attach_range16(_items, access_token)
            _items.sort(key=_volume_rank)   # Strong volume first (stable)

        html = render_template(
            "index.html",
            active_tab="dashboard",
            alerts_count=merged_count,
            grouped=grouped,
            all_sectors=all_sectors,
            all_sector_names=ALL_SECTOR_NAMES,
            available_dates=available_dates,
            selected_date=selected_date,
            today_str=today_str,
            buy_alerts_enabled=get_buy_alerts_enabled(),
            sell_alerts_enabled=get_sell_alerts_enabled(),
        )
    except Exception:
        import traceback
        # Surface the real error instead of ever returning a silent blank
        # page - this makes any future problem immediately visible.
        return f"<pre>{traceback.format_exc()}</pre>", 500

    # Build the response manually and set Content-Length explicitly. Some
    # proxies mishandle chunked responses (no Content-Length) for HTML
    # pages, which can result in the browser receiving an empty body even
    # though the server rendered the page correctly. Setting this directly
    # avoids relying on chunked transfer-encoding at all.
    body = html.encode("utf-8")
    response = make_response(body)
    response.headers["Content-Type"] = "text/html; charset=utf-8"
    response.headers["Content-Length"] = str(len(body))
    return response


@app.route("/api/alerts")
def api_alerts():
    selected_date = request.args.get("date", "")
    today_str = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    if not selected_date:
        selected_date = today_str

    hit = _alerts_api_cache.get(selected_date)
    if hit and time.time() - hit[0] < _ALERTS_CACHE_TTL:
        return jsonify(hit[1])
    try:
        alerts = _alerts_for_ist_date(selected_date)
        access_token = get_setting("upstox_access_token")
    except (psycopg2.Error, RuntimeError):
        # Database unreachable: serve the last good copy rather than erroring.
        if hit:
            return jsonify(hit[1])
        return jsonify({"error": "database unavailable"}), 503
    # Reuses the SAME prev-close cache the sector momentum filter already
    # maintains in the background - this costs nothing extra per alert.
    # No live price fetch happens here at all: the % shown is the
    # alert's own trigger_price (already stored, from Chartink itself)
    # against yesterday's close, not a live-updating number. That's a
    # deliberate tradeoff for zero added API calls per page load/refresh,
    # regardless of how many alerts are showing.
    prev_closes = _get_prev_closes(access_token) if access_token else {}
    for a in alerts:
        a["category"] = categorize(a)
        a["sector"] = get_sector(a.get("symbol", ""))
        prev_close = prev_closes.get((a.get("symbol") or "").strip().upper())
        try:
            trigger_price = float(a.get("trigger_price") or 0)
        except (TypeError, ValueError):
            trigger_price = 0
        a["pct_change_today"] = (
            round((trigger_price - prev_close) / prev_close * 100, 2)
            if prev_close and trigger_price else None
        )

    by_category: dict[str, list[dict]] = {}
    for a in alerts:
        by_category.setdefault(a["category"], []).append(a)

    merged_alerts: list[dict] = []
    for name in CATEGORY_ORDER:
        if name in by_category:
            merged_alerts.extend(merge_duplicate_symbols(by_category[name]))

    # Directional-volume badge: reads a background-maintained cache, adds
    # no per-alert API calls to this request - see _attach_volume_readings.
    _attach_volume_readings(merged_alerts, access_token, selected_date == today_str)
    _attach_sector_0925(merged_alerts, selected_date, access_token)
    _attach_sector_flow(merged_alerts, selected_date)
    _attach_daily_ib(merged_alerts, selected_date, access_token)
    _attach_ib5_lowvol(merged_alerts, selected_date, access_token)
    _attach_fno_rank(merged_alerts, access_token, selected_date == today_str)
    _attach_oi_trend(merged_alerts, access_token, selected_date == today_str)
    _attach_fut_spot(merged_alerts, selected_date == today_str)
    _attach_lot_value(merged_alerts)
    _attach_range16(merged_alerts, access_token)
    # Strong volume first within each column (stable: newest-first kept within a rank)
    _cat_pos = {name: i for i, name in enumerate(CATEGORY_ORDER)}
    merged_alerts.sort(key=lambda a: (_cat_pos.get(a.get("category"), len(_cat_pos)), _volume_rank(a)))

    _alerts_api_cache[selected_date] = (time.time(), merged_alerts)
    return jsonify(merged_alerts)


@app.route("/webhook/chartink", methods=["POST"])
def chartink_webhook():
    data = request.get_json(silent=True)
    if data is None:
        data = request.form.to_dict()

    save_alert_batch(data)
    create_paper_trades_for_batch(data)
    return jsonify({"status": "ok"}), 200


@app.route("/api/alerts/<int:alert_id>/enter", methods=["POST"])
def api_manual_enter_alert(alert_id):
    """Manually opens a trade for one specific alert picked off the
    dashboard - typically a signal that was missed because another trade
    was already open at the time it fired, and has since closed. Uses the
    exact same entry logic as the normal webhook flow
    (open_trade_for_symbol), just triggered by a button instead of
    matching a live incoming alert. Still respects the single-position
    rule - refuses if a trade is already open, same as the automatic
    path would."""
    with get_db() as conn:
        alert = conn.execute("SELECT * FROM alerts WHERE id = ?", (alert_id,)).fetchone()
    if not alert:
        return jsonify({"status": "error", "message": "Alert not found"}), 404

    alert_dict = dict(alert)
    category = categorize(alert_dict)
    if category not in ("Buy", "Sell"):
        return jsonify({"status": "error", "message": "Could not determine Buy/Sell for this alert"}), 400

    # A manual Enter is a deliberate override of the latest-entry cutoff
    # (same as it already overrides the earliest-entry filter) - but not of
    # the auto-exit time: a trade opened after it would be force-closed on
    # the very next pass, costing real slippage and charges for nothing.
    _auto_exit = get_auto_exit_time()
    if _auto_exit and _ist_hhmm() >= _auto_exit:
        return jsonify({
            "status": "error",
            "message": f"Auto-exit time ({_auto_exit} IST) has passed - a trade opened now would be closed again immediately. New entries resume tomorrow.",
        }), 409

    with get_db() as conn:
        already_open = conn.execute(
            "SELECT id FROM paper_trades WHERE status = 'OPEN' OR live_status IN ('OPEN', 'PENDING', 'ENTERING') LIMIT 1"
        ).fetchone()
    if already_open:
        return jsonify({"status": "error", "message": "A trade is already open - exit it first before manually entering another"}), 409

    symbol = alert_dict.get("symbol")
    try:
        price_val = float(alert_dict.get("trigger_price") or 0)
    except (TypeError, ValueError):
        price_val = 0
    if not symbol or price_val <= 0:
        return jsonify({"status": "error", "message": "This alert doesn't have a usable symbol/price"}), 400

    created, skip_reason = _open_trade_if_free(
        symbol, category, price_val,
        alert_name=alert_dict.get("alert_name", ""),
        scan_name=alert_dict.get("scan_name", ""),
    )
    if not created:
        # This is the actual fix: previously this endpoint always
        # returned "ok" here regardless of what open_trade_for_symbol
        # did internally, so a sector/POC filter silently rejecting the
        # entry looked identical to a successful one from the button's
        # point of view - "Trade opened" would show even though nothing
        # was created, paper or live.
        return jsonify({"status": "error", "message": skip_reason or "Entry was skipped"}), 422
    return jsonify({"status": "ok", "symbol": symbol, "category": category})


@app.route("/api/live-price/<symbol>")
def api_live_price(symbol):
    """On-demand current price + %-change-today for a single symbol -
    fetched only when the user taps the refresh button on that specific
    alert. One REST call (get_ltp), no WebSocket subscription involved
    at all - deliberately kept off the WebSocket entirely, since that
    connection is what live trading's exit checks and order placement
    depend on, and adding 50+ dashboard-cosmetic subscriptions to it
    would compete with that for no good reason. Costs nothing unless
    clicked, and even then it's a single cheap request, never a batch."""
    access_token = get_setting("upstox_access_token")
    if not access_token:
        return jsonify({"status": "error", "message": "No Upstox access token saved yet."}), 400

    instrument_key = get_instrument_key(symbol)
    if not instrument_key:
        return jsonify({"status": "error", "message": f"Could not resolve an instrument key for {symbol}"}), 404

    ltp = get_ltp(instrument_key, access_token)
    if ltp is None:
        return jsonify({"status": "error", "message": "Could not fetch a live price right now"}), 502

    prev_closes = _get_prev_closes(access_token)
    prev_close = prev_closes.get(symbol.strip().upper())
    pct_change = round((ltp - prev_close) / prev_close * 100, 2) if prev_close else None

    return jsonify({"status": "ok", "symbol": symbol, "ltp": ltp, "pct_change_today": pct_change})


@app.route("/api/chart/<symbol>")
def api_chart(symbol):
    """On-demand candle data for the dashboard's per-alert Chart button -
    fetched only when a user actually clicks Chart on a specific alert,
    never automatically for the whole alert list. Loading candles for
    every alert on the page at once would genuinely slow the dashboard
    and hammer Upstox's API for no reason - this keeps that cost at
    exactly one API call per click, nothing more (two, counting the
    separate previous-day high/low lookup).

    Also returns:
    - A 5-EMA overlay of the underlying's own lows (for a Buy position)
      or highs (for a Sell position) - the same line the EMA_SPOT
      strategies (#7/#8) trail.
    - Which 5-min candles are "inside bars" (high <= previous candle's
      high AND low >= previous candle's low) - the frontend highlights
      these in dark blue, since the inside-bar pattern is part of the
      user's own strategy.
    - The previous COMPLETED trading day's high and low, for the PDH/PDL
      reference lines - also part of the strategy.
    - 1st 5-Min FIB levels (T1-T4) for today, off this session's own
      first 5-min candle - same formula strategy #13 uses for real
      trades, fully derivable from symbol+direction alone."""
    access_token = get_setting("upstox_access_token")
    if not access_token:
        return jsonify({"status": "error", "message": "No Upstox access token saved yet."}), 400

    instrument_key = get_instrument_key(symbol)
    if not instrument_key:
        return jsonify({"status": "error", "message": f"Could not resolve an instrument key for {symbol}"}), 404

    try:
        candles = fetch_5min_candles_with_time(instrument_key, access_token)
    except Exception as e:
        return jsonify({"status": "error", "message": f"Failed to fetch candles: {e}"}), 502

    if not candles:
        return jsonify({"status": "error", "message": "No candle data available yet for today"}), 404

    direction = request.args.get("direction", "Buy")
    series = [c[3] for c in candles] if direction == "Buy" else [c[2] for c in candles]  # lows or highs
    ema_series = calculate_ema(series, 5)

    # Inside bar: current candle's whole range sits within the PRIOR
    # candle's range. The first candle of the day has no prior candle to
    # compare against, so it's never flagged.
    is_inside_bar = [False]
    for i in range(1, len(candles)):
        _, _, prev_h, prev_l, _ = candles[i - 1]
        _, _, h, l, _ = candles[i]
        is_inside_bar.append(h <= prev_h and l >= prev_l)

    prev_day_high, prev_day_low, _prev_day_close = fetch_previous_day_high_low(instrument_key, access_token)

    # 1st 5-Min FIB levels (strategy #13) - fully derivable from just
    # today's own first 5-min candle + direction, exactly like PDH/PDL
    # above, so this needs no trade-specific state to draw on ANY
    # symbol's chart, not only one with an open trade. Reuses the exact
    # same functions the live strategy computes its real targets with,
    # so what's drawn here always matches what a real trade would use.
    fib_t1 = fib_t2 = fib_t3 = fib_t4 = fib_t5 = fib_t6 = fib_t7 = fib_t8 = None
    first_candle = fetch_first_5min_candle(instrument_key, access_token)
    if first_candle:
        fib_t1, fib_t2, fib_t3, fib_t4, fib_t5, fib_t6, fib_t7, fib_t8 = compute_first_5min_fib_targets(direction, first_candle[0], first_candle[1])

    return jsonify({
        "status": "ok",
        "symbol": symbol,
        "labels": [c[0] for c in candles],
        "ohlc": [{"o": c[1], "h": c[2], "l": c[3], "c": c[4]} for c in candles],
        "is_inside_bar": is_inside_bar,
        "ema": ema_series,
        "ema_label": "EMA5(low)" if direction == "Buy" else "EMA5(high)",
        "prev_day_high": prev_day_high,
        "prev_day_low": prev_day_low,
        "fib_t1": fib_t1,
        "fib_t2": fib_t2,
        "fib_t3": fib_t3,
        "fib_t4": fib_t4,
        "fib_t5": fib_t5,
        "fib_t6": fib_t6,
        "fib_t7": fib_t7,
        "fib_t8": fib_t8,
    })


# ---------------------------------------------------------------------------
# Low Volume scanner (page: /low-volume).
# Idea: after 09:30, a 5-min candle with the day's LOWEST volume is a pause; the
# breakout of that candle in the direction of the day's mover (above its high for
# a Top Gainer = Buy, below its low for a Top Loser = Sell) has given good
# momentum. The page lists the top F&O gainers (left) and losers (right) - frozen
# at 09:30 by default - with a low-volume-breakout badge on each row, plus all
# the Dashboard's chips and its Enter / Chart buttons. Read-only except the Enter
# button, which uses the same manual-entry path as the Dashboard.
# ---------------------------------------------------------------------------
LOWVOL_MIN_START = "09:30"        # the low-volume candle must START at or after this time
LOWVOL_SNAPSHOT_AT = "09:30"      # the gainers / losers list is frozen at this time
LOWVOL_SNAPSHOT_LATEST = "09:40"  # a snapshot is only taken if the server is up by this time
_lowvol_cache: dict = {}          # symbol -> (5-min slot, closed candles of today)
_lowvol_lock = threading.Lock()


def _lowvol_snapshot_key(date_str: str) -> str:
    return f"lowvol_snapshot_{date_str}"


def _lowvol_load_snapshot(date_str: str) -> dict | None:
    raw = get_setting(_lowvol_snapshot_key(date_str))
    if not raw:
        return None
    try:
        return json.loads(raw)
    except Exception:
        return None


def _lowvol_take_snapshot(token: str, date_str: str, force: bool = False) -> dict | None:
    """Freezes today's top F&O gainers / losers (rank, % and price at this moment)."""
    if not force:
        have = _lowvol_load_snapshot(date_str)
        if have:
            return have
    data = get_fno_movers_cached(token)
    if not data or (not data.get("gainers") and not data.get("losers")):
        return None
    snap = {
        "taken_at": (datetime.utcnow() + IST_OFFSET).strftime("%H:%M"),
        "as_of": data.get("as_of"),
        "gainers": [{"symbol": r["symbol"], "rank": r["rank"], "pct": r["pct"], "ltp": r["ltp"]} for r in data.get("gainers", [])],
        "losers": [{"symbol": r["symbol"], "rank": r["rank"], "pct": r["pct"], "ltp": r["ltp"]} for r in data.get("losers", [])],
    }
    set_setting(_lowvol_snapshot_key(date_str), json.dumps(snap, separators=(",", ":")))
    return snap


def _lowvol_snapshot_loop() -> None:
    while True:
        try:
            now = datetime.utcnow() + IST_OFFSET
            hm = now.strftime("%H:%M")
            if now.weekday() < 5 and LOWVOL_SNAPSHOT_AT <= hm <= LOWVOL_SNAPSHOT_LATEST:
                token = get_setting("upstox_access_token")
                today = now.strftime("%Y-%m-%d")
                if token and not _lowvol_load_snapshot(today):
                    _lowvol_take_snapshot(token, today)
        except Exception as e:
            print(f"[lowvol] snapshot loop: {type(e).__name__}: {e}", flush=True)
        try:
            _lowvol_auto_tick()
        except Exception as e:
            print(f"[lowvol] auto tick: {type(e).__name__}: {e}", flush=True)
        time.sleep(10)


_lowvol_thread_started = False


def ensure_lowvol_snapshot_loop_started() -> None:
    global _lowvol_thread_started
    if _lowvol_thread_started:
        return
    _lowvol_thread_started = True
    threading.Thread(target=_lowvol_snapshot_loop, daemon=True, name="lowvol-snapshot").start()


def _lowvol_closed_candles(symbol: str, token: str, slot: str, now_min: int, today: str) -> list | None:
    """Today's CLOSED 5-min candles (with volume) for one symbol, cached per 5-minute slot."""
    hit = _lowvol_cache.get(symbol)
    if hit and hit[0] == slot:
        return hit[1]
    key = get_instrument_key(symbol)
    if not key:
        return hit[1] if hit else None
    try:
        raw = _vol_fetch_candles(
            f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(key, safe='|')}/minutes/5", token)
    except Exception as e:
        print(f"[lowvol] {symbol}: candles failed: {type(e).__name__}: {e}", flush=True)
        return hit[1] if hit else None
    closed = []
    for c in raw:
        ts = str(c[0])
        if ts[:10] != today:
            continue
        hm = ts[11:16]
        if int(hm[:2]) * 60 + int(hm[3:]) + 5 > now_min:     # still forming
            continue
        closed.append({"hm": hm, "o": float(c[1]), "h": float(c[2]), "l": float(c[3]), "c": float(c[4]), "v": float(c[5] or 0)})
    if len(_lowvol_cache) > 400:
        _lowvol_cache.clear()
    _lowvol_cache[symbol] = (slot, closed)
    return closed


def _lowvol_analyze(closed: list | None, side: str, ltp: float | None) -> dict:
    """The low-volume-breakout reading for one stock. side = 'Buy' (Top Gainer) or 'Sell' (Top Loser).
    state: breakout (a candle CLOSED beyond the low-volume candle's high/low, in the mover's direction),
    waiting (low-volume candle found, no close beyond either side yet), failed (a candle closed beyond the
    OPPOSITE side first), none (no valid low-volume candle yet)."""
    out: dict = {"state": "none"}
    if not closed or len(closed) < 4:
        out["note"] = "Too early - fewer than 4 closed 5-min candles"
        return out
    vols = [c["v"] for c in closed]
    cand = [i for i, v in enumerate(vols) if v > 0]
    if not cand:
        out["note"] = "No volume data"
        return out
    mi = min(cand, key=lambda i: (vols[i], -i))          # lowest volume of the day so far; a tie -> the later candle
    lv = closed[mi]
    if lv["hm"] < LOWVOL_MIN_START:
        out["note"] = f"Day's lowest-volume candle is {lv['hm']} (before {LOWVOL_MIN_START})"
        return out
    avg = sum(vols) / len(vols)
    buy = side == "Buy"
    level = lv["h"] if buy else lv["l"]
    stop = lv["l"] if buy else lv["h"]
    out.update({
        "state": "waiting", "lv_time": lv["hm"], "lv_volume": int(lv["v"]),
        "lv_vs_avg": round(lv["v"] / avg, 2) if avg > 0 else None,
        "level": round(level, 2), "stop": round(stop, 2),
        # the low-volume candle is ALSO an inside bar (high <= the previous candle's high and low >= its low, the same rule
        # as the 5-min chart): shown as an "IB" tag on the Low Volume tab and split out in the Low Volume research
        "lv_ib": bool(mi >= 1 and lv["h"] <= closed[mi - 1]["h"] and lv["l"] >= closed[mi - 1]["l"]),
    })
    after = closed[mi + 1:]
    for k, c in enumerate(after):
        beyond = c["c"] > lv["h"] if buy else c["c"] < lv["l"]
        opposite = c["c"] < lv["l"] if buy else c["c"] > lv["h"]
        if beyond:
            out.update({
                "state": "breakout", "bo_time": c["hm"], "bo_close": round(c["c"], 2),
                "bo_vol_x": round(c["v"] / lv["v"], 1) if lv["v"] > 0 else None,
                "bo_ago": len(after) - 1 - k,            # closed candles since the breakout candle
            })
            break
        if opposite:
            out.update({"state": "failed", "fail_time": c["hm"]})
            break
    ref = ltp if ltp else (closed[-1]["c"] if closed else None)
    if ref:
        out["move_pct"] = round(((ref - level) / level * 100.0) * (1 if buy else -1), 2) if level else None
        if out["state"] == "waiting":
            out["live_break"] = (ref > level) if buy else (ref < level)
    return out


def _lowvol_trade_info(symbol: str, side: str, token: str | None):
    """(info, why) for the Enter button: the stock's low-volume candle right now -> {stop, level, time}. The stop is the
    candle's low for a Buy and its high for a Sell (the same 'Stop level' the Low Volume badge shows)."""
    if not token:
        return None, "no Upstox token"
    now_ist = datetime.utcnow() + IST_OFFSET
    eff = now_ist - timedelta(seconds=3)
    closed = _lowvol_closed_candles(symbol, token, _fno_movers_slot(now_ist), eff.hour * 60 + eff.minute, now_ist.strftime("%Y-%m-%d"))
    a = _lowvol_analyze(closed, side, None)
    if a.get("stop") is None:
        return None, a.get("note") or "none found"
    return {"stop": a["stop"], "level": a["level"], "time": a.get("lv_time")}, None


_lv_candle_cache: dict = {}
LV_STOP_SETTLE_SEC = 20      # a 5-min candle counts as closed only this long after it ends (Upstox can still revise the close just after)
LV_STOP_CONFIRM_SEC = 11     # a stop-breaching close must be read again at least this long after the first read (> the 10 s fetch cache) and match
_lv_stop_confirm: dict = {}  # (symbol, candle start) -> (first seen epoch, close seen)


def _lv_closed_5m(symbol: str, token: str) -> list:
    """[(candle start IST, close)] of today's COMPLETED 5-minute candles of the stock. A candle counts as completed only
    LV_STOP_SETTLE_SEC seconds after it ends, so a provisional close read right at the boundary is never used. Cached 10 s
    (not per 5-minute slot), so a candle that has just settled is picked up on the next pass."""
    hit = _lv_candle_cache.get(symbol)
    if hit and time.time() - hit[0] < 10:
        return hit[1]
    key = get_instrument_key(symbol)
    if not key:
        return []
    raw = _vol_fetch_candles(f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(key, safe='|')}/minutes/5", token)
    now_ist = datetime.utcnow() + IST_OFFSET
    today = now_ist.strftime("%Y-%m-%d")
    out = []
    for c in raw:
        st = _to_naive_ist(str(c[0]))
        if st.strftime("%Y-%m-%d") != today or st + timedelta(minutes=5, seconds=LV_STOP_SETTLE_SEC) > now_ist:     # other day / still forming or not settled
            continue
        out.append((st, float(c[4])))
    _lv_candle_cache[symbol] = (time.time(), out)
    return out


LV_R_TARGETS = [0.5, 1.0, 1.5, 2.0, 3.0]           # research: targets as multiples of the stop distance (R)
LV_R_BANDS = [(0.0, 0.3), (0.3, 0.5), (0.5, 0.8), (0.8, 999.0)]   # research: stop distance bands (% of the stock's price)


def _lv_target_cfg() -> dict:
    """Low Volume target (Settings). r = target as a multiple of the stop distance (0 = OFF, the default), sides = which
    side gets it (sell / buy / both), min_stop / max_stop = only attach it when the stop distance (% of the stock's
    price) is inside this band (0 = no limit). Read when a trade opens, so changing it never touches open trades."""
    def num(key: str) -> float:
        try:
            return max(0.0, float(get_setting(key, "0") or 0))
        except (TypeError, ValueError):
            return 0.0
    sides = get_setting("lv_target_sides", "sell") or "sell"
    return {"r": min(10.0, num("lv_target_r")), "sides": sides if sides in ("both", "buy", "sell") else "sell",
            "min_stop": num("lv_target_min_stop"), "max_stop": num("lv_target_max_stop")}


def _lv_target_price(side: str, entry: float | None, stop: float | None) -> float | None:
    """Target price on the STOCK = entry +/- R x (distance to the stop). None when the target is OFF, the side is not
    covered, the stop distance is outside the band, or the stop is on the wrong side of the entry. Pure apart from settings."""
    cfg = _lv_target_cfg()
    if cfg["r"] <= 0 or not entry or entry <= 0 or stop is None:
        return None
    buy = side == "Buy"
    if (cfg["sides"] == "sell" and buy) or (cfg["sides"] == "buy" and not buy):
        return None
    risk = (entry - stop) if buy else (stop - entry)
    if risk <= 0:
        return None
    risk_pct = risk / entry * 100.0
    if (cfg["min_stop"] and risk_pct < cfg["min_stop"]) or (cfg["max_stop"] and risk_pct > cfg["max_stop"]):
        return None
    return round(entry + cfg["r"] * risk if buy else entry - cfg["r"] * risk, 2)


_lv_tgt_px_cache: dict = {}


def _lv_target_hit_reason(symbol: str, direction: str, target: float, token: str | None, tag: str = "Low Volume target") -> str | None:
    """Exit reason when the STOCK's live price has reached the Low Volume target (at or above it for a Buy, at or below
    it for a Sell). Uses the WebSocket price, else an LTP call cached for 4 s. None otherwise."""
    key = get_instrument_key(symbol)
    if not key:
        return None
    price = get_ws_price(key)
    if price is None and token:
        hit = _lv_tgt_px_cache.get(key)
        if hit and time.time() - hit[0] < 4:
            price = hit[1]
        else:
            price = get_ltp(key, token)
            _lv_tgt_px_cache[key] = (time.time(), price)
    if price is None:
        return None
    buy = direction == "Buy"
    if (buy and price >= target) or ((not buy) and price <= target):
        return f"{tag}: stock {price:g} reached {target:g}"
    return None


IB_LOOKBACK = 3          # an inside-bar break counts if its breakout candle is one of the last this many closed candles


def _analytics_view() -> dict:
    """What the Settings page may show about the Analytics token: never the token, only whether it is saved, its last 4
    characters, its expiry date and whether it is switched on."""
    cfg = _analytics_cfg()
    exp = cfg["exp"]
    return {"saved": bool(cfg["token"]), "enabled": cfg["enabled"], "funds": cfg["funds"], "last4": cfg["token"][-4:] if cfg["token"] else "",
            "expires": (datetime.utcfromtimestamp(exp) + IST_OFFSET).strftime("%Y-%m-%d") if exp else ""}


def _ib_cfg() -> dict:
    """Inside-bar stop for Index page alert trades (Settings). enabled = the rule is used (default ON); r = target as a
    multiple of the stop distance (default 2 = risk:reward 1:2, 0 = no target); max_stop = skip the rule when the stop
    is farther than this % of the stock's price (0 = no limit). Read when a trade opens."""
    def num(key: str, d: str) -> float:
        try:
            return max(0.0, float(get_setting(key, d) or d))
        except (TypeError, ValueError):
            return float(d)
    return {"enabled": (get_setting("ib_stop_enabled", "true") or "true") == "true", "r": min(10.0, num("ib_target_r", "2")),
            "max_stop": num("ib_max_stop", "0")}


def _ib_find_levels(candles: list, side: str, lookback: int = IB_LOOKBACK) -> dict | None:
    """candles: today's CLOSED 5-min candles [{hm, o, h, l, c, v}] oldest first. Finds the most recent inside bar whose
    NEXT candle (the breakout candle, one of the last `lookback` closed candles) closed beyond it - above its high for a
    Buy, below its low for a Sell. An inside bar = high <= the previous candle's high AND low >= its low (the same rule as
    the 5-min chart). Returns {stop, level, time, bo_time}: stop = the inside bar's low (Buy) / high (Sell). Pure function."""
    buy = side == "Buy"
    n = len(candles)
    for j in range(n - 1, max(1, n - lookback) - 1, -1):
        if j < 2:
            break
        bo, ib, mother = candles[j], candles[j - 1], candles[j - 2]
        if not (ib["h"] <= mother["h"] and ib["l"] >= mother["l"]):
            continue
        if (buy and bo["c"] > ib["h"]) or ((not buy) and bo["c"] < ib["l"]):
            return {"stop": ib["l"] if buy else ib["h"], "level": ib["h"] if buy else ib["l"], "time": ib["hm"], "bo_time": bo["hm"]}
    return None


_ib_decisions: deque = deque(maxlen=200)     # newest last: why each alert trade did / did not get the inside-bar stop


def _ib_note(symbol: str, side: str, outcome: str, detail: str = "", candles: list | None = None) -> None:
    """Records one inside-bar decision (shown at /api/ib-stop-log and printed to the app log). Never raises."""
    try:
        last = [f"{c['hm']} O{c['o']:g} H{c['h']:g} L{c['l']:g} C{c['c']:g}" for c in (candles or [])[-5:]]
        _ib_decisions.append({"time": (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S"), "symbol": symbol, "side": side,
                              "outcome": outcome, "detail": detail, "last_closed_candles": last})
        print(f"[ib-stop] {symbol} {side}: {outcome} {detail}", flush=True)
    except Exception:
        pass


@app.route("/api/ib-stop-log")
def api_ib_stop_log():
    """The last 200 inside-bar stop decisions since the app started (newest first): which alerts got the stop and, when
    one did not, why - with the last closed 5-min candles the app saw."""
    return jsonify({"count": len(_ib_decisions), "decisions": list(_ib_decisions)[::-1]})


def _ib_trade_info(symbol: str, side: str, token: str | None) -> dict | None:
    """The inside-bar stop for an Index page alert trade, or None (then the trade runs the normal exit strategy).
    Fetches the stock's 5-min candles (retrying briefly when the alert arrives within seconds of the candle close and
    the breakout candle is not published yet), checks the stop is on the right side of the live price and inside the
    optional max-distance limit, and returns {stop, level, time, bo_time, entry_px, risk_pct}."""
    cfg = _ib_cfg()
    if not cfg["enabled"] or not token:
        return None
    key = get_instrument_key(symbol)
    if not key:
        _ib_note(symbol, side, "NOT USED", "no instrument key for this symbol")
        return None
    closed = []
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    found = None
    for attempt in range(3):
        try:
            raw = _vol_fetch_candles(f"https://api.upstox.com/v3/historical-candle/intraday/{urllib.parse.quote(key, safe='|')}/minutes/5", token)
        except Exception as e:
            _ib_note(symbol, side, "NOT USED", f"candles could not be fetched ({type(e).__name__}: {e})")
            return None
        now_ist = datetime.utcnow() + IST_OFFSET
        eff = now_ist - timedelta(seconds=3)
        closed = []
        for c in raw:
            ts = str(c[0])
            if ts[:10] != today:
                continue
            hm = ts[11:16]
            if int(hm[:2]) * 60 + int(hm[3:]) + 5 > eff.hour * 60 + eff.minute:     # still forming
                continue
            closed.append({"hm": hm, "o": float(c[1]), "h": float(c[2]), "l": float(c[3]), "c": float(c[4]), "v": float(c[5] or 0)})
        found = _ib_find_levels(closed, side)
        since_boundary = (now_ist.minute % 5) * 60 + now_ist.second
        if found or since_boundary > 45 or attempt == 2:
            break
        time.sleep(2.5)                                  # just after a candle boundary: the breakout candle may not be published yet
    if not found:
        _ib_note(symbol, side, "NOT USED", "no inside bar followed by a breakout candle that closed beyond it, in the last "
                 f"{IB_LOOKBACK} closed candles - normal exit strategy used", closed)
        return None
    px = get_ltp(key, token)
    if not px or px <= 0:
        _ib_note(symbol, side, "NOT USED", "stock price could not be read", closed)
        return None
    buy = side == "Buy"
    risk = (px - found["stop"]) if buy else (found["stop"] - px)
    if risk <= 0:
        _ib_note(symbol, side, "NOT USED", f"stop {found['stop']:g} is on the wrong side of the price {px:g} - normal exit strategy used", closed)
        return None
    risk_pct = risk / px * 100.0
    if cfg["max_stop"] and risk_pct > cfg["max_stop"]:
        _ib_note(symbol, side, "NOT USED", f"stop distance {risk_pct:.2f}% is above the max {cfg['max_stop']:g}% - normal exit strategy used", closed)
        return None
    _ib_note(symbol, side, "USED", f"stop {found['stop']:g} (inside bar {found['time']}, breakout {found['bo_time']}), price {px:g}, stop distance {risk_pct:.2f}%", closed)
    return {**found, "entry_px": px, "risk_pct": round(risk_pct, 2)}


def _ib_target_price(side: str, entry: float | None, stop: float | None) -> float | None:
    """Target on the STOCK = entry +/- R x (distance to the stop), R from Settings (0 = no target)."""
    r = _ib_cfg()["r"]
    if r <= 0 or not entry or entry <= 0 or stop is None:
        return None
    risk = (entry - stop) if side == "Buy" else (stop - entry)
    if risk <= 0:
        return None
    return round(entry + r * risk if side == "Buy" else entry - r * risk, 2)


def _lv_stop_hit_reason(symbol: str, direction: str, stop: float, lv_time: str | None, token: str | None,
                        entry_ist: datetime | None = None, what: str = "low-volume candle",
                        tag: str = "Low Volume stop") -> str | None:
    """Exit reason when a 5-minute candle of the STOCK has CLOSED beyond the Low Volume stop - below it for a Buy, above it
    for a Sell - among the candles that closed after the trade opened. A price that only touches the level inside a
    candle does not exit. None otherwise."""
    if not token:
        return None
    buy = direction == "Buy"
    for st, close in _lv_closed_5m(symbol, token):
        if entry_ist is not None and st + timedelta(minutes=5) <= entry_ist:
            continue                                      # that candle closed before this trade opened
        if (buy and close < stop) or ((not buy) and close > stop):
            # Confirmation: the breaching close must be read a second time, >= LV_STOP_CONFIRM_SEC later (a fresh fetch),
            # with the same value. A first sighting, or a close that changed in between, only (re)starts the clock.
            ck = (symbol, st.strftime("%Y-%m-%d %H:%M"), round(stop, 4))
            seen = _lv_stop_confirm.get(ck)
            if seen is None or abs(seen[1] - close) > 1e-6:
                _lv_stop_confirm[ck] = (time.time(), close)
                return None
            if time.time() - seen[0] < LV_STOP_CONFIRM_SEC:
                return None
            return (f"{tag}: {st.strftime('%H:%M')} 5-min candle closed {close:g} {'below' if buy else 'above'} {stop:g} "
                    f"({'low' if buy else 'high'} of the {lv_time or '?'} {what}), confirmed on a second read")
        else:
            _lv_stop_confirm.pop((symbol, st.strftime("%Y-%m-%d %H:%M"), round(stop, 4)), None)   # the close was revised back inside the stop
    return None


def _lowvol_sort_key(a: dict) -> tuple:
    lv = a.get("lowvol") or {}
    st = lv.get("state")
    if st == "breakout":
        return (0, lv.get("bo_ago", 99), a.get("rank", 99))
    if st == "waiting":
        return (1 if lv.get("live_break") else 2, 0, a.get("rank", 99))
    if st == "failed":
        return (3, 0, a.get("rank", 99))
    return (4, 0, a.get("rank", 99))


@app.route("/low-volume")
def low_volume_page():
    return render_template("lowvol.html", active_tab="lowvol",
                           today=(datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d"))


def _lowvol_compute(token: str, want: str = "snapshot", attach: bool = True) -> dict:
    """The page data. want = snapshot (the 09:30 list if one was taken today, else live) or live."""
    if not token:
        return {"status": "unavailable", "reason": "No Upstox access token saved yet."}
    now_ist = datetime.utcnow() + IST_OFFSET
    today = now_ist.strftime("%Y-%m-%d")
    live = get_fno_movers_cached(token)

    snap = _lowvol_load_snapshot(today) if want != "live" else None
    if snap:
        mode, lists, taken_at = "snapshot", snap, snap.get("taken_at")
    elif live:
        mode, lists, taken_at = "live", live, None
    else:
        return {"status": "unavailable",
                "reason": "Previous closes are still loading, or Upstox could not be reached - retrying"}
    note = None
    if want != "live" and not snap:
        note = f"No {LOWVOL_SNAPSHOT_AT} snapshot was saved today - showing the live top movers instead."

    eff = now_ist - timedelta(seconds=3)
    now_min = eff.hour * 60 + eff.minute
    slot = _fno_movers_slot(now_ist)
    syms = [r["symbol"] for r in lists.get("gainers", [])] + [r["symbol"] for r in lists.get("losers", [])]
    live_px = {r["symbol"]: r["ltp"] for r in (live or {}).get("gainers", []) + (live or {}).get("losers", [])}

    def _need(s):
        h = _lowvol_cache.get(s)
        return not (h and h[0] == slot)

    with _lowvol_lock:
        todo = [s for s in syms if _need(s)]
        if todo:
            with ThreadPoolExecutor(max_workers=5) as pool:
                list(pool.map(lambda s: _lowvol_closed_candles(s, token, slot, now_min, today), todo))

    prev_closes = _get_prev_closes(token) or {}

    def build(rows: list, side: str) -> list:
        out = []
        for r in rows:
            sym = r["symbol"]
            closed = (_lowvol_cache.get(sym) or (None, None))[1]
            px = live_px.get(sym) or (closed[-1]["c"] if closed else r.get("ltp"))
            pc = prev_closes.get(sym)
            pct_now = round((px - pc) / pc * 100.0, 2) if px and pc else r.get("pct")
            out.append({
                "id": None, "symbol": sym, "category": side, "rank": r["rank"],
                "snap_pct": r.get("pct"), "trigger_price": round(px, 2) if px else None,
                "pct_change_today": pct_now,
                "scan_name": "Top Gainer" if side == "Buy" else "Top Loser",
                "scan_names": ["Top Gainer" if side == "Buy" else "Top Loser"],
                "alert_name": ("Top Gainer" if side == "Buy" else "Top Loser") + f" #{r['rank']}",
                "triggered_at": (taken_at if mode == "snapshot" else (live or {}).get("as_of")) or "",
                "created_at": "", "sector": get_sector(sym),
                "lowvol": _lowvol_analyze(closed, side, live_px.get(sym)),
            })
        return out

    gainers, losers = build(lists.get("gainers", []), "Buy"), build(lists.get("losers", []), "Sell")
    both = gainers + losers
    try:
        if not attach:
            raise StopIteration
        _attach_volume_readings(both, token, True)
        _attach_sector_0925(both, today, token)
        _attach_sector_flow(both, today)
        _attach_daily_ib(both, today, token)
        _attach_ib5_lowvol(both, today, token)
        _attach_fno_rank(both, token, True)
        _attach_oi_trend(both, token, True)
        _attach_fut_spot(both, True)
        _attach_lot_value(both)
        _attach_range16(both, token)
    except StopIteration:
        pass
    except Exception as e:
        print(f"[lowvol] attach failed: {type(e).__name__}: {e}", flush=True)
    gainers.sort(key=_lowvol_sort_key)
    losers.sort(key=_lowvol_sort_key)
    return {
        "status": "ok", "mode": mode, "snapshot_at": taken_at, "note": note,
        "as_of": (live or {}).get("as_of"), "market_open": _is_market_hours_ist(),
        "gainers": gainers, "losers": losers,
    }


@app.route("/api/lowvol")
def api_lowvol():
    return jsonify(_lowvol_compute(get_setting("upstox_access_token"), request.args.get("list", "snapshot")))



# ---- Low Volume auto-entry (OFF by default; switch is on the Low Volume page) ----
# A row that turns into a fresh LV Breakout is entered through the same entry path as
# every other trade (paper or live, per the current Paper/Live setting). Every signal,
# taken or skipped, is logged with the reason so the setup can be reviewed afterwards.
LOWVOL_AUTO_DEFAULTS = {"max_age": 1.0, "max_chase_pct": 0.5, "min_bo_vol_x": 1.5}


def _lowvol_auto_cfg() -> dict:
    cfg = {"enabled": (get_setting("lowvol_auto_enabled", "0") or "0") == "1"}
    for k, d in LOWVOL_AUTO_DEFAULTS.items():
        try:
            cfg[k] = float(get_setting(f"lowvol_auto_{k}", "") or d)
        except (TypeError, ValueError):
            cfg[k] = d
    return cfg


def _lowvol_signals_load(date_str: str) -> dict:
    try:
        return json.loads(get_setting(f"lowvol_signals_{date_str}", "") or "{}")
    except Exception:
        return {}


def _lowvol_volume_rule(sym: str, side: str, price: float, token: str):
    """The Settings 'Volume entry rule' (only enter when volume is Strong), applied the same way the
    Chartink path applies it. Returns (skip_reason or None, (label, ratio, asof) or None)."""
    reading = _build_volume_reading(sym, token)
    _vol_reading_cache[sym] = reading
    if reading.get("status") != "ok":
        r = f"Volume entry rule: no usable volume reading ({reading.get('status')})"
        _log_volume_entry_decision(sym, side, "skipped", r)
        return r, None
    sd = reading["buy" if side == "Buy" else "sell"]
    label, ratio = sd.get("label"), sd.get("ratio")
    age = ((datetime.utcnow() + IST_OFFSET) - (reading["candle_start_ist"] + timedelta(minutes=5))).total_seconds() / 60.0
    if age > _VOL_ENTRY_MAX_READING_AGE_MINUTES:
        r = f"Volume entry rule: volume reading is stale (as of {reading['asof']})"
        _log_volume_entry_decision(sym, side, "skipped", r)
        return r, None
    if label != "Strong":
        r = f"Volume entry rule: volume {label} ({ratio}x), not Strong"
        _log_volume_entry_decision(sym, side, "skipped", r)
        _log_volume_alert(sym, side, price, label, ratio, reading["asof"], "SKIPPED")
        return r, None
    _auto_pick_context[(sym.upper(), side)] = (time.time(), label, ratio)
    return None, (label, ratio, reading["asof"])


def _lowvol_auto_tick() -> None:
    cfg = _lowvol_auto_cfg()
    if not cfg["enabled"]:
        return
    now = datetime.utcnow() + IST_OFFSET
    if now.weekday() >= 5 or not ("09:30" <= now.strftime("%H:%M") < DERIVATIVES_CLOSE_HHMM):
        return
    if new_entry_blocked_by_clock():
        return
    token = get_setting("upstox_access_token")
    d = _lowvol_compute(token, "snapshot", attach=False)
    if d.get("status") != "ok":
        return
    today = now.strftime("%Y-%m-%d")
    seen = _lowvol_signals_load(today)
    changed = False
    rows = [r for r in d["gainers"] + d["losers"] if (r.get("lowvol") or {}).get("state") == "breakout"]
    for r in sorted(rows, key=lambda x: x["lowvol"].get("bo_ago", 99)):
        lv, sym, side = r["lowvol"], r["symbol"], r["category"]
        sig = f"{sym}|{lv['bo_time']}"
        if sig in seen:
            continue
        price, move, why = r.get("trigger_price") or 0.0, lv.get("move_pct"), None
        key = get_instrument_key(sym)
        ltp = get_ltp(key, token) if key else None
        if ltp:
            price = float(ltp)
            lvl = lv["level"]
            move = round(((price - lvl) / lvl * 100.0) * (1 if side == "Buy" else -1), 2) if lvl else move
        if lv.get("bo_ago", 99) > cfg["max_age"]:
            why = f"Stale - breakout candle was {lv.get('bo_ago')} candle(s) ago (max {cfg['max_age']:g})"
        elif move is not None and move > cfg["max_chase_pct"]:
            why = f"Stretched - price is {move}% past the break level (max {cfg['max_chase_pct']:g}%)"
        elif lv.get("bo_vol_x") is None or lv["bo_vol_x"] < cfg["min_bo_vol_x"]:
            why = f"Weak breakout volume {lv.get('bo_vol_x')}x (min {cfg['min_bo_vol_x']:g}x)"
        # The same Settings switches the Chartink webhook path checks before it opens a trade.
        if not why:
            if side == "Buy" and not get_buy_alerts_enabled():
                why = "Buy alerts are switched off in Settings"
            elif side == "Sell" and not get_sell_alerts_enabled():
                why = "Sell alerts are switched off in Settings"
            elif not is_after_entry_time_filter():
                why = "Before the entry-time filter in Settings"
        vol_ctx = None
        if not why and get_volume_entry_enabled():
            why, vol_ctx = _lowvol_volume_rule(sym, side, price, token)
        taken = False
        if not why:
            if price <= 0:
                why = "No price available"
            else:
                taken, why = _open_trade_if_free(sym, side, price, alert_name="Low Volume breakout",
                                                 scan_name="Low Volume Scanner",
                                                 lv_info={"stop": lv.get("stop"), "level": lv.get("level"), "time": lv.get("lv_time")})
                why = why or "Trade opened"
                if vol_ctx:
                    _log_volume_alert(sym, side, price, vol_ctx[0], vol_ctx[1], vol_ctx[2],
                                      "ENTERED" if taken else "STRONG_NOT_TAKEN")
                    _log_volume_entry_decision(sym, side, "ENTERED" if taken else "skipped",
                                               f"Strong {vol_ctx[1]}x as of {vol_ctx[2]}" + ("" if taken else f" but {why}"))
        seen[sig] = {"at": now.strftime("%H:%M:%S"), "symbol": sym, "side": side, "bo_time": lv["bo_time"],
                     "price": round(price, 2), "bo_vol_x": lv.get("bo_vol_x"), "move_pct": move,
                     "decision": "TAKEN" if taken else "SKIPPED", "reason": why}
        changed = True
        print(f"[lowvol-auto] {sym} {side} {lv['bo_time']}: {seen[sig]['decision']} - {why}", flush=True)
    if changed:
        set_setting(f"lowvol_signals_{today}", json.dumps(seen, separators=(",", ":")))


@app.route("/api/lowvol/auto", methods=["GET", "POST"])
def api_lowvol_auto():
    if request.method == "POST":
        b = request.get_json(silent=True) or {}
        if "enabled" in b:
            set_setting("lowvol_auto_enabled", "1" if b["enabled"] else "0")
        for k, d in LOWVOL_AUTO_DEFAULTS.items():
            if k in b:
                try:
                    v = float(b[k])
                except (TypeError, ValueError):
                    return jsonify({"status": "error", "message": f"{k} must be a number"}), 400
                if v < 0:
                    return jsonify({"status": "error", "message": f"{k} cannot be negative"}), 400
                set_setting(f"lowvol_auto_{k}", str(v))
    today = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    sigs = sorted(_lowvol_signals_load(today).values(), key=lambda x: x.get("at", ""), reverse=True)
    return jsonify({"status": "ok", "config": _lowvol_auto_cfg(), "signals": sigs})


# ---- Nifty range from India VIX: VIX / 16 = the expected one-day move in % (one standard deviation) ----
_nifty_range_cache: dict = {"at": 0.0, "key": None, "data": None}
NIFTY_KEY, VIX_KEY = "NSE_INDEX|Nifty 50", "NSE_INDEX|India VIX"


def _index_daily_closes(key: str, token: str, today: str) -> list:
    frm = (datetime.strptime(today, "%Y-%m-%d") - timedelta(days=12)).strftime("%Y-%m-%d")
    raw = _vol_fetch_candles(
        f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}/days/1/{today}/{frm}", token)
    return [(str(c[0])[:10], float(c[4])) for c in raw if c[4]]


@app.route("/api/nifty-range")
def api_nifty_range():
    """Expected Nifty range from India VIX. Before the close (or on a weekend) it is the range for the next/current
    session from the last COMPLETED session's Nifty close and VIX; after 15:40 on a trading day it uses today's close
    and VIX, i.e. tomorrow's range. Same formula as close x VIX / 1600."""
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"status": "unavailable", "reason": "No Upstox access token saved yet."})
    now = datetime.utcnow() + IST_OFFSET
    today = now.strftime("%Y-%m-%d")
    after_close = now.weekday() < 5 and now.strftime("%H:%M") >= "15:40"
    ck = (today, after_close)
    if _nifty_range_cache["key"] == ck and _nifty_range_cache["data"] and time.time() - _nifty_range_cache["at"] < 120:
        return jsonify(_nifty_range_cache["data"])
    try:
        out = {}
        for name, key in (("nifty", NIFTY_KEY), ("vix", VIX_KEY)):
            closes = _index_daily_closes(key, token, today)
            done = [c for c in closes if c[0] < today]
            if after_close:
                live = get_ltp(key, token)
                if live:
                    out[name] = (today, float(live))
                    continue
                todays = [c for c in closes if c[0] == today]
                if todays:
                    out[name] = todays[-1]
                    continue
            if not done:
                return jsonify({"status": "unavailable", "reason": f"No daily close found for {name.upper()} ({key})"})
            out[name] = done[-1]
        nifty_date, nifty = out["nifty"]
        vix_date, vix = out["vix"]
        pct = vix / 16.0
        pts = nifty * pct / 100.0
        data = {"status": "ok",
                "basis": "Tomorrow's range (from today's close)" if after_close else "Next session range (from the last completed close)",
                "nifty": round(nifty, 2), "nifty_date": nifty_date, "vix": round(vix, 2), "vix_date": vix_date,
                "pct": round(pct, 3), "points": round(pts, 1),
                "upper": round(nifty + pts, 1), "lower": round(nifty - pts, 1),
                "upper15": round(nifty + 1.5 * pts, 1), "lower15": round(nifty - 1.5 * pts, 1),
                "as_of": now.strftime("%H:%M")}
        _nifty_range_cache.update({"at": time.time(), "key": ck, "data": data})
        return jsonify(data)
    except Exception as e:
        print(f"[nifty-range] failed: {type(e).__name__}: {e}", flush=True)
        return jsonify({"status": "unavailable", "reason": f"Could not fetch Nifty / India VIX from Upstox ({type(e).__name__})"})


@app.route("/api/lowvol/snapshot", methods=["POST"])
def api_lowvol_snapshot():
    """Saves the CURRENT top gainers / losers as today's list (for a day the 09:30 one was missed)."""
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"status": "error", "message": "No Upstox access token saved yet."}), 400
    snap = _lowvol_take_snapshot(token, (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d"), force=True)
    if not snap:
        return jsonify({"status": "error", "message": "Top movers are not available right now."}), 502
    return jsonify({"status": "ok", "taken_at": snap["taken_at"]})


@app.route("/api/lowvol/enter", methods=["POST"])
def api_lowvol_enter():
    """The Enter button on the Low Volume page: same checks and same entry path as the Dashboard's manual Enter,
    for a stock that is not an alert row (so it comes by symbol + side, not by alert id)."""
    body = request.get_json(silent=True) or {}
    symbol = (body.get("symbol") or "").strip().upper()
    category = body.get("category")
    if not symbol or category not in ("Buy", "Sell"):
        return jsonify({"status": "error", "message": "Symbol and Buy/Sell are required"}), 400
    _auto_exit = get_auto_exit_time()
    if _auto_exit and _ist_hhmm() >= _auto_exit:
        return jsonify({"status": "error",
                        "message": f"Auto-exit time ({_auto_exit} IST) has passed - a trade opened now would be closed again immediately."}), 409
    with get_db() as conn:
        already_open = conn.execute(
            "SELECT id FROM paper_trades WHERE status = 'OPEN' OR live_status IN ('OPEN', 'PENDING', 'ENTERING') LIMIT 1"
        ).fetchone()
    if already_open:
        return jsonify({"status": "error", "message": "A trade is already open - exit it first before manually entering another"}), 409
    token = get_setting("upstox_access_token")
    price_val = 0.0
    key = get_instrument_key(symbol)
    if token and key:
        ltp = get_ltp(key, token)
        price_val = float(ltp) if ltp else 0.0
    if price_val <= 0:
        try:
            price_val = float(body.get("price") or 0)
        except (TypeError, ValueError):
            price_val = 0.0
    if price_val <= 0:
        return jsonify({"status": "error", "message": "Could not get a price for this stock"}), 400
    lv_info, lv_why = _lowvol_trade_info(symbol, category, token)
    if not lv_info:
        return jsonify({"status": "error",
                        "message": f"No low-volume candle yet ({lv_why}) - its low is the stop of a Low Volume trade, so there is nothing to set it from."}), 422
    created, skip_reason = _open_trade_if_free(symbol, category, price_val, alert_name="Low Volume breakout",
                                               scan_name="Low Volume Scanner", lv_info=lv_info)
    if not created:
        return jsonify({"status": "error", "message": skip_reason or "Entry was skipped"}), 422
    return jsonify({"status": "ok", "symbol": symbol, "category": category})


@app.route("/clear", methods=["POST"])
def clear_alerts():
    with get_db() as conn:
        conn.execute("DELETE FROM alerts")
        conn.commit()
    return redirect(url_for("index"))


def attach_stop_info(open_trades: list[dict], access_token: str | None) -> None:
    """Adds a human-readable 'stop_info' string (and 'atr_value' when
    relevant) to each open trade, showing exactly where its stop actually
    sits right now - not just the exit_reason that appears after the fact
    once it's hit. Strategy-aware: reads the same fields/logic
    run_paper_trade_check uses to decide exits, so this is a live view of
    the real stop, not an approximation. For ATR_TRAIL specifically, this
    also does a fresh ATR calculation off the latest candles (one extra
    Upstox call per open trade using that strategy - never more than one,
    since only a single position is open at a time in this app)."""
    for t in open_trades:
        strategy = t.get("strategy") or "EMA"
        entry = t.get("entry_price")
        if not entry:
            t["stop_info"] = None
            t["atr_value"] = None
            continue

        if isinstance(strategy, str) and strategy.startswith("LAB:"):
            t["stop_info"] = _lab_stop_info(t)
            t["atr_value"] = None
            continue

        if strategy in ("LV_STOP", "IB_STOP"):
            if t.get("lv_stop") is not None:
                buy = t.get("direction") == "Buy"
                t["stop_info"] = (f"{'IB' if strategy == 'IB_STOP' else 'LV'} stop: exit if a 5m candle closes {'below' if buy else 'above'} {t['lv_stop']:g} "
                                  f"({'low' if buy else 'high'} of {t.get('lv_candle_time') or '?'} candle)"
                                  + (f"; target {t['lv_target']:g} on the stock" if t.get("lv_target") else ""))
            else:
                t["stop_info"] = None
            t["atr_value"] = None
            continue

        if strategy == "HALF_HALF_HARD4":
            stop_pct = 0.0 if t.get("target1_hit_time") else -2.0
            stop_price = entry * (1 + stop_pct / 100)
            t["stop_info"] = f"{'Breakeven' if stop_pct == 0 else 'Stop'}: {stop_pct:+.1f}% ({stop_price:.2f})"
            t["atr_value"] = None

        elif strategy == "TRAIL_FROM_2":
            trail_high = t.get("trail_high_pct")
            stop_pct = -2.0 if trail_high is None else round(trail_high - 0.2, 2)
            stop_price = entry * (1 + stop_pct / 100)
            t["stop_info"] = f"{'Stop' if trail_high is None else 'Trail stop'}: {stop_pct:+.2f}% ({stop_price:.2f})"
            t["atr_value"] = None

        elif strategy in ("FULL_AT_2", "FULL_AT_4"):
            stop_price = entry * 0.98
            t["stop_info"] = f"Stop: -2.0% ({stop_price:.2f})"
            t["atr_value"] = None

        elif strategy == "ATR_TRAIL":
            trail_high = t.get("trail_high_pct")
            if trail_high is not None:
                # Past +2% - in the plain 0.5%-step trailing phase.
                stop_pct = round(trail_high - 0.5, 2)
                stop_price = entry * (1 + stop_pct / 100)
                t["stop_info"] = f"Trail stop: {stop_pct:+.2f}% ({stop_price:.2f})"
                t["atr_value"] = None
            else:
                # Still in the ATR phase - recompute live off fresh candles.
                current_atr = None
                instrument_key = t.get("paper_instrument_key")
                if instrument_key and access_token:
                    try:
                        candles = get_5min_candles_with_warmup(instrument_key, access_token)
                        atr_series = calculate_atr(candles, get_atr_period())
                        current_atr = atr_series[-1] if atr_series else None
                    except Exception:
                        current_atr = None
                if current_atr is None:
                    t["stop_info"] = "Stop: -2.0% (ATR warming up)"
                    t["atr_value"] = None
                else:
                    last_price = t.get("last_checked_price")
                    peak_price = t.get("atr_trail_peak_price") or entry
                    if last_price is not None:
                        peak_price = max(peak_price, last_price)
                    atr_mult = get_atr_multiplier()
                    stop_price = peak_price - (current_atr * atr_mult)
                    stop_price = max(stop_price, entry * 0.98)  # never display looser than the -2% floor
                    stop_pct = round((stop_price / entry - 1) * 100, 2)
                    t["atr_value"] = round(current_atr, 2)
                    t["stop_info"] = f"ATR stop: {stop_price:.2f} ({stop_pct:+.2f}%)"

        elif strategy in ("EMA_SPOT_TRAIL", "EMA_SPOT_PURE"):
            # Informational only - unlike the others, this isn't a single
            # stop price. Exit needs 2 consecutive spot candles closing
            # beyond the current 5-EMA, so show the live 5-EMA(low/high)
            # value as context, not something that fires the instant
            # price touches it.
            spot_ema_note = ""
            spot_key = t.get("symbol")
            if spot_key and access_token:
                try:
                    resolved_key = get_instrument_key(spot_key)
                    if resolved_key:
                        spot_candles = get_5min_candles_with_warmup(resolved_key, access_token)
                        if spot_candles:
                            series = [c[2] for c in spot_candles] if t.get("direction") == "Buy" else [c[1] for c in spot_candles]
                            ema_series = calculate_ema(series, 5)
                            current_ema = ema_series[-1] if ema_series else None
                            if current_ema is not None:
                                label = "EMA5(low)" if t.get("direction") == "Buy" else "EMA5(high)"
                                spot_ema_note = f" | spot {label}: {current_ema:.2f}"
                except Exception:
                    spot_ema_note = ""
            if strategy == "EMA_SPOT_TRAIL":
                stop_price = entry * 0.98
                t["stop_info"] = f"Stop: -2.0% ({stop_price:.2f}){spot_ema_note}"
            else:
                t["stop_info"] = f"No floor - pattern exit only{spot_ema_note}"
            t["atr_value"] = None

        elif strategy in ("JOAT_HYBRID", "JOAT_TEST_B", "JOAT_TEST_C"):
            # All three run off the underlying's price, not the option's -
            # recompute fresh off the latest spot candles, same pattern as
            # ATR_TRAIL/EMA_SPOT_TRAIL above, just using spot-scaled
            # thresholds (SPOT_FLOOR_PCT/SPOT_BOOK_PCT) instead of -2%/+2%.
            spot_entry = t.get("spot_entry_price")
            direction = t.get("direction")
            spot_candles = None
            spot_key = t.get("symbol")
            if spot_key and access_token:
                try:
                    resolved_key = get_instrument_key(spot_key)
                    if resolved_key:
                        spot_candles = get_5min_candles_with_warmup(resolved_key, access_token)
                except Exception:
                    spot_candles = None
            spot_last = spot_candles[-1][3] if spot_candles else None
            spot_pct = get_spot_pct_change(direction, spot_entry, spot_last)

            if spot_pct is None:
                t["stop_info"] = "Waiting for spot price data"
                t["atr_value"] = None
            elif strategy == "JOAT_HYBRID" and t.get("target1_hit_time"):
                # Post-book: breakeven protection + spot 5-EMA trail info.
                series = [c[2] for c in spot_candles] if direction == "Buy" else [c[1] for c in spot_candles]
                ema_series = calculate_ema(series, 5) if spot_candles else []
                current_ema = ema_series[-1] if ema_series else None
                ema_note = f" | spot EMA5: {current_ema:.2f}" if current_ema is not None else ""
                t["stop_info"] = f"Breakeven (spot 0%) + 5-EMA trail{ema_note}"
                t["atr_value"] = None
            elif strategy in ("JOAT_TEST_B", "JOAT_TEST_C") and t.get("trail_high_pct") is not None:
                series = [c[2] for c in spot_candles] if direction == "Buy" else [c[1] for c in spot_candles]
                ema_series = calculate_ema(series, 5) if spot_candles else []
                current_ema = ema_series[-1] if ema_series else None
                ema_note = f" | spot EMA5: {current_ema:.2f}" if current_ema is not None else ""
                t["stop_info"] = f"5-EMA (spot) trail only{ema_note}"
                t["atr_value"] = None
            else:
                # Pre-book/pre-threshold: ATR structural stop phase.
                atr_period = get_atr_period_c() if strategy == "JOAT_TEST_C" else get_atr_period()
                atr_mult = get_atr_multiplier_c() if strategy == "JOAT_TEST_C" else get_atr_multiplier()
                atr_series = calculate_atr(spot_candles or [], atr_period)
                current_atr = atr_series[-1] if atr_series else None
                if current_atr is None:
                    t["stop_info"] = f"Stop: {SPOT_FLOOR_PCT:g}% spot (ATR warming up)"
                    t["atr_value"] = None
                else:
                    prev_peak = t.get("spot_atr_trail_peak_price")
                    if direction == "Buy":
                        peak = max(prev_peak, spot_last) if prev_peak is not None else max(spot_entry, spot_last)
                        stop_price_spot = peak - (current_atr * atr_mult)
                    else:
                        peak = min(prev_peak, spot_last) if prev_peak is not None else min(spot_entry, spot_last)
                        stop_price_spot = peak + (current_atr * atr_mult)
                    t["atr_value"] = round(current_atr, 2)
                    t["stop_info"] = f"ATR structural stop (spot): {stop_price_spot:.2f}"

        elif strategy == "RSI_MOMENTUM":
            # Runs off the underlying, same fresh-fetch pattern as the
            # JOAT family above. Shows the live RSI/EMA reading and which
            # tuning (Deep ITM widening / mid-day tightening) is active
            # right now, not just the eventual exit_reason.
            direction = t.get("direction")
            spot_candles = None
            spot_key = t.get("symbol")
            if spot_key and access_token:
                try:
                    resolved_key = get_instrument_key(spot_key)
                    if resolved_key:
                        spot_candles = get_5min_candles_with_warmup(resolved_key, access_token)
                except Exception:
                    spot_candles = None
            if not spot_candles:
                t["stop_info"] = "Waiting for underlying candle data"
                t["atr_value"] = None
                t["rsi_value"] = None
                continue

            confirm_candles = get_rsi_confirm_candles()
            midday_active = _is_midday_session(get_rsi_midday_start(), get_rsi_midday_end())
            if midday_active:
                confirm_candles = get_rsi_midday_confirm_candles()
            call_threshold = get_rsi_call_threshold()
            put_warning_threshold = get_rsi_put_warning_threshold()
            deep_itm = _is_deep_itm_option(direction, t.get("paper_strike"), spot_candles[-1][3], get_rsi_deep_itm_moneyness_pct())
            if deep_itm:
                call_threshold = get_rsi_deep_itm_call_threshold()
                put_warning_threshold = get_rsi_deep_itm_put_warning_threshold()

            _, rsi_info = check_rsi_momentum_exit(
                direction, spot_candles,
                rsi_period=get_rsi_period(), ema_period=get_rsi_ema_period(),
                call_threshold=call_threshold, put_warning_threshold=put_warning_threshold,
                confirm_candles=confirm_candles,
            )
            current_rsi = rsi_info.get("rsi")
            current_ema = rsi_info.get("ema")
            t["rsi_value"] = round(current_rsi, 2) if current_rsi is not None else None
            t["atr_value"] = None
            threshold_note = f"CALL<{call_threshold:g}" if direction == "Buy" else f"PUT>{put_warning_threshold:g}"
            tags = [tag for tag, on in (("Deep ITM", deep_itm), ("mid-day tighter", midday_active)) if on]
            tag_note = f" [{', '.join(tags)}]" if tags else ""
            # Momentum state label - "Strong"/"Warning" for a Call is just
            # which side of the one CALL threshold RSI sits on; a Put has
            # a genuine third "Neutral" band (the doc's own 35-45 gap)
            # since its strong/warning thresholds differ, so this is the
            # one place get_rsi_put_strong_threshold() actually gets read.
            if current_rsi is None:
                momentum_state = "?"
            elif direction == "Buy":
                momentum_state = "Strong" if current_rsi >= call_threshold else "Warning"
            else:
                put_strong = get_rsi_put_strong_threshold()
                if current_rsi <= put_strong:
                    momentum_state = "Strong"
                elif current_rsi > put_warning_threshold:
                    momentum_state = "Warning"
                else:
                    momentum_state = "Neutral"
            ema_note = f", EMA{get_rsi_ema_period()} {current_ema:.2f}" if current_ema is not None else ""
            rsi_disp = f"{current_rsi:.1f}" if current_rsi is not None else "?"
            # Spelled out explicitly (not left implicit) because it's the
            # single most common source of "is this broken?" confusion:
            # this reading is always the LAST CLOSED 5-min candle, which
            # can look stale next to a live chart's still-forming candle
            # (different RSI/EMA/price entirely) for up to 5 minutes at a
            # stretch. Correct behavior, not a bug - see resample_1min_
            # to_5min - but invisible unless said outright here.
            t["stop_info"] = f"RSI {rsi_disp} [{momentum_state}] (need {threshold_note} x{confirm_candles}{ema_note}){tag_note} · last CLOSED 5m candle, not the live one"

        elif strategy == "CAMARILLA_LADDER":
            stage = t.get("camarilla_ratchet_stage") or 0
            if stage >= 1:
                # Ratchet already active - show the ladder status, not
                # RSI (RSI isn't consulted anymore once a tier's been
                # reached - see the exit-check logic).
                stop_val = t.get("camarilla_stop_premium")
                stop_disp = f"{stop_val:.2f}" if stop_val is not None else "?"
                t["stop_info"] = f"Camarilla Ladder: T{stage} reached, stop now {stop_disp} (option premium terms)"
                t["atr_value"] = None
                t["rsi_value"] = None
            else:
                # Pre-T1 - RSI Simple Exit's bare rule protects this trade
                # right now (no EMA leg, no Deep-ITM widening - switched
                # from RSI Momentum's EMA-gated check after live use
                # showed EMA confirmation firing too late).
                direction = t.get("direction")
                spot_candles = None
                spot_key = t.get("symbol")
                if spot_key and access_token:
                    try:
                        resolved_key = get_instrument_key(spot_key)
                        if resolved_key:
                            spot_candles = get_5min_candles_with_warmup(resolved_key, access_token)
                    except Exception:
                        spot_candles = None
                if not spot_candles:
                    t["stop_info"] = "Camarilla Ladder (pre-T1): waiting for underlying candle data"
                    t["atr_value"] = None
                    t["rsi_value"] = None
                    continue
                confirm_candles = get_rsi_confirm_candles()
                midday_active = _is_midday_session(get_rsi_midday_start(), get_rsi_midday_end())
                if midday_active:
                    confirm_candles = get_rsi_midday_confirm_candles()
                call_threshold = get_rsi_call_threshold()
                put_warning_threshold = get_rsi_put_warning_threshold()
                _, rsi_info = check_rsi_simple_exit(
                    direction, spot_candles,
                    rsi_period=get_rsi_period(),
                    call_threshold=call_threshold, put_warning_threshold=put_warning_threshold,
                    confirm_candles=confirm_candles,
                )
                current_rsi = rsi_info.get("rsi")
                t["rsi_value"] = round(current_rsi, 2) if current_rsi is not None else None
                t["atr_value"] = None
                rsi_disp = f"{current_rsi:.1f}" if current_rsi is not None else "?"
                threshold_note = f"CALL<{call_threshold:g}" if direction == "Buy" else f"PUT>{put_warning_threshold:g}"
                t1_val = t.get("camarilla_t1")
                t1_disp = f", T1 {t1_val:.2f}" if t1_val is not None else ""
                t["stop_info"] = f"Camarilla Ladder (pre-T1): RSI {rsi_disp} (need {threshold_note} x{confirm_candles}){t1_disp} · last CLOSED 5m candle"

        elif strategy == "FIRST5MIN_FIB":
            stage = t.get("fib_stage") or 0
            t1_val = t.get("fib_t1")
            if stage >= 1:
                # T1+ already reached - the floor is whichever tier was
                # last reached, ratcheting forward as price advances.
                # Watching for the NEXT tier or a reversal back through
                # the current floor - no RSI involved anymore.
                floor_val = t.get(f"fib_t{stage}")
                floor_disp = f"{floor_val:.2f}" if floor_val is not None else "?"
                if stage >= 8:
                    t["stop_info"] = f"1st 5 Min FIB: T8 ({floor_disp}) - final target, should have exited"
                else:
                    next_val = t.get(f"fib_t{stage + 1}")
                    next_disp = f"{next_val:.2f}" if next_val is not None else "?"
                    t["stop_info"] = f"1st 5 Min FIB: T{stage} ({floor_disp}) reached - exits at T{stage + 1} ({next_disp}) or on reversal back through T{stage}"
                t["atr_value"] = None
                t["rsi_value"] = None
            elif t1_val is None:
                t["stop_info"] = "1st 5 Min FIB: waiting for today's first 5-min candle to close (~09:20 IST)"
                t["atr_value"] = None
                t["rsi_value"] = None
            else:
                # Pre-T1 - same RSI Simple Exit display as strategies
                # #11/#12's own pre-T1 phase.
                direction = t.get("direction")
                spot_candles = None
                spot_key = t.get("symbol")
                if spot_key and access_token:
                    try:
                        resolved_key = get_instrument_key(spot_key)
                        if resolved_key:
                            spot_candles = get_5min_candles_with_warmup(resolved_key, access_token)
                    except Exception:
                        spot_candles = None
                if not spot_candles:
                    t["stop_info"] = "1st 5 Min FIB (pre-T1): waiting for underlying candle data"
                    t["atr_value"] = None
                    t["rsi_value"] = None
                    continue
                confirm_candles = get_rsi_confirm_candles()
                midday_active = _is_midday_session(get_rsi_midday_start(), get_rsi_midday_end())
                if midday_active:
                    confirm_candles = get_rsi_midday_confirm_candles()
                call_threshold = get_rsi_call_threshold()
                put_warning_threshold = get_rsi_put_warning_threshold()
                _, rsi_info = check_rsi_simple_exit(
                    direction, spot_candles,
                    rsi_period=get_rsi_period(),
                    call_threshold=call_threshold, put_warning_threshold=put_warning_threshold,
                    confirm_candles=confirm_candles,
                )
                current_rsi = rsi_info.get("rsi")
                t["rsi_value"] = round(current_rsi, 2) if current_rsi is not None else None
                t["atr_value"] = None
                rsi_disp = f"{current_rsi:.1f}" if current_rsi is not None else "?"
                threshold_note = f"CALL<{call_threshold:g}" if direction == "Buy" else f"PUT>{put_warning_threshold:g}"
                t1_disp = f", T1 {t1_val:.2f}" if t1_val is not None else ""
                t["stop_info"] = f"1st 5 Min FIB (pre-T1): RSI {rsi_disp} (need {threshold_note} x{confirm_candles}){t1_disp} · last CLOSED 5m candle"

        elif strategy == "SUPERTREND":
            # #14 - fresh fetch, same pattern as RSI Simple below.
            direction = t.get("direction")
            spot_candles = None
            spot_sym = t.get("symbol")
            if spot_sym and access_token:
                try:
                    resolved_key = get_instrument_key(spot_sym)
                    if resolved_key:
                        spot_candles = get_5min_candles_with_warmup(resolved_key, access_token, min_candles=75)
                except Exception:
                    spot_candles = None
            t["atr_value"] = None
            t["rsi_value"] = None
            if not spot_candles:
                t["stop_info"] = "Waiting for underlying candle data"
                continue
            _, st_info = check_supertrend_exit(direction, spot_candles,
                                               length=get_supertrend_length(), factor=get_supertrend_factor())
            if st_info.get("trend") is None:
                t["stop_info"] = "SuperTrend: not enough candles yet"
            else:
                state = "bullish" if st_info["trend"] == 1 else "bearish"
                need = "bearish" if direction == "Buy" else "bullish"
                t["stop_info"] = (f"SuperTrend {get_supertrend_length()}/{get_supertrend_factor():g}: {state}, line {st_info['line']:.2f} "
                                  f"- exits when it turns {need} on a closed 5m candle")

        elif strategy == "RSI_SIMPLE":
            # #12 - same fresh-fetch pattern as RSI Momentum above, but
            # the bare rule: no EMA/structure check, no Deep-ITM
            # widening, no mid-day tightening. Shares #10's core RSI
            # period/threshold/confirm-candles settings.
            direction = t.get("direction")
            spot_candles = None
            spot_key = t.get("symbol")
            if spot_key and access_token:
                try:
                    resolved_key = get_instrument_key(spot_key)
                    if resolved_key:
                        spot_candles = get_5min_candles_with_warmup(resolved_key, access_token)
                except Exception:
                    spot_candles = None
            if not spot_candles:
                t["stop_info"] = "Waiting for underlying candle data"
                t["atr_value"] = None
                t["rsi_value"] = None
                continue

            confirm_candles = get_rsi_confirm_candles()
            call_threshold = get_rsi_call_threshold()
            put_warning_threshold = get_rsi_put_warning_threshold()
            _, rsi_info = check_rsi_simple_exit(
                direction, spot_candles,
                rsi_period=get_rsi_period(),
                call_threshold=call_threshold, put_warning_threshold=put_warning_threshold,
                confirm_candles=confirm_candles,
            )
            current_rsi = rsi_info.get("rsi")
            t["rsi_value"] = round(current_rsi, 2) if current_rsi is not None else None
            t["atr_value"] = None
            threshold_note = f"CALL<{call_threshold:g}" if direction == "Buy" else f"PUT>{put_warning_threshold:g}"
            if current_rsi is None:
                momentum_state = "?"
            elif direction == "Buy":
                momentum_state = "Strong" if current_rsi >= call_threshold else "Warning"
            else:
                put_strong = get_rsi_put_strong_threshold()
                if current_rsi <= put_strong:
                    momentum_state = "Strong"
                elif current_rsi > put_warning_threshold:
                    momentum_state = "Warning"
                else:
                    momentum_state = "Neutral"
            rsi_disp = f"{current_rsi:.1f}" if current_rsi is not None else "?"
            t["stop_info"] = f"RSI {rsi_disp} [{momentum_state}] (need {threshold_note} x{confirm_candles}) · last CLOSED 5m candle, not the live one"

        else:
            t["stop_info"] = None
            t["atr_value"] = None


def attach_unrealized_pnl(open_trades: list[dict]) -> None:
    """Adds 'unrealized_pnl' and 'unrealized_pnl_pct' to each open trade.
    The percentage is against the capital actually deployed for that
    specific trade (entry_price * quantity), not the account's total
    current capital - so it answers 'what % gain/loss is this trade at',
    useful for deciding whether a target has been hit."""
    for t in open_trades:
        last_price = t.get("last_checked_price")
        qty = t.get("quantity") or 1
        entry = t["entry_price"]
        capital_used = entry * qty
        if last_price is None:
            t["unrealized_pnl"] = None
            t["unrealized_pnl_pct"] = None
            continue
        # Always a long option position (Call or Put bought, never
        # written) - profit is always current price minus entry,
        # regardless of alert direction.
        pnl = (last_price - entry) * qty
        t["unrealized_pnl"] = round(pnl, 2)
        t["unrealized_pnl_pct"] = round((pnl / capital_used) * 100, 2) if capital_used else 0


def attach_live_unrealized_pnl(open_trades: list[dict]) -> None:
    """Same as attach_unrealized_pnl but sized off live_quantity and priced
    off live_entry_price (the REAL fill price) - not the paper trade's own
    quantity/entry_price, since the two are sized/priced from different
    sources (paper capital + theoretical premium vs real Upstox funds +
    real order fill)."""
    for t in open_trades:
        last_price = t.get("last_checked_price")
        qty = t.get("live_quantity") or 0
        entry = t.get("live_entry_price") if t.get("live_entry_price") is not None else t.get("entry_price")
        if last_price is None or not qty or entry is None:
            t["unrealized_pnl"] = None
            t["unrealized_pnl_pct"] = None
            continue
        capital_used = entry * qty
        pnl = (last_price - entry) * qty
        t["unrealized_pnl"] = round(pnl, 2)
        t["unrealized_pnl_pct"] = round((pnl / capital_used) * 100, 2) if capital_used else 0


def attach_running_balance(closed_trades_desc: list[dict], starting_capital: float,
                           adjustments: list[dict] | None = None) -> None:
    """closed_trades_desc: newest first (as queried). Adds 'balance_after'
    to each trade - the account balance right after that trade closed,
    computed by walking the trades oldest-to-newest and accumulating P&L.
    This is what actually shows the compounding progression over time.

    `adjustments` (the funds ledger) are applied at the moment they were
    made: a top-up counts for every trade that closed at/after it and for
    none before it. So adding funds today leaves every earlier trade's
    'balance after' exactly as it was - only the balance from then on
    steps up. (Editing the starting capital instead would re-base all of
    history, which is the thing this ledger exists to avoid.)"""
    running = starting_capital
    # The pages list only the latest 200 closed trades. The P&L of every OLDER closed trade is part of the balance the
    # listed ones start from, so it is added first - otherwise "Balance after" restarts from the seed capital at the
    # oldest listed trade and no longer matches the current capital once there are more than 200 closed trades.
    try:
        listed_ids = [t["id"] for t in closed_trades_desc if t.get("id") is not None]
        if listed_ids:
            with get_db() as conn:
                row = conn.execute("SELECT COALESCE(SUM(pnl), 0) AS s FROM paper_trades WHERE status = 'CLOSED' AND id < ?",
                                   (min(listed_ids),)).fetchone()
            running += float(row["s"] or 0)
    except Exception as e:
        print(f"[balance] could not add the older trades' P&L: {type(e).__name__}: {e}", flush=True)
    pending = sorted(adjustments or [], key=lambda a: (a["created_at"], a.get("id") or 0))
    i = 0
    for t in reversed(closed_trades_desc):  # oldest first for the running sum
        closed_at = t.get("exit_time") or ""
        while i < len(pending) and pending[i]["created_at"] <= closed_at:
            running += pending[i]["amount"] or 0
            i += 1
        running += t["pnl"] or 0
        t["balance_after"] = round(running, 2)


# Strategies whose PAPER-side simulation enforces one fixed, known-at-
# entry stop-loss (a hard -2% on the option premium, checked explicitly
# in run_paper_trade_check - see each strategy's block there and its
# entry in STRATEGY_DESCRIPTIONS). Every other strategy is deliberately
# floorless, pattern/structure-driven, or floored on the SPOT price
# (not a fixed option-premium %) - for those, a single entry-time number
# would misrepresent the real risk, so they fall back to the MAE-based
# proxy below instead of a fabricated fixed R.
FIXED_RISK_STRATEGIES_PAPER = frozenset({
    "HALF_HALF_HARD4", "TRAIL_FROM_2", "FULL_AT_2", "FULL_AT_4",
    "ATR_TRAIL", "EMA_SPOT_TRAIL", "VOL_FADE_STOP",
})
PAPER_HARD_STOP_PCT = 2.0

# Strategies where a LIVE position gets NO broker-side stop order at all
# by design (see the sl_note branches at live entry) - RSI Momentum,
# Camarilla Ladder and the FIB strategy are explicitly unprotected until/
# unless their own software condition fires. Every other strategy gets a
# real resting -2% SL order at the broker the moment it fills, regardless
# of that strategy's own PAPER-side logic - so the real contractual risk
# on the live side is simpler and more uniform than the paper side.
NO_BROKER_STOP_STRATEGIES_LIVE = frozenset({
    "RSI_MOMENTUM", "CAMARILLA_LADDER", "FIRST5MIN_FIB", "SUPERTREND", "VOL_FADE", "LV_STOP", "IB_STOP",
})
LIVE_HARD_STOP_PCT = 2.0


def strategy_planned_risk_pct(entry_strategy: str | None) -> float | None:
    """The PAPER side's known-at-entry risk for this strategy, in %, or
    None if this strategy has no fixed floor (see
    FIXED_RISK_STRATEGIES_PAPER). Computed once at trade open and stored
    on the trade (planned_risk_pct) so it reflects whatever strategy was
    actually active then, even if the default strategy changes later."""
    return PAPER_HARD_STOP_PCT if entry_strategy in FIXED_RISK_STRATEGIES_PAPER else None


def strategy_live_planned_risk_pct(entry_strategy: str | None) -> float | None:
    """Same idea as strategy_planned_risk_pct, but for the LIVE side's
    real broker-side risk (see NO_BROKER_STOP_STRATEGIES_LIVE) - stored
    separately (live_planned_risk_pct) since live and paper can have
    different real risk under the identical strategy label."""
    if not get_live_broker_stop_enabled():
        return None
    return None if entry_strategy in NO_BROKER_STOP_STRATEGIES_LIVE else LIVE_HARD_STOP_PCT


def compute_rr(reward_pct: float | None, mae_pct: float | None, planned_risk_pct: float | None = None) -> float | None:
    """Realized R-multiple. When planned_risk_pct is known (a fixed,
    stated-at-entry stop-loss % for this strategy - see
    strategy_planned_risk_pct/strategy_live_planned_risk_pct), this is a
    TRUE R-multiple: actual %gain divided by the risk that was actually
    on the table at entry, exactly like a trading journal's R. Otherwise
    falls back to the old proxy: how many times the trade's worst
    drawdown (mae_pct, the running Max Adverse Excursion) its actual/
    current %gain came out to - the standard stand-in for 'risk' when a
    strategy has no single fixed stop. None (shown as '-') only in the
    proxy case when the trade never drew down meaningfully, since
    dividing by ~0 would report a huge, meaningless multiple rather than
    a useful one; a true planned-risk R has no such cutoff, since the
    denominator is fixed and real regardless of how little the trade
    actually drew down."""
    if reward_pct is None:
        return None
    if planned_risk_pct is not None and planned_risk_pct > 0:
        return round(reward_pct / planned_risk_pct, 2)
    risk = abs(mae_pct) if mae_pct is not None and mae_pct < 0 else 0
    if risk < 0.05:
        return None
    return round(reward_pct / risk, 2)


def attach_rr(trades: list[dict], reward_field: str, mae_field: str, risk_field: str | None = None) -> None:
    """Adds 'rr_multiple' to each trade in the list - see compute_rr.
    reward_field/mae_field name the keys already on each trade dict to
    read the reward (a %gain, realized or unrealized) and risk (stored
    MAE %) from - e.g. ("pnl_pct", "mae_pct") for paper closed trades,
    ("unrealized_pnl_pct", "live_mae_pct") for live open trades.
    risk_field, when given, names the column holding this trade's fixed
    planned-risk % (planned_risk_pct or live_planned_risk_pct) - also
    sets 'rr_is_true' so templates can show a true R differently from
    the MAE-based proxy."""
    for t in trades:
        planned_risk = t.get(risk_field) if risk_field else None
        t["rr_multiple"] = compute_rr(t.get(reward_field), t.get(mae_field), planned_risk)
        t["rr_is_true"] = bool(planned_risk)


def group_trades_by_date(trades: list[dict], date_field: str = "exit_time", pnl_field: str = "pnl") -> list[dict]:
    """Groups closed trades by exit date into [{"date", "total_pnl",
    "trades"}, ...], most recent date first - powers the collapsible
    per-day view (like a trading diary). date_field/pnl_field let this
    serve both paper trades (exit_time/pnl) and live trades
    (live_exit_time/live_pnl_value), which can now close at different
    times/prices since the two run independent exit rules. Rows aren't
    guaranteed to already be in date order here (unlike the paper-only
    case, since live_exit_time isn't tied to insertion order the way
    exit_time was), so this sorts by the date field first."""
    trades_sorted = sorted(trades, key=lambda t: t.get(date_field) or "", reverse=True)
    groups: list[dict] = []
    current_date = None
    for t in trades_sorted:
        exit_date = (t.get(date_field) or "")[:10] or "Unknown"
        if exit_date != current_date:
            groups.append({"date": exit_date, "total_pnl": 0.0, "trades": []})
            current_date = exit_date
        groups[-1]["trades"].append(t)
        groups[-1]["total_pnl"] += t.get(pnl_field) or 0
    for g in groups:
        g["total_pnl"] = round(g["total_pnl"], 2)
    return groups


@app.route("/paper-trading")
def paper_trading():
    with get_db() as conn:
        open_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE status = 'OPEN' ORDER BY id DESC"
        ).fetchall()
        closed_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE status = 'CLOSED' ORDER BY id DESC LIMIT 200"
        ).fetchall()

    open_trades = [dict(t) for t in open_trades]
    _attach_rule_notes(open_trades)
    closed_trades = [dict(t) for t in closed_trades]
    _attach_rule_notes(closed_trades)
    attach_unrealized_pnl(open_trades)
    attach_rr(open_trades, "unrealized_pnl_pct", "mae_pct", "planned_risk_pct")
    attach_ist_times(open_trades)
    _attach_volume_to_trades(open_trades)
    attach_stop_info(open_trades, get_setting("upstox_access_token"))

    _summary = get_paper_closed_summary()
    total_pnl, wins = _summary["total_pnl"], _summary["wins"]
    total_closed, win_rate = _summary["total_closed"], _summary["win_rate"]

    token_saved = bool(get_setting("upstox_access_token"))
    capital = get_capital()
    capital_adjustments = get_capital_adjustments()
    adjustments_total = round(sum(a["amount"] for a in capital_adjustments), 2)
    attach_running_balance(closed_trades, capital, capital_adjustments)
    attach_rr(closed_trades, "pnl_pct", "mae_pct", "planned_risk_pct")
    attach_ist_times(closed_trades)
    closed_by_date = group_trades_by_date(closed_trades)
    current_capital = get_current_capital()
    live_trading_enabled = get_live_trading_enabled()
    exit_strategy = get_exit_strategy()
    sector_filter_enabled = get_sector_filter_enabled()
    sector_filter_top_n = get_sector_filter_top_n()

    live_stats = compute_live_stats(open_trades, closed_trades)
    live_available_funds = None
    if token_saved:
        live_available_funds = get_upstox_available_funds_for_display(get_setting("upstox_access_token"))

    html = render_template(
        "paper_trading.html",
        active_tab="paper",
        open_trades=open_trades,
        closed_trades=closed_trades,
        closed_by_date=closed_by_date,
        total_pnl=round(total_pnl, 2),
        win_rate=win_rate,
        total_closed=total_closed,
        wins=wins,
        token_saved=token_saved,
        capital=capital,
        adjustments_total=adjustments_total,
        capital_base=round(capital + adjustments_total, 2),
        current_capital=round(current_capital, 2),
        live_trading_enabled=live_trading_enabled,
        exit_strategy=exit_strategy,
        sector_filter_enabled=sector_filter_enabled,
        sector_filter_top_n=sector_filter_top_n,
        live_open=live_stats["live_open"],
        live_closed=live_stats["live_closed"],
        live_pnl=live_stats["live_pnl"],
        live_available_funds=live_available_funds,
    )
    body = html.encode("utf-8")
    response = make_response(body)
    response.headers["Content-Type"] = "text/html; charset=utf-8"
    response.headers["Content-Length"] = str(len(body))
    return response


@app.route("/stats")
def stats_page():
    html = render_template("stats.html", active_tab="stats")
    body = html.encode("utf-8")
    response = make_response(body)
    response.headers["Content-Type"] = "text/html; charset=utf-8"
    response.headers["Content-Length"] = str(len(body))
    return response


@app.route("/websocket-stats")
def websocket_stats_page():
    html = render_template("websocket_stats.html", active_tab="websocket_stats")
    body = html.encode("utf-8")
    response = make_response(body)
    response.headers["Content-Type"] = "text/html; charset=utf-8"
    response.headers["Content-Length"] = str(len(body))
    return response


@app.route("/api/stats/pnl-curve")
def api_stats_pnl_curve():
    """Two independent equity/P&L curves - paper and live are fully
    decoupled (different exit rules, different money), so they're built
    and returned separately rather than combined into one line.

    Paper: starting capital + cumulative P&L, walked oldest-to-newest -
    the same running-balance math attach_running_balance uses for the
    Paper Trading page's closed-trades table, just returned as a time
    series instead of attached per-row.

    Live: cumulative REAL P&L (live_entry_price/live_exit_price, the
    actual fill prices - see compute_live_stats), starting at 0 rather
    than a seeded capital figure, since live trading draws on the
    Upstox account's real funds rather than a seeded pool this app
    tracks."""
    with get_db() as conn:
        paper_rows = conn.execute(
            "SELECT exit_time, pnl FROM paper_trades WHERE status = 'CLOSED' AND exit_time IS NOT NULL ORDER BY exit_time ASC"
        ).fetchall()
        live_rows = conn.execute(
            "SELECT live_exit_time, live_entry_price, live_exit_price, live_quantity, entry_price, exit_price "
            "FROM paper_trades WHERE live_status = 'CLOSED' AND live_exit_time IS NOT NULL ORDER BY live_exit_time ASC"
        ).fetchall()

    paper_points = []
    running = get_capital()
    # Trades and fund top-ups in one time-ordered pass, so a deposit shows
    # up as a step on the curve at the moment it was made (not as if the
    # money had been there from the start).
    events = [(r["exit_time"], 0, r["pnl"] or 0) for r in paper_rows]
    events += [(a["created_at"], 1, a["amount"] or 0) for a in get_capital_adjustments()]
    for when, _kind, delta in sorted(events, key=lambda e: (e[0], e[1])):
        running += delta
        paper_points.append({"time": when, "balance": round(running, 2)})

    live_points = []
    running_live = 0.0
    for r in live_rows:
        qty = r["live_quantity"] or 0
        if r["live_entry_price"] is None or r["live_exit_price"] is None:
            continue  # unconfirmed live fill - not counted, never replaced by paper prices
        running_live += (r["live_exit_price"] - r["live_entry_price"]) * qty
        live_points.append({"time": r["live_exit_time"], "pnl": round(running_live, 2)})

    return jsonify({"paper": paper_points, "live": live_points})


def _summarize_group(rows: list[dict], group_key: str) -> list[dict]:
    """Groups a list of closed-trade rows (each with at least 'pnl') by
    group_key, computing the standard set of performance metrics used by
    both the Alert Name and Exit Strategy breakdowns: total trades, win
    rate, total P&L, average P&L per trade, profit factor (gross wins /
    gross losses - undefined/None if there are no losses to divide by),
    and max single-trade loss (used as the drawdown proxy for the exit
    strategy table - a true equity-curve drawdown would need each
    strategy's own running balance, which isn't a meaningful concept for
    a shared single-position account split across groups)."""
    groups: dict[str, list[float]] = {}
    pcts: dict[str, list[float]] = {}
    for r in rows:
        key = r.get(group_key) or "(not recorded)"
        groups.setdefault(key, []).append(r["pnl"] or 0)
        if r.get("pnl_pct") is not None:
            pcts.setdefault(key, []).append(r["pnl_pct"])

    summary = []
    for key, pnls in groups.items():
        total = sum(pnls)
        wins = [p for p in pnls if p > 0]
        losses = [p for p in pnls if p < 0]
        gross_win = sum(wins)
        gross_loss = abs(sum(losses))
        summary.append({
            "name": key,
            "total_trades": len(pnls),
            "win_rate": round((len(wins) / len(pnls)) * 100, 1) if pnls else 0,
            "total_pnl": round(total, 2),
            "avg_pnl": round(total / len(pnls), 2) if pnls else 0,
            "profit_factor": round(gross_win / gross_loss, 2) if gross_loss > 0 else None,
            "max_loss": round(min(pnls), 2) if pnls else 0,
            # Average % return per trade: unlike Rs, it is not distorted by the
            # account compounding, so it is the fair number to compare groups on.
            "avg_pct": round(sum(pcts[key]) / len(pcts[key]), 2) if pcts.get(key) else None,
        })
    summary.sort(key=lambda s: s["total_pnl"], reverse=True)
    return summary


def _is_manual_exit(row: dict) -> bool:
    return (row.get("exit_reason") or "").startswith("Manual")


def _is_volume_exit(row: dict) -> bool:
    return (row.get("exit_reason") or "").startswith("Volume exit")


def _is_stock_fallback(row: dict) -> bool:
    """A trade that fell back to the STOCK because the option price couldn't
    be fetched - not an options trade, so it doesn't belong in options stats."""
    return (row.get("paper_option_label") or "").startswith("EQUITY")


_EXIT_KIND_ORDER = ("volume exit", "strategy exit", "manual exit", "end-of-day exit")
_LABEL_ORDER = ("Strong", "Moderate", "Weak")


def _exit_kind(row: dict) -> str:
    reason = row.get("exit_reason") or ""
    if reason.startswith("Manual"):
        return "manual exit"
    if reason.startswith("Volume exit"):
        return "volume exit"
    if reason.startswith("End-of-day"):
        return "end-of-day exit"
    return "strategy exit"   # the active strategy's own rule (RSI momentum, stop-loss, trail...)


def _volume_group_label(row: dict) -> str:
    """Group key for the 'by entry volume' table: the entry label, split by
    HOW the trade ended - volume exit, the strategy's own rule, a hand-picked
    manual exit, or the end-of-day exit. These are different rules and must
    not share a row: lumping 'every automatic exit' together hid that the old
    RSI exits and the new Volume exits behave very differently. Stock-fallback
    trades are kept apart so they can't dilute the options results."""
    if _is_stock_fallback(row):
        return "Stock fallback (not options)"
    label = row.get("entry_volume_label")
    if not label:
        return "(not recorded)"
    return f"{label} \u00b7 {_exit_kind(row)}"


def _volume_group_sort_key(name: str) -> tuple[int, int]:
    for i, label in enumerate(_LABEL_ORDER):
        if name.startswith(label + " \u00b7 "):
            kind = name.split(" \u00b7 ", 1)[1]
            return (i, _EXIT_KIND_ORDER.index(kind) if kind in _EXIT_KIND_ORDER else len(_EXIT_KIND_ORDER))
    return (len(_LABEL_ORDER), 0)


def _shadow_weak_exit_summary(rows: list[dict]) -> dict:
    """Counterfactual for a 'weak-volume exit' rule, computed from trades that
    were tracked from entry (shadow_tracked) and ended by the strategy's own
    exit rule. Excluded: manual exits (the trader's timing), VOLUME exits (the
    rule being measured already decided those - their shadow result equals the
    actual by construction, which would just dilute the answer) and stock
    fallbacks (not options). So it only measures anything while the Volume
    exit switch is off.
    For each: actual % vs the % had it been closed at the first time its
    volume read Weak while open. A trade whose volume never turned Weak would
    not have been touched by the rule, so its shadow result equals the actual.
    Percent of option premium throughout (avoids mixing in quantities/partial
    exits). Nothing here exits anything - it only measures."""
    tracked = [
        r for r in rows
        if r.get("shadow_tracked") == 1 and not _is_manual_exit(r)
        and not _is_volume_exit(r) and not _is_stock_fallback(r)
        and r.get("entry_price") and r.get("pnl_pct") is not None
    ]

    def shadow_pct(r: dict) -> float:
        return (r["shadow_weak_price"] - r["entry_price"]) / r["entry_price"] * 100.0

    fired = [r for r in tracked if r.get("shadow_weak_price") is not None]

    def avg(vals: list[float]) -> float | None:
        return round(sum(vals) / len(vals), 2) if vals else None

    return {
        "tracked_trades": len(tracked),
        "weak_fired_trades": len(fired),
        "avg_actual_pct": avg([r["pnl_pct"] for r in tracked]),
        "avg_if_exited_at_weak_pct": avg([shadow_pct(r) if r.get("shadow_weak_price") is not None else r["pnl_pct"] for r in tracked]),
        "fired_avg_actual_pct": avg([r["pnl_pct"] for r in fired]),
        "fired_avg_if_exited_pct": avg([shadow_pct(r) for r in fired]),
    }


@app.route("/api/stats/breakdown")
def api_stats_breakdown():
    """Performance breakdown by Alert Name and by Exit Strategy, plus the
    single best-performing (Alert, Exit Strategy) pair - all computed
    from closed paper trades only (open trades have no final P&L yet).

    Exit Strategy is answerable from day one - the 'strategy' column has
    been recorded on every trade since early in this build. Alert Name
    is only as complete as how far back alert_name/scan_name have been
    recorded on paper_trades (added later) - trades from before that
    will show up as '(not recorded)' rather than being silently dropped,
    so the gap is visible instead of hidden."""
    with get_db() as conn:
        rows = conn.execute(
            "SELECT alert_name, scan_name, strategy, pnl, pnl_pct, entry_price, exit_reason, entry_volume_label, "
            "entry_fc_ratio, paper_option_label, shadow_tracked, shadow_weak_price FROM paper_trades "
            "WHERE status = 'CLOSED' AND pnl IS NOT NULL"
        ).fetchall()
    rows = [dict(r) for r in rows]

    by_alert = _summarize_group(rows, "alert_name")
    # A trade keeps the exit strategy that was selected at entry even when you closed it by hand, so grouping by
    # 'strategy' alone credited manual exits to the strategy. Split by how the trade actually ended instead.
    by_strategy = _summarize_group(
        [{**r, "strat_how": f'{r.get("strategy") or "(not recorded)"} - {"MANUAL exit" if _is_manual_exit(r) else "rule exit"}'} for r in rows],
        "strat_how")
    by_exit_type = _summarize_group(
        [{**r, "exit_type": "Manual exit (all strategies)" if _is_manual_exit(r) else "Rule / automatic exit (all strategies)"} for r in rows],
        "exit_type")
    by_volume = _summarize_group([{**r, "vol_group": _volume_group_label(r)} for r in rows], "vol_group")
    by_volume.sort(key=lambda g: (_volume_group_sort_key(g["name"]), g["name"]))  # Strong -> Weak, then the rest
    shadow_weak = _shadow_weak_exit_summary(rows)

    # 9:15 volume band (logged on every trade at entry) - alone, and split by exit strategy.
    band_names = [b[0] for b in _FCV_BANDS]
    band_rows = []
    for r in rows:
        if r.get("entry_fc_ratio") is None:
            continue
        bn = band_names[fcv_band_index(r["entry_fc_ratio"])]
        strat = r.get("strategy") or "(not recorded)"
        band_rows.append({**r, "band": bn, "band_strategy": f"{bn}  |  {_FCV_STRATEGY_LABELS.get(strat, strat)}"})
    by_band = _summarize_group(band_rows, "band")
    by_band.sort(key=lambda g: band_names.index(g["name"]) if g["name"] in band_names else 99)
    by_band_strategy = _summarize_group(band_rows, "band_strategy")
    by_band_strategy.sort(key=lambda g: (band_names.index(g["name"].split("  |  ")[0]) if g["name"].split("  |  ")[0] in band_names else 99, g["name"]))

    # Combined (alert, strategy) pair breakdown.
    pair_rows = []
    for r in rows:
        pair_rows.append({
            "alert_name": f'{r.get("alert_name") or "(not recorded)"} + {r.get("strategy") or "(not recorded)"}',
            "pnl": r["pnl"],
        })
    by_pair = _summarize_group(pair_rows, "alert_name")

    return jsonify({
        "by_alert": by_alert,
        "by_strategy": by_strategy,
        "by_exit_type": by_exit_type,
        "by_volume": by_volume,
        "by_fc_band": by_band,
        "by_fc_band_strategy": by_band_strategy,
        "volume_tracking_note": (
            "Directional volume at entry vs the same time of day over the last ~10 "
            "sessions - an estimate from candle structure, not true buy/sell volume. "
            "Only trades opened after this tracking was added have a reading; the rest "
            "show as '(not recorded)'. Each row is split by how the trade ended - the "
            "Volume rule, the strategy's own rule (e.g. RSI), a manual exit, or the "
            "end-of-day exit - because those are different rules and must be judged "
            "separately; manual rows carry the trader's own timing. Trades that fell "
            "back to the stock (no option price) are listed apart since they aren't "
            "options trades. Needs a good number of trades per row before any "
            "comparison means anything."
        ),
        "shadow_weak_exit": shadow_weak,
        "by_pair": by_pair[:10],  # top 10 combos only - the full cross-product isn't useful to scan
        "total_closed_trades": len(rows),
        "alert_tracking_note": (
            "alert_name/scan_name were only recently added to paper_trades - "
            "trades opened before that will show as '(not recorded)' rather "
            "than being excluded, so you can see how much of your history "
            "predates this tracking."
        ),
    })


def backfill_volume_for_date(date_str: str, access_token: str, limit: int = 40) -> dict:
    """Fills any MISSING entry/exit volume reading on that IST day's closed
    trades, reconstructing 'as of' the trade's own entry/exit moment with the
    same definition the live logger uses. Never overwrites an existing value."""
    day = datetime.strptime(date_str, "%Y-%m-%d")
    start = (day - IST_OFFSET).isoformat()
    end = (day + timedelta(days=1) - IST_OFFSET).isoformat()
    with get_db() as conn:
        trades = [dict(r) for r in conn.execute(
            "SELECT id, symbol, direction, entry_time, exit_time, entry_volume_label, exit_volume_label "
            "FROM paper_trades WHERE status = 'CLOSED' AND exit_time >= ? AND exit_time < ? "
            "AND (exit_volume_label IS NULL OR entry_volume_label IS NULL) ORDER BY id LIMIT ?",
            (start, end, limit)).fetchall()]
    result = {"date": date_str, "trades_checked": len(trades), "entry_filled": 0, "exit_filled": 0, "skipped": []}
    for t in trades:
        if t["direction"] not in ("Buy", "Sell"):
            continue
        for kind, ts_col in (("exit", "exit_time"), ("entry", "entry_time")):
            if t[f"{kind}_volume_label"] is not None or not t[ts_col]:
                continue
            at_ist = datetime.fromisoformat(t[ts_col]) + IST_OFFSET
            try:
                reading = _build_volume_reading((t["symbol"] or "").strip().upper(), access_token, as_of_ist=at_ist)
            except Exception as e:
                result["skipped"].append(f"{t['symbol']} {kind}: {type(e).__name__}")
                continue
            side = reading.get("buy" if t["direction"] == "Buy" else "sell") if reading.get("status") == "ok" else None
            if not side or side.get("label") is None:
                result["skipped"].append(f"{t['symbol']} {kind}: {reading.get('status')}")
                continue
            with get_db() as conn:
                conn.execute(f"UPDATE paper_trades SET {kind}_volume_label = ?, {kind}_volume_ratio = ? WHERE id = ?",
                             (side["label"], side["ratio"], t["id"]))
                conn.commit()
            result[f"{kind}_filled"] += 1
    return result


@app.route("/api/volume/backfill")
def api_volume_backfill():
    """?date=YYYY-MM-DD (default today) &days=N (default 1) - fills missing
    entry/exit volume on closed trades for that many IST days ending at date."""
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    end_day = datetime.strptime(request.args.get("date") or (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d"), "%Y-%m-%d")
    days = max(1, min(int(request.args.get("days", 1)), 7))
    try:
        results = [backfill_volume_for_date((end_day - timedelta(days=i)).strftime("%Y-%m-%d"), token) for i in range(days)]
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    return jsonify({"results": results})


# =============================================================================
# First-5-min-candle volume report. READ-ONLY: never opens/closes a trade and
# writes nothing. For one stock and one IST day it measures the 09:15 candle's
# volume against the same 09:15 candle of the previous sessions, so a "big
# opening volume" can be given a number (ratio, rank, share of a normal day's
# volume) and later compared across many stocks / days.
# =============================================================================
def _fc_median(vals: list) -> float:
    s = sorted(vals)
    n = len(s)
    if n == 0:
        return 0.0
    return s[n // 2] if n % 2 else (s[n // 2 - 1] + s[n // 2]) / 2.0


def _fc_pct(a, b):
    """(a - b) / b * 100, or None when b is missing/zero."""
    try:
        if not b:
            return None
        return round((float(a) - float(b)) / float(b) * 100.0, 2)
    except (TypeError, ValueError):
        return None


def _first_candle_stats(symbol: str, date_str: str, hist: list, raw_day: list, daily: list | None = None) -> dict:
    """Pure calculation (no network). `hist` = 5-min candles of earlier
    sessions, `raw_day` = 5-min candles of date_str, both in Upstox format
    [timestamp, open, high, low, close, volume, oi]. `daily` (optional) =
    daily candles of earlier sessions, used for the 20/60-day high."""
    cont_end = _VOL_CONTINUOUS_END_MINUTES

    def continuous(c):
        h, m = int(c[0][11:13]), int(c[0][14:16])
        return h * 60 + m < cont_end

    sessions: dict[str, list] = {}
    for c in hist:
        d = c[0][:10]
        if d < date_str and continuous(c):
            sessions.setdefault(d, []).append(c)
    base_days = sorted(sessions, reverse=True)[:_VOL_HISTORY_SESSIONS]

    day_c = sorted((c for c in raw_day if c[0][:10] == date_str and continuous(c)), key=lambda c: c[0])
    first = next((c for c in day_c if c[0][11:16] == "09:15"), None)
    if first is None:
        return {"symbol": symbol, "date": date_str, "status": "no_first_candle"}

    last_slot = day_c[-1][0][11:16]   # latest candle of the day under study
    base_rows = []
    for d in base_days:
        cs = sorted(sessions[d], key=lambda c: c[0])
        f = next((c for c in cs if c[0][11:16] == "09:15"), None)
        if f is None:
            continue
        slot = {c[0][11:16]: c for c in cs}
        base_rows.append({
            "date": d,
            "first_vol": float(f[5] or 0),
            "slot_vol": {k: float(v[5] or 0) for k, v in slot.items() if k in ("09:20", "09:25")},
            "buy": _directional_pressure(f[2], f[3], f[4], f[5])[0],
            "sell": _directional_pressure(f[2], f[3], f[4], f[5])[1],
            "day_vol": sum(float(c[5] or 0) for c in cs),
            "cum_same_time": sum(float(c[5] or 0) for c in cs if c[0][11:16] <= last_slot),
            "first_open": float(f[1]), "last_close": float(cs[-1][4]),
        })
    n = len(base_rows)
    v1 = float(first[5] or 0)
    out: dict = {"symbol": symbol, "date": date_str, "status": "ok", "baseline_sessions": n}
    if n < _VOL_MIN_HISTORY_SESSIONS:
        out["status"] = "no_baseline"
        out["first_candle_volume"] = int(v1)
        return out

    vols = [r["first_vol"] for r in base_rows]
    mean_v = sum(vols) / n
    med_v = _fc_median(vols)
    sd = (sum((x - mean_v) ** 2 for x in vols) / n) ** 0.5
    daily_mean = sum(r["day_vol"] for r in base_rows) / n
    buy1, sell1 = _directional_pressure(first[2], first[3], first[4], first[5])
    mean_buy = sum(r["buy"] for r in base_rows) / n
    mean_sell = sum(r["sell"] for r in base_rows) / n

    out["first_candle"] = {
        "open": float(first[1]), "high": float(first[2]), "low": float(first[3]), "close": float(first[4]),
        "volume": int(v1),
        "range_pct": _fc_pct(first[2], first[3]),
        "body_pct": _fc_pct(first[4], first[1]),
        "close_position_in_range": (round((float(first[4]) - float(first[3])) / (float(first[2]) - float(first[3])), 2)
                                    if float(first[2]) > float(first[3]) else None),
    }
    out["volume_strength"] = {
        "avg_first_candle_volume": int(mean_v),
        "median_first_candle_volume": int(med_v),
        "max_first_candle_volume": int(max(vols)),
        "ratio_vs_average": round(v1 / mean_v, 2) if mean_v > 0 else None,
        "ratio_vs_median": round(v1 / med_v, 2) if med_v > 0 else None,
        "ratio_vs_max": round(v1 / max(vols), 2) if max(vols) > 0 else None,
        "beats_sessions": f"{sum(1 for x in vols if x < v1)} of {n}",
        "z_score": round((v1 - mean_v) / sd, 2) if sd > 0 else None,
        "pct_of_avg_full_day_volume": round(v1 / daily_mean * 100.0, 2) if daily_mean > 0 else None,
        "buy_pressure_ratio": round(buy1 / mean_buy, 2) if mean_buy > 0 else None,
        "sell_pressure_ratio": round(sell1 / mean_sell, 2) if mean_sell > 0 else None,
        "buy_share_of_candle_pct": round(buy1 / v1 * 100.0, 1) if v1 > 0 else None,
    }

    # does the volume persist after the opening candle?
    persist = {}
    for slot in ("09:20", "09:25"):
        c = next((x for x in day_c if x[0][11:16] == slot), None)
        bases = [r["slot_vol"][slot] for r in base_rows if slot in r["slot_vol"]]
        if c is not None and len(bases) >= _VOL_MIN_HISTORY_SESSIONS and sum(bases) > 0:
            persist[slot] = {"volume": int(c[5] or 0), "ratio_vs_average": round(float(c[5] or 0) / (sum(bases) / len(bases)), 2)}
    out["next_candles"] = persist

    # price outcome (partial if the day is still running)
    prev_close = None
    if base_days:
        last_prev = sorted(sessions[base_days[0]], key=lambda c: c[0])[-1]
        prev_close = float(last_prev[4])
    hi_c = max(day_c, key=lambda c: float(c[2]))
    after_c = day_c[1:]   # candles after the 9:15 one - what a trader entering later could still catch
    up_after = _fc_pct(max(float(c[2]) for c in after_c), first[4]) if after_c else None
    down_after = _fc_pct(min(float(c[3]) for c in after_c), first[4]) if after_c else None
    out["price"] = {
        "best_up_after_first_pct": up_after, "best_down_after_first_pct": down_after,
        "prev_close": prev_close,
        "gap_open_pct": _fc_pct(first[1], prev_close),
        "first_candle_close_vs_prev_close_pct": _fc_pct(first[4], prev_close),
        "day_high": float(hi_c[2]), "day_high_time": hi_c[0][11:16],
        "day_high_vs_prev_close_pct": _fc_pct(hi_c[2], prev_close),
        "last_close": float(day_c[-1][4]), "last_candle": day_c[-1][0][11:16],
        "last_close_vs_prev_close_pct": _fc_pct(day_c[-1][4], prev_close),
        "move_after_first_candle_to_high_pct": _fc_pct(hi_c[2], first[4]),
        "move_after_first_candle_to_last_pct": _fc_pct(day_c[-1][4], first[4]),
    }
    # whole-day volume so far, like-for-like (same clock time in earlier sessions)
    cum_today = sum(float(c[5] or 0) for c in day_c)
    mean_cum = sum(r["cum_same_time"] for r in base_rows) / n
    out["day_volume_so_far"] = {
        "through": last_slot,
        "volume": int(cum_today),
        "ratio_vs_same_time_average": round(cum_today / mean_cum, 2) if mean_cum > 0 else None,
        "pct_of_avg_full_day_volume": round(cum_today / daily_mean * 100.0, 1) if daily_mean > 0 else None,
        "avg_daily": int(daily_mean),
    }

    # where the stock was coming from: distance below its recent highs/lows
    if daily:
        ds = sorted((c for c in daily if c[0][:10] < date_str), key=lambda c: c[0])
        ctx = {}
        for label, cnt in (("20d", 20), ("60d", 60)):
            win = ds[-cnt:]
            if len(win) >= max(10, cnt // 2) and prev_close:
                hi = max(float(c[2]) for c in win)
                lo = min(float(c[3]) for c in win)
                ctx[f"high_{label}"] = hi
                ctx[f"prev_close_vs_high_{label}_pct"] = _fc_pct(prev_close, hi)
                ctx[f"low_{label}"] = lo
                ctx[f"prev_close_vs_low_{label}_pct"] = _fc_pct(prev_close, lo)
                ctx[f"sessions_used_{label}"] = len(win)
        if len(ds) >= 2:                       # previous-day inside bar (same rule as the Dashboard badge)
            ib_c, mo_c = ds[-1], ds[-2]
            ctx["prev_day_ib"] = 1 if (float(ib_c[2]) <= float(mo_c[2]) and float(ib_c[3]) >= float(mo_c[3])) else 0
            ctx["ib_high"], ctx["ib_low"], ctx["ib_date"] = float(ib_c[2]), float(ib_c[3]), ib_c[0][:10]
            ctx["day_high_px"] = max(float(c[2]) for c in day_c)
            ctx["day_low_px"] = min(float(c[3]) for c in day_c)
        if ctx:
            out["context"] = ctx

    out["baseline"] = [
        {"date": r["date"], "first_candle_volume": int(r["first_vol"]),
         "day_move_open_to_close_pct": _fc_pct(r["last_close"], r["first_open"])}
        for r in base_rows
    ]
    return out


def _first_candle_report(symbol: str, date_str: str, access_token: str, with_context: bool = True) -> dict:
    key = get_instrument_key(symbol)
    if not key:
        return {"symbol": symbol, "date": date_str, "status": "no_instrument"}
    day = datetime.strptime(date_str, "%Y-%m-%d")
    q = urllib.parse.quote(key, safe="|")
    base_url = "https://api.upstox.com/v3/historical-candle/"
    try:
        hist = _vol_fetch_candles(
            f"{base_url}{q}/minutes/5/{(day - timedelta(days=1)).strftime('%Y-%m-%d')}/{(day - timedelta(days=20)).strftime('%Y-%m-%d')}",
            access_token)
        daily = None
        try:   # context only - a failure here must not lose the main report
            if not with_context:
                raise RuntimeError("context not requested")
            daily = _vol_fetch_candles(
                f"{base_url}{q}/days/1/{(day - timedelta(days=1)).strftime('%Y-%m-%d')}/{(day - timedelta(days=100)).strftime('%Y-%m-%d')}",
                access_token)
        except Exception:
            daily = None
        if date_str < _ist_today_str():
            raw_day = _vol_fetch_candles(f"{base_url}{q}/minutes/5/{date_str}/{date_str}", access_token)
        else:
            raw_day = _vol_fetch_candles(f"{base_url}intraday/{q}/minutes/5", access_token)
    except Exception as e:
        return {"symbol": symbol, "date": date_str, "status": "error", "reason": f"{type(e).__name__}: {e}"[:200]}
    stats = _first_candle_stats(symbol, date_str, hist, raw_day, daily)
    try:   # day volume vs usual at 09:30 and 10:30 (same definition as the Entry rule)
        slots = _volume_slots_from_raw(hist)
        day_c = [c for c in raw_day if c[0][:10] == date_str]
        stats["dv0930"] = _daypace(slots, day_c, "09:30")
        stats["dv1030"] = _daypace(slots, day_c, "10:30")
    except Exception:
        pass
    return stats


@app.route("/api/first-candle-report")
def api_first_candle_report():
    """?symbol=DIXON (or DIXON,TRENT)  &date=YYYY-MM-DD (default today IST)
    ?all=1 hands over to /api/first-candle-board (background job, ranked
    table of every Buy/Sell-alerted stock that day)."""
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    date_str = request.args.get("date") or _ist_today_str()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "date must be YYYY-MM-DD"}), 400

    if request.args.get("all"):
        return api_first_candle_board()
    symbols = [x.strip().upper() for x in (request.args.get("symbol") or "").split(",") if x.strip()][:10]
    if not symbols:
        return jsonify({"error": "give ?symbol=DIXON (or ?symbol=DIXON,TRENT)"}), 400

    reports = [_first_candle_report(x, date_str, token) for x in symbols]

    if len(reports) == 1:
        return jsonify(reports[0])
    return jsonify({"date": date_str, "details": reports})


def _fc_ib_fields(r: dict) -> dict:
    """Previous-day inside-bar columns of the First Candle table: flag, levels, whether the day broke the level in the
    alert's direction, and whether the day's volume reached the average daily volume."""
    ctx = r.get("context") or {}
    if ctx.get("prev_day_ib") is None:
        return {"prev_day_ib": None}
    if not ctx["prev_day_ib"]:
        return {"prev_day_ib": 0}
    buy = r.get("alert_category") != "Sell"
    ext, lvl = (ctx.get("day_high_px"), ctx["ib_high"]) if buy else (ctx.get("day_low_px"), ctx["ib_low"])
    pct = (r.get("day_volume_so_far") or {}).get("pct_of_avg_full_day_volume")
    return {"prev_day_ib": 1, "ib_high": ctx["ib_high"], "ib_low": ctx["ib_low"], "ib_date": ctx.get("ib_date"),
            "ib_broke": None if ext is None else (1 if ((ext > lvl) if buy else (ext < lvl)) else 0),
            "ib_vol_ok": None if pct is None else (1 if pct >= 100.0 else 0)}


def _fc_table_row(r: dict) -> dict:
    vs = r.get("volume_strength") or {}
    pr = r.get("price") or {}
    return {
        "symbol": r.get("symbol"), "category": r.get("alert_category"), "status": r.get("status"),
        "first_candle_ratio": vs.get("ratio_vs_average"),
        "beats_sessions": vs.get("beats_sessions"),
        "first_candle_volume": (r.get("first_candle") or {}).get("volume"),
        "pct_of_avg_day_volume": vs.get("pct_of_avg_full_day_volume"),
        "first_candle_body_pct": (r.get("first_candle") or {}).get("body_pct"),
        "gap_open_pct": pr.get("gap_open_pct"),
        "day_volume_ratio": (r.get("day_volume_so_far") or {}).get("ratio_vs_same_time_average"),
        "day_vol_today": (r.get("day_volume_so_far") or {}).get("volume"),
        "day_vol_avg": (r.get("day_volume_so_far") or {}).get("avg_daily"),
        "day_vol_x": ((r.get("day_volume_so_far") or {}).get("pct_of_avg_full_day_volume") / 100.0)
                     if (r.get("day_volume_so_far") or {}).get("pct_of_avg_full_day_volume") is not None else None,
        "dv0930": r.get("dv0930"),
        "dv1030": r.get("dv1030"),
        "below_20d_high_pct": (r.get("context") or {}).get("prev_close_vs_high_20d_pct"),
        **_fc_ib_fields(r),
        "day_high_vs_prev_close_pct": pr.get("day_high_vs_prev_close_pct"),
        "last_close_vs_prev_close_pct": pr.get("last_close_vs_prev_close_pct"),
        "after_first_pct": pr.get("move_after_first_candle_to_last_pct"),
        "after_first_up_pct": pr.get("best_up_after_first_pct"),
        "after_first_down_pct": pr.get("best_down_after_first_pct"),
        "buy_share_pct": vs.get("buy_share_of_candle_pct"),
        "buy_pressure_ratio": vs.get("buy_pressure_ratio"),
        "sell_pressure_ratio": vs.get("sell_pressure_ratio"),
    }


# The board covers many stocks (3 Upstox calls each). The app runs ONE
# gunicorn worker, so doing that inside a web request would freeze every
# other request - including the Chartink webhook. It therefore runs in a
# background thread; the page just polls for progress.
_fc_board_lock = threading.Lock()
_fc_board: dict = {}              # date_str -> job state
_FC_BOARD_TTL_SECONDS = 600       # reuse a finished board for 10 minutes
_FC_BOARD_MAX_SYMBOLS = 120


def _fc_board_worker(date_str: str, token: str, symbols: list, cats: dict) -> None:
    st = _fc_board[date_str]
    try:
        for sym in symbols:
            try:
                r = _first_candle_report(sym, date_str, token)
            except Exception as e:
                r = {"symbol": sym, "date": date_str, "status": "error", "reason": f"{type(e).__name__}"}
            r["alert_category"] = cats.get(sym)
            st["reports"].append(r)
            st["done"] += 1
            time.sleep(0.15)   # be gentle with Upstox's rate limit
        st["state"] = "done"
    except Exception as e:
        st["state"] = "error"
        st["error"] = f"{type(e).__name__}: {e}"[:200]
    finally:
        st["finished"] = time.monotonic()


@app.route("/api/first-candle-board")
def api_first_candle_board():
    """?date=YYYY-MM-DD (default today IST) &refresh=1 to force a re-run.
    Returns {state: running|done|error, total, done, rows:[...]} for every
    Buy/Sell-alerted stock of that day, ranked by first-candle volume ratio."""
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    date_str = request.args.get("date") or _ist_today_str()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "date must be YYYY-MM-DD"}), 400
    force = bool(request.args.get("refresh"))
    with _fc_board_lock:
        st = _fc_board.get(date_str)
        now_m = time.monotonic()
        stale = (st is None
                 or (st["state"] == "running" and now_m - st["started"] > 600)   # stuck job
                 or (st["state"] != "running" and (force or now_m - (st.get("finished") or 0) > _FC_BOARD_TTL_SECONDS)))
        if stale:
            try:
                cats: dict[str, str] = {}
                day_alerts = _alerts_for_ist_date(date_str)
                for a in day_alerts:
                    sym = (a.get("symbol") or "").strip().upper()
                    cat = categorize(a)
                    if sym and sym not in cats and cat in ("Buy", "Sell"):
                        cats[sym] = cat
                # Which alert(s) fired for each stock, in the category the stock is listed under.
                names: dict[str, set] = {}
                for a in day_alerts:
                    sym = (a.get("symbol") or "").strip().upper()
                    nm = (a.get("alert_name") or a.get("scan_name") or "").strip()
                    if sym in cats and categorize(a) == cats[sym] and nm:
                        names.setdefault(sym, set()).add(nm)
                alert_names = {k: sorted(v) for k, v in names.items()}
                prices_by_sym: dict = {}
                for a in sorted(day_alerts, key=lambda x: x.get("created_at") or ""):
                    sym = (a.get("symbol") or "").strip().upper()
                    if sym in cats and sym not in prices_by_sym:
                        try:
                            pv = float(a.get("trigger_price") or 0)
                        except (TypeError, ValueError):
                            pv = 0
                        if pv > 0:
                            prices_by_sym[sym] = pv
            except (psycopg2.Error, RuntimeError):
                return jsonify({"error": "database unavailable"}), 503
            symbols = list(cats)[:_FC_BOARD_MAX_SYMBOLS]
            if len(_fc_board) >= 30:   # keep memory bounded: drop the oldest finished dates
                old_dates = sorted(k for k, v in _fc_board.items() if v["state"] != "running" and k != date_str)
                for k in old_dates[:len(_fc_board) - 29]:
                    _fc_board.pop(k, None)
            st = {"state": "running", "started": now_m, "finished": None, "total": len(symbols), "alerted": len(cats),
                  "done": 0, "reports": [], "error": None, "names": alert_names, "prices": prices_by_sym}
            _fc_board[date_str] = st
            if not symbols:
                st["state"] = "done"
                st["finished"] = now_m
            else:
                threading.Thread(target=_fc_board_worker, args=(date_str, token, symbols, cats), daemon=True).start()
    rows = [_fc_table_row(r) for r in list(st["reports"])]
    rows.sort(key=lambda r: r["first_candle_ratio"] or 0, reverse=True)
    decisions = _decisions_by_symbol(date_str)   # read now, not cached with the board
    try:
        sec25 = _sector_0925_for_dates([date_str], token).get(date_str) or {}
    except Exception:
        sec25 = {}
    for r in rows:
        d = decisions.get(r["symbol"])
        r["decision"] = d["decision"] if d else None
        r["decision_reason"] = d["reason"] if d else None
        r["alert_names"] = (st.get("names") or {}).get(r["symbol"], [])
        _p = (st.get("prices") or {}).get(r["symbol"])
        _lot = _lot_size_for(r["symbol"])
        r["alert_price"] = _p
        r["lot_size"] = _lot
        r["lot_value"] = round(_p * _lot) if _p and _lot else None
        r["sector"] = SECTOR_MAP.get(r["symbol"])
        r["sector_pct_0925"] = sec25.get(r["sector"]) if r["sector"] else None
    if date_str == _ist_today_str():          # Rule-of-16 column (needs today's previous close and live IV)
        for r in rows:
            r["trigger_price"] = r.get("alert_price")
        _attach_range16(rows, token)
    return jsonify({"date": date_str, "state": st["state"], "total": st["total"], "done": st["done"],
                    "total_alerted": st.get("alerted", st["total"]), "error": st["error"], "rows": rows,
                    "sector_0925_state": _sector0925_state["state"]})



# =============================================================================
# EXIT COMPARE. Replays every closed paper trade through four exit rules on the
# SAME trade (same entry, same option, same day), so the strategies can be
# compared fairly instead of on different trades. Read-only: it never opens or
# closes anything; results go to its own table (exit_replay).
#
# How each rule is reproduced (the live rules themselves are reused, not copied):
#   RSI Simple    - check_rsi_simple_exit on the underlying's closed 5-min candles
#   RSI Momentum  - check_rsi_momentum_exit, incl. the mid-day and Deep-ITM tweaks
#   1st 5 Min FIB - tiers from the 09:15 candle, fib_stage_transition for the
#                   ratchet, floor needs a 5-min CLOSE through it, RSI stop pre-T1
#   5-EMA trail   - -2% hard stop on the option + check_exit (2 candles past EMA5)
# The exit is priced at the option's 1-minute close at the signal time (what an
# LTP quote would have shown). No slippage or charges are added to any rule.
# =============================================================================
_EC_STRATS = (("RSI_SIMPLE", "RSI Simple"), ("RSI_MOMENTUM", "RSI Momentum"),
              ("FIRST5MIN_FIB", "1st 5 Min FIB"), ("EMA_SPOT_TRAIL", "5-EMA trail"),
              # The same three rules with the 5-EMA trail's hard -2% stop added underneath,
              # to show how much of the 5-EMA result is just the stop-loss.
              ("RSI_SIMPLE_STOP", "RSI Simple + -2% stop"), ("RSI_MOMENTUM_STOP", "RSI Momentum + -2% stop"),
              ("FIRST5MIN_FIB_STOP", "1st 5 Min FIB + -2% stop"),
              # Added in v3: the live SuperTrend exit (#14), and a plain profit-target rule that turns the manual habit
              # of taking a quick profit into a testable rule: exit at +X% on the option or after N minutes, whichever first.
              ("SUPERTREND", "SuperTrend exit"),
              ("PROFIT_TARGET", "Profit target +3% / 25 min"), ("PROFIT_TARGET_STOP", "Profit target + -2% stop"),
              # Added in v4: volume-fade exits. They turn the manual habit "entered on Strong volume, leave when the volume
              # fades" into testable rules, using the same Strong / Moderate / Weak reading as the dashboard badge.
              ("VOL_FADE", "Volume leaves Strong"), ("VOL_FADE_STOP", "Volume leaves Strong + -2% stop"),
              ("VOL_FADE2", "Volume not Strong 2 candles"), ("VOL_FADE2_STOP", "Volume not Strong 2 candles + -2% stop"),
              ("VOL_WEAK", "Volume turns Weak (live rule)"),
              # Added in v5: the Inside-bar and Low Volume CANDLE stops (the stop is on the STOCK: a 5-min close beyond the
              # inside bar's / low-volume candle's low (Buy) or high (Sell)), with and without a target of _EC_CANDLE_R x the
              # stock stop distance. They only exist on trades where that candle was there at entry (see _EC_PARTIAL).
              ("IB_CANDLE", "Inside-bar candle stop (no target)"), ("IB_CANDLE_T", "Inside-bar candle stop + 2R target"),
              ("LV_CANDLE", "Low Volume candle stop (no target)"), ("LV_CANDLE_T", "Low Volume candle stop + 2R target"))
_EC_PARTIAL = {"IB_CANDLE", "IB_CANDLE_T", "LV_CANDLE", "LV_CANDLE_T"}   # not every trade has these setups: left out of the 'paired' view
_EC_CANDLE_R = 2.0            # target of the candle-stop variants, as a multiple of the stock's stop distance
# Option confirmation check (v6, research only - nothing here changes a live entry or exit):
_EC_CONF_LOOKBACK = 6         # the option's own "resistance" = highest high of its last N closed 5-min candles before entry
_EC_CONF_MIN_HIST = 3         # fewer closed option candles than this before entry -> not testable
_EC_CONF_RVOL = 1.5           # volume variant: the confirming candle's volume must be >= this x the average of the last 20 option candles
_EC_CONF_RVOL_BASE = 20
_EC_TARGET_PCT = 3.0          # profit target on the option premium
_EC_TARGET_MINUTES = 25       # time exit if the target has not been reached
_EC_VERSION = "v6"   # bump when the replay gains new results, so older rows are recomputed


def _ec_candles_v(spot_1m: list) -> list:
    """[(candle, end_ist)] 5-min candles WITH volume, built from the underlying's 1-minute candles. candle = {hm, o, h, l, c, v}
    (the shape _ib_find_levels / _lowvol_analyze read). Pure function."""
    agg: dict = {}
    for r in spot_1m:
        st = _to_naive_ist(r[0])
        k = st.replace(minute=(st.minute // 5) * 5, second=0, microsecond=0)
        a = agg.get(k)
        if a is None:
            agg[k] = [r[1], r[2], r[3], r[4], float(r[5] or 0)]
        else:
            a[1] = max(a[1], r[2]); a[2] = min(a[2], r[3]); a[3] = r[4]; a[4] += float(r[5] or 0)
    return [({"hm": k.strftime("%H:%M"), "o": v[0], "h": v[1], "l": v[2], "c": v[3], "v": v[4]}, k + timedelta(minutes=5))
            for k, v in sorted(agg.items())]


def _ec_candle_rules(direction: str, entry_ist: datetime, entry_price: float, qty, spot_1m: list, opt_1m: list, eod: datetime) -> dict:
    """The four candle-stop results {IB_CANDLE, IB_CANDLE_T, LV_CANDLE, LV_CANDLE_T}. The inside bar / low-volume candle is
    found exactly as live does at entry (_ib_find_levels on the candles closed 3 s before entry; _lowvol_analyze). The STOP
    exits on the first 5-min candle that closes beyond the candle's low (Buy) / high (Sell); the TARGET (the _T variants) exits
    when the stock's 1-minute high / low reaches entry +/- R x stop distance (target first if both fall in the same minute
    window as the stop candle's close). The exit is priced at the OPTION's 1-minute close, like every other rule here. Live
    adds about 30 s (candle settle + confirm read) before a stop exit; that lag is not modelled. A result with no price means
    the setup did not exist at entry (or the stop was on the wrong side) - the reason is in the cell's tooltip. Pure function."""
    buy = direction == "Buy"
    entry_min = entry_ist.replace(second=0, microsecond=0)
    cands = _ec_candles_v(spot_1m)
    closed = [c for c, e in cands if e <= entry_ist - timedelta(seconds=3)]

    def na(why):
        return _ec_book(entry_price, qty, None, None, why)

    def price_at(when):
        return _option_price_at(opt_1m, when)
    out = {k: na("no 5-min candles before entry") for k in _EC_PARTIAL}
    if not closed:
        return out
    spot_px = _option_price_at(spot_1m, entry_ist)       # last 1-min close at / before entry (works on any 1-min rows)
    if not spot_px or spot_px <= 0:
        spot_px = closed[-1]["c"]

    def run(info, key: str, tkey: str, none_why: str) -> None:
        if not info or info.get("stop") is None:
            out[key] = na(none_why); out[tkey] = na(none_why)
            return
        stop = float(info["stop"])
        risk = (spot_px - stop) if buy else (stop - spot_px)
        if risk <= 0:
            why = f"stop {stop:g} is on the wrong side of the stock price {spot_px:g}"
            out[key] = na(why); out[tkey] = na(why)
            return
        target = spot_px + _EC_CANDLE_R * risk if buy else spot_px - _EC_CANDLE_R * risk
        t_stop = None
        for c, e in cands:
            if e <= entry_ist or e > eod or c["hm"] >= "15:15":
                continue
            if (buy and c["c"] < stop) or ((not buy) and c["c"] > stop):
                t_stop = e
                break
        t_tgt = None
        for r in spot_1m:
            st = _to_naive_ist(r[0])
            en = st + timedelta(minutes=1)
            if st < entry_min + timedelta(minutes=1) or en > eod:
                continue
            if (buy and r[2] >= target) or ((not buy) and r[3] <= target):
                t_tgt = en
                break
        eod_note = "neither stop nor target reached - held to end of day"
        out[key] = (_ec_book(entry_price, qty, price_at(t_stop), t_stop, "stock closed beyond the candle stop") if t_stop
                    else _ec_book(entry_price, qty, price_at(eod), eod, "stop not hit - held to end of day"))
        if t_tgt and (t_stop is None or t_tgt <= t_stop):
            out[tkey] = _ec_book(entry_price, qty, price_at(t_tgt), t_tgt, f"stock reached the {_EC_CANDLE_R:g}R target")
        elif t_stop:
            out[tkey] = _ec_book(entry_price, qty, price_at(t_stop), t_stop, "stock closed beyond the candle stop")
        else:
            out[tkey] = _ec_book(entry_price, qty, price_at(eod), eod, eod_note)
    ib = _ib_find_levels(closed, direction)
    run(ib, "IB_CANDLE", "IB_CANDLE_T", "no inside bar + breakout in the last 3 candles at entry")
    lv = _lowvol_analyze(closed, direction, None)
    run(lv if lv.get("stop") is not None else None, "LV_CANDLE", "LV_CANDLE_T", lv.get("note") or "no low-volume candle at entry")
    return out


def _ec_opt_confirmation(entry_ist: datetime, opt_1m: list, eod: datetime) -> dict:
    """Offline test of the 'does the ATM option confirm?' idea. Uses only the traded option's own 5-min candles (built from its
    1-minute candles). Its resistance is fixed at entry: the highest high of its last _EC_CONF_LOOKBACK closed candles. After entry,
    the first candle that CLOSES above that level confirms ('price'); the first one that also has volume >= _EC_CONF_RVOL x the
    20-candle average confirms the 'vol' variant. The check is made at the candle's close, so nothing later is used. Returns
    {level, price: {time, px, rvol, delay_min} | None, vol: {...} | None} or {na: reason}. Never raises. Pure function."""
    try:
        cands = _ec_candles_v(opt_1m)
        prior = [(c, e) for c, e in cands if e <= entry_ist]
        if len(prior) < _EC_CONF_MIN_HIST:
            return {"na": "fewer than %d closed option candles before entry" % _EC_CONF_MIN_HIST}
        level = max(c["h"] for c, _ in prior[-_EC_CONF_LOOKBACK:])
        base = [c["v"] for c, _ in prior[-_EC_CONF_RVOL_BASE:]]
        avg = sum(base) / len(base) if base else 0.0
        found = {"price": None, "vol": None}
        for c, e in cands:
            if e <= entry_ist or e > eod or c["hm"] >= "15:15":
                continue
            if c["c"] > level:
                rv = (c["v"] / avg) if avg > 0 else None
                hit = {"time": e.strftime("%H:%M"), "px": round(c["c"], 2), "rvol": round(rv, 2) if rv is not None else None,
                       "delay_min": round((e - entry_ist).total_seconds() / 60.0, 1)}
                if found["price"] is None:
                    found["price"] = hit
                if found["vol"] is None and rv is not None and rv >= _EC_CONF_RVOL:
                    found["vol"] = hit
                if found["price"] and found["vol"]:
                    break
        return {"level": round(level, 2), "price": found["price"], "vol": found["vol"]}
    except Exception as e:  # never let the research add-on break a replay
        return {"na": "check failed: %s" % type(e).__name__}


def _ec_vol_labels(spot_1m: list, slots: dict, direction: str) -> list:
    """[(candle_end_ist, label)] for the day's continuous-session 5-min candles, built from the underlying's 1-minute
    candles with exactly the dashboard's reading: the candle's directional volume (buy for a Buy, sell for a Sell) vs the
    average of the same time slot over earlier sessions, labelled Strong / Moderate / Weak (None = no baseline for that
    slot). Pure function."""
    agg: dict = {}
    for r in spot_1m:
        st = _to_naive_ist(r[0])
        k = st.replace(minute=(st.minute // 5) * 5, second=0, microsecond=0)
        a = agg.get(k)
        if a is None:
            agg[k] = [r[2], r[3], r[4], float(r[5] or 0)]
        else:
            a[0] = max(a[0], r[2]); a[1] = min(a[1], r[3]); a[2] = r[4]; a[3] += float(r[5] or 0)
    side = "buy" if direction == "Buy" else "sell"
    out, prev_ratio = [], None
    for k in sorted(agg):
        if k.hour * 60 + k.minute >= _VOL_CONTINUOUS_END_MINUTES:
            continue
        h, l, c, v = agg[k]
        base = (slots or {}).get(k.strftime("%H:%M"))
        ratio = None
        if base and base["n"] >= _VOL_MIN_HISTORY_SESSIONS and base[side] > 0:
            buy, sell = _directional_pressure(h, l, c, v)
            ratio = (buy if side == "buy" else sell) / base[side]
        out.append((k + timedelta(minutes=5), _volume_strength_label(ratio, prev_ratio)))
        prev_ratio = ratio
    return out


def _ec_params() -> dict:
    hh, mm = ((get_auto_exit_time() or "15:20") + ":0").split(":")[:2]
    return {
        "eod_h": int(hh), "eod_m": int(mm),
        "rule": dict(rsi_period=get_rsi_period(), call_threshold=get_rsi_call_threshold(),
                     put_warning_threshold=get_rsi_put_warning_threshold(), confirm_candles=get_rsi_confirm_candles()),
        "ema_period": get_rsi_ema_period(),
        "midday_start": get_rsi_midday_start(), "midday_end": get_rsi_midday_end(),
        "midday_confirm": get_rsi_midday_confirm_candles(),
        "deep_pct": get_rsi_deep_itm_moneyness_pct(),
        "deep_call": get_rsi_deep_itm_call_threshold(), "deep_put": get_rsi_deep_itm_put_warning_threshold(),
        "st_length": get_supertrend_length(), "st_factor": get_supertrend_factor(),
    }


def _ec_book(entry_price, qty, price, when, reason):
    if price is None or when is None:
        return {"time": None, "price": None, "pct": None, "pnl": None, "reason": reason or "option had no price"}
    return {"time": when.strftime("%H:%M"), "price": round(price, 2),
            "pct": round((price / entry_price - 1) * 100, 2) if entry_price else None,
            "pnl": round((price - entry_price) * qty, 2), "reason": reason}


def _ec_replay_trade(trade: dict, spot_1m: list, warm: list, opt_1m: list, params: dict) -> dict:
    """Pure calculation (no network, no DB). trade needs: direction, entry_ist,
    entry_price, qty, strike. spot_1m / opt_1m are raw 1-minute candles
    [ts, o, h, l, c, vol, oi]; warm is (o, h, l, c) candles of earlier sessions.
    Returns {strategy_id: {time, price, pct, pnl, reason}}."""
    import bisect
    direction, entry_ist = trade["direction"], trade["entry_ist"]
    entry_price, qty = trade["entry_price"], trade["qty"]
    day0 = entry_ist.replace(hour=0, minute=0, second=0, microsecond=0)
    eod = day0.replace(hour=params["eod_h"], minute=params["eod_m"])
    buckets = _spot_5min_buckets(spot_1m, day0 + timedelta(days=1))
    ends = [k + timedelta(minutes=5) for k, _ in buckets]
    ohlc = [v for _, v in buckets]
    close_at_end = {e: v[3] for e, v in zip(ends, ohlc)}
    times = [entry_ist] + [e for e in ends if entry_ist < e <= eod]
    rule = params["rule"]
    entry_min = entry_ist.replace(second=0, microsecond=0)

    def price_at(when):
        return _option_price_at(opt_1m, when)

    def hold_to_eod(note):
        return _ec_book(entry_price, qty, price_at(eod), eod, note)

    def first_fire(check):
        for T in times:
            n = bisect.bisect_right(ends, T)
            if n and check(T, _engine_series(warm, ohlc[:n]), n):
                return T
        return None

    out = {}
    # ---- RSI Simple
    T = first_fire(lambda T, ser, n: check_rsi_simple_exit(direction, ser, **rule)[0])
    T_simple = T
    out["RSI_SIMPLE"] = (_ec_book(entry_price, qty, price_at(T), T, "RSI rule fired") if T else hold_to_eod("never fired - held to end of day"))

    # ---- RSI Momentum (with the live mid-day / Deep-ITM adjustments)
    def mom_check(T, ser, n):
        confirm = params["midday_confirm"] if params["midday_start"] <= T.strftime("%H:%M") < params["midday_end"] else rule["confirm_candles"]
        call_t, put_t = rule["call_threshold"], rule["put_warning_threshold"]
        if _is_deep_itm_option(direction, trade.get("strike"), ohlc[n - 1][3], params["deep_pct"]):
            call_t, put_t = params["deep_call"], params["deep_put"]
        return check_rsi_momentum_exit(direction, ser, rsi_period=rule["rsi_period"], ema_period=params["ema_period"],
                                       call_threshold=call_t, put_warning_threshold=put_t, confirm_candles=confirm)[0]
    T = first_fire(mom_check)
    T_mom = T
    out["RSI_MOMENTUM"] = (_ec_book(entry_price, qty, price_at(T), T, "RSI + EMA rule fired") if T else hold_to_eod("never fired - held to end of day"))

    # ---- 5-EMA (spot) trail with the -2% hard stop on the option
    ema_T = first_fire(lambda T, ser, n: check_exit(direction, ser)[0])
    stop_level = entry_price * 0.98
    stop = None      # (time, price) of the first minute the option trades at/below -2%
    for r in opt_1m:
        st = _to_naive_ist(r[0])
        en = st + timedelta(minutes=1)
        if st < entry_min + timedelta(minutes=1) or en > eod:
            continue
        if r[3] <= stop_level:
            stop = (en, min(r[1], stop_level))     # a gap open below the stop fills at the open
            break

    def with_stop(plain: dict, rule_time):
        """The plain rule, unless the -2% stop would have fired first."""
        if stop is not None and (rule_time is None or stop[0] <= rule_time):
            return _ec_book(entry_price, qty, stop[1], stop[0], "-2% stop-loss")
        return dict(plain)
    rsi_simple_T = T_simple
    out["RSI_SIMPLE_STOP"] = with_stop(out["RSI_SIMPLE"], rsi_simple_T)
    out["RSI_MOMENTUM_STOP"] = with_stop(out["RSI_MOMENTUM"], T_mom)

    if stop is not None and (ema_T is None or stop[0] <= ema_T):
        out["EMA_SPOT_TRAIL"] = _ec_book(entry_price, qty, stop[1], stop[0], "-2% stop-loss")
    elif ema_T is not None:
        out["EMA_SPOT_TRAIL"] = _ec_book(entry_price, qty, price_at(ema_T), ema_T, "5-EMA (spot) reversal")
    else:
        out["EMA_SPOT_TRAIL"] = hold_to_eod("no stop or reversal - held to end of day")

    # ---- SuperTrend exit (#14): on the underlying's closed 5-min candles, exit once SuperTrend is against the trade.
    st_len, st_fac = params.get("st_length", 10), params.get("st_factor", 1.3)
    st_T = first_fire(lambda T, ser, n: check_supertrend_exit(
        direction, _engine_series(warm, ohlc[:n], 75), length=st_len, factor=st_fac)[0])
    out["SUPERTREND"] = (_ec_book(entry_price, qty, price_at(st_T), st_T, f"SuperTrend {st_len}/{st_fac:g} turned against the trade")
                         if st_T else hold_to_eod("SuperTrend never turned - held to end of day"))

    # ---- Profit target: +X% on the option, or after N minutes, whichever comes first (optionally with the -2% stop).
    # The target is assumed to fill at its price (a limit order), or at the open if the option gapped past it. If the
    # stop and the target are both touched within the same minute the stop is assumed to have come first.
    def profit_target(with_stop_flag: bool) -> dict:
        tgt = entry_price * (1 + _EC_TARGET_PCT / 100.0)
        deadline = min(entry_ist + timedelta(minutes=_EC_TARGET_MINUTES), eod)
        for r in opt_1m:
            st = _to_naive_ist(r[0])
            en = st + timedelta(minutes=1)
            if st < entry_min + timedelta(minutes=1) or en > deadline:
                continue
            if with_stop_flag and r[3] <= stop_level:
                return _ec_book(entry_price, qty, min(r[1], stop_level), en, "-2% stop-loss")
            if r[2] >= tgt:
                return _ec_book(entry_price, qty, max(r[1], tgt), en, f"+{_EC_TARGET_PCT:g}% target reached")
        why = "end of day" if deadline >= eod else f"{_EC_TARGET_MINUTES} min elapsed"
        return _ec_book(entry_price, qty, price_at(deadline), deadline, f"target not reached - exited ({why})")
    out["PROFIT_TARGET"] = profit_target(False)
    out["PROFIT_TARGET_STOP"] = profit_target(True)

    # ---- Volume-fade exits (v4). Checked on every 5-min candle that closes after entry, like the live Volume exit:
    # leaves Strong = the first candle whose label is not Strong; 2 candles = two in a row; Weak = the live rule.
    vol_labels = _ec_vol_labels(spot_1m, trade.get("vol_slots") or {}, direction) if trade.get("vol_slots") else []
    vol_labels = [(e, lab) for e, lab in vol_labels if entry_ist < e <= eod]
    if any(lab is not None for _e, lab in vol_labels):
        def vol_fire(need: int, bad):
            run = 0
            for e, lab in vol_labels:
                run = run + 1 if (lab is not None and bad(lab)) else 0
                if run >= need:
                    return e
            return None
        T1 = vol_fire(1, lambda lab: lab != "Strong")
        T2 = vol_fire(2, lambda lab: lab != "Strong")
        TW = vol_fire(1, lambda lab: lab == "Weak")
        out["VOL_FADE"] = (_ec_book(entry_price, qty, price_at(T1), T1, "volume left Strong") if T1
                           else hold_to_eod("volume never left Strong - held to end of day"))
        out["VOL_FADE2"] = (_ec_book(entry_price, qty, price_at(T2), T2, "volume not Strong for 2 candles") if T2
                            else hold_to_eod("volume stayed Strong - held to end of day"))
        out["VOL_WEAK"] = (_ec_book(entry_price, qty, price_at(TW), TW, "volume turned Weak") if TW
                           else hold_to_eod("volume never turned Weak - held to end of day"))
        out["VOL_FADE_STOP"] = with_stop(out["VOL_FADE"], T1)
        out["VOL_FADE2_STOP"] = with_stop(out["VOL_FADE2"], T2)
    else:
        none = _ec_book(entry_price, qty, None, None, "no volume baseline for this stock/day")
        for key in ("VOL_FADE", "VOL_FADE_STOP", "VOL_FADE2", "VOL_FADE2_STOP", "VOL_WEAK"):
            out[key] = dict(none)

    # ---- Inside-bar / Low Volume candle stops (v5) - before the FIB block, which can return early
    out.update(_ec_candle_rules(direction, entry_ist, entry_price, qty, spot_1m, opt_1m, eod))
    out["OPT_CONF"] = _ec_opt_confirmation(entry_ist, opt_1m, eod)   # not a rule: a per-trade confirmation record (see the Option confirmation table)

    # ---- 1st 5 Min FIB
    first = next((b for b in buckets if b[0].strftime("%H:%M") == "09:15"), None)
    if first is None:
        out["FIRST5MIN_FIB"] = _ec_book(entry_price, qty, None, None, "no 09:15 candle - FIB levels unavailable")
        out["FIRST5MIN_FIB_STOP"] = dict(out["FIRST5MIN_FIB"])
        return out
    tiers = compute_first_5min_fib_targets(direction, first[1][1], first[1][2])
    live_from = day0.replace(hour=9, minute=20)
    fire = None
    n0 = bisect.bisect_right(ends, entry_ist)
    if entry_ist >= live_from and n0 and check_rsi_simple_exit(direction, _engine_series(warm, ohlc[:n0]), **rule)[0]:
        fire = (entry_ist, "RSI stoploss before T1")
    stage, reach = 0, None
    if fire is None:
        for r in spot_1m:
            st = _to_naive_ist(r[0])
            en = st + timedelta(minutes=1)
            if en <= entry_ist or en > eod or en <= live_from:
                continue
            containing = st <= entry_ist < en
            price = r[4] if containing else (r[2] if direction == "Buy" else r[3])   # extreme of the minute, close for the entry minute
            new_stage, outcome = fib_stage_transition(direction, stage, tiers, price)
            if outcome == "target":
                fire = (en, f"reached the final target (T{new_stage})")
                break
            if new_stage > stage:
                stage, reach = new_stage, st
            if en.minute % 5 == 0 and en in close_at_end:
                c5 = close_at_end[en]
                if stage >= 1:
                    floor = tiers[stage - 1]
                    if en > reach and ((c5 <= floor) if direction == "Buy" else (c5 >= floor)):
                        fire = (en, f"5-min close back through T{stage}")
                        break
                else:
                    n = bisect.bisect_right(ends, en)
                    if check_rsi_simple_exit(direction, _engine_series(warm, ohlc[:n]), **rule)[0]:
                        fire = (en, "RSI stoploss before T1")
                        break
    out["FIRST5MIN_FIB"] = (_ec_book(entry_price, qty, price_at(fire[0]), fire[0], fire[1]) if fire
                            else hold_to_eod("no target / reversal - held to end of day"))
    out["FIRST5MIN_FIB_STOP"] = with_stop(out["FIRST5MIN_FIB"], fire[0] if fire else None)
    return out


_ec_lock = threading.Lock()
_ec_job: dict = {"state": "idle"}
_EC_MAX_TRADES = 600


def _ec_save(trade_id: int, trade_date: str, status: str, note: str, results) -> None:
    with get_db() as conn:
        conn.execute(
            "INSERT INTO exit_replay (trade_id, trade_date, computed_at, status, note, results) VALUES (?,?,?,?,?,?) "
            "ON CONFLICT (trade_id) DO UPDATE SET trade_date = EXCLUDED.trade_date, computed_at = EXCLUDED.computed_at, "
            "status = EXCLUDED.status, note = EXCLUDED.note, results = EXCLUDED.results",
            (trade_id, trade_date, datetime.utcnow().isoformat(), status, note[:200],
             json.dumps(results, separators=(",", ":")) if results is not None else None))
        conn.commit()


def _ec_worker(token: str, trades: list) -> None:
    job = _ec_job
    params = _ec_params()
    spot_cache: dict = {}
    try:
        for t in trades:
            try:
                entry_ist = datetime.fromisoformat(t["entry_time"]) + IST_OFFSET
                day = entry_ist.strftime("%Y-%m-%d")
                now_ist = datetime.utcnow() + IST_OFFSET
                if day == now_ist.strftime("%Y-%m-%d") and now_ist.strftime("%H:%M") < "15:30":
                    job["waiting"] += 1                     # today's session is still running
                    continue
                spot_key = get_instrument_key(t["symbol"])
                opt_key = t.get("paper_instrument_key")
                if not spot_key or not opt_key:
                    _ec_save(t["id"], day, "no_data", "no instrument key", None)
                    job["no_data"] += 1
                    continue
                if (spot_key, day) not in spot_cache:
                    spot_cache[(spot_key, day)] = (_fetch_1min_raw(spot_key, token, day=day),
                                                   _vt_warmup_before(spot_key, token, day),
                                                   _get_volume_history_before(spot_key, token, day))
                    time.sleep(0.15)
                spot_1m, warm, vol_slots = spot_cache[(spot_key, day)]
                try:
                    opt_1m = _fetch_1min_raw(opt_key, token, day=day)
                except Exception as e:
                    opt_1m = []
                time.sleep(0.15)
                if not spot_1m or not opt_1m:
                    _ec_save(t["id"], day, "no_data",
                             "no option candles returned (contract may have expired)" if spot_1m and not opt_1m else "no underlying candles", None)
                    job["no_data"] += 1
                    continue
                res = _ec_replay_trade(
                    {"direction": t["direction"], "entry_ist": entry_ist, "entry_price": t["entry_price"],
                     "qty": t.get("original_quantity") or t.get("quantity") or 1, "strike": t.get("paper_strike"),
                     "vol_slots": vol_slots},
                    spot_1m, warm, opt_1m, params)
                _ec_save(t["id"], day, "ok", _EC_VERSION, res)
                job["done_ok"] += 1
            except Exception as e:
                job["no_data"] += 1
            finally:
                job["checked"] += 1
        job["state"] = "done"
    except Exception as e:
        job["state"] = "error"
        job["error"] = f"{type(e).__name__}: {e}"[:200]


@app.route("/api/exit-compare/run", methods=["POST"])
def api_exit_compare_run():
    """Starts the replay in the background. {"retry": true} also re-tries trades that earlier had no data."""
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"status": "error", "message": "No Upstox token saved - log in to Upstox first"}), 400
    retry = bool((request.get_json(silent=True) or {}).get("retry"))
    with _ec_lock:
        if _ec_job.get("state") == "running":
            return jsonify(dict(_ec_job))
        try:
            with get_db() as conn:
                skip_rows = (f"(status = 'ok' AND note = '{_EC_VERSION}')" if retry
                             else f"(status = 'ok' AND note = '{_EC_VERSION}') OR status = 'no_data'")
                trades = [dict(r) for r in conn.execute(
                    "SELECT id, symbol, direction, entry_time, entry_price, quantity, original_quantity, "
                    "paper_instrument_key, paper_strike FROM paper_trades "
                    "WHERE status = 'CLOSED' AND direction IN ('Buy', 'Sell') AND entry_time IS NOT NULL "
                    "AND entry_price IS NOT NULL AND paper_instrument_key IS NOT NULL "
                    "AND COALESCE(paper_option_label, '') NOT LIKE ? "
                    f"AND id NOT IN (SELECT trade_id FROM exit_replay WHERE {skip_rows}) "
                    "ORDER BY id DESC LIMIT ?", ("EQUITY%", _EC_MAX_TRADES)).fetchall()]
        except Exception as e:
            return jsonify({"status": "error", "message": f"could not list trades: {type(e).__name__}"}), 500
        _ec_job.clear()
        _ec_job.update({"state": "running", "total": len(trades), "checked": 0, "done_ok": 0, "no_data": 0,
                        "waiting": 0, "error": None})
        if not trades:
            _ec_job["state"] = "done"
        else:
            threading.Thread(target=_ec_worker, args=(token, trades), daemon=True).start()
    return jsonify(dict(_ec_job))


@app.route("/api/exit-compare/status")
def api_exit_compare_status():
    return jsonify(dict(_ec_job))


@app.route("/api/exit-compare/data")
def api_exit_compare_data():
    """Every replayed trade with its four results and what actually ran."""
    try:
        with get_db() as conn:
            rs = conn.execute(
                "SELECT r.trade_id, r.trade_date, r.results, t.symbol, t.direction, t.entry_fc_ratio, t.entry_time, "
                "t.exit_time, t.entry_price, t.strategy, t.pnl_pct, t.pnl, t.exit_reason FROM exit_replay r "
                "JOIN paper_trades t ON t.id = r.trade_id WHERE r.status = 'ok' ORDER BY r.trade_date, r.trade_id").fetchall()
            cov = conn.execute("SELECT status, COUNT(*) AS n FROM exit_replay GROUP BY status").fetchall()
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    band_names = [b[0] for b in _FCV_BANDS]
    trades = []
    for r in rs:
        ratio = r["entry_fc_ratio"]
        trades.append({
            "id": r["trade_id"], "date": r["trade_date"], "symbol": r["symbol"], "direction": r["direction"],
            "fc_ratio": ratio, "band": band_names[fcv_band_index(ratio)] if ratio is not None else None,
            "entry_hhmm": (datetime.fromisoformat(r["entry_time"]) + IST_OFFSET).strftime("%H:%M"),
            "exit_hhmm": (datetime.fromisoformat(r["exit_time"]) + IST_OFFSET).strftime("%H:%M") if r["exit_time"] else None,
            "entry_price": r["entry_price"], "actual_strategy": _FCV_STRATEGY_LABELS.get(r["strategy"], r["strategy"] or ""),
            "actual_pct": r["pnl_pct"], "actual_pnl": r["pnl"], "results": json.loads(r["results"]),
            "actual_manual": (r["exit_reason"] or "").startswith("Manual"),
        })
    outdated = sum(1 for t in trades if "VOL_FADE" not in t["results"] or "IB_CANDLE" not in t["results"] or "OPT_CONF" not in t["results"])
    return jsonify({"trades": trades, "outdated": outdated, "coverage": {c["status"]: c["n"] for c in cov},
                    "strategies": [{"id": a, "name": b, "partial": a in _EC_PARTIAL} for a, b in _EC_STRATS], "bands": band_names})


@app.route("/exit-compare")
def exit_compare_page():
    return render_template("exit_compare.html", active_tab="exit_compare")

# ---------------------------------------------------------------------------
# Back-fill of the 9:15 volume reading onto PAST trades, so the Stats page can
# compare strategies by band on history too. Runs in a background thread (the
# app has one worker; Upstox calls must never run inside a web request).
# Only fills columns that are still empty and never touches anything else.
# ---------------------------------------------------------------------------
_fc_backfill_lock = threading.Lock()
_fc_backfill: dict = {"state": "idle"}
_FC_BACKFILL_MAX_TRADES = 800


def _fc_backfill_worker(token: str, trades: list, include_early: bool) -> None:
    st = _fc_backfill
    cache: dict = {}
    try:
        for t in trades:
            try:
                at_ist = datetime.fromisoformat(t["entry_time"]) + IST_OFFSET
                date_str = at_ist.strftime("%Y-%m-%d")
                sym = (t["symbol"] or "").strip().upper()
                if not include_early and at_ist.hour * 60 + at_ist.minute < 9 * 60 + 22:
                    st["skipped_early"] += 1      # entered before the 9:15 candle was even known
                    continue
                key = (sym, date_str)
                if key not in cache:
                    cache[key] = _first_candle_report(sym, date_str, token, with_context=False)
                    time.sleep(0.2)               # be gentle with Upstox's rate limit
                rep_ = cache[key]
                vs = rep_.get("volume_strength") or {}
                if rep_.get("status") != "ok" or vs.get("ratio_vs_average") is None:
                    st["no_data"] += 1
                    continue
                buy_share = vs.get("buy_share_of_candle_pct")
                dir_share = None if buy_share is None else (buy_share if t["direction"] == "Buy" else round(100.0 - buy_share, 1))
                with get_db() as conn:
                    conn.execute(
                        "UPDATE paper_trades SET entry_fc_ratio = ?, entry_fc_dir_share = ? "
                        "WHERE id = ? AND entry_fc_ratio IS NULL",
                        (vs["ratio_vs_average"], dir_share, t["id"]))
                    conn.commit()
                st["filled"] += 1
            except Exception:
                st["no_data"] += 1
            finally:
                st["done"] += 1
        st["state"] = "done"
    except Exception as e:
        st["state"] = "error"
        st["error"] = f"{type(e).__name__}: {e}"[:200]


@app.route("/api/first-candle-backfill", methods=["GET", "POST"])
def api_first_candle_backfill():
    """POST starts the back-fill (optionally {"include_early": true}); GET returns progress."""
    if request.method == "POST":
        token = get_setting("upstox_access_token")
        if not token:
            return jsonify({"status": "error", "message": "No Upstox token saved - log in to Upstox first"}), 400
        include_early = bool((request.get_json(silent=True) or {}).get("include_early"))
        with _fc_backfill_lock:
            if _fc_backfill.get("state") == "running":
                return jsonify(dict(_fc_backfill))
            try:
                with get_db() as conn:
                    trades = [dict(r) for r in conn.execute(
                        "SELECT id, symbol, direction, entry_time FROM paper_trades "
                        "WHERE entry_fc_ratio IS NULL AND entry_time IS NOT NULL "
                        "AND direction IN ('Buy', 'Sell') ORDER BY id DESC LIMIT ?",
                        (_FC_BACKFILL_MAX_TRADES,)).fetchall()]
            except (psycopg2.Error, RuntimeError):
                return jsonify({"status": "error", "message": "database unavailable"}), 503
            _fc_backfill.clear()
            _fc_backfill.update({"state": "running", "total": len(trades), "done": 0, "filled": 0,
                                 "no_data": 0, "skipped_early": 0, "error": None})
            if not trades:
                _fc_backfill["state"] = "done"
            else:
                threading.Thread(target=_fc_backfill_worker, args=(token, trades, include_early), daemon=True).start()
    return jsonify(dict(_fc_backfill))


# =============================================================================
# Alert Stats: every alert of one day, one row per alert (same stock from two scans =
# two rows), with its alert type, alert time (IST) and where the stock stands among the
# F&O movers. Read-only: nothing here touches paper or live trading.
#   Today      -> the live Top-10 gainers/losers snapshot (same source as First Candle).
#   Past days  -> the stored end-of-day ranking (fno_daily_change); built in the
#                 background with the same job the Top movers study uses if missing.
# =============================================================================
def _alert_time_ist(created_at: str) -> datetime | None:
    """alerts.created_at is UTC (isoformat, normally without a zone) -> naive IST."""
    try:
        dt = datetime.fromisoformat(created_at)
    except (ValueError, TypeError):
        return None
    if dt.tzinfo is not None:
        return (dt - dt.utcoffset()).replace(tzinfo=None) + IST_OFFSET
    return dt + IST_OFFSET


def _alert_stats_ranks_for_past_day(date_str: str, token: str | None):
    """({symbol: {type, rank, pct}}, universe, state) for a past day. state: ok | ranking | no_token."""
    def load():
        with get_db() as conn:
            rows = conn.execute("SELECT symbol, pct FROM fno_daily_change WHERE date = ? AND pct IS NOT NULL",
                                (date_str,)).fetchall()
        return [(r["symbol"], float(r["pct"])) for r in rows]
    data = load()
    if len(data) < 150:
        if not token:
            return {}, 0, "no_token"
        with _fno_rank_lock:
            free = _fno_rank_state["state"] != "running"
            if free:
                _fno_rank_state.update(state="running", done=0, total=0, error=None)
        if free:
            threading.Thread(target=_fno_rank_worker, args=(token, date_str, [date_str]), daemon=True).start()
        return {}, 0, "ranking"
    gainers = sorted((d for d in data if d[1] > 0), key=lambda x: -x[1])
    losers = sorted((d for d in data if d[1] < 0), key=lambda x: x[1])
    out = {}
    for i, (sym, pct) in enumerate(gainers, 1):
        out[sym] = {"type": "gain", "rank": i, "pct": round(pct, 2)}
    for i, (sym, pct) in enumerate(losers, 1):
        out[sym] = {"type": "lose", "rank": i, "pct": round(pct, 2)}
    return out, len(data), "ok"


@app.route("/api/alert-stats")
def api_alert_stats():
    date_str = request.args.get("date") or _ist_today_str()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "date must be YYYY-MM-DD"}), 400
    try:
        alerts = _alerts_for_ist_date(date_str)
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    token = get_setting("upstox_access_token")
    is_today = date_str == _ist_today_str()
    movers_map: dict = {}
    movers_state, movers_note = "ok", ""
    if is_today:
        data = get_fno_movers_cached(token)
        if data and data.get("status") == "ok":
            for g in data.get("gainers", []):
                movers_map[g["symbol"]] = {"type": "gain", "rank": g["rank"], "pct": g["pct"]}
            for l in data.get("losers", []):
                movers_map[l["symbol"]] = {"type": "lose", "rank": l["rank"], "pct": l["pct"]}
            movers_note = f"Live Top 10 as of {data.get('as_of')} (refreshes every 5 min)"
        else:
            movers_state = "unavailable"
            movers_note = "Live movers unavailable (no Upstox token, or not computed yet)"
    else:
        movers_map, universe, movers_state = _alert_stats_ranks_for_past_day(date_str, token)
        movers_note = {"ok": f"End-of-day ranking of {universe} F&O stocks",
                       "ranking": "Building the day's ranking from Upstox daily candles (about a minute) - refreshing...",
                       "no_token": "No Upstox token saved, so this day's ranking can't be built"}[movers_state]
    rows = []
    for a in alerts:
        sym = (a.get("symbol") or "").strip().upper()
        t_ist = _alert_time_ist(a.get("created_at"))
        cat = categorize(a)
        m = movers_map.get(sym)
        agrees = None
        if m and cat in ("Buy", "Sell"):
            agrees = (m["type"] == "gain") == (cat == "Buy")
        rows.append({"symbol": sym, "alert_type": (a.get("alert_name") or a.get("scan_name") or "").strip(),
                     "category": cat, "time": t_ist.strftime("%H:%M:%S") if t_ist else "",
                     "_sort": t_ist.isoformat() if t_ist else "", "mover": m, "agrees": agrees})
    try:
        for ev in _lowvol_day_events(date_str):          # Low Volume breakouts count as alerts here too
            sym, cat = (ev.get("symbol") or "").strip().upper(), ev.get("side")
            if not sym or cat not in ("Buy", "Sell"):
                continue
            hm = str(ev.get("bo_time") or "")
            hms = hm + ":00" if len(hm) == 5 else hm
            m = movers_map.get(sym)
            agrees = ((m["type"] == "gain") == (cat == "Buy")) if m else None
            rows.append({"symbol": sym, "alert_type": f"Low Volume breakout - {cat}", "category": cat,
                         "time": hms, "_sort": f"{date_str}T{hms}", "mover": m, "agrees": agrees})
    except Exception as e:
        print(f"[alert-stats] low volume rows failed: {type(e).__name__}: {e}", flush=True)
    rows.sort(key=lambda r: r["_sort"])
    summary: dict = {}
    for r in rows:
        s = summary.setdefault(r["alert_type"] or "(unnamed)", {"alert_type": r["alert_type"] or "(unnamed)",
                               "category": r["category"], "alerts": 0, "symbols": set(),
                               "top10_same_dir": set(), "top10_opposite": set()})
        s["alerts"] += 1
        s["symbols"].add(r["symbol"])
        if r["mover"] and r["mover"]["rank"] <= 10 and r["agrees"] is not None:
            (s["top10_same_dir"] if r["agrees"] else s["top10_opposite"]).add(r["symbol"])
    summ = []
    for s in summary.values():
        n = len(s["symbols"])
        summ.append({"alert_type": s["alert_type"], "category": s["category"], "alerts": s["alerts"], "stocks": n,
                     "top10_same": len(s["top10_same_dir"]), "top10_opposite": len(s["top10_opposite"]),
                     "top10_same_pct": round(len(s["top10_same_dir"]) / n * 100, 1) if n else 0})
    summ.sort(key=lambda x: -x["alerts"])
    return jsonify({"date": date_str, "is_today": is_today, "movers_state": movers_state, "movers_note": movers_note,
                    "total_alerts": len(rows), "unique_stocks": len({r["symbol"] for r in rows}),
                    "rows": [{k: v for k, v in r.items() if k != "_sort"} for r in rows], "summary": summ})


def _lowvol_day_events(date_str: str) -> list:
    """Everything the Low Volume scanner did on one IST day: the logged signals (taken and skipped, with reasons -
    logged only while auto-entry is ON) plus every paper trade opened from the scanner (auto or manual Enter)
    that has no logged signal, each with its paper result."""
    sigs = sorted(_lowvol_signals_load(date_str).values(), key=lambda x: (x.get("bo_time", ""), x.get("at", "")))
    trades = []
    try:
        with get_db() as conn:
            rows = conn.execute(
                "SELECT id, symbol, direction, entry_time, spot_entry_price, status, pnl_pct FROM paper_trades "
                "WHERE scan_name = 'Low Volume Scanner' OR alert_name = 'Low Volume breakout' "
                "ORDER BY id DESC LIMIT 300").fetchall()
        for r in rows:
            r = dict(r)
            stamp = ist_stamp(r.get("entry_time"))
            if stamp[:10] == date_str:
                trades.append({**r, "entry_ist": stamp[11:19]})
    except Exception as e:
        print(f"[alert-stats-lowvol] trades query failed: {type(e).__name__}: {e}", flush=True)
    used = set()
    out = []
    for sg in sigs:
        row = dict(sg)
        if sg.get("decision") == "TAKEN":
            for t in trades:
                if t["id"] not in used and t["symbol"] == sg.get("symbol") and t["direction"] == sg.get("side"):
                    used.add(t["id"])
                    row["pnl_pct"] = t.get("pnl_pct") if t.get("status") == "CLOSED" else None
                    row["trade_status"] = t.get("status")
                    break
        out.append(row)
    for t in sorted(trades, key=lambda x: x["entry_ist"]):      # trades with no logged signal, e.g. the manual Enter button
        if t["id"] in used:
            continue
        out.append({"symbol": t["symbol"], "side": t["direction"], "bo_time": t["entry_ist"][:5],
                    "price": t.get("spot_entry_price"), "bo_vol_x": None, "move_pct": None, "decision": "TAKEN",
                    "reason": "Trade opened from the Low Volume scanner (manual Enter or no signal logged)",
                    "pnl_pct": t.get("pnl_pct") if t.get("status") == "CLOSED" else None,
                    "trade_status": t.get("status")})
    return out


@app.route("/api/alert-stats-lowvol")
def api_alert_stats_lowvol():
    date_str = request.args.get("date") or _ist_today_str()
    try:
        datetime.strptime(date_str, "%Y-%m-%d")
    except ValueError:
        return jsonify({"error": "date must be YYYY-MM-DD"}), 400
    return jsonify({"date": date_str, "signals": _lowvol_day_events(date_str)})


@app.route("/api/alert-stats-range")
def api_alert_stats_range():
    """Multi-day monitoring. ?days=N (last N weekdays up to today) &top=5|10|15|20|30.
    Per alert type: distinct stock-days alerted, and how many of them were among that day's Top N movers
    in the alert's direction (Buy -> gainers, Sell -> losers). Past days use the stored end-of-day ranking
    (built in the background if missing); today uses the live Top 10."""
    try:
        days = min(60, max(1, int(request.args.get("days", 10))))
        top = int(request.args.get("top", 10))
    except ValueError:
        return jsonify({"error": "days and top must be numbers"}), 400
    if top not in (5, 10, 15, 20, 30):
        top = 10
    today = _ist_today_str()
    dates, d = [], datetime.strptime(today, "%Y-%m-%d")
    while len(dates) < days:
        if d.weekday() < 5:
            dates.append(d.strftime("%Y-%m-%d"))
        d -= timedelta(days=1)
    dates.sort()
    try:
        alerts_by_date = {dt: _alerts_for_ist_date(dt) for dt in dates}
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    alert_dates = [dt for dt in dates if alerts_by_date[dt]]
    token = get_setting("upstox_access_token")
    ranks: dict = {}          # date -> {"gain": {sym: rank}, "lose": {sym: rank}, "limit": N}
    missing: list = []
    state, universe = "ok", 0
    past = [dt for dt in alert_dates if dt != today]
    if past:
        with get_db() as conn:
            counts = {r["date"]: r["n"] for r in conn.execute(
                "SELECT date, COUNT(*) AS n FROM fno_daily_change WHERE date >= ? AND date <= ? GROUP BY date",
                (past[0], past[-1])).fetchall()}
            have = [dt for dt in past if counts.get(dt, 0) >= 150]
            for dt in have:
                rows = conn.execute("SELECT symbol, pct FROM fno_daily_change WHERE date = ? AND pct IS NOT NULL",
                                    (dt,)).fetchall()
                data = [(r["symbol"], float(r["pct"])) for r in rows]
                universe = max(universe, len(data))
                g = sorted((x for x in data if x[1] > 0), key=lambda x: -x[1])[:top]
                l = sorted((x for x in data if x[1] < 0), key=lambda x: x[1])[:top]
                ranks[dt] = {"gain": {s: i for i, (s, _p) in enumerate(g, 1)},
                             "lose": {s: i for i, (s, _p) in enumerate(l, 1)}, "limit": top}
        missing = [dt for dt in past if dt not in ranks]
        if missing:
            if not token:
                state = "no_token"
            else:
                with _fno_rank_lock:
                    free = _fno_rank_state["state"] != "running"
                    if free:
                        _fno_rank_state.update(state="running", done=0, total=0, error=None)
                if free:
                    threading.Thread(target=_fno_rank_worker, args=(token, missing[0], list(missing)), daemon=True).start()
                state = "ranking"
    note_parts = []
    if today in alert_dates:
        snap = get_fno_movers_cached(token)
        if snap and snap.get("status") == "ok":
            ranks[today] = {"gain": {m["symbol"]: m["rank"] for m in snap.get("gainers", []) if m["rank"] <= top},
                            "lose": {m["symbol"]: m["rank"] for m in snap.get("losers", []) if m["rank"] <= top},
                            "limit": min(top, 10)}
            universe = universe or snap.get("universe", 0)
            if top > 10:
                note_parts.append("Today only has the live Top 10, so today counts hits within Top 10")
        else:
            missing.append(today)
            note_parts.append("Today's live movers are unavailable, so today is left out")
    types: dict = {}
    for dt in alert_dates:
        if dt not in ranks:
            continue
        rk = ranks[dt]
        seen: dict = {}
        for a in alerts_by_date[dt]:
            sym = (a.get("symbol") or "").strip().upper()
            name = (a.get("alert_name") or a.get("scan_name") or "").strip() or "(unnamed)"
            cat = categorize(a)
            t = types.setdefault(name, {"alert_type": name, "category": cat, "alerts": 0, "stock_days": 0,
                                        "hit": 0, "opp": 0, "per_date": {}, "active": set()})
            t["alerts"] += 1
            if (name, sym) in seen:
                continue
            seen[(name, sym)] = True
            t["stock_days"] += 1
            t["active"].add(dt)
            pd = t["per_date"].setdefault(dt, [0, 0])
            pd[0] += 1
            if cat in ("Buy", "Sell"):
                same = rk["gain"].get(sym) if cat == "Buy" else rk["lose"].get(sym)
                opposite = rk["lose"].get(sym) if cat == "Buy" else rk["gain"].get(sym)
                if same:
                    t["hit"] += 1
                    pd[1] += 1
                elif opposite:
                    t["opp"] += 1
    out = []
    for t in types.values():
        directional = t["category"] in ("Buy", "Sell")
        out.append({"alert_type": t["alert_type"], "category": t["category"], "active_days": len(t["active"]),
                    "alerts": t["alerts"], "stock_days": t["stock_days"], "hit": t["hit"] if directional else None,
                    "opp": t["opp"] if directional else None,
                    "hit_pct": round(t["hit"] / t["stock_days"] * 100, 1) if directional and t["stock_days"] else None,
                    "per_date": t["per_date"]})
    out.sort(key=lambda x: -x["stock_days"])
    baseline = round(top / universe * 100, 1) if universe else None
    if state == "ranking":
        note_parts.append("Building the end-of-day ranking for " + ", ".join(missing) + " (about a minute) - refreshing...")
    elif state == "no_token":
        note_parts.append("No Upstox token saved, so " + ", ".join(missing) + " can't be ranked and are left out")
    return jsonify({"state": state, "top": top, "days": days, "dates": dates, "ranked_dates": sorted(ranks),
                    "missing_dates": missing, "baseline_pct": baseline, "note": ". ".join(note_parts), "types": out})


# =============================================================================
# Gate Backtest: replays the Live Confirmation Gate on PAST closed paper trades.
# Read-only analysis - never places or changes anything.
#   1. "Prepare data" fetches, per past trade, the stock's and the option's 1-minute prices for the 40
#      minutes after entry (same Upstox history Exit Compare uses) and stores them in gate_bt_trades.
#   2. Any gate setting is then evaluated instantly from that stored data (no more Upstox calls).
# Approximations (shown on the page): minute candles, not ticks; if one minute contains both the
# "against" and the "confirm" level the trade is counted as REJECTED (conservative); live would exit
# with paper (the paper exit price is used); no slippage or charges.
# =============================================================================
_GBT_PATH_MIN = 40
_GBT_MAX_TRADES = 600
_gbt_lock = threading.Lock()
_gbt_job: dict = {"state": "idle"}


def _gbt_build_path(entry_ist: datetime, spot_1m: list, opt_1m: list) -> dict:
    """Per-minute prices after entry. off = whole minutes after the entry minute (off 0 = the entry minute)."""
    base = entry_ist.replace(second=0, microsecond=0)
    s, o, ref0 = [], [], None
    for r in spot_1m:
        off = int((_to_naive_ist(r[0]) - base).total_seconds() // 60)
        if off == 0:
            ref0 = r[4]
        elif 1 <= off <= _GBT_PATH_MIN:
            s.append([off, r[2], r[3], r[4]])
    for r in opt_1m:
        off = int((_to_naive_ist(r[0]) - base).total_seconds() // 60)
        if 0 <= off <= _GBT_PATH_MIN:
            o.append([off, r[4]])
    return {"ref0": ref0, "s": s, "o": o}


def _gbt_worker(token: str, trades: list) -> None:
    job = _gbt_job
    cache: dict = {}
    try:
        for t in trades:
            try:
                entry_ist = datetime.fromisoformat(t["entry_time"]) + IST_OFFSET
                day = entry_ist.strftime("%Y-%m-%d")
                now_ist = datetime.utcnow() + IST_OFFSET
                if day == now_ist.strftime("%Y-%m-%d") and now_ist.strftime("%H:%M") < "15:30":
                    job["waiting"] += 1
                    continue
                spot_key = get_instrument_key(t["symbol"])
                opt_key = t.get("paper_instrument_key")
                if not spot_key or not opt_key:
                    _gbt_save(t["id"], day, "no_data", "no instrument key", None)
                    job["no_data"] += 1
                    continue
                if (spot_key, day) not in cache:
                    cache[(spot_key, day)] = _fetch_1min_raw(spot_key, token, day=day)
                    time.sleep(0.15)
                spot_1m = cache[(spot_key, day)]
                try:
                    opt_1m = _fetch_1min_raw(opt_key, token, day=day)
                except Exception:
                    opt_1m = []
                time.sleep(0.15)
                if not spot_1m or not opt_1m:
                    _gbt_save(t["id"], day, "no_data",
                              "no option candles (contract may have expired)" if spot_1m else "no underlying candles", None)
                    job["no_data"] += 1
                    continue
                _gbt_save(t["id"], day, "ok", "v1", _gbt_build_path(entry_ist, spot_1m, opt_1m))
                job["done_ok"] += 1
            except Exception:
                job["no_data"] += 1
            finally:
                job["checked"] += 1
        job["state"] = "done"
    except Exception as e:
        job["state"] = "error"
        job["error"] = f"{type(e).__name__}: {e}"[:200]


def _gbt_save(trade_id: int, trade_date: str, status: str, note: str, path) -> None:
    with get_db() as conn:
        conn.execute(
            "INSERT INTO gate_bt_trades (trade_id, trade_date, status, note, path) VALUES (?,?,?,?,?) "
            "ON CONFLICT (trade_id) DO UPDATE SET trade_date = EXCLUDED.trade_date, status = EXCLUDED.status, "
            "note = EXCLUDED.note, path = EXCLUDED.path",
            (trade_id, trade_date, status, note, json.dumps(path, separators=(",", ":")) if path is not None else None))
        conn.commit()


@app.route("/api/gate-backtest/prepare", methods=["POST"])
def api_gate_backtest_prepare():
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"status": "error", "message": "No Upstox token saved - log in to Upstox first"}), 400
    retry = bool((request.get_json(silent=True) or {}).get("retry"))
    with _gbt_lock:
        if _gbt_job.get("state") == "running":
            return jsonify(dict(_gbt_job))
        try:
            with get_db() as conn:
                skip = "status = 'ok'" if retry else "status IN ('ok', 'no_data')"
                trades = [dict(r) for r in conn.execute(
                    "SELECT id, symbol, direction, entry_time, paper_instrument_key FROM paper_trades "
                    "WHERE status = 'CLOSED' AND direction IN ('Buy', 'Sell') AND entry_time IS NOT NULL "
                    "AND entry_price IS NOT NULL AND exit_price IS NOT NULL AND paper_instrument_key IS NOT NULL "
                    "AND COALESCE(paper_option_label, '') NOT LIKE ? "
                    f"AND id NOT IN (SELECT trade_id FROM gate_bt_trades WHERE {skip}) "
                    "ORDER BY id DESC LIMIT ?", ("EQUITY%", _GBT_MAX_TRADES)).fetchall()]
        except Exception as e:
            return jsonify({"status": "error", "message": f"could not list trades: {type(e).__name__}"}), 500
        _gbt_job.clear()
        _gbt_job.update(state="running", total=len(trades), checked=0, done_ok=0, no_data=0, waiting=0, error=None)
        if not trades:
            _gbt_job["state"] = "done"
            return jsonify(dict(_gbt_job))
        threading.Thread(target=_gbt_worker, args=(token, trades), daemon=True).start()
        return jsonify(dict(_gbt_job))


@app.route("/api/gate-backtest/status")
def api_gate_backtest_status():
    with get_db() as conn:
        n_ok = conn.execute("SELECT COUNT(*) AS n FROM gate_bt_trades WHERE status = 'ok'").fetchone()["n"]
        n_no = conn.execute("SELECT COUNT(*) AS n FROM gate_bt_trades WHERE status = 'no_data'").fetchone()["n"]
    return jsonify({"job": dict(_gbt_job), "ready": n_ok, "no_data": n_no})


def _gbt_simulate(direction: str, ref: float, ref_prem, path: dict, exit_off, p: dict) -> dict:
    """One trade, one gate setting. p: mode ('1'|'2'), move, wait, pullback, chase (all in % / minutes)."""
    sign = 1 if direction == "Buy" else -1
    move = p["move"]
    confirm_at = move if move > 0 else 0.02
    reject_at = p["pullback"] if p["mode"] == "2" else (move if move > 0 else 0.05)
    opt = path.get("o") or []
    for off, hi, lo, _c in path.get("s") or []:
        if off > p["wait"]:
            break
        if exit_off is not None and off > exit_off:
            return {"decision": "EXPIRED", "why": "paper closed first"}
        fav = ((hi - ref) / ref * 100.0) if sign == 1 else ((ref - lo) / ref * 100.0)
        adv = ((ref - lo) / ref * 100.0) if sign == 1 else ((hi - ref) / ref * 100.0)
        rej, conf = adv >= reject_at, fav >= confirm_at
        if rej:                       # also covers the ambiguous minute that has both levels (conservative)
            return {"decision": "REJECTED", "why": "against the trade"}
        if conf:
            prem = None
            for o_off, o_close in opt:
                if o_off <= off:
                    prem = o_close
                else:
                    break
            if p["chase"] > 0 and prem and ref_prem and (prem - ref_prem) / ref_prem * 100.0 > p["chase"]:
                return {"decision": "REJECTED", "why": "premium already ran (chase cap)"}
            return {"decision": "APPROVED", "off": off, "prem": prem}
    return {"decision": "EXPIRED", "why": "sideways"}


def _gbt_load(direction: str, d_from: str, d_to: str) -> list:
    sql = ("SELECT t.id, t.direction, t.entry_price, t.exit_price, t.exit_time, t.entry_time, t.spot_entry_price, g.trade_date, g.path "
           "FROM gate_bt_trades g JOIN paper_trades t ON t.id = g.trade_id "
           "WHERE g.status = 'ok' AND t.status = 'CLOSED'")
    args: list = []
    if direction in ("Buy", "Sell"):
        sql += " AND t.direction = ?"; args.append(direction)
    if d_from:
        sql += " AND g.trade_date >= ?"; args.append(d_from)
    if d_to:
        sql += " AND g.trade_date <= ?"; args.append(d_to)
    sql += " ORDER BY g.trade_date, t.id"
    with get_db() as conn:
        rows = [dict(r) for r in conn.execute(sql, tuple(args)).fetchall()]
    out = []
    for r in rows:
        try:
            path = json.loads(r["path"])
            entry_ist = datetime.fromisoformat(r["entry_time"]) + IST_OFFSET
            exit_off = None
            if r.get("exit_time"):
                exit_off = int(((datetime.fromisoformat(r["exit_time"]) + IST_OFFSET)
                                - entry_ist.replace(second=0, microsecond=0)).total_seconds() // 60)
            ref = r.get("spot_entry_price") or path.get("ref0")
            if not ref or not r["entry_price"] or not r["exit_price"]:
                continue
            out.append({"id": r["id"], "date": r["trade_date"], "dir": r["direction"], "ref": ref, "ref_prem": r["entry_price"],
                        "exit": r["exit_price"], "exit_off": exit_off, "path": path,
                        "paper_pct": (r["exit_price"] / r["entry_price"] - 1) * 100.0})
        except Exception:
            continue
    return out


def _gbt_stats(vals: list) -> dict:
    n = len(vals)
    if not n:
        return {"n": 0, "avg": None, "win": None, "total": None, "pf": None}
    wins = [v for v in vals if v > 0]
    loss = -sum(v for v in vals if v < 0)
    return {"n": n, "avg": round(sum(vals) / n, 2), "win": round(len(wins) / n * 100, 1), "total": round(sum(vals), 1),
            "pf": round(sum(wins) / loss, 2) if loss > 0 else None}


def _gbt_evaluate(trades: list, p: dict) -> dict:
    res = [(t, _gbt_simulate(t["dir"], t["ref"], t["ref_prem"], t["path"], t["exit_off"], p)) for t in trades]
    appr = [(t, s) for t, s in res if s["decision"] == "APPROVED"]
    live_pcts, paper_appr = [], []
    for t, s in appr:
        paper_appr.append(t["paper_pct"])
        if s.get("prem"):
            live_pcts.append((t["exit"] / s["prem"] - 1) * 100.0)      # entering later, at the premium live would pay
        else:
            live_pcts.append(t["paper_pct"])
    rest = [t["paper_pct"] for t, s in res if s["decision"] != "APPROVED"]
    half = len(trades) // 2
    first_dates = {t["id"] for t in trades[:half]}
    h1 = [lp for (t, _s), lp in zip(appr, live_pcts) if t["id"] in first_dates]
    h2 = [lp for (t, _s), lp in zip(appr, live_pcts) if t["id"] not in first_dates]
    return {"trades": len(trades),
            "approved": _gbt_stats(live_pcts), "approved_paper": _gbt_stats(paper_appr),
            "filtered_out": _gbt_stats(rest), "rejected": sum(1 for _t, s in res if s["decision"] == "REJECTED"),
            "expired": sum(1 for _t, s in res if s["decision"] == "EXPIRED"),
            "half1_avg": _gbt_stats(h1)["avg"] if len(h1) >= 3 else None,
            "half2_avg": _gbt_stats(h2)["avg"] if len(h2) >= 3 else None,
            "half1_n": len(h1), "half2_n": len(h2)}


def _gbt_reason_text(direction: str, ref: float, ref_prem, path: dict, exit_off, p: dict, sim: dict) -> str:
    """A plain-English reason for one replayed Case 2 decision, in the same spirit as the live gate's own notes."""
    sign = 1 if direction == "Buy" else -1
    move, pb, wait = p["move"], p["pullback"], p["wait"]
    confirm_at = move if move > 0 else 0.02
    reject_at = pb if p["mode"] == "2" else (move if move > 0 else 0.05)
    move_txt = f"{move:g}%" if move > 0 else "any move"
    worst = best = 0.0
    stop_off = None
    for off, hi, lo, _c in path.get("s") or []:
        if off > wait or (exit_off is not None and off > exit_off):
            break
        fav = ((hi - ref) / ref * 100.0) if sign == 1 else ((ref - lo) / ref * 100.0)
        adv = ((ref - lo) / ref * 100.0) if sign == 1 else ((hi - ref) / ref * 100.0)
        worst, best = max(worst, adv), max(best, fav)
        stop_off = off
        if adv >= reject_at or fav >= confirm_at:
            break
    tag = "Case 2 replay"
    d, why = sim.get("decision"), sim.get("why")
    if d == "APPROVED":
        txt = (f"{tag} - approved at minute {sim.get('off')}: stock moved {best:+.2f}% in the trade's direction "
               f"(needs {move_txt}), deepest dip -{worst:.2f}% (limit {pb:g}%)")
        prem = sim.get("prem")
        if prem and ref_prem:
            txt += f"; option premium {prem:g} vs paper {ref_prem:g} ({(prem - ref_prem) / ref_prem * 100:+.1f}%)"
        return txt
    if d == "REJECTED" and why and "premium" in why:
        return f"{tag} - rejected: confirmed ({best:+.2f}%) but the option premium had already run more than {p['chase']:g}%, so the live entry is skipped"
    if d == "REJECTED":
        return f"{tag} - rejected: stock went {worst:.2f}% against the trade, beyond the {pb:g}% pullback limit"
    if why == "paper closed first":
        return f"{tag} - expired: paper trade closed before the {move_txt} confirmation"
    return (f"{tag} - expired: best move only {best:+.2f}% within {wait:g} min (needs {move_txt}); "
            f"deepest dip -{worst:.2f}% (limit {pb:g}%)")


def _gbt_replay_ids(ids: list, p: dict) -> dict:
    """Re-judges specific CLOSED paper trades under one gate setting p, from their prepared 1-minute paths
    (Gate Backtest 'Prepare / update data'). Returns {trade_id: {decision, why}}; a trade with no prepared
    data is simply absent."""
    out: dict = {}
    ids = [int(i) for i in ids if i is not None]
    if not ids:
        return out
    marks = ",".join("?" * len(ids))
    with get_db() as conn:
        rows = [dict(r) for r in conn.execute(
            "SELECT t.id, t.direction, t.entry_price, t.exit_price, t.exit_time, t.entry_time, t.spot_entry_price, g.path "
            "FROM gate_bt_trades g JOIN paper_trades t ON t.id = g.trade_id "
            f"WHERE g.status = 'ok' AND t.status = 'CLOSED' AND t.id IN ({marks})", tuple(ids)).fetchall()]
    for r in rows:
        try:
            path = json.loads(r["path"])
            entry_ist = datetime.fromisoformat(r["entry_time"]) + IST_OFFSET
            exit_off = None
            if r.get("exit_time"):
                exit_off = int(((datetime.fromisoformat(r["exit_time"]) + IST_OFFSET)
                                - entry_ist.replace(second=0, microsecond=0)).total_seconds() // 60)
            ref = r.get("spot_entry_price") or path.get("ref0")
            if not ref or not r["entry_price"]:
                continue
            sim = _gbt_simulate(r["direction"], ref, r["entry_price"], path, exit_off, p)
            out[r["id"]] = {"decision": sim["decision"], "why": sim.get("why"),
                            "reason": _gbt_reason_text(r["direction"], ref, r["entry_price"], path, exit_off, p, sim)}
        except Exception:
            continue
    return out


def _gbt_params_from_request() -> dict | None:
    a = request.args
    try:
        p = {"mode": "2" if a.get("mode") == "2" else "1", "move": float(a.get("move", 0.2)),
             "wait": float(a.get("wait", 3)), "pullback": float(a.get("pullback", 0.5)), "chase": float(a.get("chase", 10))}
    except ValueError:
        return None
    if not (0 <= p["move"] <= 5 and 0.5 <= p["wait"] <= _GBT_PATH_MIN and 0.1 <= p["pullback"] <= 5 and 0 <= p["chase"] <= 100):
        return None
    return p


@app.route("/api/gate-backtest/run")
def api_gate_backtest_run():
    p = _gbt_params_from_request()
    if p is None:
        return jsonify({"error": "invalid parameters"}), 400
    trades = _gbt_load(request.args.get("direction", "All"), request.args.get("from", ""), request.args.get("to", ""))
    base = _gbt_stats([t["paper_pct"] for t in trades])
    return jsonify({"params": p, "baseline": base, "result": _gbt_evaluate(trades, p)})


@app.route("/api/gate-backtest/grid")
def api_gate_backtest_grid():
    mode = "2" if request.args.get("mode") == "2" else "1"
    try:
        chase = float(request.args.get("chase", 10))
    except ValueError:
        chase = 10.0
    trades = _gbt_load(request.args.get("direction", "All"), request.args.get("from", ""), request.args.get("to", ""))
    base = _gbt_stats([t["paper_pct"] for t in trades])
    rows = []
    # Every option the Settings page offers, so one click covers all possibilities.
    moves = (0, 0.05, 0.1, 0.15, 0.2, 0.3, 0.5)            # 0 = "any move in direction"
    waits = (1, 2, 3, 5, 10, 15, 20, 30)
    if mode == "1":
        combos = [(m, w, 0.5) for m in moves for w in waits]
    else:
        combos = [(m, w, pb) for m in moves for pb in (0.3, 0.5, 0.75, 1.0, 1.5) for w in waits]
    for m, w, pb in combos:
        p = {"mode": mode, "move": m, "wait": w, "pullback": pb, "chase": chase}
        rows.append({"move": m, "wait": w, "pullback": pb if mode == "2" else None, "result": _gbt_evaluate(trades, p)})
    return jsonify({"mode": mode, "baseline": base, "rows": rows, "trades": len(trades)})


@app.route("/gate-backtest")
def gate_backtest_page():
    return render_template("gate_backtest.html", active_tab="gate_backtest")


@app.route("/alert-stats")
def alert_stats_page():
    return render_template("alert_stats.html", active_tab="alert_stats", date=_ist_today_str())


@app.route("/first-candle")
def first_candle_page():
    return render_template("first_candle.html", active_tab="first_candle", date=_ist_today_str())


# =============================================================================
# Manual-exit vs RSI-rule shadow log. RECORD-ONLY: nothing here ever opens,
# closes or alters a trade. For every trade closed with "Manual exit" it
# re-runs the exact RSI Simple Exit rule (check_rsi_simple_exit, same
# settings, same warm-up) over that day's candles and records when it would
# have fired and what it would have booked, next to what the manual exit made.
# Also records how many minutes the option actually traded while held, which
# explains exits that print exactly the entry price (contract didn't trade).
# =============================================================================
_SHADOW_COLS = [
    "trade_id", "trade_date", "symbol", "direction", "quantity", "entry_price",
    "manual_exit_time", "manual_exit_price", "manual_pnl",
    "rsi_fired", "rsi_fire_time", "rsi_fire_value", "rsi_price", "rsi_pnl", "rsi_basis",
    "diff_pnl", "option_minutes_traded", "minutes_held", "note", "final", "computed_at", "strategy",
]


def _to_naive_ist(ts: str) -> datetime:
    dt = datetime.fromisoformat(ts)
    if dt.tzinfo is not None:
        dt = (dt - dt.utcoffset()).replace(tzinfo=None) + IST_OFFSET
    return dt


def _fetch_1min_raw(instrument_key: str, access_token: str, day: str | None = None) -> list:
    """Raw 1-minute candles [ts, o, h, l, c, vol, oi], oldest first - today's
    session by default, or a past `day` (YYYY-MM-DD) from the historical
    endpoint. Minutes in which nothing traded are absent for illiquid contracts."""
    q = urllib.parse.quote(instrument_key, safe='|')
    if day and day < _ist_today_str():
        url = f"https://api.upstox.com/v3/historical-candle/{q}/minutes/1/{day}/{day}"
    else:
        url = f"https://api.upstox.com/v3/historical-candle/intraday/{q}/minutes/1"
    req = urllib.request.Request(url, headers={
        "Authorization": f"Bearer {_mkt_token(access_token)}", "Accept": "application/json",
        "User-Agent": BROWSER_USER_AGENT,
    })
    with urllib.request.urlopen(req, timeout=15) as resp:
        payload = json.loads(resp.read().decode())
    return sorted(payload.get("data", {}).get("candles", []), key=lambda c: c[0])


def _spot_5min_buckets(rows: list, now_ist: datetime) -> list:
    """[(bucket_start_ist, (o, h, l, c))] for COMPLETE 5-min buckets only."""
    buckets: dict = {}
    for r in rows:
        st = _to_naive_ist(r[0])
        k = st.replace(minute=(st.minute // 5) * 5, second=0, microsecond=0)
        b = buckets.get(k)
        if b is None:
            buckets[k] = [r[1], r[2], r[3], r[4]]
        else:
            b[1] = max(b[1], r[2]); b[2] = min(b[2], r[3]); b[3] = r[4]
    return [(k, tuple(v)) for k, v in sorted(buckets.items()) if k + timedelta(minutes=5) <= now_ist]


def _engine_series(warm: list, today_prefix: list, min_candles: int = 30) -> list:
    """The exact candle list get_5min_candles_with_warmup hands the exit rule."""
    if len(today_prefix) >= min_candles or not warm:
        return today_prefix
    return warm[-(min_candles - len(today_prefix)):] + today_prefix


def _option_price_at(opt_rows: list, when_ist: datetime):
    """Close of the last 1-min option candle that ended at/before when_ist
    (what an LTP quote would have shown). None if it hasn't traded yet today."""
    best = None
    for r in opt_rows:
        if _to_naive_ist(r[0]) + timedelta(minutes=1) <= when_ist:
            best = r[4]
        else:
            break
    return best


def compute_rsi_shadow(trade: dict, access_token: str, now_ist: datetime | None = None) -> dict:
    now_ist = now_ist or (datetime.utcnow() + IST_OFFSET)
    entry_ist = datetime.fromisoformat(trade["entry_time"]) + IST_OFFSET
    exit_ist = datetime.fromisoformat(trade["exit_time"]) + IST_OFFSET
    qty = trade.get("original_quantity") or trade.get("quantity") or 1
    entry_price = trade["entry_price"]
    manual_pnl = trade.get("pnl")
    trade_date = entry_ist.strftime("%Y-%m-%d")
    out = {
        "trade_id": trade["id"], "trade_date": trade_date, "symbol": trade["symbol"],
        "direction": trade["direction"], "quantity": qty, "entry_price": entry_price,
        "strategy": trade.get("strategy") or "", "manual_exit_time": exit_ist.strftime("%H:%M:%S"), "manual_exit_price": trade.get("exit_price"),
        "manual_pnl": manual_pnl, "rsi_fired": None, "rsi_fire_time": None, "rsi_fire_value": None,
        "rsi_price": None, "rsi_pnl": None, "rsi_basis": None, "diff_pnl": None,
        "option_minutes_traded": None, "minutes_held": None, "note": "",
        "final": 1 if (trade_date < now_ist.strftime("%Y-%m-%d") or now_ist.strftime("%H:%M") >= "15:30") else 0,
        "computed_at": datetime.utcnow().isoformat(),
    }
    notes = []
    spot_key = get_instrument_key(trade["symbol"])
    opt_key = trade.get("paper_instrument_key")
    if not spot_key or not opt_key or str(trade.get("paper_option_label") or "").startswith("EQUITY"):
        out["note"] = "not an option trade / no instrument key - not comparable"
        return out
    try:
        spot_rows = _fetch_1min_raw(spot_key, access_token)
        opt_rows = _fetch_1min_raw(opt_key, access_token)
    except Exception as e:
        out["note"] = f"candle fetch failed: {type(e).__name__}"
        out["final"] = 0
        return out
    if not spot_rows:
        out["note"] = "no underlying candles returned (older than today? intraday data only covers the current session)"
        out["final"] = 0
        return out

    # liquidity: did the option trade while held? (explains exit == entry)
    held = [r for r in opt_rows if entry_ist <= _to_naive_ist(r[0]) < exit_ist]
    out["option_minutes_traded"] = len(held)
    out["minutes_held"] = max(0, int((exit_ist - entry_ist).total_seconds() // 60))
    if trade.get("exit_price") == entry_price:
        notes.append(f"exit==entry: option traded in {len(held)} of {out['minutes_held']} minutes held")

    buckets = _spot_5min_buckets(spot_rows, now_ist)
    try:
        warm = fetch_prev_session_5min_candles(spot_key, access_token)
    except Exception:
        warm = []
    rule = dict(rsi_period=get_rsi_period(), call_threshold=get_rsi_call_threshold(),
                put_warning_threshold=get_rsi_put_warning_threshold(), confirm_candles=get_rsi_confirm_candles())
    # Compare against the rule the trade was actually running under. Today's
    # trades mixed RSI Simple and RSI Momentum (Settings was changed mid-day).
    strat = trade.get("strategy") or ""
    if strat == "RSI_MOMENTUM":
        rule_name = "RSI Momentum"
        notes.append("momentum rule uses base RSI/EMA settings (live may apply mid-day / Deep-ITM overrides)")
        def rule_fn(series):
            return check_rsi_momentum_exit(trade["direction"], series, ema_period=get_rsi_ema_period(), **rule)
    else:
        rule_name = "RSI Simple"
        if strat not in ("RSI_SIMPLE", ""):
            notes.append(f"trade ran {strat}; compared against RSI Simple")
        def rule_fn(series):
            return check_rsi_simple_exit(trade["direction"], series, **rule)
    today_ohlc = [ohlc for _, ohlc in buckets]
    ends = [k + timedelta(minutes=5) for k, _ in buckets]

    # the live loop's very first pass looks at candles already closed at entry
    fire_time = fire_rsi = None
    closed_at_entry = [i for i, e in enumerate(ends) if e <= entry_ist]
    if closed_at_entry:
        i = closed_at_entry[-1]
        hit, info = rule_fn(_engine_series(warm, today_ohlc[:i + 1]))
        if hit:
            fire_time, fire_rsi = entry_ist, info.get("rsi")
    if fire_time is None:
        for i, e in enumerate(ends):
            if e <= entry_ist:
                continue
            hit, info = rule_fn(_engine_series(warm, today_ohlc[:i + 1]))
            if hit:
                fire_time, fire_rsi = e, info.get("rsi")
                break

    if fire_time is not None:
        out["rsi_fired"] = 1
        out["rsi_fire_time"] = fire_time.strftime("%H:%M:%S")
        out["rsi_fire_value"] = fire_rsi
        out["rsi_basis"] = f"{rule_name} fired"
        when = fire_time
        if fire_time <= exit_ist:
            notes.append("rule would have fired BEFORE the manual exit - check the strategy/threshold settings active at that time")
    else:
        out["rsi_fired"] = 0
        auto_exit = get_auto_exit_time()
        end_dt = None
        if auto_exit:
            try:
                hh, mm = auto_exit.split(":")
                end_dt = entry_ist.replace(hour=int(hh), minute=int(mm), second=0, microsecond=0)
            except Exception:
                end_dt = None
        end_dt = end_dt or entry_ist.replace(hour=15, minute=30, second=0, microsecond=0)
        when = min(now_ist, end_dt) if trade_date == now_ist.strftime("%Y-%m-%d") else end_dt
        out["rsi_basis"] = f"{rule_name} never fired - held to {when.strftime('%H:%M')}"

    price = _option_price_at(opt_rows, when)
    out["rsi_price"] = price
    if price is not None:
        out["rsi_pnl"] = round((price - entry_price) * qty, 2)
        if manual_pnl is not None:
            out["diff_pnl"] = round(out["rsi_pnl"] - manual_pnl, 2)
    else:
        notes.append("option had not traded by then - no price to book")
    out["note"] = "; ".join(notes)
    return out


def _save_rsi_shadow(row: dict) -> None:
    cols = _SHADOW_COLS
    sql = (f"INSERT INTO rsi_shadow ({','.join(cols)}) VALUES ({','.join('?' * len(cols))}) "
           f"ON CONFLICT (trade_id) DO UPDATE SET "
           + ",".join(f"{c} = EXCLUDED.{c}" for c in cols if c != "trade_id"))
    with get_db() as conn:
        conn.execute(sql, tuple(row.get(c) for c in cols))
        conn.commit()


def compute_shadow_for_date(date_str: str, access_token: str) -> int:
    day = datetime.strptime(date_str, "%Y-%m-%d")
    start = (day - IST_OFFSET).isoformat()
    end = (day + timedelta(days=1) - IST_OFFSET).isoformat()
    with get_db() as conn:
        trades = [dict(r) for r in conn.execute(
            "SELECT * FROM paper_trades WHERE status = 'CLOSED' AND exit_reason = 'Manual exit' "
            "AND exit_time >= ? AND exit_time < ? ORDER BY id", (start, end)).fetchall()]
        # rows saved before the strategy column existed (strategy IS NULL) are recomputed once
        done = {r["trade_id"] for r in conn.execute("SELECT trade_id FROM rsi_shadow WHERE final = 1 AND strategy IS NOT NULL").fetchall()}
    n = 0
    for t in trades:
        if t["id"] in done:
            continue
        _save_rsi_shadow(compute_rsi_shadow(t, access_token))
        n += 1
    return n


_shadow_thread_started = False


def _shadow_daily_loop() -> None:
    """Once per trading day, shortly after the close, fills the shadow log for
    that day's manual exits. Only touches the database inside the 15:40-16:30
    IST window, so it never keeps Neon awake the rest of the day."""
    done_date = None
    while True:
        try:
            now = datetime.utcnow() + IST_OFFSET
            today = now.strftime("%Y-%m-%d")
            if now.weekday() < 5 and "15:40" <= now.strftime("%H:%M") <= "16:30" and done_date != today:
                token = get_setting("upstox_access_token")
                if token:
                    for job in (compute_shadow_for_date, fill_volume_alert_outcomes, auto_refresh_table):
                        try:
                            job(today, token)
                        except Exception as e:
                            print(f"[shadow-loop] {job.__name__} error: {e}")
                    done_date = today
        except Exception as e:
            print(f"[shadow-loop] error: {e}")
        time.sleep(120)


def ensure_shadow_loop_started() -> None:
    global _shadow_thread_started
    if _shadow_thread_started:
        return
    _shadow_thread_started = True
    threading.Thread(target=_shadow_daily_loop, daemon=True, name="shadow-daily").start()


def _shadow_rows(date_str: str) -> tuple[list[dict], dict]:
    with get_db() as conn:
        rows = [dict(r) for r in conn.execute(
            "SELECT * FROM rsi_shadow WHERE trade_date = ? ORDER BY manual_exit_time", (date_str,)).fetchall()]
    both = [r for r in rows if r["rsi_pnl"] is not None and r["manual_pnl"] is not None]
    summary = {
        "trades_logged": len(rows), "comparable": len(both),
        "manual_total": round(sum(r["manual_pnl"] for r in both), 2),
        "rsi_rule_total": round(sum(r["rsi_pnl"] for r in both), 2),
        "rsi_rule_minus_manual": round(sum(r["diff_pnl"] for r in both), 2),
        "rule_better_count": sum(1 for r in both if (r["diff_pnl"] or 0) > 0),
        "manual_better_count": sum(1 for r in both if (r["diff_pnl"] or 0) < 0),
    }
    return rows, summary


@app.route("/api/shadow/rsi-vs-manual")
def api_shadow_rsi_vs_manual():
    date_str = request.args.get("date") or (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    try:
        if request.args.get("refresh") == "1":
            token = get_setting("upstox_access_token")
            if not token:
                return jsonify({"error": "No Upstox token saved"}), 400
            compute_shadow_for_date(date_str, token)
        rows, summary = _shadow_rows(date_str)
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    return jsonify({"date": date_str, "summary": summary, "rows": rows})


@app.route("/api/diag/equal-price-exits")
def api_diag_equal_price_exits():
    """Explains trades that exited at exactly the entry price: for each, how
    many minutes the option actually traded while held (today's session only)."""
    date_str = request.args.get("date") or (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    token = get_setting("upstox_access_token")
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    day = datetime.strptime(date_str, "%Y-%m-%d")
    start = (day - IST_OFFSET).isoformat()
    end = (day + timedelta(days=1) - IST_OFFSET).isoformat()
    with get_db() as conn:
        trades = [dict(r) for r in conn.execute(
            "SELECT * FROM paper_trades WHERE status = 'CLOSED' AND exit_price = entry_price "
            "AND exit_time >= ? AND exit_time < ? ORDER BY id", (start, end)).fetchall()]
    out = []
    for t in trades:
        item = {"trade_id": t["id"], "symbol": t["symbol"], "contract": t.get("paper_option_label"),
                "entry_price": t["entry_price"], "exit_reason": t["exit_reason"]}
        try:
            rows = _fetch_1min_raw(t["paper_instrument_key"], token) if t.get("paper_instrument_key") else []
            e_ist = datetime.fromisoformat(t["entry_time"]) + IST_OFFSET
            x_ist = datetime.fromisoformat(t["exit_time"]) + IST_OFFSET
            held = [r for r in rows if e_ist <= _to_naive_ist(r[0]) < x_ist]
            item["minutes_held"] = int((x_ist - e_ist).total_seconds() // 60)
            item["minutes_option_traded"] = len(held)
            item["volume_while_held"] = sum((r[5] or 0) for r in held)
            lo = min((r[3] for r in held), default=None)
            hi = max((r[2] for r in held), default=None)
            item["price_range_while_held"] = [lo, hi]
            if not held:
                item["verdict"] = "option did not trade while held - exit used the stale last-traded price"
            elif lo == hi == t["entry_price"]:
                item["verdict"] = ("option traded but every print (high/low/close) stayed at the entry price - "
                                   "thin, sticky market; exit==entry is genuine but the price is not reliable")
            else:
                item["verdict"] = "option traded at different prices while held - exit price should have moved; investigate"
        except Exception as e:
            item["verdict"] = f"could not check: {type(e).__name__}"
        out.append(item)
    return jsonify({"date": date_str, "count": len(out), "trades": out})


def _vt_underlying_day(key: str, access_token: str, day: str) -> list:
    """The underlying's 5-minute candles for one IST day (today via the intraday
    endpoint, an earlier day via the historical one), oldest first."""
    q = urllib.parse.quote(key, safe='|')
    if day < _ist_today_str():
        url = f"https://api.upstox.com/v3/historical-candle/{q}/minutes/5/{day}/{day}"
    else:
        url = f"https://api.upstox.com/v3/historical-candle/intraday/{q}/minutes/5"
    return [c for c in _vol_fetch_candles(url, access_token) if c[0][:10] == day]


def _vt_warmup_before(key: str, access_token: str, day: str) -> list:
    """(o, h, l, c) 5-minute candles from the sessions BEFORE `day`, for RSI warm-up."""
    d = datetime.strptime(day, "%Y-%m-%d")
    url = (f"https://api.upstox.com/v3/historical-candle/{urllib.parse.quote(key, safe='|')}/minutes/5/"
           f"{(d - timedelta(days=1)).strftime('%Y-%m-%d')}/{(d - timedelta(days=8)).strftime('%Y-%m-%d')}")
    try:
        raw = _vol_fetch_candles(url, access_token)
    except Exception:
        return []
    return [(c[1], c[2], c[3], c[4]) for c in raw][-60:]


def _vt_volume_series(raw_day: list, slots: dict) -> list:
    """The directional-volume reading at EVERY 5-minute close of the day, using
    exactly the same maths as _build_volume_reading: [(end_ist, {'buy': (label,
    ratio), 'sell': (label, ratio)})]."""
    closed = []
    for c in sorted(raw_day, key=lambda c: c[0]):
        start = datetime.strptime(c[0][:19], "%Y-%m-%dT%H:%M:%S")
        if start.hour * 60 + start.minute >= _VOL_CONTINUOUS_END_MINUTES:
            continue
        closed.append((start, c))

    def side_ratio(c, side):
        base = slots.get(c[0][11:16])
        if not base or base["n"] < _VOL_MIN_HISTORY_SESSIONS or base[side] <= 0:
            return None
        buy, sell = _directional_pressure(c[2], c[3], c[4], c[5])
        return (buy if side == "buy" else sell) / base[side]

    out = []
    for i, (start, c) in enumerate(closed):
        prev = closed[i - 1][1] if i > 0 else None
        rd = {}
        for side in ("buy", "sell"):
            r = side_ratio(c, side)
            pr = side_ratio(prev, side) if prev else None
            rd[side] = (_volume_strength_label(r, pr), None if r is None else round(r, 2))
        out.append((start + timedelta(minutes=5), rd))
    return out


def _vt_rsi_marks(direction: str, warm: list, raw_day: list, t0: datetime, eod: datetime):
    """Minutes after the alert at which the RSI Simple / RSI Momentum exit rule
    (current settings) would first fire - evaluated on the candles already
    closed at the alert and then at every later 5-minute close."""
    candles = []
    for c in sorted(raw_day, key=lambda c: c[0]):
        st = datetime.strptime(c[0][:19], "%Y-%m-%dT%H:%M:%S")
        candles.append((st + timedelta(minutes=5), (c[1], c[2], c[3], c[4])))
    rule = dict(rsi_period=get_rsi_period(), call_threshold=get_rsi_call_threshold(),
                put_warning_threshold=get_rsi_put_warning_threshold(), confirm_candles=get_rsi_confirm_candles())
    ema = get_rsi_ema_period()
    simple = mom = None
    for T in [t0] + [e for e, _ in candles if t0 < e <= eod]:
        prefix = [ohlc for e, ohlc in candles if e <= T]
        if not prefix:
            continue
        series = _engine_series(warm, prefix)
        minute = max(1, int(-(-(T - t0).total_seconds() // 60)))
        if simple is None and check_rsi_simple_exit(direction, series, **rule)[0]:
            simple = minute
        if mom is None and check_rsi_momentum_exit(direction, series, ema_period=ema, **rule)[0]:
            mom = minute
        if simple is not None and mom is not None:
            break
    return simple, mom


def fill_volume_alert_outcomes(date_str: str, access_token: str, now_ist: datetime | None = None) -> dict:
    """Measures what each logged alert's option did next, from the option's own
    1-minute candles (closes): its price at the alert and +15/+30/+60 minutes
    and at the close, plus the peak and the deepest dip inside the first 60
    minutes (and the peak of the whole day) with how many minutes after the
    alert each happened, and how many of the first 30 minutes actually traded.
    Same method for every group. Re-measures rows still lacking the newer
    columns, so older rows are upgraded in place."""
    now_ist = now_ist or (datetime.utcnow() + IST_OFFSET)
    with get_db() as conn:
        rows = [dict(r) for r in conn.execute(
            "SELECT * FROM volume_alert_log WHERE ist_date = ? AND (final = 0 OR traded_min_30 IS NULL "
            "OR opt_path IS NULL OR vol_path IS NULL) ORDER BY id LIMIT 300",
            (date_str,)).fetchall()]
    day_over = date_str < now_ist.strftime("%Y-%m-%d") or now_ist.strftime("%H:%M") >= "15:30"
    auto_exit = get_auto_exit_time()
    try:
        hh, mm = (auto_exit or "15:20").split(":")
        eod = datetime.strptime(date_str, "%Y-%m-%d").replace(hour=int(hh), minute=int(mm))
    except Exception:
        eod = datetime.strptime(date_str, "%Y-%m-%d").replace(hour=15, minute=20)
    cache: dict = {}
    ucache: dict = {}
    is_past_day = date_str < _ist_today_str()
    out = {"date": date_str, "rows": len(rows), "measured": 0, "failed": 0}
    for r in rows:
        try:
            if r["option_key"] not in cache:
                cache[r["option_key"]] = _fetch_1min_raw(r["option_key"], access_token, day=date_str)
            opt = cache[r["option_key"]]
            t0 = datetime.fromisoformat(r["alert_time"]) + IST_OFFSET
            def at(when):
                return _option_price_at(opt, when) if when <= now_ist else None
            vals = {"p0": at(t0), "p15": at(t0 + timedelta(minutes=15)), "p30": at(t0 + timedelta(minutes=30)),
                    "p60": at(t0 + timedelta(minutes=60)), "p_eod": at(eod) if eod > t0 else None}
            cs = []
            for c in opt:
                st = _to_naive_ist(c[0])
                cs.append((st, st + timedelta(minutes=1), c[4], c[5] or 0))
            def series(limit):
                return [(max(1, int(-(-(en - t0).total_seconds() // 60))), cl)
                        for st, en, cl, v in cs if st >= t0 and st < limit and en <= now_ist]
            s60, sday = series(t0 + timedelta(minutes=60)), series(eod)
            def peak(sr):
                if not sr:
                    return None, None, None
                i = 0
                for k, (m, cl) in enumerate(sr):
                    if cl > sr[i][1]:
                        i = k
                return sr[i][1], sr[i][0], i
            pk60, pk60_min, pk_i = peak(s60)
            dd60 = min((cl for _, cl in s60), default=None)
            dd_pre60 = min((cl for _, cl in s60[:pk_i + 1]), default=None) if pk_i is not None else None
            pk_day, pk_day_min, _ = peak(sday)
            w30 = [x for x in cs if x[0] >= t0 and x[0] < t0 + timedelta(minutes=30) and x[1] <= now_ist]
            traded_min_30 = sum(1 for x in w30 if x[3] > 0)
            vol30 = float(sum(x[3] for x in w30))

            # --- the per-minute option path and the volume / RSI signals the Exit Lab replays ---
            path_json, vol_json, rsi_s, rsi_m = "[]", None, None, None
            if vals["p0"] is not None:
                ends_closes = [(en, cl) for st, en, cl, v in cs]
                path, j, last = [], 0, vals["p0"]
                for i in range(1, max(0, int((eod - t0).total_seconds() // 60)) + 1):
                    when = t0 + timedelta(minutes=i)
                    if when > now_ist:
                        break
                    while j < len(ends_closes) and ends_closes[j][0] <= when:
                        last = ends_closes[j][1]
                        j += 1
                    path.append(round(last, 2))
                path_json = json.dumps(path, separators=(",", ":"))
                try:
                    ukey = get_instrument_key(r["symbol"])
                    if ukey:
                        if (ukey, date_str) not in ucache:
                            raw_day = _vt_underlying_day(ukey, access_token, date_str)
                            slots = (_get_volume_history_before(ukey, access_token, date_str) if is_past_day
                                     else _get_volume_history(ukey, access_token))
                            warm = _vt_warmup_before(ukey, access_token, date_str)
                            ucache[(ukey, date_str)] = (raw_day, slots, warm)
                            time.sleep(0.15)
                        raw_day, slots, warm = ucache[(ukey, date_str)]
                        side = "buy" if r["category"] == "Buy" else "sell"
                        vp = []
                        for end, rd in _vt_volume_series(raw_day, slots):
                            if t0 < end <= eod:
                                lab, ratio = rd[side]
                                vp.append([max(1, int(-(-(end - t0).total_seconds() // 60))),
                                           {"Strong": "S", "Moderate": "M", "Weak": "W"}.get(lab, "N"), ratio])
                        vol_json = json.dumps(vp, separators=(",", ":"))
                        rsi_s, rsi_m = _vt_rsi_marks(r["category"], warm, raw_day, t0, eod)
                except Exception:
                    vol_json = None      # stays NULL so the next measurement run retries it
            with get_db() as conn:
                conn.execute(
                    "UPDATE volume_alert_log SET p0 = ?, p15 = ?, p30 = ?, p60 = ?, p_eod = ?, opt_candles_30 = ?, "
                    "traded_min_30 = ?, vol30 = ?, pk60 = ?, pk60_min = ?, dd60 = ?, dd_pre60 = ?, pk_day = ?, "
                    "pk_day_min = ?, opt_path = ?, vol_path = ?, rsi_simple_min = ?, rsi_mom_min = ?, final = ? WHERE id = ?",
                    (vals["p0"], vals["p15"], vals["p30"], vals["p60"], vals["p_eod"], len(w30), traded_min_30, vol30,
                     pk60, pk60_min, dd60, dd_pre60, pk_day, pk_day_min, path_json, vol_json, rsi_s, rsi_m,
                     1 if day_over else 0, r["id"]))
                conn.commit()
            out["measured"] += 1
        except Exception:
            out["failed"] += 1
    _exit_lab_cache.clear()
    return out


def _vt_group(r: dict) -> str:
    if r["decision"] == "ENTERED":
        return "Strong - traded" if (r.get("vol_label") or "") == "Strong" else "Traded without Strong (rule was off)"
    if r["decision"] == "STRONG_NOT_TAKEN":
        return "Strong - not taken (trade open etc.)"
    lab = r["vol_label"] or "None"
    return f"{lab} - skipped" if lab in ("Moderate", "Weak") else "No reading - skipped"


_VT_ORDER = ["Strong - traded", "Strong - not taken (trade open etc.)", "Moderate - skipped", "Weak - skipped", "No reading - skipped",
             "Traded without Strong (rule was off)"]
_VT_BUCKETS = ("Strong", "Moderate", "Weak")
_VT_STOPS = (3, 5, 8, 10, 15)
_VT_TARGETS = (3, 5, 8, 10, 15)
_VT_LIQUID_MIN_TRADED_MINUTES = 5


def _vt_liquid(r: dict) -> bool:
    """Liquid = the option really traded (volume > 0) in 5+ of the first 30 minutes."""
    return (r.get("traded_min_30") or 0) >= _VT_LIQUID_MIN_TRADED_MINUTES


def _vt_pc(r: dict, col: str):
    v, p0 = r.get(col), r.get("p0")
    return None if v is None or not p0 else (v - p0) / p0 * 100


def _vt_avg(xs):
    xs = [x for x in xs if x is not None]
    return round(sum(xs) / len(xs), 2) if xs else None


def _vt_med(xs):
    import statistics
    xs = [x for x in xs if x is not None]
    return round(statistics.median(xs), 2) if xs else None


def _volume_test_summary(rows: list[dict], liquid_only: bool = False) -> list[dict]:
    """Per decision group: how the option moved after the alert (all long
    options, so a positive % always means the alert's direction was right)."""
    groups: dict[str, list[dict]] = {g: [] for g in _VT_ORDER}
    for r in rows:
        if not r.get("p0") or (liquid_only and not _vt_liquid(r)):
            continue
        groups[_vt_group(r)].append(r)
    out = []
    for g in _VT_ORDER:
        rs = groups[g]
        p30 = [x for x in (_vt_pc(r, "p30") for r in rs) if x is not None]
        item = {"group": g, "n": len(rs), "n30": len(p30)}
        for col, key in (("p15", "avg15"), ("p30", "avg30"), ("p60", "avg60"), ("p_eod", "avg_eod")):
            item[key] = _vt_avg([_vt_pc(r, col) for r in rs])
        item["med30"] = _vt_med(p30)
        item["up30"] = round(100 * sum(1 for v in p30 if v > 0) / len(p30), 1) if p30 else None
        out.append(item)
    return out


def _volume_test_analysis(rows: list[dict]) -> dict:
    """Exit-strategy evidence, by volume strength at the alert: how far and how
    fast the option moves, how deep it dips first, and how often a stop or a
    target would have been touched in the first 60 minutes."""
    by = {b: [r for r in rows if r.get("p0") and r.get("vol_label") == b] for b in _VT_BUCKETS}
    speed = []
    for b in _VT_BUCKETS:
        rs = by[b]
        pk = [None if _vt_pc(r, "pk60") is None else max(0.0, _vt_pc(r, "pk60")) for r in rs]
        dd = [None if _vt_pc(r, "dd60") is None else min(0.0, _vt_pc(r, "dd60")) for r in rs]
        dpre = [None if _vt_pc(r, "dd_pre60") is None else min(0.0, _vt_pc(r, "dd_pre60")) for r in rs]
        pkd = [None if _vt_pc(r, "pk_day") is None else max(0.0, _vt_pc(r, "pk_day")) for r in rs]
        speed.append({
            "bucket": b, "n": len(rs), "avg_peak60": _vt_avg(pk), "med_peak60": _vt_med(pk),
            "med_min_peak60": _vt_med([r.get("pk60_min") for r in rs]), "avg_dip60": _vt_avg(dd),
            "med_dip_pre": _vt_med(dpre), "avg_peak_day": _vt_avg(pkd),
            "med_min_peak_day": _vt_med([r.get("pk_day_min") for r in rs]), "avg_close": _vt_avg([_vt_pc(r, "p_eod") for r in rs]),
        })
    stops = []
    for lv in _VT_STOPS:
        row = {"level": lv}
        for b in _VT_BUCKETS:
            have = [r for r in by[b] if _vt_pc(r, "dd60") is not None]
            touched = [r for r in have if _vt_pc(r, "dd60") <= -lv]
            rec = [r for r in touched if _vt_pc(r, "p60") is not None]
            row[b] = {
                "touched": round(100 * len(touched) / len(have), 0) if have else None,
                "recovered": round(100 * sum(1 for r in rec if _vt_pc(r, "p60") >= 0) / len(rec), 0) if rec else None,
            }
        stops.append(row)
    targets = []
    for lv in _VT_TARGETS:
        row = {"level": lv}
        for b in _VT_BUCKETS:
            have = [r for r in by[b] if _vt_pc(r, "pk60") is not None]
            row[b] = round(100 * sum(1 for r in have if _vt_pc(r, "pk60") >= lv) / len(have), 0) if have else None
        targets.append(row)
    windows = [("09:20-10:30", "09:20", "10:30"), ("10:30-12:30", "10:30", "12:30"), ("12:30-15:15", "12:30", "15:15")]
    tod = []
    for name, lo, hi in windows:
        for label, pick in (("Strong", lambda r: r.get("vol_label") == "Strong"),
                            ("Moderate/Weak", lambda r: r.get("vol_label") in ("Moderate", "Weak"))):
            rs = [r for r in rows if r.get("p0") and pick(r)
                  and lo <= (datetime.fromisoformat(r["alert_time"]) + IST_OFFSET).strftime("%H:%M") < hi]
            p30 = [x for x in (_vt_pc(r, "p30") for r in rs) if x is not None]
            tod.append({
                "window": name, "bucket": label, "n": len(rs), "avg30": _vt_avg(p30),
                "avg60": _vt_avg([_vt_pc(r, "p60") for r in rs]), "avg_close": _vt_avg([_vt_pc(r, "p_eod") for r in rs]),
                "up30": round(100 * sum(1 for v in p30 if v > 0) / len(p30), 0) if p30 else None,
                "med_peak60": _vt_med([None if _vt_pc(r, "pk60") is None else max(0.0, _vt_pc(r, "pk60")) for r in rs]),
                "med_min_peak_day": _vt_med([r.get("pk_day_min") for r in rs]),
            })
    return {"speed": speed, "stops": stops, "targets": targets, "tod": tod}


def _volume_test_view(limit_rows: int = 40, liquid_only: bool = False) -> dict:
    with get_db() as conn:
        rows = [dict(r) for r in conn.execute("SELECT * FROM volume_alert_log ORDER BY id DESC LIMIT 3000").fetchall()]
    use = [r for r in rows if (not liquid_only or _vt_liquid(r))]
    return {
        "total_logged": len(rows),
        "measured": sum(1 for r in rows if r.get("p0")),
        "liquid_only": liquid_only,
        "liquid_count": sum(1 for r in rows if r.get("p0") and _vt_liquid(r)),
        "all": _volume_test_summary(rows),
        "liquid": _volume_test_summary(rows, liquid_only=True),
        "analysis": _volume_test_analysis(use),
        "recent": rows[:limit_rows],
    }


_vt_backfill_state: dict = {"running": False}


def _vt_backfill_job(dates: list[str], token: str, log_alerts: bool = True) -> None:
    """Rebuilds the volume-filter log from alerts already stored in the
    database: for each past Buy/Sell alert, the volume reading AS OF that
    moment, whether a trade was actually opened for it, and (afterwards) what
    its option did. Runs in the background, gently, one alert at a time."""
    st = _vt_backfill_state
    st.update(running=True, started=(datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S"), dates=dates,
              day=None, alerts_seen=0, logged=0, no_reading=0, no_option=0, measured=0, error=None, finished=None)
    try:
        for d in dates:
            st["day"] = d
            alerts = sorted(_alerts_for_ist_date(d), key=lambda a: a["created_at"]) if log_alerts else []
            last_seen: dict = {}
            for a in alerts:
                cat = categorize(a)
                if cat not in ("Buy", "Sell"):
                    continue
                st["alerts_seen"] += 1
                t_utc = datetime.fromisoformat(a["created_at"])
                t_ist = t_utc + IST_OFFSET
                if not ("09:20" <= t_ist.strftime("%H:%M") <= "15:15"):
                    continue
                sym = (a["symbol"] or "").strip().upper()
                try:
                    price = float(str(a["trigger_price"]).replace(",", ""))
                except Exception:
                    continue
                prev = last_seen.get((sym, cat))
                if prev and (t_utc - prev) < timedelta(minutes=15):
                    continue
                last_seen[(sym, cat)] = t_utc
                with get_db() as conn:
                    if conn.execute("SELECT 1 AS x FROM volume_alert_log WHERE symbol = ? AND category = ? AND alert_time = ?",
                                    (sym, cat, a["created_at"])).fetchone():
                        continue
                option = get_atm_option(sym, "CE" if cat == "Buy" else "PE", price)
                if not option:
                    st["no_option"] += 1
                    continue
                reading = _build_volume_reading(sym, token, as_of_ist=t_ist)
                side = reading.get("buy" if cat == "Buy" else "sell") if reading.get("status") == "ok" else None
                if not side or side.get("label") is None:
                    st["no_reading"] += 1
                    time.sleep(0.2)
                    continue
                with get_db() as conn:
                    entered = conn.execute(
                        "SELECT 1 AS x FROM paper_trades WHERE symbol = ? AND entry_time >= ? AND entry_time < ? LIMIT 1",
                        (sym, a["created_at"], (t_utc + timedelta(minutes=4)).isoformat())).fetchone()
                    decision = "ENTERED" if entered else ("STRONG_NOT_TAKEN" if side["label"] == "Strong" else "SKIPPED")
                    conn.execute(
                        "INSERT INTO volume_alert_log (alert_time, ist_date, symbol, category, decision, vol_label, vol_ratio, "
                        "vol_asof, spot_price, option_key, option_label) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                        (a["created_at"], d, sym, cat, decision, side["label"], side["ratio"], reading.get("asof"), price,
                         option["instrument_key"], f"{sym} {option['strike']:g} {'CE' if cat == 'Buy' else 'PE'} exp {option['expiry']}"))
                    conn.commit()
                st["logged"] += 1
                time.sleep(0.3)
            while True:
                r = fill_volume_alert_outcomes(d, token)
                st["measured"] += r["measured"]
                if r["rows"] < 300 or r["measured"] == 0:
                    break
    except Exception as e:
        st["error"] = f"{type(e).__name__}: {e}"[:200]
    finally:
        st["running"] = False
        st["finished"] = (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S")


@app.route("/api/volume-test/backfill")
def api_volume_test_backfill():
    """?from=YYYY-MM-DD&to=YYYY-MM-DD (to defaults to today, max 14 days).
    Starts the background rebuild; watch /api/volume-test/backfill-status."""
    if _vt_backfill_state.get("running"):
        return jsonify({"error": "a backfill is already running", **_vt_backfill_state}), 409
    try:
        token = get_setting("upstox_access_token")
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    if not token:
        return jsonify({"error": "No Upstox token saved"}), 400
    today = (datetime.utcnow() + IST_OFFSET).date()
    try:
        to_d = datetime.strptime(request.args.get("to") or today.strftime("%Y-%m-%d"), "%Y-%m-%d").date()
        from_d = datetime.strptime(request.args.get("from") or (to_d - timedelta(days=6)).strftime("%Y-%m-%d"), "%Y-%m-%d").date()
    except ValueError:
        return jsonify({"error": "dates must be YYYY-MM-DD"}), 400
    if from_d > to_d or (to_d - from_d).days > 14:
        return jsonify({"error": "range must be 1-15 days"}), 400
    dates = [(from_d + timedelta(days=i)).strftime("%Y-%m-%d") for i in range((to_d - from_d).days + 1)
             if (from_d + timedelta(days=i)).weekday() < 5]
    measure_only = request.args.get("measure_only") == "1"   # re-measure existing rows only, log nothing new
    threading.Thread(target=_vt_backfill_job, args=(dates, token, not measure_only), daemon=True, name="vt-backfill").start()
    return jsonify({"started": True, "dates": dates, "status_url": "/api/volume-test/backfill-status"})


@app.route("/api/volume-test/backfill-status")
def api_volume_test_backfill_status():
    return jsonify(_vt_backfill_state)


# =============================================================================
# EXIT LAB - replays a library of exit rules on every logged alert's real
# option path and ranks them. Record-only: it never touches a trade.
# Each alert is "bought" at its alert-time price and followed minute by minute
# (1-minute option closes) with the volume readings and RSI exit signals the
# measurement step stored. Exits happen at the close of the minute the rule
# fires; a round-trip cost % (spread/slippage) is deducted from every trade.
# =============================================================================
_exit_lab_cache: dict = {}
_EXIT_LAB_TTL = 300


def _avol_width(spec: dict, code, ratio, prev):
    """The trailing width (%) the latest volume reading calls for. 0 = volume
    has faded -> exit. `prev` when the reading says nothing (no reading)."""
    if spec["by"] == "label":
        return spec["table"].get(code, prev) if code in ("S", "M", "W") else prev
    if ratio is None:
        return prev
    for min_r, w in spec["table"]:
        if ratio >= min_r:
            return w
    return 0


def _avol_initial_width(spec: dict, r0):
    """Width at entry: the trade opened on a Strong reading of ratio r0."""
    w = _avol_width(spec, "S", r0, None)
    if not w:
        w = max(v for v in (spec["table"].values() if spec["by"] == "label" else [x[1] for x in spec["table"]]))
    return w


_AVOL_STATE_TEXT = {"S": "Strong", "M": "Moderate", "W": "Weak", "N": "no reading"}


def _avol_table_text(spec: dict) -> str:
    if spec["by"] == "label":
        t = spec["table"]
        f = lambda v: "exit" if v == 0 else f"{v:g}%"
        return f"trail by volume: Strong {f(t['S'])} / Moderate {f(t['M'])} / Weak {f(t['W'])}"
    return "trail by volume ratio: " + " / ".join(f">={r:g}x {w:g}%" for r, w in spec["table"]) + " / below: exit"


def _sim_exit(spec: dict, path: list, p0: float, vmap: dict, r0, rsi_s, rsi_m):
    """One exit rule on one alert. path[i] = option price i+1 minutes after the
    alert. Returns (exit_minute, exit_price), or None if there is no path."""
    n = len(path)
    if n == 0 or not p0:
        return None
    kind = spec["kind"]
    if kind == "scale":
        base = _sim_exit(spec["then"], path, p0, vmap, r0, rsi_s, rsi_m)
        if base is None:
            return None
        tgt = p0 * (1 + spec["t1"] / 100)
        hit = next((i + 1 for i in range(base[0]) if path[i] >= tgt), None)
        if hit is not None:
            frac = spec.get("frac", 0.5)
            return base[0], frac * path[hit - 1] + (1 - frac) * base[1]
        return base
    if kind == "avol":
        cap = min(spec.get("max_min") or n, n)
        stop_px = p0 * (1 - spec["stop"] / 100) if spec.get("stop") else None
        arm_px = p0 * (1 + (spec.get("arm") or 0) / 100)
        peak, armed = p0, not spec.get("arm")
        width = _avol_initial_width(spec, r0)
        for i in range(cap):
            px, m = path[i], i + 1
            if stop_px is not None and px <= stop_px:
                return m, px
            if px > peak:
                peak = px
            if m in vmap:
                width = _avol_width(spec, vmap[m][0], vmap[m][1], width)
                if width == 0:
                    return m, px
            if not armed and peak >= arm_px:
                armed = True
            if armed:
                lvl = peak * (1 - width / 100)
                if spec.get("be") and lvl < p0:
                    lvl = p0
                if px <= lvl:
                    return m, px
        return cap, path[cap - 1]
    cap = min(spec.get("max_min") or n, n)
    stop, target, trail = spec.get("stop"), spec.get("target"), spec.get("trail")
    stop_px = p0 * (1 - stop / 100) if stop else None
    tgt_px = p0 * (1 + target / 100) if target else None
    arm_px = p0 * (1 + (spec.get("arm") or 0) / 100)
    be = spec.get("be", False)
    peak, armed = p0, trail is not None and not spec.get("arm")
    mode, streak = spec.get("mode"), 0
    rsi_min = rsi_s if spec.get("which") == "simple" else rsi_m
    for i in range(cap):
        px, m = path[i], i + 1
        if stop_px is not None and px <= stop_px:
            return m, px
        if tgt_px is not None and px >= tgt_px:
            return m, px
        if px > peak:
            peak = px
        if trail is not None:
            if not armed and peak >= arm_px:
                armed = True
            if armed:
                lvl = peak * (1 - trail / 100)
                if be and lvl < p0:
                    lvl = p0
                if px <= lvl:
                    return m, px
        if kind == "vol" and m in vmap:
            code, ratio = vmap[m]
            if mode == "weak":
                hit = code == "W"
            elif mode == "not_strong":
                hit = code in ("M", "W")
            elif mode == "two_not_strong":
                streak = streak + 1 if code in ("M", "W") else 0
                hit = streak >= 2
            elif mode == "half_ratio":
                hit = ratio is not None and bool(r0) and ratio < 0.5 * r0
            else:
                hit = False
            if hit:
                return m, px
        if kind == "rsi" and rsi_min is not None and m >= rsi_min:
            return m, px
    return cap, path[cap - 1]


def _exit_lab_strategies() -> list[dict]:
    out = []
    def add(family, name, **spec):
        live_ok = spec["kind"] in ("bracket", "trail", "vol", "avol") and bool(spec.get("stop"))
        note = ""
        if not live_ok:
            note = {"hold": "no stop-loss - not selectable for real trades",
                    "rsi": "already in Settings (RSI Momentum #10 / RSI Simple #12)",
                    "scale": "needs partial exits - not supported yet",
                    "vol": "volume-only, no stop-loss - use the Volume exit switch in Settings"}.get(spec["kind"], "not selectable")
        slug = "".join(ch if ch.isalnum() else "-" for ch in name.lower())
        slug = "-".join(x for x in slug.split("-") if x)[:70]
        out.append({"family": family, "name": name, "spec": spec, "id": "LAB:" + slug, "live_ok": live_ok, "live_note": note})
    for mins in (15, 30, 45, 60, 90, 120):
        add("Time hold", f"Sell after {mins} min", kind="hold", max_min=mins)
    add("Time hold", "Hold to the end of the day", kind="hold")
    for st in (8, 10, 15, 20):
        add("Stop only", f"Stop -{st}%, otherwise hold to close", kind="bracket", stop=st)
    for st in (8, 10, 15):
        for tg in (10, 15, 20, 30):
            add("Stop + target", f"Stop -{st}% / target +{tg}%", kind="bracket", stop=st, target=tg)
    for st in (10, 15):
        for tr in (5, 8, 10, 15):
            add("Trailing stop", f"Trail {tr}% from the peak (hard stop -{st}%)", kind="trail", trail=tr, stop=st)
    for tr in (5, 8, 10):
        add("Trailing stop", f"Trail {tr}% once up +5% (hard stop -10%)", kind="trail", trail=tr, arm=5, stop=10)
    for arm, tr in ((5, 6), (5, 10), (8, 6), (8, 10)):
        add("Breakeven + trail", f"After +{arm}% lock breakeven, trail {tr}% (stop -10%)", kind="trail", trail=tr, arm=arm, be=True, stop=10)
    for mm in (60, 90):
        for tr in (8, 10):
            add("Trail + time cap", f"Trail {tr}% (stop -10%), sell by {mm} min", kind="trail", trail=tr, stop=10, max_min=mm)
    names = {"weak": "volume turns Weak", "not_strong": "volume drops below Strong", "two_not_strong": "volume below Strong twice in a row",
             "half_ratio": "volume ratio halves vs entry"}
    for mode, label in names.items():
        for st in (None, 10, 15):
            add("Volume exit", f"Exit when {label}" + (f" (stop -{st}%)" if st else ""), kind="vol", mode=mode, stop=st)
    for mode in ("weak", "two_not_strong"):
        add("Volume + trail", f"Exit when {names[mode]} OR trail 10% (stop -10%)", kind="vol", mode=mode, trail=10, stop=10)
    for which, label in (("simple", "RSI Simple"), ("mom", "RSI Momentum")):
        for st in (None, 10, 15):
            add("RSI (your current rules)", f"{label} exit" + (f" (stop -{st}%)" if st else ""), kind="rsi", which=which, stop=st)
    for t1 in (8, 10, 15):
        add("Scale-out", f"Half at +{t1}%, rest trails 10% (stop -10%)", kind="scale", t1=t1, frac=0.5,
            then={"kind": "trail", "trail": 10, "stop": 10})
        add("Scale-out", f"Half at +{t1}%, rest exits when volume turns Weak (stop -10%)", kind="scale", t1=t1, frac=0.5,
            then={"kind": "vol", "mode": "weak", "stop": 10})
    # Volume-adaptive: ONE trailing stop whose width follows the stock's live
    # volume - wide while volume is Strong (let it run), tighter as it fades,
    # and (width 0) out the moment it turns Weak. The hard stop stays throughout.
    label_tables = (("S12 / M6 / exit on Weak", {"S": 12, "M": 6, "W": 0}), ("S15 / M8 / exit on Weak", {"S": 15, "M": 8, "W": 0}),
                    ("S10 / M5 / exit on Weak", {"S": 10, "M": 5, "W": 0}), ("S20 / M10 / exit on Weak", {"S": 20, "M": 10, "W": 0}),
                    ("S12 / M6 / W3", {"S": 12, "M": 6, "W": 3}), ("S15 / M8 / W4", {"S": 15, "M": 8, "W": 4}))
    for label, tab in label_tables:
        for st in (10, 15):
            add("Volume-adaptive", f"Adaptive trail {label} (stop -{st}%)", kind="avol", stop=st, by="label", table=tab)
    for label, tab in (("ratio ladder 15/10/6", [[3.0, 15], [1.5, 10], [1.0, 6]]), ("ratio ladder 12/8/5", [[3.0, 12], [1.5, 8], [1.0, 5]])):
        for st in (10, 15):
            add("Volume-adaptive", f"Adaptive trail {label}, exit below 1x (stop -{st}%)", kind="avol", stop=st, by="ratio", table=tab)
    add("Volume-adaptive", "Adaptive trail S12 / M6 / exit on Weak, breakeven after +8% (stop -10%)", kind="avol", stop=10, by="label",
        table={"S": 12, "M": 6, "W": 0}, arm=8, be=True)
    return out


_LAB_RULES: dict | None = None
_lab_vol_cache: dict = {}
_LAB_VOL_MODE_TEXT = {"weak": "volume turned Weak", "not_strong": "volume dropped below Strong",
                      "two_not_strong": "volume stayed below Strong for 2 readings",
                      "half_ratio": "volume ratio fell below half of its entry level"}


def _lab_rule_by_id(rule_id) -> dict | None:
    """A Lab rule that may drive real trades (needs a hard stop), by its id."""
    global _LAB_RULES
    if not isinstance(rule_id, str) or not rule_id.startswith("LAB:"):
        return None
    if _LAB_RULES is None:
        _LAB_RULES = {x["id"]: x for x in _exit_lab_strategies() if x["live_ok"]}
    return _LAB_RULES.get(rule_id)


def _lab_description(rule_id) -> str:
    r = _lab_rule_by_id(rule_id)
    return (f"Lab rule - {r['name']} ({r['family']}): picked from the Exit Lab; replayed on past alerts there, "
            f"now running as the real exit rule. Its hard stop is placed as the broker-side SL for live trades.") if r else ""


def _lab_live_step(spec: dict, state: dict, entry: float, price: float, elapsed_min: int, vol, r0=None):
    """ONE live evaluation of a Lab rule - the same logic as the replay in
    _sim_exit, but incremental: `state` (peak, armed, volume streak, last
    volume reading seen) is carried between passes. vol = (asof, code, ratio,
    entry_ratio) for the latest volume reading after entry, or None.
    Returns (exit_reason or None, new_state)."""
    st = dict(state)
    peak = max(st.get("peak") or entry, price)
    st["peak"] = peak
    pct = (price / entry - 1) * 100
    stop, target, trail = spec.get("stop"), spec.get("target"), spec.get("trail")
    if stop and price <= entry * (1 - stop / 100):
        return f"hard stop -{stop:g}% hit ({pct:+.1f}%)", st
    if target and price >= entry * (1 + target / 100):
        return f"target +{target:g}% hit ({pct:+.1f}%)", st
    if spec["kind"] == "avol":
        width = st.get("width")
        if width is None:
            width = _avol_initial_width(spec, r0)
            if r0 is not None or spec["by"] == "label":
                st["width"] = width
        if vol:
            asof, code, ratio, _r0 = vol
            if asof != st.get("vol_asof"):                  # a new 5-minute reading
                st["vol_asof"] = asof
                width = _avol_width(spec, code, ratio, width)
                st["width"] = width
                if width == 0:
                    return f"volume faded ({_AVOL_STATE_TEXT.get(code, 'weak')}) at {asof} ({pct:+.1f}%)", st
        arm = spec.get("arm") or 0
        armed = bool(st.get("armed")) or not arm or peak >= entry * (1 + arm / 100)
        st["armed"] = armed
        if armed and width:
            lvl = peak * (1 - width / 100)
            if spec.get("be") and lvl < entry:
                lvl = entry
            if price <= lvl:
                return f"adaptive trail hit (peak {peak:.2f}, trail {width:g}% -> {lvl:.2f}, now {pct:+.1f}%)", st
    if trail is not None:
        arm = spec.get("arm") or 0
        armed = bool(st.get("armed")) or not arm or peak >= entry * (1 + arm / 100)
        st["armed"] = armed
        if armed:
            lvl = peak * (1 - trail / 100)
            if spec.get("be") and lvl < entry:
                lvl = entry
            if price <= lvl:
                return f"trailing stop hit (peak {peak:.2f}, trail {trail:g}% -> {lvl:.2f}, now {pct:+.1f}%)", st
    if spec["kind"] == "vol" and vol:
        asof, code, ratio, r0 = vol
        if asof != st.get("vol_asof"):                      # a new 5-minute reading
            st["vol_asof"] = asof
            mode = spec.get("mode")
            if mode == "weak":
                hit = code == "W"
            elif mode == "not_strong":
                hit = code in ("M", "W")
            elif mode == "two_not_strong":
                st["streak"] = st.get("streak", 0) + 1 if code in ("M", "W") else 0
                hit = st["streak"] >= 2
            elif mode == "half_ratio":
                hit = ratio is not None and bool(r0) and ratio < 0.5 * r0
            else:
                hit = False
            if hit:
                return f"{_LAB_VOL_MODE_TEXT.get(mode, 'volume faded')} at {asof} ({pct:+.1f}%)", st
    cap = spec.get("max_min")
    if cap and elapsed_min >= cap:
        return f"time cap of {cap} min reached ({pct:+.1f}%)", st
    return None, st


def _lab_current_volume(symbol: str, access_token: str, direction: str, after_hhmm: str, r0):
    """Latest 5-minute volume reading for the trade's side, only if it closed
    AFTER the trade began. Cached 45s per stock (one reading per 5-min candle)."""
    hit = _lab_vol_cache.get(symbol)
    if hit and time.time() - hit[0] < 45:
        reading = hit[1]
    else:
        reading = _build_volume_reading(symbol, access_token)
        _lab_vol_cache[symbol] = (time.time(), reading)
    if not reading or reading.get("status") != "ok" or reading.get("asof", "") <= after_hhmm:
        return None
    side = reading["buy" if direction == "Buy" else "sell"]
    return (reading["asof"], {"Strong": "S", "Moderate": "M", "Weak": "W"}.get(side.get("label"), "N"), side.get("ratio"), r0)


def _lab_decide(trade: dict, access_token: str, symbol: str, last_price: float, now_iso: str):
    """The Lab rule on one open trade. Returns (exit_reason or None,
    new_state_json or None when nothing changed)."""
    rule = _lab_rule_by_id(trade.get("strategy"))
    entry = trade.get("entry_price")
    if not rule or not entry or last_price is None:
        return None, None
    try:
        state = json.loads(trade["lab_state"]) if trade.get("lab_state") else {}
    except Exception:
        state = {}
    t0 = datetime.fromisoformat(state.get("t0") or trade["entry_time"])
    elapsed = int((datetime.fromisoformat(now_iso) - t0).total_seconds() // 60)
    vol = None
    if rule["spec"]["kind"] in ("vol", "avol"):
        vol = _lab_current_volume(symbol, access_token, trade["direction"],
                                  (t0 + IST_OFFSET).strftime("%H:%M"), trade.get("entry_volume_ratio"))
    reason, new_state = _lab_live_step(rule["spec"], state, entry, last_price, elapsed, vol, trade.get("entry_volume_ratio"))
    if reason:
        return f"Lab rule '{rule['name']}': {reason}", None
    return None, (json.dumps(new_state, separators=(",", ":")) if new_state != state else None)


def _lab_stop_info(t: dict) -> str:
    """Human text for the Stop column: where this Lab rule's exit sits right now."""
    rule = _lab_rule_by_id(t.get("strategy"))
    entry = t.get("entry_price")
    if not rule or not entry:
        return "Lab rule (unknown id)"
    spec = rule["spec"]
    try:
        state = json.loads(t["lab_state"]) if t.get("lab_state") else {}
    except Exception:
        state = {}
    peak = max(state.get("peak") or entry, entry)
    parts = []
    if spec.get("stop"):
        parts.append(f"Stop -{spec['stop']:g}% ({entry * (1 - spec['stop'] / 100):.2f})")
    if spec.get("trail") is not None:
        if spec.get("arm") and not state.get("armed") and peak < entry * (1 + spec["arm"] / 100):
            parts.append(f"Trail {spec['trail']:g}% arms at +{spec['arm']:g}%")
        else:
            lvl = peak * (1 - spec["trail"] / 100)
            if spec.get("be"):
                lvl = max(lvl, entry)
            parts.append(f"Trail stop {lvl:.2f} (peak {peak:.2f})")
    if spec.get("target"):
        parts.append(f"Target +{spec['target']:g}% ({entry * (1 + spec['target'] / 100):.2f})")
    if spec["kind"] == "avol":
        w = state.get("width")
        if w is None:
            w = _avol_initial_width(spec, t.get("entry_volume_ratio"))
        if spec.get("arm") and not state.get("armed") and peak < entry * (1 + spec["arm"] / 100):
            parts.append(f"Adaptive trail arms at +{spec['arm']:g}%")
        else:
            lvl = peak * (1 - w / 100)
            if spec.get("be"):
                lvl = max(lvl, entry)
            parts.append(f"Adaptive trail {w:g}% now -> stop {lvl:.2f} (peak {peak:.2f})")
        parts.append(_avol_table_text(spec))
    if spec["kind"] == "vol":
        parts.append("exit when " + _LAB_VOL_MODE_TEXT.get(spec.get("mode"), "volume fades"))
    if spec.get("max_min"):
        parts.append(f"sell by {spec['max_min']} min")
    return "Lab: " + " | ".join(parts)


def _lab_metrics(pnls: list[float]) -> dict:
    import statistics
    n = len(pnls)
    wins = [x for x in pnls if x > 0]
    losses = [x for x in pnls if x <= 0]
    avg = sum(pnls) / n
    sd = statistics.pstdev(pnls) if n > 1 else 0.0
    return {
        "avg": round(avg, 2), "med": round(statistics.median(pnls), 2), "win": round(100 * len(wins) / n, 0),
        "avg_win": round(sum(wins) / len(wins), 2) if wins else None,
        "avg_loss": round(sum(losses) / len(losses), 2) if losses else None,
        "pf": round(sum(wins) / abs(sum(losses)), 2) if losses and sum(losses) < 0 else None,
        "worst": round(min(pnls), 2), "best": round(max(pnls), 2),
        "per_risk": round(avg / sd, 2) if sd > 0 else None,
    }


def _lab_sample(bucket: str, liquid: bool) -> list[dict]:
    """The alerts the Exit Lab and the Auto picker replay: price path, volume
    readings and RSI marks parsed, filtered by entry-volume bucket / liquidity."""
    with get_db() as conn:
        rows = [dict(r) for r in conn.execute(
            "SELECT ist_date, alert_time, category, vol_label, vol_ratio, p0, traded_min_30, opt_path, vol_path, rsi_simple_min, rsi_mom_min "
            "FROM volume_alert_log WHERE p0 IS NOT NULL AND opt_path IS NOT NULL ORDER BY id DESC LIMIT 3000").fetchall()]
    sample = []
    for r in rows:
        if bucket != "All" and r["vol_label"] != bucket:
            continue
        is_liquid = _vt_liquid(r)
        if liquid and not is_liquid:
            continue
        try:
            path = json.loads(r["opt_path"])
            vmap = {int(m): (c, ratio) for m, c, ratio in json.loads(r["vol_path"] or "[]")}
            hhmm = (datetime.fromisoformat(r["alert_time"]) + IST_OFFSET).strftime("%H:%M")
        except Exception:
            continue
        if len(path) < 5:
            continue
        sample.append({"day": r["ist_date"], "p0": r["p0"], "path": path, "vmap": vmap, "r0": r["vol_ratio"],
                       "rs": r["rsi_simple_min"], "rm": r["rsi_mom_min"], "hhmm": hhmm, "liquid": is_liquid})
    return sample


def _exit_lab_run(bucket: str = "Strong", liquid: bool = False, cost: float = 1.0) -> dict:
    key = (bucket, liquid, round(cost, 2))
    hit = _exit_lab_cache.get(key)
    if hit and time.time() - hit[0] < _EXIT_LAB_TTL:
        return hit[1]
    t_start = time.time()
    sample = _lab_sample(bucket, liquid)
    days = sorted({a["day"] for a in sample})
    results = []
    for st in _exit_lab_strategies():
        pnls, holds, by_day = [], [], {}
        for a in sample:
            res = _sim_exit(st["spec"], a["path"], a["p0"], a["vmap"], a["r0"], a["rs"], a["rm"])
            if res is None:
                continue
            m, px = res
            pnl = (px / a["p0"] - 1) * 100 - cost
            pnls.append(pnl)
            holds.append(m)
            by_day.setdefault(a["day"], []).append(pnl)
        if not pnls:
            continue
        item = {"name": st["name"], "family": st["family"], "n": len(pnls), "id": st["id"], "live_ok": st["live_ok"],
                "live_note": st["live_note"], "hold": round(sum(holds) / len(holds)), **_lab_metrics(pnls)}
        item["per_day"] = {d: round(sum(v) / len(v), 2) for d, v in by_day.items()}
        item["pos_days"] = sum(1 for v in item["per_day"].values() if v > 0)
        results.append(item)
    results.sort(key=lambda x: x["avg"], reverse=True)
    picks = {}
    if results:
        picks["Highest average"] = results[0]
        with_pf = [x for x in results if x["pf"] is not None]
        if with_pf:
            picks["Best profit factor"] = max(with_pf, key=lambda x: x["pf"])
        with_risk = [x for x in results if x["per_risk"] is not None]
        if with_risk:
            picks["Best return per unit of risk"] = max(with_risk, key=lambda x: x["per_risk"])
        steady = [x for x in results if len(days) >= 2 and x["pos_days"] == len(days)]
        if steady:
            picks["Positive on every day (highest avg)"] = steady[0]
    out = {"bucket": bucket, "liquid": liquid, "cost": cost, "alerts": len(sample), "days": days,
           "strategies_tested": len(results), "results": results, "picks": picks,
           "seconds": round(time.time() - t_start, 1)}
    _exit_lab_cache[key] = (time.time(), out)
    return out


# =============================================================================
# AUTO (volume-driven) exit picker. When switched ON, every new trade gets its
# exit rule chosen automatically from the Exit Lab's replays: by how strong the
# volume was at entry (1-2x / 2-4x / 4x+) and the time of day. A rule is only
# chosen where it (1) has enough alerts, (2) is profitable on most days,
# (3) beats your current exit (RSI Momentum replay) by a clear margin on a
# cautious score (average minus one standard error). Otherwise the trade keeps
# the strategy you had before switching Auto on. The table is rebuilt once a
# day after the close, so a day's picks never use that day's own results.
# =============================================================================
_AUTO_MIN_N = 12
_AUTO_MARGIN = 1.0
_AUTO_COST = 1.5
_AUTO_BUCKETS = ("1-2x", "2-4x", "4x+")
_AUTO_WINDOWS = (("morning", "09:20", "11:00"), ("midday", "11:00", "13:00"), ("afternoon", "13:00", "15:15"))
_auto_pick_context: dict = {}
_auto_table_cache: list = [0.0, None]


def _auto_ratio_bucket(ratio):
    if ratio is None:
        return None
    return "4x+" if ratio >= 4 else ("2-4x" if ratio >= 2 else "1-2x")


def _auto_window(hhmm: str):
    for name, lo, hi in _AUTO_WINDOWS:
        if lo <= hhmm < hi:
            return name
    return None


def _auto_stats(pairs: list) -> dict:
    import statistics, math
    pn = [p for _, p in pairs]
    n = len(pn)
    avg = sum(pn) / n
    se = (statistics.pstdev(pn) / math.sqrt(n)) if n > 1 else abs(avg)
    by_day: dict = {}
    for d, p in pairs:
        by_day.setdefault(d, []).append(p)
    return {"n": n, "avg": round(avg, 2), "score": round(avg - se, 2), "days": len(by_day),
            "pos_days": sum(1 for v in by_day.values() if sum(v) / len(v) > 0)}


def _auto_best(sub: list, rules: list, cost: float):
    """(choice dict or None, why-not text) for one group of alerts."""
    if len(sub) < _AUTO_MIN_N:
        return None, f"only {len(sub)} alerts (need {_AUTO_MIN_N})"
    def run(spec):
        out = []
        for a in sub:
            res = _sim_exit(spec, a["path"], a["p0"], a["vmap"], a["r0"], a["rs"], a["rm"])
            if res:
                out.append((a["day"], (res[1] / a["p0"] - 1) * 100 - cost))
        return out
    base = _auto_stats(run({"kind": "rsi", "which": "mom"}))
    best = None
    for r in rules:
        st = _auto_stats(run(r["spec"]))
        if st["avg"] <= 0 or (st["days"] >= 2 and st["pos_days"] / st["days"] < 0.6):
            continue
        if best is None or st["score"] > best[1]["score"]:
            best = (r, st)
    if best is None:
        return None, "no rule was profitable on enough days"
    r, st = best
    if st["score"] <= base["score"] + _AUTO_MARGIN:
        return None, f"best rule ({r['name']}) did not clearly beat your current exit"
    return {"rule_id": r["id"], "name": r["name"], "family": r["family"], "n": st["n"], "avg": st["avg"],
            "score": st["score"], "pos_days": f"{st['pos_days']}/{st['days']}", "base_avg": base["avg"]}, ""


def _auto_build_table(cost: float = _AUTO_COST) -> dict:
    sample = _lab_sample("Strong", False)
    liquid_sample = [a for a in sample if a["liquid"]]
    liquid_only = len(liquid_sample) >= 40
    if liquid_only:
        sample = liquid_sample
    rules = [x for x in _exit_lab_strategies() if x["live_ok"]]
    out = {"built_at": (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d %H:%M"), "alerts": len(sample),
           "days": sorted({a["day"] for a in sample}), "liquid_only": liquid_only, "cost": cost,
           "min_n": _AUTO_MIN_N, "margin": _AUTO_MARGIN, "buckets": {}, "cells": {}}
    out["global"], out["global_why"] = _auto_best(sample, rules, cost)
    for b in _AUTO_BUCKETS:
        sub = [a for a in sample if _auto_ratio_bucket(a["r0"]) == b]
        ch, why = _auto_best(sub, rules, cost)
        out["buckets"][b] = {"choice": ch, "why": why, "n": len(sub)}
        for w, lo, hi in _AUTO_WINDOWS:
            sub2 = [a for a in sub if lo <= a["hhmm"] < hi]
            ch2, why2 = _auto_best(sub2, rules, cost)
            out["cells"][f"{b}|{w}"] = {"choice": ch2, "why": why2, "n": len(sub2)}
    return out


def _auto_table_load():
    if time.time() - _auto_table_cache[0] < 30:
        return _auto_table_cache[1]
    raw = get_setting("auto_vol_table")
    try:
        table = json.loads(raw) if raw else None
    except Exception:
        table = None
    _auto_table_cache[0], _auto_table_cache[1] = time.time(), table
    return table


def _auto_table_save(table: dict) -> None:
    set_setting("auto_vol_table", json.dumps(table, separators=(",", ":")))
    _auto_table_cache[0], _auto_table_cache[1] = time.time(), table


def auto_refresh_table(_date=None, _token=None) -> None:
    """Daily job (after the close): rebuild the table from everything measured so far."""
    table = _auto_build_table()
    if table["alerts"] >= _AUTO_MIN_N:
        _auto_table_save(table)


def _auto_resolve(table, bucket, window):
    """(level used, choice or None, why-not): the most specific group that has a proven rule."""
    if not table:
        return None, None, "no table built yet"
    if bucket and window:
        c = table["cells"].get(f"{bucket}|{window}")
        if c and c["choice"]:
            return "this volume level + time of day", c["choice"], ""
    if bucket:
        c = table["buckets"].get(bucket)
        if c and c["choice"]:
            return "this volume level", c["choice"], ""
    if table.get("global"):
        return "all Strong alerts", table["global"], ""
    return None, None, table.get("global_why") or "no rule beat your current exit"


def _auto_previous() -> str:
    """The strategy new trades return to when Auto is switched OFF."""
    fb = get_setting("auto_vol_fallback", "RSI_MOMENTUM")
    return "RSI_MOMENTUM" if (not fb or fb == "AUTO_VOL") else fb


def _auto_fallback() -> str:
    """What a trade uses when Auto has no proven rule for its situation: the
    default rule you chose (any selectable Exit Lab rule), else your previous strategy."""
    d = get_setting("auto_vol_default", "")
    if d and _lab_rule_by_id(d):
        return d
    return _auto_previous()


def _strategy_name(strategy_id: str) -> str:
    rule = _lab_rule_by_id(strategy_id) if isinstance(strategy_id, str) and strategy_id.startswith("LAB:") else None
    return rule["name"] if rule else (strategy_id or "")


def _rule_note_core(t: dict) -> str:
    """One line for a trade row: which exit rule it runs and, for Auto trades, why."""
    strat = t.get("strategy") or ""
    try:
        st = json.loads(t.get("lab_state") or "{}")
    except Exception:
        st = {}
    auto = st.get("auto") if isinstance(st, dict) else None
    name = _strategy_name(strat)
    if auto:
        if auto.get("picked"):
            return f"Auto picked: {name} ({auto.get('level')}, {auto.get('n')} alerts)"
        return f"Auto: no proven rule ({auto.get('why') or 'n/a'}) - used default: {name}"
    return f"Exit rule: {name}" if name else ""


def _rule_note(t: dict) -> str:
    """Exit-rule note plus, when known, how the 9:15 volume looked at entry (and
    whether it picked the exit rule). Shown as the small line under the symbol."""
    parts = [_rule_note_core(t)]
    if t.get("strategy") in ("LV_STOP", "IB_STOP"):
        parts[0] = ""                     # the Low Volume / inside-bar line below already says which rule runs
    if t.get("strategy") == "IB_STOP" and t.get("lv_stop") is not None:
        _buy = t.get("direction") == "Buy"
        parts.insert(0, f"INSIDE-BAR TRADE - stop {t['lv_stop']:g}: exit when a 5-min candle closes {'below' if _buy else 'above'} it "
                        f"({'low' if _buy else 'high'} of the {t.get('lv_candle_time') or '?'} inside bar)"
                        + (f"; target {t['lv_target']:g} on the stock" if t.get("lv_target") else ""))
    if t.get("scan_name") == "Low Volume Scanner":
        buy = t.get("direction") == "Buy"
        if t.get("lv_stop") is not None:
            parts.insert(0, f"LOW VOLUME TRADE - stop {t['lv_stop']:g}: exit when a 5-min candle closes {'below' if buy else 'above'} it "
                            f"({'low' if buy else 'high'} of the {t.get('lv_candle_time') or '?'} low-volume candle)"
                            + (f"; target {t['lv_target']:g} on the stock" if t.get("lv_target") else ""))
        else:
            parts.insert(0, "LOW VOLUME TRADE")
    try:
        st = json.loads(t.get("lab_state") or "{}")
    except Exception:
        st = {}
    fcv = st.get("fcv") if isinstance(st, dict) else None
    if fcv and fcv.get("rotation"):
        parts.append("Exit-strategy rotation test")
    elif fcv and fcv.get("auto"):
        parts.append(f"Auto-picked for 9:15 volume {fcv.get('ratio')}x ({fcv.get('band')}), "
                     f"past {fcv.get('n')} trades avg {fcv.get('avg')}%")
    elif fcv:
        parts.append(f"Routed by 9:15 volume {fcv.get('ratio')}x ({fcv.get('band')})")
    try:
        er = json.loads(t.get("entry_rule") or "null")
    except Exception:
        er = None
    if isinstance(er, dict):
        oi = er.get("oi")
        oi_txt = f" OI {oi[0]:+.2f}% -> {oi[1]:+.2f}%" if isinstance(oi, list) and len(oi) == 2 else ""
        liq = er.get("liq")
        if isinstance(liq, list) and len(liq) == 2:
            oi_txt += f" | option {liq[0]:g} lots, {liq[1]}/10 min"
        if er.get("v") == "ALLOWED":
            parts.append(f"Entry rule: allowed, a reading was missing{oi_txt}")
        else:
            parts.append(f"Entry rule passed{oi_txt}")
    if t.get("entry_fc_ratio") is not None:
        txt = f"9:15 vol {t['entry_fc_ratio']}x"
        if t.get("entry_fc_dir_share") is not None:
            txt += f", {t['entry_fc_dir_share']}% {'buying' if t.get('direction') == 'Buy' else 'selling'}"
        parts.append(txt)
    return " | ".join(p for p in parts if p)


def _attach_rule_notes(trades: list) -> None:
    for t in trades:
        try:
            t["rule_note"] = _rule_note(t)
        except Exception:
            t["rule_note"] = ""


def _auto_resolve_entry(symbol: str, category: str):
    """At a new entry with Auto ON: (strategy id for the trade, info dict saved on it)."""
    fallback = _auto_fallback()
    ctx = _auto_pick_context.pop((symbol.upper(), category), None)
    label = ratio = None
    if ctx and time.time() - ctx[0] < 180:
        label, ratio = ctx[1], ctx[2]
    bucket = _auto_ratio_bucket(ratio) if label == "Strong" else None
    window = _auto_window((datetime.utcnow() + IST_OFFSET).strftime("%H:%M"))
    try:
        table = _auto_table_load()
    except Exception:
        table = None
    level, choice, why = _auto_resolve(table, bucket, window)
    base = {"auto": True, "bucket": bucket, "window": window, "ratio": ratio}
    if not choice or not _lab_rule_by_id(choice["rule_id"]):
        return fallback, {**base, "picked": None, "fallback": fallback, "why": why or "rule no longer available"}
    return choice["rule_id"], {**base, "picked": choice["name"], "level": level, "n": choice["n"],
                               "avg": choice["avg"], "base_avg": choice.get("base_avg")}


def _auto_turn_on() -> None:
    cur = get_exit_strategy()
    if cur != "AUTO_VOL":
        set_setting("auto_vol_fallback", cur)
    set_setting("exit_strategy", "AUTO_VOL")


def _auto_state() -> dict:
    fb = _auto_fallback()
    return {"active": get_exit_strategy() == "AUTO_VOL", "live_ok": get_setting("auto_vol_live_ok", "false") == "true",
            "fallback": fb, "fallback_name": _strategy_name(fb), "previous": _auto_previous(),
            "default": get_setting("auto_vol_default", "") or "", "table": _auto_table_load()}


@app.route("/api/auto-vol/action", methods=["POST"])
def api_auto_vol_action():
    """The Auto picker's switches: on / off / live_on / live_off / refresh / set_default."""
    action = (request.get_json(silent=True) or {}).get("action")
    try:
        if action == "on":
            _auto_turn_on()
            if _auto_table_load() is None:
                t = _auto_build_table()
                if t["alerts"] >= _AUTO_MIN_N:
                    _auto_table_save(t)
        elif action == "off":
            set_setting("exit_strategy", _auto_previous())
        elif action == "set_default":
            rid = (request.get_json(silent=True) or {}).get("rule_id") or ""
            if rid and not _lab_rule_by_id(rid):
                return jsonify({"status": "error", "message": "that rule can't be used as a default"}), 400
            set_setting("auto_vol_default", rid)
        elif action == "live_on":
            set_setting("auto_vol_live_ok", "true")
        elif action == "live_off":
            set_setting("auto_vol_live_ok", "false")
        elif action == "refresh":
            t = _auto_build_table()
            if t["alerts"] < _AUTO_MIN_N:
                return jsonify({"status": "error", "message": f"only {t['alerts']} measured Strong alerts - need {_AUTO_MIN_N}"}), 400
            _auto_table_save(t)
        else:
            return jsonify({"status": "error", "message": "action must be on, off, live_on, live_off, refresh or set_default"}), 400
        st = _auto_state()
    except (psycopg2.Error, RuntimeError):
        return jsonify({"status": "error", "message": "database unavailable"}), 503
    return jsonify({"status": "ok", "active": st["active"], "live_ok": st["live_ok"], "fallback": st["fallback"],
                    "built_at": (st["table"] or {}).get("built_at")})


@app.route("/exit-lab")
def exit_lab_page():
    # Only the RSI Simple / 1st 5 Min FIB history cards remain (each loads its own data when you press Show),
    # so opening this page no longer replays every exit rule or reads the trade tables.
    return render_template("exit_lab.html", active_tab="exit_lab")


@app.route("/api/exit-lab/replay")
def api_exit_lab_replay():
    """What every exit rule would have done on ONE real trade: its volume
    readings over time, and each rule's exit time, price and P&L on that
    trade's own option-price path (gross, no cost)."""
    try:
        trade_id = int(request.args.get("trade_id", ""))
    except ValueError:
        return jsonify({"error": "trade_id is required"}), 400
    try:
        with get_db() as conn:
            t = conn.execute("SELECT * FROM paper_trades WHERE id = ?", (trade_id,)).fetchone()
            if not t:
                return jsonify({"error": "no such trade"}), 404
            t = dict(t)
            et = datetime.fromisoformat(t["entry_time"])
            row = conn.execute(
                "SELECT * FROM volume_alert_log WHERE UPPER(symbol) = ? AND category = ? AND alert_time >= ? AND alert_time <= ? "
                "ORDER BY alert_time DESC LIMIT 1",
                ((t["symbol"] or "").upper(), t["direction"], (et - timedelta(minutes=4)).isoformat(),
                 (et + timedelta(minutes=2)).isoformat())).fetchone()
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    if not row:
        return jsonify({"error": "This trade's alert was not logged by the Volume filter test, so it can't be replayed "
                                 "(only trades that came from a logged, volume-judged alert can)."}), 404
    row = dict(row)
    if not row.get("opt_path") or row.get("p0") is None:
        return jsonify({"error": "This alert has not been measured yet. Run the re-measure step (Manual vs RSI tab) and try again."}), 409
    path = json.loads(row["opt_path"])
    vmap = {int(m): (c, ratio) for m, c, ratio in json.loads(row["vol_path"] or "[]")}
    p0 = row["p0"]
    qty = t.get("original_quantity") or t.get("quantity") or 1
    t0 = datetime.fromisoformat(row["alert_time"]) + IST_OFFSET
    clock = lambda m: (t0 + timedelta(minutes=m)).strftime("%H:%M")
    results = []
    for st in _exit_lab_strategies():
        res = _sim_exit(st["spec"], path, p0, vmap, row["vol_ratio"], row["rsi_simple_min"], row["rsi_mom_min"])
        if not res:
            continue
        m, px = res
        results.append({"name": st["name"], "family": st["family"], "selectable": bool(st["live_ok"]), "minute": m,
                        "clock": clock(m), "price": round(px, 2), "pct": round((px / p0 - 1) * 100, 2),
                        "pnl": round(qty * (px - p0), 0)})
    results.sort(key=lambda x: -x["pnl"])
    actual_min = None
    if t.get("exit_time"):
        actual_min = max(1, int((datetime.fromisoformat(t["exit_time"]) - datetime.fromisoformat(row["alert_time"])).total_seconds() // 60))
    horizon = min(len(path), (actual_min or len(path)) + 20)
    timeline = [{"clock": clock(m), "minute": m, "state": _AVOL_STATE_TEXT.get(c, c), "ratio": ratio,
                 "price": path[m - 1], "pct": round((path[m - 1] / p0 - 1) * 100, 1)}
                for m, (c, ratio) in sorted(vmap.items()) if m <= horizon and m - 1 < len(path)]
    peak = max(path[:horizon]) if path else None
    return jsonify({
        "trade": {"id": t["id"], "symbol": t["symbol"], "direction": t["direction"], "qty": qty, "entry_price": t.get("entry_price"),
                  "exit_price": t.get("exit_price"), "pnl": t.get("pnl"), "exit_reason": t.get("exit_reason"),
                  "rule": _rule_note(t), "alert_clock": t0.strftime("%H:%M"), "exit_minute": actual_min,
                  "exit_clock": clock(actual_min) if actual_min else None},
        "entry_volume": {"label": row["vol_label"], "ratio": row["vol_ratio"]},
        "p0": p0, "peak": peak, "peak_minute": (path[:horizon].index(peak) + 1) if peak else None,
        "timeline": timeline, "results": results,
    })


@app.route("/api/exit-lab/rsi-simple-history")
def api_exit_lab_rsi_simple_history():
    """For EVERY closed trade that came from a logged alert: what the RSI Simple
    exit would have made on that trade's own option path, next to what the trade
    actually made. Read-only; gross (before costs), same replay engine and
    P&L formula (qty x (exit - alert price)) as the single-trade replay."""
    try:
        stop = int(request.args.get("stop", "0") or 0)
    except ValueError:
        stop = 0
    if stop not in (0, 10, 15):
        stop = 0
    try:
        limit = max(1, min(int(request.args.get("limit", "300")), 1000))
    except ValueError:
        limit = 300
    spec = {"kind": "rsi", "which": "simple", "stop": stop or None}
    rows_out, skipped = [], []
    try:
        with get_db() as conn:
            trades = [dict(r) for r in conn.execute(
                "SELECT * FROM paper_trades WHERE status = 'CLOSED' ORDER BY id DESC LIMIT ?", (limit,)).fetchall()]
            for t in trades:
                try:
                    et = datetime.fromisoformat(t["entry_time"])
                    row = conn.execute(
                        "SELECT * FROM volume_alert_log WHERE UPPER(symbol) = ? AND category = ? AND alert_time >= ? AND alert_time <= ? "
                        "ORDER BY alert_time DESC LIMIT 1",
                        ((t["symbol"] or "").upper(), t["direction"], (et - timedelta(minutes=4)).isoformat(),
                         (et + timedelta(minutes=2)).isoformat())).fetchone()
                except Exception:
                    row = None
                if not row:
                    skipped.append({"id": t["id"], "symbol": t["symbol"], "why": "alert not logged"})
                    continue
                row = dict(row)
                if not row.get("opt_path") or row.get("p0") is None:
                    skipped.append({"id": t["id"], "symbol": t["symbol"], "why": "alert not measured yet"})
                    continue
                path = json.loads(row["opt_path"])
                vmap = {int(m): (c, ratio) for m, c, ratio in json.loads(row["vol_path"] or "[]")}
                p0 = row["p0"]
                res = _sim_exit(spec, path, p0, vmap, row["vol_ratio"], row["rsi_simple_min"], row["rsi_mom_min"])
                if not res:
                    skipped.append({"id": t["id"], "symbol": t["symbol"], "why": "no price path"})
                    continue
                m, px = res
                qty = t.get("original_quantity") or t.get("quantity") or 1
                t0 = datetime.fromisoformat(row["alert_time"]) + IST_OFFSET
                actual = round(t.get("pnl") or 0)
                sim = round(qty * (px - p0))
                # RSI Simple only "fires" if the stored RSI mark exists; otherwise the
                # replay just holds to the end of the stored path.
                fired = bool(row["rsi_simple_min"]) or m < len(path)
                rows_out.append({
                    "id": t["id"], "symbol": t["symbol"], "direction": t["direction"], "qty": qty,
                    "date": t0.strftime("%d %b"), "entry_clock": t0.strftime("%H:%M"),
                    "actual_exit": (datetime.fromisoformat(t["exit_time"]) + IST_OFFSET).strftime("%H:%M") if t.get("exit_time") else "-",
                    "actual_pnl": actual, "actual_reason": t.get("exit_reason") or "",
                    "rsi_exit": (t0 + timedelta(minutes=m)).strftime("%H:%M"), "rsi_minute": m,
                    "p0": round(p0, 2), "rsi_price": round(px, 2),
                    "rsi_pct": round((px / p0 - 1) * 100, 2), "rsi_pnl": sim, "diff": sim - actual,
                    "no_signal": not fired,
                })
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    n = len(rows_out)
    tot_a = sum(r["actual_pnl"] for r in rows_out)
    tot_s = sum(r["rsi_pnl"] for r in rows_out)
    by_day: dict = {}
    for r in rows_out:
        d = by_day.setdefault(r["date"], {"date": r["date"], "n": 0, "actual": 0, "rsi": 0})
        d["n"] += 1
        d["actual"] += r["actual_pnl"]
        d["rsi"] += r["rsi_pnl"]
    return jsonify({
        "rule": "RSI Simple exit" + (f" (stop -{stop}%)" if stop else ""), "stop": stop, "count": n,
        "skipped": skipped, "rows": sorted(rows_out, key=lambda r: r["id"]),
        "totals": {"actual": tot_a, "rsi": tot_s, "diff": tot_s - tot_a,
                   "actual_wins": sum(1 for r in rows_out if r["actual_pnl"] > 0),
                   "rsi_wins": sum(1 for r in rows_out if r["rsi_pnl"] > 0),
                   "better": sum(1 for r in rows_out if r["diff"] > 0),
                   "no_signal": sum(1 for r in rows_out if r["no_signal"])},
        "by_day": list(by_day.values()),
    })


@app.route("/api/exit-lab")
def api_exit_lab():
    bucket = request.args.get("bucket", "Strong")
    try:
        cost = max(0.0, min(float(request.args.get("cost", 1.0)), 10.0))
        res = _exit_lab_run(bucket if bucket in ("Strong", "Moderate", "Weak", "All") else "Strong",
                            request.args.get("liquid") == "1", cost)
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    return jsonify(res)


@app.route("/api/volume-test")
def api_volume_test():
    """?refresh=1&date=YYYY-MM-DD measures that day now (today or a past day)."""
    date_str = request.args.get("date") or (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    try:
        refreshed = None
        if request.args.get("refresh") == "1":
            token = get_setting("upstox_access_token")
            if not token:
                return jsonify({"error": "No Upstox token saved"}), 400
            refreshed = fill_volume_alert_outcomes(date_str, token)
        view = _volume_test_view(liquid_only=request.args.get("liquid") == "1")
    except (psycopg2.Error, RuntimeError):
        return jsonify({"error": "database unavailable"}), 503
    return jsonify({"refreshed": refreshed, **view})


@app.route("/shadow")
def shadow_page():
    date_str = request.args.get("date") or (datetime.utcnow() + IST_OFFSET).strftime("%Y-%m-%d")
    try:
        if request.args.get("refresh") == "1":
            token = get_setting("upstox_access_token")
            if token:
                compute_shadow_for_date(date_str, token)
                fill_volume_alert_outcomes(date_str, token)
        rows, summary = _shadow_rows(date_str)
        vt = _volume_test_view(liquid_only=request.args.get("liquid") == "1")
    except (psycopg2.Error, RuntimeError):
        return "Database unavailable", 503
    return render_template("shadow.html", active_tab="shadow", date=date_str, rows=rows, s=summary, vt=vt)


@app.route("/settings")
def settings_page():
    token_saved = bool(get_setting("upstox_access_token"))
    capital = get_capital()
    _adjustments = list(reversed(get_capital_adjustments()))   # newest first for display
    for _a in _adjustments:
        _a["when_ist"] = (datetime.fromisoformat(_a["created_at"]) + IST_OFFSET).strftime("%d %b %Y %H:%M")
    html = render_template(
        "settings.html",
        active_tab="settings",
        capital_adjustments=_adjustments,
        adjustments_total=round(sum(a["amount"] for a in _adjustments), 2),
        current_capital=round(get_current_capital(), 2),
        token_saved=token_saved,
        capital=capital,
        live_trading_enabled=get_live_trading_enabled(),
        live_broker_stop_enabled=get_live_broker_stop_enabled(),
        exit_strategy=get_exit_strategy(),
        strategy_descriptions={**STRATEGY_DESCRIPTIONS, get_exit_strategy(): STRATEGY_DESCRIPTIONS.get(get_exit_strategy()) or _lab_description(get_exit_strategy())},
        lab_label=(_lab_rule_by_id(get_exit_strategy()) or {}).get("name", ""),
        sector_filter_enabled=get_sector_filter_enabled(),
        sector_filter_top_n=get_sector_filter_top_n(),
        sector_filter_mode=get_sector_filter_mode(),
        flow_top_n=_flow_cfg()["top_n"],
        flow_rank_by=_flow_cfg()["rank_by"],
        flow_gate_sides=get_setting("flow_gate_sides", "both") or "both",
        lv_target=_lv_target_cfg(),
        ib_cfg=_ib_cfg(),
        an_cfg=_analytics_view(),
        atr_period=get_atr_period(),
        atr_multiplier=get_atr_multiplier(),
        entry_time_filter=get_entry_time_filter() or "",
        entry_cutoff_time=get_entry_cutoff_time() or "",
        auto_exit_time=get_auto_exit_time() or "",
        volume_entry_enabled=get_volume_entry_enabled(),
        volume_exit_enabled=get_volume_exit_enabled(),
        fcv=fcv_settings(),
        fcv_route_list=[fcv_settings()["route"][i] for i in range(len(_FCV_BANDS))],
        fcv_band_names=[b[0] for b in _FCV_BANDS],
        fcv_strategy_options=[(sid, _FCV_STRATEGY_LABELS.get(sid, sid)) for sid in VALID_STRATEGIES],
        theta_switch_enabled=get_theta_switch_enabled(),
        live_entry_mode=get_live_entry_mode(),
        live_funds_use_pct=get_live_funds_use_pct(),
        live_gate_enabled=get_live_gate_enabled(),
        live_gate_move_pct=get_live_gate_move_pct(),
        live_gate_move2_pct=get_live_gate_move2_pct(),
        live_gate_window_min=get_live_gate_window_min(),
        live_gate_max_chase_pct=get_live_gate_max_chase_pct(),
        live_gate_contract_case=get_live_gate_contract_case(),
        live_gate_mode=get_live_gate_mode(),
        live_gate_pullback_pct=get_live_gate_pullback_pct(),
        live_gate_window2_min=get_live_gate_window2_min(),
        supertrend_length=get_supertrend_length(),
        supertrend_factor=get_supertrend_factor(),
        gtt_trailing_gap_mode=get_gtt_trailing_gap_mode(),
        gtt_trailing_gap_value=get_gtt_trailing_gap_value(),
        atr_period_c=get_atr_period_c(),
        atr_multiplier_c=get_atr_multiplier_c(),
        rsi_period=get_rsi_period(),
        rsi_ema_period=get_rsi_ema_period(),
        rsi_call_threshold=get_rsi_call_threshold(),
        rsi_put_strong_threshold=get_rsi_put_strong_threshold(),
        rsi_put_warning_threshold=get_rsi_put_warning_threshold(),
        rsi_confirm_candles=get_rsi_confirm_candles(),
        rsi_deep_itm_moneyness_pct=get_rsi_deep_itm_moneyness_pct(),
        rsi_deep_itm_call_threshold=get_rsi_deep_itm_call_threshold(),
        rsi_deep_itm_put_warning_threshold=get_rsi_deep_itm_put_warning_threshold(),
        rsi_midday_start=get_rsi_midday_start(),
        rsi_midday_end=get_rsi_midday_end(),
        rsi_midday_confirm_candles=get_rsi_midday_confirm_candles(),
    )
    body = html.encode("utf-8")
    response = make_response(body)
    response.headers["Content-Type"] = "text/html; charset=utf-8"
    response.headers["Content-Length"] = str(len(body))
    return response


@app.route("/live-trading")
def live_trading_page():
    with get_db() as conn:
        open_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE live_status = 'OPEN' ORDER BY id DESC"
        ).fetchall()
        closed_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE live_status = 'CLOSED' ORDER BY id DESC LIMIT 200"
        ).fetchall()
        failed_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE live_status = 'FAILED' ORDER BY id DESC LIMIT 50"
        ).fetchall()

    open_trades = [dict(t) for t in open_trades]
    _attach_rule_notes(open_trades)
    closed_trades = [dict(t) for t in closed_trades]
    _attach_rule_notes(closed_trades)
    failed_trades = [dict(t) for t in failed_trades]
    attach_ist_times(failed_trades)
    attach_live_unrealized_pnl(open_trades)
    attach_rr(open_trades, "unrealized_pnl_pct", "live_mae_pct", "live_planned_risk_pct")
    attach_ist_times(open_trades)
    _attach_volume_to_trades(open_trades)
    for t in closed_trades:
        qty = t.get("live_quantity") or 0
        if t.get("live_entry_price") is None or t.get("live_exit_price") is None:
            # Live fill price not confirmed - never substitute paper prices.
            t["live_pnl_value"] = 0.0
            t["live_pnl_pct"] = None
            t["live_unverified"] = True
            continue
        entry, exit_p = t["live_entry_price"], t["live_exit_price"]
        t["live_pnl_value"] = round((exit_p - entry) * qty, 2)
        capital_used = entry * qty
        t["live_pnl_pct"] = round((t["live_pnl_value"] / capital_used) * 100, 2) if capital_used else None
    attach_rr(closed_trades, "live_pnl_pct", "live_mae_pct", "live_planned_risk_pct")
    attach_ist_times(closed_trades)

    live_stats = compute_live_stats(open_trades, closed_trades)
    closed_by_date = group_trades_by_date(closed_trades, date_field="live_exit_time", pnl_field="live_pnl_value")
    failed_by_date = group_trades_by_date(failed_trades, date_field="entry_time", pnl_field="pnl")
    token_saved = bool(get_setting("upstox_access_token"))
    live_available_funds = None
    if token_saved:
        live_available_funds = get_upstox_available_funds_for_display(get_setting("upstox_access_token"))

    html = render_template(
        "live_trading.html",
        active_tab="live",
        open_trades=open_trades,
        closed_trades=closed_trades,
        failed_trades=failed_trades,
        failed_by_date=failed_by_date,
        closed_by_date=closed_by_date,
        live_trading_enabled=get_live_trading_enabled(),
        live_open=live_stats["live_open"],
        live_closed=live_stats["live_closed"],
        live_pnl=live_stats["live_pnl"],
        live_available_funds=live_available_funds,
    )
    body = html.encode("utf-8")
    response = make_response(body)
    response.headers["Content-Type"] = "text/html; charset=utf-8"
    response.headers["Content-Length"] = str(len(body))
    return response


@app.route("/api/live-trading/data")
def live_trading_data():
    """Dedicated data endpoint for the Live Trading page - deliberately
    separate from /api/paper-trading/data since paper and live now run
    independent exit rules and can be open/closed in different states at
    the same time. This one is always keyed off live_status, never the
    paper trade's own status."""
    with get_db() as conn:
        open_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE live_status = 'OPEN' ORDER BY id DESC"
        ).fetchall()
        closed_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE live_status = 'CLOSED' ORDER BY id DESC LIMIT 200"
        ).fetchall()
        failed_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE live_status = 'FAILED' ORDER BY id DESC LIMIT 50"
        ).fetchall()
        pending_trades = [dict(t) for t in conn.execute(
            "SELECT id, symbol, direction, gate_ref_spot, gate_deadline, gate_mode, gate_worst_pct, gate_dry FROM paper_trades "
            "WHERE live_status IN ('PENDING', 'ENTERING') OR gate_result = 'WATCHING' ORDER BY id DESC").fetchall()]
        gate_decisions = [dict(t) for t in conn.execute(
            "SELECT id, symbol, direction, entry_time, gate_mode, gate_dry, gate_result, gate_ref_spot, "
            "gate_decision_spot, gate_worst_pct, gate_note, status, pnl_pct, pnl, exit_reason FROM paper_trades "
            "WHERE gate_result IS NOT NULL ORDER BY id DESC LIMIT 60").fetchall()]
        for _g in gate_decisions:
            _g["entry_time_ist"] = ist_stamp(_g.get("entry_time"))
    gate_case2_params = None
    try:   # the same trades re-judged under the CURRENT Case 2 settings (needs Gate Backtest data to be prepared)
        gate_case2_params = {"mode": "2", "move": get_live_gate_move2_pct(), "wait": get_live_gate_window2_min(),
                             "pullback": get_live_gate_pullback_pct(), "chase": get_live_gate_max_chase_pct()}
        _replay = _gbt_replay_ids([g["id"] for g in gate_decisions], gate_case2_params)
        for _g in gate_decisions:
            _g["case2"] = _replay.get(_g["id"])
    except Exception as e:
        print(f"[live-trading] case 2 replay failed: {type(e).__name__}: {e}", flush=True)
    open_trades = [dict(t) for t in open_trades]
    _attach_rule_notes(open_trades)
    closed_trades = [dict(t) for t in closed_trades]
    _attach_rule_notes(closed_trades)
    attach_live_unrealized_pnl(open_trades)
    attach_rr(open_trades, "unrealized_pnl_pct", "live_mae_pct", "live_planned_risk_pct")
    attach_ist_times(open_trades)
    _attach_volume_to_trades(open_trades)
    for t in closed_trades:
        qty = t.get("live_quantity") or 0
        if t.get("live_entry_price") is None or t.get("live_exit_price") is None:
            # Live fill price not confirmed - never substitute paper prices.
            t["live_pnl_value"] = 0.0
            t["live_pnl_pct"] = None
            t["live_unverified"] = True
            continue
        entry, exit_p = t["live_entry_price"], t["live_exit_price"]
        t["live_pnl_value"] = round((exit_p - entry) * qty, 2)
        capital_used = entry * qty
        t["live_pnl_pct"] = round((t["live_pnl_value"] / capital_used) * 100, 2) if capital_used else None
    attach_rr(closed_trades, "live_pnl_pct", "live_mae_pct", "live_planned_risk_pct")
    attach_ist_times(closed_trades)
    failed_trades = [dict(t) for t in failed_trades]
    attach_ist_times(failed_trades)

    live_stats = compute_live_stats(open_trades, closed_trades)
    access_token = get_setting("upstox_access_token")
    live_available_funds = get_upstox_available_funds_for_display(access_token) if access_token else None

    return jsonify({
        "open": open_trades,
        "closed": closed_trades,
        "failed": failed_trades,
        "pending": pending_trades,
        "gate_decisions": gate_decisions,
        "gate_case2_params": gate_case2_params,
        "gate_enabled": get_live_gate_enabled(),
        "live_open": live_stats["live_open"],
        "live_closed": live_stats["live_closed"],
        "live_pnl": live_stats["live_pnl"],
        "live_available_funds": live_available_funds,
    })


@app.route("/api/paper-trading/data")
def paper_trading_data():
    with get_db() as conn:
        open_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE status = 'OPEN' ORDER BY id DESC"
        ).fetchall()
        closed_trades = conn.execute(
            "SELECT * FROM paper_trades WHERE status = 'CLOSED' ORDER BY id DESC LIMIT 200"
        ).fetchall()
    open_trades = [dict(t) for t in open_trades]
    _attach_rule_notes(open_trades)
    closed_trades = [dict(t) for t in closed_trades]
    _attach_rule_notes(closed_trades)
    attach_unrealized_pnl(open_trades)
    attach_rr(open_trades, "unrealized_pnl_pct", "mae_pct", "planned_risk_pct")
    attach_ist_times(open_trades)
    _attach_volume_to_trades(open_trades)
    attach_running_balance(closed_trades, get_capital(), get_capital_adjustments())
    attach_rr(closed_trades, "pnl_pct", "mae_pct", "planned_risk_pct")
    attach_ist_times(closed_trades)

    live_stats = compute_live_stats(open_trades, closed_trades)
    access_token = get_setting("upstox_access_token")
    attach_stop_info(open_trades, access_token)
    live_available_funds = get_upstox_available_funds_for_display(access_token) if access_token else None

    return jsonify({
        "open": open_trades,
        "closed": closed_trades,
        "current_capital": round(get_current_capital(), 2),
        "closed_summary": get_paper_closed_summary(),
        "live_trading_enabled": get_live_trading_enabled(),
        "exit_strategy": get_exit_strategy(),
        "live_open": live_stats["live_open"],
        "live_closed": live_stats["live_closed"],
        "live_pnl": live_stats["live_pnl"],
        "live_available_funds": live_available_funds,
    })


@app.route("/api/paper-trading/settings", methods=["POST"])
def paper_trading_settings():
    data = request.get_json(silent=True) or {}
    token = (data.get("access_token") or "").strip()
    if not token:
        return jsonify({"status": "error", "message": "No token provided"}), 400
    set_setting("upstox_access_token", token)
    return jsonify({"status": "ok"})


@app.route("/api/paper-trading/capital", methods=["POST"])
def paper_trading_capital():
    data = request.get_json(silent=True) or {}
    try:
        capital = float(data.get("capital"))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "Invalid amount"}), 400
    if capital <= 0:
        return jsonify({"status": "error", "message": "Amount must be positive"}), 400
    set_setting("paper_trade_capital", str(capital))
    return jsonify({"status": "ok", "capital": capital})


@app.route("/api/paper-trading/capital-adjust", methods=["POST"])
def paper_trading_capital_adjust():
    """Add (positive) or remove (negative) paper funds WITHOUT touching any
    trade or its history. Append-only ledger; fix a mistake with an
    offsetting entry. The balance can't be taken to zero or below."""
    data = request.get_json(silent=True) or {}
    try:
        amount = float(data.get("amount"))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "Enter a valid amount"}), 400
    if not math.isfinite(amount) or amount == 0:
        return jsonify({"status": "error", "message": "Enter a non-zero amount (negative removes funds)"}), 400
    if abs(amount) > 1_000_000_000:
        return jsonify({"status": "error", "message": "Amount is unrealistically large"}), 400
    amount = round(amount, 2)
    note = (data.get("note") or "").strip()[:120]
    current = get_current_capital()
    if current + amount <= 0:
        return jsonify({
            "status": "error",
            "message": f"That would take the paper balance to zero or below (current balance: Rs {fmt_inr(round(current, 2))})",
        }), 400
    with get_db() as conn:
        conn.execute(
            "INSERT INTO paper_capital_adjustments (amount, note, created_at) VALUES (?, ?, ?)",
            (amount, note or None, datetime.utcnow().isoformat()),
        )
        conn.commit()
    return jsonify({"status": "ok", "amount": amount, "current_capital": round(get_current_capital(), 2)})


@app.route("/api/paper-trading/live-stop-toggle", methods=["POST"])
def paper_trading_live_stop_toggle():
    """ON (default): every live fill gets a real -2% broker stop. OFF: none is placed. Applies to the NEXT live trade;
    a stop already resting at the broker for an open position is left as it is."""
    data = request.get_json(silent=True) or {}
    enabled = bool(data.get("enabled"))
    set_setting("live_broker_stop_enabled", "true" if enabled else "false")
    return jsonify({"status": "ok", "live_broker_stop_enabled": enabled})


@app.route("/api/paper-trading/live-toggle", methods=["POST"])
def paper_trading_live_toggle():
    """Master on/off switch for placing real Upstox orders. Off by default -
    turning this on means the NEXT Buy alert (and its eventual exit) will
    place real CNC market orders with real money."""
    data = request.get_json(silent=True) or {}
    enabled = bool(data.get("enabled"))
    set_setting("live_trading_enabled", "true" if enabled else "false")
    return jsonify({"status": "ok", "live_trading_enabled": enabled})


VALID_STRATEGIES = ("HALF_HALF_HARD4", "TRAIL_FROM_2", "FULL_AT_2", "FULL_AT_4", "ATR_TRAIL", "EMA_SPOT_TRAIL", "EMA_SPOT_PURE", "JOAT_HYBRID", "JOAT_TEST_B", "JOAT_TEST_C", "RSI_MOMENTUM", "CAMARILLA_LADDER", "RSI_SIMPLE", "FIRST5MIN_FIB", "SUPERTREND", "VOL_FADE_STOP", "VOL_FADE")

STRATEGY_DESCRIPTIONS = {
    "IB_STOP": "Inside-bar trade (assigned automatically to Index page alert trades when a 5-minute inside bar sits just before the breakout candle; switch it on/off and set the target in Settings): the stop is the inside bar's low for a Buy, its high for a Sell, on the STOCK, fixed when the trade opens. The option is sold when a 5-minute candle of the stock CLOSES below it (Buy) / above it (Sell), read 20 s after the candle ends and confirmed on a second read. Target = the stop distance x the multiple in Settings (default 2, i.e. risk:reward 1:2), also on the stock. If no inside bar is found the normal exit strategy runs. Other exits: the Settings volume exit if on, the end-of-day exit, or you closing it by hand.",
    "LV_STOP": "Low Volume trade (assigned automatically to every trade opened from the Low Volume tab, not selectable in Settings): the stop is the low of the low-volume candle for a Buy, its high for a Sell, on the STOCK, fixed when the trade opens. The option is sold when a 5-minute candle of the stock CLOSES below it (Buy) / above it (Sell) - touching it inside a candle does not exit. The close is used only 20 s after the candle ends and must be read again 11+ s later with the same value (guards against a provisional close). In live trading nothing rests at the broker; this app sells at market. Optional target (Settings, OFF by default): a multiple of the stop distance, fixed when the trade opens; the option is sold when the stock touches it. Other exits: the Settings volume exit if on, the end-of-day exit, or you closing it by hand.",
    "VOL_FADE": "16) Volume leaves Strong (no stop): NO stop-loss of any kind. The full quantity exits the first time the underlying's directional volume (buying volume for a Buy, selling volume for a Sell, vs its usual level for that time of day) stops reading Strong on a 5-min candle that closed after entry - the same Strong / Moderate / Weak badge as the dashboard - or at the end-of-day auto-exit. If volume never leaves Strong the position is held to the end of the day, so a trade that goes the wrong way is not cut by any price rule. In live trading nothing rests at the broker; only this app closes it, so there is no safety net if the app goes down. Compare with 15), which adds a -2% stop; judge both on new trades.",
    "VOL_FADE_STOP": "15) Volume leaves Strong + -2% stop: a hard -2% stop-loss on the option protects the trade throughout. The full quantity also exits the first time the underlying's directional volume (buying volume for a Buy, selling volume for a Sell, vs its usual level for that time of day) stops reading Strong on a 5-min candle that closed after entry - the same Strong / Moderate / Weak badge as the dashboard. In live trading a real -2% stop order rests at the broker, and the volume exit is checked by this app. Added after replaying past trades in Exit Compare; judge it on new trades before relying on it.",
    "AUTO_VOL": "Auto (volume-driven): each new trade's exit rule is chosen automatically from the Exit Lab - by volume strength at entry and time of day - but only where a rule has proven clearly better than your previous strategy; otherwise the trade uses that previous strategy. Paper-only until you allow it for live trades on the Exit Lab page. Switch off any time.",
    "EMA": "1) 5-EMA only, let it run - retired from selection (let losses run too deep waiting for a pattern reversal to confirm). Kept only for trades that already opened under it.",
    "HALF_HALF_HARD4": "2) Hard -2% stop-loss protects until +2% (immediate, not pattern-based). At +2%, half the qty books (Target-1) and the rest is protected at breakeven. At +4%, the remaining half exits in full - a hard target, no trailing beyond it.",
    "TRAIL_FROM_2": "3) Hard -2% stop-loss protects until +2%. No half-booking - the full quantity starts trailing from +2%, in 0.2% steps, always one step behind the peak.",
    "FULL_AT_2": "4) Hard -2% stop-loss protects until +2%, then the full quantity exits at +2% - one fixed target, 1:1 risk-reward.",
    "FULL_AT_4": "5) Hard -2% stop-loss protects until +4%, then the full quantity exits at +4% - one fixed target, 1:2 risk-reward.",
    "ATR_TRAIL": "6) Hybrid ATR + trail: an ATR (Chandelier-style) stop protects the downside until +2% profit - stop = highest price since entry minus (ATR x multiplier), widening automatically in choppy conditions and tightening when calm. A -2% floor covers the trade until enough candle history exists for the first ATR reading. Once +2% is reached, hands off entirely to a plain 0.5% step trailing stop on the % gain, to lock in profit mechanically. Uses the ATR period/multiplier set below.",
    "EMA_SPOT_TRAIL": "7) 5-EMA (spot) trail with -2% floor: a hard -2% stop-loss protects the trade throughout. On top of that, the full quantity exits the moment the UNDERLYING stock (not the option premium) closes 2 consecutive candles beyond its own 5-EMA - below EMA(5) of the lows for a Buy, above EMA(5) of the highs for a Sell. Tracks the same clean trend line you'd watch on the spot chart, instead of the option premium's noisier candles.",
    "EMA_SPOT_PURE": "8) Pure 5-EMA (spot) trail, NO floor: same underlying-based 5-EMA rule as #7 (2 consecutive candles closing beyond EMA(5) of lows/highs), but with no -2% stop underneath it. The trade is never cut off before the EMA itself gets a chance to trail - deliberately unprotected on the downside, so a losing trade can run further than any other strategy here before this fires.",
    "JOAT_HYBRID": f"9) JOAT-inspired Adaptive Hybrid Runner: everything runs off the UNDERLYING's own price move, not the option premium. A spot ATR (Chandelier-style) structural stop protects the trade, floored at {SPOT_FLOOR_PCT:g}% until enough candle history exists for the first ATR reading. At {SPOT_BOOK_PCT:g}% (spot), books half the qty and moves the rest to spot breakeven. The remaining half then trails via the underlying's own 5-EMA reversal pattern (same rule as #7/#8) instead of a further percentage trail. Uses the shared ATR period/multiplier set below.",
    "JOAT_TEST_B": f"Test-B (JOAT-inspired): spot ATR structural stop (shared ATR period/multiplier, same as #6) until {SPOT_BOOK_PCT:g}% spot, then hands off entirely to the underlying's 5-EMA reversal trail - no half-booking. For comparing against #6's option-premium-based version and Test-C's wider ATR period.",
    "JOAT_TEST_C": "Test-C (JOAT-inspired, wider ATR): identical to Test-B, but reads its OWN separate ATR period/multiplier (set below, defaults to 14x2 vs Test-B's 8x2) - kept as a distinct strategy specifically so its results never mix with Test-B's in the Stats breakdown, even if the shared ATR settings change later.",
    "RSI_MOMENTUM": "10) RSI Momentum Exit (Rajaram's method): runs off the UNDERLYING's own RSI and EMA-of-Close (not the option premium) - Call exits once RSI has held below the CALL threshold for N consecutive 5-min candles AND that candle's Close is below the EMA (Put mirrors this: RSI above its threshold + Close above the EMA). Automatically widens its RSI threshold for a Deep ITM option (needs a bigger RSI move before exiting, since Deep ITM premium moves less per point of underlying) and tightens (fewer confirming candles needed) during the mid-day session when theta decay bites hardest. No fixed stop-loss floor - purely momentum/structure driven, per the original method. Every number (RSI/EMA periods, thresholds, candle counts, Deep-ITM %, mid-day window) is editable below so different combinations can be tested against each other. WARNING if live trading is on: by your own choice, live positions under this strategy have NO broker-side stop-loss at all (matches paper exactly) - the RSI/EMA check is the ONLY thing that closes them, so a position can sit fully unprotected if this app goes down, your connection drops, or (at the start of a trading day) there simply isn't enough candle history yet for RSI to be computable.",
    "CAMARILLA_LADDER": "11) Camarilla Ladder Exit (hybrid): before the underlying's price ever reaches its first Camarilla target (T1, standard public formula off the PREVIOUS day's High/Low/Close - not a guess at any proprietary indicator), this runs RSI Simple Exit's bare rule (#12) - RSI<70/>45 for 2 closed candles, no EMA leg - same no-broker-stop-until-triggered design (switched from RSI Momentum's EMA-gated check after a live example showed EMA confirmation firing too late). The moment spot price first reaches T1, that RSI check stops being used entirely and a real broker-side stop-loss order takes over instead: placed at breakeven (your entry price) the instant T1 hits, then MOVED UP (never down) each time a further tier is reached - to T1's own option premium once T2 hits, to T2's premium once T3 hits, and so on through T4. Exit happens when that stop is hit, whichever tier it's currently sitting at - there's no fixed target/booking, this only ever tightens the floor as price proves itself, using Upstox's regular Modify Order (not GTT - a plain SL order updated in place). WARNING if live trading is on: exactly like RSI Simple/Momentum, there is NO broker-side protection at all until spot first touches T1 - if this app goes down before that point, this position has nothing resting at the broker.",
    "SUPERTREND": "14) SuperTrend Exit: runs on the UNDERLYING's 5-min candles. A Buy (Call) exits when SuperTrend turns bearish on a CLOSED candle, a Sell (Put) when it turns bullish. Length and Factor are editable in the SuperTrend box below (default 10 / 1.3). The exit is checked only on CLOSED 5-min candles, never on a live tick. There is NO stop-loss in paper or live - SuperTrend itself is the stop. WARNING for live: no broker-side stop is placed (same as #10, #11 and #13), so a live position has nothing protecting it if this app goes down, your connection drops, or candle data is unavailable. If SuperTrend is already against the trade when it opens, it exits on the first check.",
    "RSI_SIMPLE": "12) RSI Simple Exit: the bare rule with nothing else added - exit Buy once 2 consecutive CLOSED 5-min candles (of the underlying) show RSI<70, exit Sell once 2 consecutive closed candles show RSI>45. No EMA/structure check, no Deep-ITM widening, no mid-day tightening - added after live testing of #10 and #11 found the plain version working better than either one with more conditions layered on top. Shares #10's core RSI period/threshold/confirm-candles settings above (not its EMA period, Deep-ITM, or mid-day settings - none of those apply here). Live trading note: unlike #10/#11, this one is NOT wired into live's own exit trigger - a live position under this strategy still gets the normal broker-side -2% stop and 0.5% trail, same as strategies #2-#9. Say the word if you'd rather it match #10/#11's no-floor, RSI-only live behavior instead.",
    "FIRST5MIN_FIB": "13) 1st 5 Min FIB levels strategy: a separate strategy from #11/#12, though it shares the same pre-T1 RSI-only stoploss idea. T1-T8 are computed once at entry from TODAY's own FIRST 5-min candle (09:15-09:20 IST): that candle's High is the 1.00 level, Low is the 0.00 level, Range = High-Low - Buy's T1=High+Range*0.5 (1.50) through T8=High+Range*4.0 (5.00), stepping by 0.5*Range each tier; Sell mirrors this below the Low. A bigger opening candle produces bigger targets and vice versa, by design. Before spot ever reaches T1: pure RSI stoploss, no broker floor - RSI<70 (Buy) />the shared PUT threshold above (Sell) for 2 closed candles, identical rule to #12. Once T1 is reached, it's an 8-tier ratchet: the floor becomes whichever tier was last reached, advancing forward each time the next tier is hit; if spot instead falls back to the CURRENT floor before reaching the next tier, nothing happens yet - the trade exits only if a 5-minute candle then CLOSES at/through that floor (Buy: closes at or below it, Sell: at or above it); if the candle closes back on the right side the trade simply carries on. Reaching the next tier still counts the moment price touches it. Reaching T8 is always an immediate full exit - the final tier, nothing further to ratchet to. No partial booking at any stage, just the floor moving forward. Simpler than strategy #11 on purpose: no order-modification, no captured-premium tracking - just a plain market exit the instant an outcome fires, live and paper independently (each tracks its own stage separately, so one side closing early never affects the other's checks). WARNING if live trading is on: no broker-side protection at all, for the ENTIRE life of this trade, not just pre-T1 - if this app goes down at any point, this position has nothing resting at the broker.",
}



@app.route("/api/paper-trading/strategy-toggle", methods=["POST"])
def paper_trading_strategy_toggle():
    """Switches which exit strategy the NEXT new trade uses. Trades already
    open keep whatever strategy was active when they opened (stored per
    trade), so switching mid-day never changes the rules for a position
    already in flight."""
    data = request.get_json(silent=True) or {}
    strategy = data.get("strategy")
    if strategy == "AUTO_VOL":
        _auto_turn_on()
        return jsonify({"status": "ok", "exit_strategy": strategy, "description": STRATEGY_DESCRIPTIONS["AUTO_VOL"]})
    if strategy not in VALID_STRATEGIES and not _lab_rule_by_id(strategy):
        return jsonify({"status": "error", "message": f"strategy must be one of {VALID_STRATEGIES} or a Lab rule from /exit-lab"}), 400
    set_setting("exit_strategy", strategy)
    return jsonify({"status": "ok", "exit_strategy": strategy,
                    "description": STRATEGY_DESCRIPTIONS.get(strategy) or _lab_description(strategy)})


@app.route("/api/paper-trading/apply-lab-rule", methods=["POST"])
def paper_trading_apply_lab_rule():
    """Hands the currently OPEN trade to a Lab rule from now on. The peak and
    clock start at this moment (peak = the better of entry and the last price
    seen), so the rule judges the trade from here, not from before."""
    rule_id = (request.get_json(silent=True) or {}).get("rule_id")
    rule = _lab_rule_by_id(rule_id)
    if not rule:
        return jsonify({"status": "error", "message": "unknown or non-selectable rule"}), 400
    now = datetime.utcnow().isoformat()
    with get_db() as conn:
        trades = [dict(r) for r in conn.execute("SELECT * FROM paper_trades WHERE status = 'OPEN'").fetchall()]
        if not trades:
            return jsonify({"status": "error", "message": "There is no open trade to apply it to."}), 404
        for t in trades:
            peak = max(t["entry_price"] or 0, t["last_checked_price"] or 0)
            conn.execute("UPDATE paper_trades SET strategy = ?, lab_state = ? WHERE id = ?",
                         (rule_id, json.dumps({"peak": peak, "t0": now}, separators=(",", ":")), t["id"]))
        conn.commit()
    live = [t for t in trades if t.get("live_status") == "OPEN"]
    live_note = ""
    if live:
        if all(t.get("live_sl_order_id") or t.get("live_gtt_order_id") for t in live):
            live_note = ("A live position is open. The broker-side stop placed at its entry stays where it is and can still "
                         "fire before this rule; the rule's own stop / trail / volume / time exits now run in software and "
                         "close the real position.")
        else:
            live_note = ("WARNING: a live position is open and it has NO broker-side stop (the rule it opened under placed none). "
                         "This rule's stop runs in software only, so nothing protects the position at the broker if the app "
                         "is down.")
    return jsonify({
        "status": "ok", "applied_to": [f"{t['symbol']} (#{t['id']})" for t in trades], "rule": rule["name"],
        "live_note": live_note,
    })


@app.route("/api/paper-trading/atr-settings", methods=["POST"])
def paper_trading_atr_settings():
    """Sets the ATR period and multiplier used by the ATR_TRAIL exit
    strategy. Takes effect immediately for any open trade already running
    that strategy (the check reads these settings fresh every pass), not
    just new trades - unlike exit_strategy, which is locked in per-trade
    at entry."""
    data = request.get_json(silent=True) or {}
    try:
        period = max(2, int(data.get("atr_period")))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "atr_period must be a whole number >= 2"}), 400
    try:
        multiplier = max(0.1, float(data.get("atr_multiplier")))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "atr_multiplier must be a number >= 0.1"}), 400
    set_setting("atr_period", str(period))
    set_setting("atr_multiplier", str(multiplier))
    return jsonify({"status": "ok", "atr_period": period, "atr_multiplier": multiplier})


@app.route("/api/paper-trading/atr-settings-c", methods=["POST"])
def paper_trading_atr_settings_c():
    """Same as atr-settings, but for Test-C's own dedicated ATR
    period/multiplier - kept separate on purpose (see JOAT_TEST_C's
    strategy description)."""
    data = request.get_json(silent=True) or {}
    try:
        period = max(2, int(data.get("atr_period")))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "atr_period must be a whole number >= 2"}), 400
    try:
        multiplier = max(0.1, float(data.get("atr_multiplier")))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "atr_multiplier must be a number >= 0.1"}), 400
    set_setting("atr_period_c", str(period))
    set_setting("atr_multiplier_c", str(multiplier))
    return jsonify({"status": "ok", "atr_period": period, "atr_multiplier": multiplier})


@app.route("/api/paper-trading/rsi-settings", methods=["POST"])
def paper_trading_rsi_settings():
    """Sets every tunable number the RSI Momentum Exit strategy (#10)
    uses - RSI/EMA periods, CALL/PUT thresholds, confirm-candle count,
    Deep-ITM widening, and the mid-day tightening window. All saved
    together since they're meant to be tuned as a set. Takes effect
    immediately for any open RSI_MOMENTUM trade (read fresh every pass),
    same as the ATR settings above."""
    data = request.get_json(silent=True) or {}
    try:
        rsi_period = max(2, int(data.get("rsi_period")))
        ema_period = max(2, int(data.get("rsi_ema_period")))
        call_threshold = float(data.get("rsi_call_threshold"))
        put_strong = float(data.get("rsi_put_strong_threshold"))
        put_warning = float(data.get("rsi_put_warning_threshold"))
        confirm_candles = max(1, int(data.get("rsi_confirm_candles")))
        deep_itm_moneyness = max(0.0, float(data.get("rsi_deep_itm_moneyness_pct")))
        deep_itm_call = float(data.get("rsi_deep_itm_call_threshold"))
        deep_itm_put_warning = float(data.get("rsi_deep_itm_put_warning_threshold"))
        midday_confirm_candles = max(1, int(data.get("rsi_midday_confirm_candles")))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "all RSI Momentum fields must be numbers"}), 400
    midday_start = (data.get("rsi_midday_start") or "").strip()
    midday_end = (data.get("rsi_midday_end") or "").strip()
    if not re.fullmatch(r"[0-2]\d:[0-5]\d", midday_start or "") or not re.fullmatch(r"[0-2]\d:[0-5]\d", midday_end or ""):
        return jsonify({"status": "error", "message": "mid-day start/end must be HH:MM"}), 400

    set_setting("rsi_period", str(rsi_period))
    set_setting("rsi_ema_period", str(ema_period))
    set_setting("rsi_call_threshold", str(call_threshold))
    set_setting("rsi_put_strong_threshold", str(put_strong))
    set_setting("rsi_put_warning_threshold", str(put_warning))
    set_setting("rsi_confirm_candles", str(confirm_candles))
    set_setting("rsi_deep_itm_moneyness_pct", str(deep_itm_moneyness))
    set_setting("rsi_deep_itm_call_threshold", str(deep_itm_call))
    set_setting("rsi_deep_itm_put_warning_threshold", str(deep_itm_put_warning))
    set_setting("rsi_midday_start", midday_start)
    set_setting("rsi_midday_end", midday_end)
    set_setting("rsi_midday_confirm_candles", str(midday_confirm_candles))
    return jsonify({"status": "ok"})


@app.route("/api/paper-trading/entry-time-filter", methods=["POST"])
def paper_trading_entry_time_filter():
    """Sets (or clears) the earliest clock time new trades are allowed to
    open - lets the noisier opening minutes be skipped entirely. Takes
    effect on the very next alert; doesn't touch anything already open."""
    data = request.get_json(silent=True) or {}
    raw = (data.get("entry_time_filter") or "").strip()
    if not raw:
        set_setting("entry_time_filter", "")
        return jsonify({"status": "ok", "entry_time_filter": None})
    try:
        parsed = datetime.strptime(raw, "%H:%M")
    except ValueError:
        return jsonify({"status": "error", "message": "entry_time_filter must be HH:MM (24-hour), e.g. 09:45"}), 400
    value = parsed.strftime("%H:%M")
    set_setting("entry_time_filter", value)
    return jsonify({"status": "ok", "entry_time_filter": value})


def _save_clock_setting(setting_key: str, field: str, lo: str, hi: str, hi_inclusive: bool):
    """Shared save handler for the two end-of-day clock settings. Empty
    clears (feature off). Otherwise HH:MM (24h IST) within lo..hi."""
    data = request.get_json(silent=True) or {}
    raw = (data.get(field) or "").strip()
    if not raw:
        set_setting(setting_key, "")
        return jsonify({"status": "ok", field: None})
    try:
        value = datetime.strptime(raw, "%H:%M").strftime("%H:%M")
    except ValueError:
        return jsonify({"status": "error", "message": f"{field} must be HH:MM (24-hour), e.g. 15:25"}), 400
    if value < lo or value > hi or (value == hi and not hi_inclusive):
        return jsonify({"status": "error", "message": f"Pick a time between {lo} and {hi} IST (options trade until {DERIVATIVES_CLOSE_HHMM})"}), 400
    set_setting(setting_key, value)
    return jsonify({"status": "ok", field: value})


@app.route("/api/paper-trading/entry-cutoff-time", methods=["POST"])
def paper_trading_entry_cutoff_time():
    """Sets (or clears) the latest-entry time - no new trades from then on.
    Takes effect on the very next alert; doesn't touch anything open."""
    return _save_clock_setting("entry_cutoff_time", "entry_cutoff_time", "09:15", DERIVATIVES_CLOSE_HHMM, True)


@app.route("/api/paper-trading/auto-exit-time", methods=["POST"])
def paper_trading_auto_exit_time():
    """Sets (or clears) the end-of-day auto-exit time. From that time
    until the derivatives close, every open trade - paper and live - is
    closed automatically. Takes effect on the next exit-check pass."""
    return _save_clock_setting("auto_exit_time", "auto_exit_time", "09:15", DERIVATIVES_CLOSE_HHMM, False)


@app.route("/api/paper-trading/sector-filter-toggle", methods=["POST"])
def paper_trading_sector_filter_toggle():
    """Turns the sector-momentum filter on/off and sets the top-N cutoff.
    When on, an alert only opens a trade if its sector currently ranks
    among the top N (Buy) or bottom N (Sell) by today's % change."""
    data = request.get_json(silent=True) or {}
    enabled = bool(data.get("enabled"))
    top_n = data.get("top_n")
    set_setting("sector_filter_enabled", "true" if enabled else "false")
    if data.get("mode") in ("pct", "flow", "both"):
        set_setting("sector_filter_mode", data["mode"])
    if data.get("flow_top_n") is not None:
        try:
            set_setting("flow_leader_top_n", str(max(1, min(5, int(data["flow_top_n"])))))
        except (TypeError, ValueError):
            pass
    if data.get("flow_rank_by") in ("cr", "pct"):
        set_setting("flow_leader_rank_by", data["flow_rank_by"])
    if data.get("flow_gate_sides") in ("both", "buy", "sell"):
        set_setting("flow_gate_sides", data["flow_gate_sides"])
    _flow_cfg_cache["v"] = None
    if top_n is not None:
        try:
            top_n = max(1, int(top_n))
            set_setting("sector_filter_top_n", str(top_n))
        except (TypeError, ValueError):
            pass
    return jsonify({
        "status": "ok",
        "sector_filter_enabled": enabled,
        "sector_filter_top_n": get_sector_filter_top_n(),
        "sector_filter_mode": get_sector_filter_mode(),
        "flow_top_n": _flow_cfg()["top_n"],
        "flow_rank_by": _flow_cfg()["rank_by"],
        "flow_gate_sides": get_setting("flow_gate_sides", "both") or "both",
    })


@app.route("/api/paper-trading/lv-target", methods=["POST"])
def paper_trading_lv_target():
    """Saves the optional Low Volume target: r (multiple of the stop distance, 0 = OFF), sides, and the stop-distance band
    (% of the stock's price, 0 = no limit) it applies to. Only trades opened afterwards get it."""
    data = request.get_json(silent=True) or {}
    def num(key: str, hi: float) -> str:
        try:
            return f"{max(0.0, min(hi, float(data.get(key) or 0))):g}"
        except (TypeError, ValueError):
            return "0"
    set_setting("lv_target_r", num("r", 10.0))
    if data.get("sides") in ("both", "buy", "sell"):
        set_setting("lv_target_sides", data["sides"])
    set_setting("lv_target_min_stop", num("min_stop", 5.0))
    set_setting("lv_target_max_stop", num("max_stop", 5.0))
    return jsonify({"status": "ok", **_lv_target_cfg()})


@app.route("/api/paper-trading/analytics-token", methods=["POST"])
def paper_trading_analytics_token():
    """Saves the Upstox Analytics token and/or switches its use on or off. The token itself is never sent back to the page."""
    data = request.get_json(silent=True) or {}
    tok = (data.get("token") or "").strip()
    if tok:
        set_setting("upstox_analytics_token", tok)
    if "enabled" in data:
        set_setting("use_analytics_token", "true" if data.get("enabled") else "false")
    if "funds" in data:
        set_setting("use_analytics_funds", "true" if data.get("funds") else "false")
    _mkt_tok_cache["v"] = None
    cfg = _analytics_cfg()
    exp = cfg["exp"]
    return jsonify({"status": "ok", "saved": bool(cfg["token"]), "enabled": cfg["enabled"], "funds": cfg["funds"],
                    "last4": cfg["token"][-4:] if cfg["token"] else None,
                    "expires": (datetime.utcfromtimestamp(exp) + IST_OFFSET).strftime("%Y-%m-%d") if exp else None})


@app.route("/api/paper-trading/analytics-token/test", methods=["POST"])
def paper_trading_analytics_token_test():
    """Tries the saved Analytics token on the two kinds of call RTT makes with it (an LTP quote and 5-min candles) and
    reports each result, so it can be checked before it is switched on."""
    cfg = _analytics_cfg()
    if not cfg["token"]:
        return jsonify({"status": "error", "message": "No Analytics token saved yet"}), 400
    out = {}
    key = "NSE_INDEX|Nifty 50"
    try:
        req = urllib.request.Request("https://api.upstox.com/v3/market-quote/ltp?instrument_key=" + urllib.parse.quote(key, safe=""),
                                     headers={"Accept": "application/json", "User-Agent": BROWSER_USER_AGENT,
                                              "Authorization": f"Bearer {cfg['token']}"})
        with urllib.request.urlopen(req, timeout=10) as resp:
            out["ltp"] = "ok" if resp.status == 200 else f"HTTP {resp.status}"
    except Exception as e:
        out["ltp"] = f"failed: {type(e).__name__} {getattr(e, 'code', '')}".strip()
    try:
        raw = _vol_fetch_candles("https://api.upstox.com/v3/historical-candle/intraday/" + urllib.parse.quote(key, safe="|") + "/minutes/5", cfg["token"])
        out["candles"] = f"ok ({len(raw)} candles today)"
    except Exception as e:
        out["candles"] = f"failed: {type(e).__name__} {getattr(e, 'code', '')}".strip()
    try:                # funds need the static IP registered with Upstox: reported separately, not part of the pass / fail
        req = urllib.request.Request(UPSTOX_FUNDS_URL, headers={"Authorization": f"Bearer {cfg['token']}", "Accept": "application/json",
                                                                "Api-Version": "3.0", "User-Agent": BROWSER_USER_AGENT})
        with urllib.request.urlopen(req, timeout=10) as resp:
            out["funds"] = "ok" if resp.status == 200 else f"HTTP {resp.status}"
    except Exception as e:
        out["funds"] = f"failed: {type(e).__name__} {getattr(e, 'code', '')}".strip()
    out["ok"] = out["ltp"] == "ok" and out["candles"].startswith("ok")
    return jsonify({"status": "ok", **out})


@app.route("/api/paper-trading/ib-stop", methods=["POST"])
def paper_trading_ib_stop():
    """Saves the inside-bar stop settings for Index page alert trades: enabled, r (target as a multiple of the stop
    distance, 0 = no target) and max_stop (% of the stock's price, 0 = no limit). Only trades opened afterwards use them."""
    data = request.get_json(silent=True) or {}
    def num(key: str, hi: float) -> str:
        try:
            return f"{max(0.0, min(hi, float(data.get(key) or 0))):g}"
        except (TypeError, ValueError):
            return "0"
    set_setting("ib_stop_enabled", "true" if data.get("enabled") else "false")
    set_setting("ib_target_r", num("r", 10.0))
    set_setting("ib_max_stop", num("max_stop", 5.0))
    return jsonify({"status": "ok", **_ib_cfg()})


@app.route("/api/paper-trading/theta-switch-toggle", methods=["POST"])
def paper_trading_theta_switch_toggle():
    """Turns the next-month expiry auto-roll on/off. When on, new trades
    whose nearest monthly expiry has crossed into the back (high-decay)
    half of its own trading-day cycle open in the NEXT monthly expiry
    instead - see get_atm_option for the actual trading-day math."""
    data = request.get_json(silent=True) or {}
    enabled = bool(data.get("enabled"))
    set_setting("theta_switch_enabled", "true" if enabled else "false")
    return jsonify({"status": "ok", "theta_switch_enabled": enabled})


@app.route("/api/paper-trading/live-entry-mode", methods=["POST"])
def paper_trading_live_entry_mode():
    """Sets the live entry mode - 'SL' (direct entry + separate SL stop,
    default) or 'GTT' (entry + trailing stop combined into one GTT
    order). Takes effect on the next live trade only; doesn't touch
    anything already open."""
    data = request.get_json(silent=True) or {}
    mode = (data.get("mode") or "").upper()
    if mode not in ("SL", "GTT"):
        return jsonify({"status": "error", "message": "mode must be 'SL' or 'GTT'"}), 400
    set_setting("live_entry_mode", mode)
    return jsonify({"status": "ok", "live_entry_mode": mode})


@app.route("/api/paper-trading/supertrend-settings", methods=["POST"])
def paper_trading_supertrend_settings():
    """Length (2-100) and Factor (0.1-10) for the SuperTrend exit (#14).
    Read fresh every pass, so open SUPERTREND trades pick the change up."""
    data = request.get_json(silent=True) or {}
    try:
        length = int(data.get("length"))
        factor = float(data.get("factor"))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "length must be a whole number and factor a number"}), 400
    if not (2 <= length <= 100) or not (0.1 <= factor <= 10):
        return jsonify({"status": "error", "message": "length must be 2-100 and factor 0.1-10"}), 400
    set_setting("supertrend_length", str(length))
    set_setting("supertrend_factor", f"{factor:g}")
    return jsonify({"status": "ok", "supertrend_length": length, "supertrend_factor": factor})


@app.route("/api/live-gate/settings", methods=["POST"])
def live_gate_settings():
    """Live Confirmation Gate settings: on/off, favourable-move %, window (min), chase cap %."""
    d = request.get_json(silent=True) or {}
    try:
        enabled = "1" if d.get("enabled") else "0"
        case = "2" if str(d.get("contract_case")) == "2" else "1"
        mode = "2" if str(d.get("mode")) == "2" else "1"
        pullback = float(d.get("pullback_pct", 0.5)); window2 = float(d.get("window2_min", 10))
        move2 = float(d.get("move2_pct", d.get("move_pct")))
        move = float(d.get("move_pct")); window = float(d.get("window_min")); chase = float(d.get("max_chase_pct"))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "Invalid values"}), 400
    if not (0 <= move2 <= 5 and 0 <= move <= 5 and 0.5 <= window <= 30 and 0 <= chase <= 100 and 0.1 <= pullback <= 5 and 1 <= window2 <= 60):
        return jsonify({"status": "error", "message": "Value out of range"}), 400
    set_setting("live_gate_enabled", enabled)
    set_setting("live_gate_move_pct", f"{move:g}")
    set_setting("live_gate_move2_pct", f"{move2:g}")
    set_setting("live_gate_window_min", f"{window:g}")
    set_setting("live_gate_max_chase_pct", f"{chase:g}")
    set_setting("live_gate_contract_case", case)
    set_setting("live_gate_mode", mode)
    set_setting("live_gate_pullback_pct", f"{pullback:g}")
    set_setting("live_gate_window2_min", f"{window2:g}")
    return jsonify({"status": "ok", "enabled": enabled == "1", "move_pct": move, "window_min": window, "max_chase_pct": chase, "contract_case": case, "move2_pct": move2, "mode": mode, "pullback_pct": pullback, "window2_min": window2})


@app.route("/api/paper-trading/live-funds-use", methods=["POST"])
def paper_trading_live_funds_use():
    """Sets what % of available Upstox funds live lot sizing may use (1-100).
    Takes effect on the next live trade only."""
    data = request.get_json(silent=True) or {}
    try:
        pct = float(data.get("pct"))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "pct must be a number between 1 and 100"}), 400
    if not (1 <= pct <= 100):
        return jsonify({"status": "error", "message": "pct must be between 1 and 100"}), 400
    set_setting("live_funds_use_pct", f"{pct:g}")
    return jsonify({"status": "ok", "live_funds_use_pct": pct})


@app.route("/api/paper-trading/gtt-trailing-settings", methods=["POST"])
def paper_trading_gtt_trailing_settings():
    """Sets the GTT trailing gap mode ('points' or 'percent') and value.
    Only used when live_entry_mode is 'GTT'."""
    data = request.get_json(silent=True) or {}
    mode = (data.get("gap_mode") or "").lower()
    if mode not in ("points", "percent"):
        return jsonify({"status": "error", "message": "gap_mode must be 'points' or 'percent'"}), 400
    try:
        value = max(0.01, float(data.get("gap_value")))
    except (TypeError, ValueError):
        return jsonify({"status": "error", "message": "gap_value must be a positive number"}), 400
    set_setting("gtt_trailing_gap_mode", mode)
    set_setting("gtt_trailing_gap_value", str(value))
    return jsonify({"status": "ok", "gap_mode": mode, "gap_value": value})


@app.route("/api/paper-trading/category-toggle", methods=["POST"])
def paper_trading_category_toggle():
    """Turns Buy-side or Sell-side trade creation on/off. The alert feed on
    the dashboard is unaffected either way - this only controls whether a
    paper/live trade gets created from that side's alerts."""
    data = request.get_json(silent=True) or {}
    category = data.get("category")
    enabled = bool(data.get("enabled"))
    if category not in ("Buy", "Sell"):
        return jsonify({"status": "error", "message": "category must be 'Buy' or 'Sell'"}), 400
    set_setting(f"{category.lower()}_alerts_enabled", "true" if enabled else "false")
    return jsonify({"status": "ok", "category": category, "enabled": enabled})


@app.route("/api/paper-trading/reset", methods=["POST"])
def paper_trading_reset():
    """Clears all paper trades so single-position sequential trading can
    start clean - needed once when switching from the old model (many
    simultaneous trades) to this one (one at a time)."""
    with get_db() as conn:
        conn.execute("DELETE FROM paper_trades")
        # A reset means "back to the starting capital", so the funds ledger
        # goes with it - otherwise old top-ups would linger on an empty
        # history with nothing to explain them.
        conn.execute("DELETE FROM paper_capital_adjustments")
        conn.commit()
    return jsonify({"status": "ok"})


@app.route("/api/paper-trading/manual-exit/<int:trade_id>", methods=["POST"])
def paper_trading_manual_exit(trade_id):
    """Takes the same lock the 5s exit loop holds, so a manual click and an
    automatic exit don't close the same trade at the same moment - but a manual
    exit has priority and is never refused because of it:
      1. While this request waits, no NEW background check starts, so the lock
         frees up as soon as the check already running finishes.
      2. If that check is still running after MANUAL_EXIT_LOCK_WAIT_SECONDS
         (a slow or hung Upstox call - typically in a fast market, exactly when
         you want out), the exit goes ahead WITHOUT the lock. That is safe
         because the live SELL step is serialised by _live_close_lock and
         checks the order book first, and both paper close writes only apply
         to a trade that is still OPEN."""
    global _manual_exit_waiting
    with _manual_exit_waiting_lock:
        _manual_exit_waiting += 1
    got_lock = False
    try:
        got_lock = _exit_check_lock.acquire(timeout=MANUAL_EXIT_LOCK_WAIT_SECONDS)
        if not got_lock:
            started = _pass_info.get("started")
            running = f"{time.monotonic() - started:.0f}s" if started else "unknown time"
            print(f"[manual-exit] exit check still running after {running} (stage: {_pass_info.get('stage')!r}) - "
                  f"closing trade {trade_id} without waiting for it", flush=True)
        return _paper_trading_manual_exit_impl(trade_id)
    finally:
        if got_lock:
            _exit_check_lock.release()
        with _manual_exit_waiting_lock:
            _manual_exit_waiting -= 1


def _paper_trading_manual_exit_impl(trade_id):
    """Manually closes a trade right now, at the freshest price we can get -
    since the exit rules don't cover every situation you might want to
    exit on (e.g. hitting a target %, end of day, news, etc.). Handles two
    cases since paper and live now run independent exit rules: the normal
    case (paper still open - closes both together), and a live-only case
    (paper already closed via its own rule, but the live leg is still
    running its own separate exit logic - closes just that)."""
    with get_db() as conn:
        trade = conn.execute(
            "SELECT * FROM paper_trades WHERE id = ? AND (status = 'OPEN' OR live_status = 'OPEN')",
            (trade_id,),
        ).fetchone()
    if not trade:
        return jsonify({"status": "error", "message": "Trade not found or already fully closed"}), 404

    exit_price = None
    access_token = get_setting("upstox_access_token")
    if access_token:
        try:
            instrument_key = trade["paper_instrument_key"] or get_instrument_key(trade["symbol"])
            if instrument_key:
                ws_price = get_ws_price(instrument_key)
                if ws_price is not None:
                    exit_price = ws_price
                else:
                    # Genuinely live quote before ever falling to a
                    # candle close (which can be minutes stale) - same
                    # fix as run_paper_trade_check's own price
                    # resolution. This was the direct cause of exiting
                    # at a price meaningfully off from what was on
                    # screen at click time.
                    exit_price = get_ltp(instrument_key, access_token)
                    if exit_price is None:
                        candles = fetch_5min_candles(instrument_key, access_token)
                        if candles:
                            exit_price = candles[-1][3]
        except Exception:
            pass  # fall back to last_checked_price below

    if exit_price is None:
        exit_price = trade["last_checked_price"]
    if exit_price is None:
        return jsonify({"status": "error", "message": "No price available - save a token and run Check Exits Now at least once first"}), 400

    now = datetime.utcnow().isoformat()

    if trade["live_status"] == "OPEN":
        live_exit_order_id, live_exit_error, live_fill_price = _close_live_position_if_any(trade, access_token)
    else:
        live_exit_order_id, live_exit_error, live_fill_price = None, None, None

    if trade["status"] == "OPEN":
        entry_price = trade["entry_price"]
        qty = trade["quantity"] or 1
        # Always a long option position (Call or Put bought, never
        # written) - profit is always exit minus entry, regardless of
        # alert direction. Combines this leg with whatever Target-1
        # already booked, if any.
        leg_pnl = round((exit_price - entry_price) * qty, 2)
        pnl = round(leg_pnl + (trade["target1_pnl"] or 0), 2)
        original_qty = trade["original_quantity"] or qty
        capital_used = entry_price * original_qty
        pnl_pct = round((pnl / capital_used) * 100, 2) if capital_used else 0
        with get_db() as conn:
            cur = conn.execute(
                """
                UPDATE paper_trades
                SET status = 'CLOSED', exit_price = ?, exit_time = ?,
                    pnl = ?, pnl_pct = ?, exit_reason = ?, last_checked_time = ?,
                    live_exit_order_id = COALESCE(?, live_exit_order_id),
                    live_status = CASE WHEN ? THEN 'CLOSED' ELSE live_status END,
                    live_error = COALESCE(?, live_error),
                    live_exit_reason = CASE WHEN ? THEN 'Manual exit' ELSE live_exit_reason END,
                    live_exit_price = CASE WHEN ? THEN COALESCE(?, live_exit_price) ELSE live_exit_price END,
                    live_exit_time = CASE WHEN ? THEN ? ELSE live_exit_time END
                WHERE id = ? AND status = 'OPEN'
                """,
                (
                    exit_price, now, pnl, pnl_pct, "Manual exit", now,
                    live_exit_order_id,
                    live_exit_order_id is not None,
                    live_exit_error,
                    live_exit_order_id is not None,
                    live_exit_order_id is not None,
                    live_fill_price,
                    live_exit_order_id is not None,
                    now,
                    trade_id,
                ),
            )
            closed_here = cur.rowcount > 0
            conn.commit()
        if not closed_here:
            # The background check closed the paper side in the same instant.
            # Keep ITS result, but still record the live exit we just made.
            with get_db() as conn:
                conn.execute(
                    """
                    UPDATE paper_trades
                    SET live_exit_order_id = COALESCE(?, live_exit_order_id),
                        live_status = CASE WHEN ? THEN 'CLOSED' ELSE live_status END,
                        live_error = COALESCE(?, live_error),
                        live_exit_reason = CASE WHEN ? THEN 'Manual exit' ELSE live_exit_reason END,
                        live_exit_price = CASE WHEN ? THEN COALESCE(?, live_exit_price) ELSE live_exit_price END,
                        live_exit_time = CASE WHEN ? THEN ? ELSE live_exit_time END
                    WHERE id = ?
                    """,
                    (live_exit_order_id, live_exit_order_id is not None, live_exit_error,
                     live_exit_order_id is not None,
                     live_exit_order_id is not None, live_fill_price,
                     live_exit_order_id is not None, now, trade_id),
                )
                conn.commit()
            return jsonify({"status": "ok", "exit_price": exit_price,
                            "note": "The trade was closed automatically at the same moment; its result was kept."})
        _log_exit_volume_async(trade_id, trade["symbol"], trade["direction"], now)
        resp = {"status": "ok", "exit_price": exit_price, "pnl": pnl, "pnl_pct": pnl_pct}
        if trade["live_status"] == "OPEN" and live_exit_order_id is None:
            # Paper leg is closed but the real SELL was NOT confirmed - the
            # live position may still be open at the broker. Never say plain "ok".
            resp["status"] = "warning"
            resp["message"] = ("Paper trade closed, but the LIVE position was NOT confirmed closed: "
                               f"{live_exit_error or 'no confirmation from Upstox'}. Check Upstox now.")
        return jsonify(resp)
    else:
        # Paper already closed via its own rule - this manual exit only
        # closes the still-running live leg, leaving the paper trade's
        # own result untouched.
        with get_db() as conn:
            conn.execute(
                """
                UPDATE paper_trades
                SET live_exit_order_id = COALESCE(?, live_exit_order_id),
                    live_status = CASE WHEN ? THEN 'CLOSED' ELSE live_status END,
                    live_error = COALESCE(?, live_error),
                    live_exit_reason = CASE WHEN ? THEN 'Manual exit' ELSE live_exit_reason END,
                    live_exit_price = CASE WHEN ? THEN COALESCE(?, live_exit_price) ELSE live_exit_price END,
                    live_exit_time = CASE WHEN ? THEN ? ELSE live_exit_time END
                WHERE id = ?
                """,
                (live_exit_order_id, live_exit_order_id is not None, live_exit_error,
                 live_exit_order_id is not None,
                 live_exit_order_id is not None, live_fill_price,
                 live_exit_order_id is not None, now, trade_id),
            )
            conn.commit()
        if live_exit_order_id is None:
            return jsonify({"status": "error",
                            "message": f"Live position NOT confirmed closed: {live_exit_error or 'no confirmation from Upstox'}. Check Upstox."}), 502
        return jsonify({"status": "ok", "exit_price": exit_price, "note": "Closed the live leg only (paper side had already closed)"})


@app.route("/api/paper-trading/check", methods=["POST"])
def paper_trading_check():
    result = run_paper_trade_check()
    return jsonify(result)


@app.route("/api/gamma-setup")
def api_gamma_setup():
    """Diagnostic: ?symbol=RELIANCE[&category=Buy|Sell][&force=1]. Shows the nearest expiry, days to expiry and the chain
    numbers behind the Gamma chip. force=1 fetches even when the expiry is far, so you can check the numbers any day."""
    sym = (request.args.get("symbol") or "").strip().upper()
    cat = request.args.get("category", "Buy")
    token = get_setting("upstox_access_token")
    if not sym or not token:
        return jsonify({"error": "need ?symbol= and a saved Upstox token"}), 400
    try:
        rec = _gamma_fetch(sym, token, _ist_today_str(), force=request.args.get("force") == "1")
    except Exception as e:
        return jsonify({"error": f"{type(e).__name__}: {e}"}), 502
    return jsonify({"symbol": sym, "expiry": rec["expiry"], "dte": rec["dte"], "max_dte_for_chip": GAMMA_MAX_DTE,
                    "chain": rec["chain"], "score": _gamma_score(rec["chain"], rec["dte"], cat) if rec["dte"] is not None else None,
                    "note": "score is None when dte is above the gate, or when there is no chain data"})


@app.route("/api/paper-trading/debug-instruments")
def debug_instruments():
    """Diagnostic-only: forces a fresh download of Upstox's instrument
    master and shows exactly what came back - real column names, sample
    rows, and any error - so a mismatch in the parsing code can be spotted
    and fixed precisely. Includes the option-chain parsing results too.

    Pass ?symbol=XYZ to check one specific symbol directly, rather than
    guessing from the 5-item samples below - this is what actually
    answers "why did this alert fall back to equity": whether the exact
    string an alert uses is present as an option-chain key, present only
    under the equity map, or not found under either, which points at a
    genuinely different fix (a naming alias to add) than a premium-fetch
    problem would."""
    _load_instrument_master()
    result = {"equities": _instrument_debug, "options": _option_debug}
    symbol = request.args.get("symbol")
    if symbol:
        sym_upper = symbol.upper()
        contracts = _option_chain_cache.get(sym_upper, [])
        result["symbol_check"] = {
            "symbol_queried": sym_upper,
            "found_in_equity_map": sym_upper in _instrument_cache,
            "equity_instrument_key": _instrument_cache.get(sym_upper),
            "found_in_option_chain": sym_upper in _option_chain_cache,
            "option_contract_count": len(contracts),
            "sample_contracts": contracts[:5],
            "all_option_chain_keys_containing_symbol": [
                k for k in _option_chain_cache if sym_upper in k or k in sym_upper
            ][:10],
        }
    return jsonify(result)


@app.route("/api/paper-trading/debug-proxy-ip")
def debug_proxy_ip():
    """Diagnostic-only: confirms the static-IP proxy is configured and
    check what outbound IP it actually produces, before trusting it with a
    real order. Hits a plain IP-echo service (not Upstox) through the same
    proxy path place_live_order() uses, so this is a safe, order-free way
    to verify the proxy itself works end-to-end."""
    opener = _get_order_proxy_opener()
    if not opener:
        return jsonify({
            "ok": False,
            "error": "Proxy env vars not set (need STATICIP_HOST, STATICIP_PORT, STATICIP_USER, STATICIP_PASS on Render)",
        })
    try:
        req = urllib.request.Request("https://api.ipify.org?format=json", headers={"User-Agent": BROWSER_USER_AGENT})
        with opener.open(req, timeout=15) as resp:
            payload = json.loads(resp.read().decode())
        return jsonify({"ok": True, "outbound_ip_seen": payload.get("ip")})
    except Exception as e:
        return jsonify({"ok": False, "error": str(e)})


@app.route("/api/paper-trading/debug-websocket")
def debug_websocket():
    """Diagnostic-only: shows the WebSocket feed's connection status,
    whether upstox-python-sdk is installed, what's currently subscribed,
    and how many prices are cached - so a connection problem can be
    diagnosed precisely instead of just seeing slower-than-expected
    reactions with no visible cause."""
    access_token = get_setting("upstox_access_token")
    if access_token:
        ensure_websocket_started(access_token)
    with _ws_lock:
        cache_size = len(_ws_price_cache)
        sample_prices = dict(list(_ws_price_cache.items())[:5])
    return jsonify({
        **_ws_debug,
        "thread_started": _ws_thread_started,
        "subscribed_keys": list(_ws_subscribed_keys),
        "cached_price_count": cache_size,
        "sample_prices": {
            k: {"ltp": v["ltp"], "age_seconds": round((datetime.utcnow() - v["updated_at"]).total_seconds(), 1)}
            for k, v in sample_prices.items()
        },
    })


@app.route("/api/paper-trading/websocket-stats")
def api_websocket_stats():
    """Derived, human-readable WebSocket health stats for the WS Speed
    page - built on top of the same raw counters debug-websocket exposes,
    plus the tick-timing history (_ws_tick_history/_ws_tick_gaps) that
    endpoint doesn't compute. Never requires manually re-hitting a raw
    JSON URL - this is meant to be polled by the page's own auto-refresh."""
    access_token = get_setting("upstox_access_token")
    if access_token:
        ensure_websocket_started(access_token)
    # Piggybacks the same staleness check the background watchdog thread
    # runs every 20s onto this request itself - see _ws_check_and_heal's
    # docstring. The WS Speed page's own 2s auto-refresh means this fires
    # far more often than the watchdog thread while someone has it open,
    # catching a stall almost immediately instead of waiting on a
    # background thread Render's free tier may not schedule promptly.
    _ws_check_and_heal()

    now = datetime.utcnow()
    with _ws_lock:
        sample_prices = {
            k: {"ltp": v["ltp"], "age_seconds": round((now - v["updated_at"]).total_seconds(), 1)}
            for k, v in _ws_price_cache.items()
        }
        tick_gaps = list(_ws_tick_gaps)
        tick_history = list(_ws_tick_history)
        debug_snapshot = dict(_ws_debug)

    last_message_at = debug_snapshot.get("last_message_at")
    current_tick_age = None
    if last_message_at:
        current_tick_age = round((now - datetime.fromisoformat(last_message_at)).total_seconds(), 2)

    avg_gap = round(sum(tick_gaps) / len(tick_gaps), 2) if tick_gaps else None
    min_gap = round(min(tick_gaps), 2) if tick_gaps else None
    max_gap = round(max(tick_gaps), 2) if tick_gaps else None

    one_min_ago = now.timestamp() - 60
    ticks_last_min = sum(1 for t in tick_history if t >= one_min_ago)
    ticks_per_sec = round(ticks_last_min / 60, 2) if ticks_last_min else 0.0

    connected_since = debug_snapshot.get("connected_since")
    uptime_seconds = None
    if connected_since:
        uptime_seconds = round((now - datetime.fromisoformat(connected_since)).total_seconds())

    # Proves the watchdog thread itself is alive and looping (every 20s -
    # see _ws_watchdog_loop), separately from whether the FEED is alive.
    # A stale feed + a fresh watchdog_age means needs_kick's own logic
    # isn't triggering a reconnect; a stale feed + a growing/missing
    # watchdog_age means the watchdog thread itself isn't running -
    # these point to different bugs and used to be indistinguishable
    # from this page.
    watchdog_last_run = debug_snapshot.get("watchdog_last_run")
    watchdog_age_seconds = None
    if watchdog_last_run:
        watchdog_age_seconds = round((now - datetime.fromisoformat(watchdog_last_run)).total_seconds())

    # Feed quality classification, off the CURRENT tick's age - the
    # single most actionable number for live trading execution safety
    # (a stale feed means every strategy is deciding off old prices).
    if current_tick_age is None:
        quality = "NO_DATA"
    elif current_tick_age <= 1:
        quality = "EXCELLENT"
    elif current_tick_age <= 2:
        quality = "GOOD"
    elif current_tick_age <= 5:
        quality = "DELAYED"
    elif current_tick_age <= 10:
        quality = "SLOW"
    else:
        quality = "STALE"

    return jsonify({
        "status": debug_snapshot.get("status"),
        "error": debug_snapshot.get("error"),
        "sdk_available": debug_snapshot.get("sdk_available"),
        "thread_started": _ws_thread_started,
        "connect_attempts": debug_snapshot.get("connect_attempts", 0),
        "reconnect_count": debug_snapshot.get("reconnect_count", 0),
        "stale_reconnect_count": debug_snapshot.get("stale_reconnect_count", 0),
        "subscribed_count": len(_ws_subscribed_keys),
        "subscribed_keys": list(_ws_subscribed_keys),
        "cached_price_count": len(sample_prices),
        "sample_prices": sample_prices,
        "current_tick_age": current_tick_age,
        "avg_tick_gap": avg_gap,
        "min_tick_gap": min_gap,
        "max_tick_gap": max_gap,
        "ticks_per_min": ticks_last_min,
        "ticks_per_sec": ticks_per_sec,
        "total_ticks": debug_snapshot.get("total_ticks", 0),
        "connected_since": connected_since,
        "uptime_seconds": uptime_seconds,
        "feed_quality": quality,
        "watchdog_age_seconds": watchdog_age_seconds,
    })



@app.route("/api/paper-trading/debug-atm")
def debug_atm():
    """Diagnostic-only: looks up the ATM CE and PE for a given symbol and
    reference price, e.g. /api/paper-trading/debug-atm?symbol=RELIANCE&price=1400
    - shows the resolved contract or explains why none was found."""
    symbol = request.args.get("symbol", "")
    try:
        price = float(request.args.get("price", ""))
    except (TypeError, ValueError):
        return jsonify({"ok": False, "error": "Pass ?symbol=X&price=Y in the URL"})
    _load_instrument_master()
    return jsonify({
        "symbol": symbol.upper(),
        "reference_price": price,
        "chain_length": len(_option_chain_cache.get(symbol.upper(), [])),
        "atm_call": get_atm_option(symbol, "CE", price),
        "atm_put": get_atm_option(symbol, "PE", price),
    })


@app.route("/api/paper-trading/debug-funds")
def debug_funds():
    """Diagnostic-only: forces a fresh call to Upstox's funds-and-margin
    API and shows the real response or error - so a failed fetch (shown as
    just '-' on the page) can be diagnosed precisely."""
    access_token = get_setting("upstox_access_token")
    if not access_token:
        return jsonify({"ok": False, "error": "No Upstox access token saved"})
    value = get_upstox_available_funds(access_token)
    return jsonify({"value": value, **_funds_debug})


@app.route("/api/paper-trading/debug-profile")
def debug_profile():
    """Diagnostic-only: calls Upstox's basic v2 user profile endpoint, which
    needs only the Authorization header (no Api-Version, no static IP
    requirement). If THIS also 401s with the saved token, the token itself
    is the problem, not anything specific to the v3 funds/order code."""
    access_token = get_setting("upstox_access_token")
    if not access_token:
        return jsonify({"ok": False, "error": "No Upstox access token saved"})
    req = urllib.request.Request(
        "https://api.upstox.com/v2/user/profile",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Accept": "application/json",
            "User-Agent": BROWSER_USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            payload = json.loads(resp.read().decode())
        return jsonify({"ok": True, "raw": payload})
    except urllib.error.HTTPError as e:
        try:
            body_text = e.read().decode("utf-8", errors="replace")[:500]
        except Exception:
            body_text = ""
        return jsonify({"ok": False, "error": f"HTTP {e.code}: {body_text}"})
    except Exception as e:
        return jsonify({"ok": False, "error": str(e)})


def _init_db_with_retry() -> None:
    delay = 5
    while True:
        try:
            init_db()
            print("[init_db] database ready")
            return
        except Exception as e:
            print(f"[init_db] database unavailable ({e}); retrying in {delay}s")
            time.sleep(delay)
            delay = min(delay * 2, 120)


# Runs on import too (gunicorn). A Neon outage/quota error here used to crash
# the import, so Render marked the deploy failed and the app never came up.
# Now the app boots, and creating the tables keeps retrying in the background.
try:
    init_db()
except Exception as _init_err:
    print(f"[init_db] database unavailable at startup ({_init_err}); retrying in background")
    threading.Thread(target=_init_db_with_retry, daemon=True, name="init-db-retry").start()
ensure_exit_check_loop_started()  # same: starts on import, tab-independent from here on
ensure_gate_loop_started()  # the Live Confirmation Gate's own loop
ensure_shadow_loop_started()
ensure_oi_loop_started()
ensure_preopen_loop_started()
ensure_lowvol_snapshot_loop_started()
ensure_ib_log_loop_started()

# ---------------------------------------------------------------------------
# Date-wise "what if" reports (read-only, nothing is written to the DB):
#   /rsi-history  - RSI Simple exit vs actual, per date   (?stop=10 / ?stop=15, ?trades=1)
#   /fib-history  - 1st 5 Min FIB exit vs actual, per date (?trades=1)
# ---------------------------------------------------------------------------
def _register_history_pages(app, g):
    get_db, sim, IST = g["get_db"], g["_sim_exit"], g["IST_OFFSET"]

    STYLE = ("<meta name=viewport content='width=device-width,initial-scale=1'>"
             "<script>(function(){try{var t=localStorage.getItem('rtt-theme')||'dark';document.documentElement.setAttribute('data-theme',t);}catch(e){}})();</script>"
             "<style>:root{--bg:#0b0e14;--panel:#131722;--border:#1e222d;--text:#e6e9f0;--muted:#6b7280;--green:#00c896;--red:#ff5370}"
             ":root[data-theme=light-gray]{--red:#dc2626;--bg:#e9ebee;--panel:#fff;--border:#d0d4da;--text:#1a1d23;--green:#0e9f6e}"
             ":root[data-theme=sky-blue]{--red:#dc2626;--bg:#eaf4fb;--panel:#fff;--border:#bfe0f2;--text:#10222c;--muted:#4a6572;--green:#0e9f6e}"
             ":root[data-theme=off-white]{--red:#dc2626;--bg:#f7f5f0;--panel:#fff;--border:#e2ddd2;--text:#1f1c16;--muted:#6b6455;--green:#0e9f6e}"
             "body{font-family:'Segoe UI',Arial,sans-serif;background:var(--bg);color:var(--text);margin:0;padding:12px 14px}"
             "h3{margin:0 0 10px;font-size:15px}"
             "table{border-collapse:collapse;width:100%;font-size:12px;background:var(--panel);border:1px solid var(--border);margin-bottom:10px}"
             "th,td{border-bottom:1px solid var(--border);padding:7px 9px;white-space:nowrap}"
             "th{color:var(--muted);font-size:11px;text-transform:uppercase;text-align:right}th:first-child{text-align:left}"
             "p{font-size:12.5px;line-height:1.55;margin:8px 0}.mut{color:var(--muted);font-size:12px}a{color:var(--green)}"
             "</style>")

    @app.route("/rsi-history")
    def rsi_history_page():
        stop = request.args.get("stop", "0")
        stop = int(stop) if stop in ("10", "15") else 0
        spec = {"kind": "rsi", "which": "simple", "stop": stop or None}
        days, rows, skipped = {}, [], 0
        with get_db() as conn:
            trades = [dict(r) for r in conn.execute(
                "SELECT * FROM paper_trades WHERE status = 'CLOSED' ORDER BY id").fetchall()]
            for t in trades:
                try:
                    et = datetime.fromisoformat(t["entry_time"])
                    row = conn.execute(
                        "SELECT * FROM volume_alert_log WHERE UPPER(symbol) = ? AND category = ? "
                        "AND alert_time >= ? AND alert_time <= ? ORDER BY alert_time DESC LIMIT 1",
                        ((t["symbol"] or "").upper(), t["direction"],
                         (et - timedelta(minutes=4)).isoformat(), (et + timedelta(minutes=2)).isoformat())).fetchone()
                except Exception:
                    row = None
                if not row or not row["opt_path"] or row["p0"] is None:
                    skipped += 1
                    continue
                row = dict(row)
                path = json.loads(row["opt_path"])
                vmap = {int(m): (c, r) for m, c, r in json.loads(row["vol_path"] or "[]")}
                res = sim(spec, path, row["p0"], vmap, row["vol_ratio"], row["rsi_simple_min"], row["rsi_mom_min"])
                if not res:
                    skipped += 1
                    continue
                qty = t.get("original_quantity") or t.get("quantity") or 1
                a = round(t.get("pnl") or 0)
                s = round(qty * (res[1] - row["p0"]))
                t0 = datetime.fromisoformat(row["alert_time"]) + IST
                d = days.setdefault(t0.strftime("%Y-%m-%d"), [0, 0, 0])
                d[0] += 1; d[1] += a; d[2] += s
                rows.append((t["id"], t["symbol"], t0.strftime("%d %b"), a, s))
        f = lambda v: fmt_inr(v, plus=True)
        c = lambda v: "var(--green)" if v > 0 else "var(--red)" if v < 0 else "var(--muted)"
        h = [STYLE + "<body>",
             f"<h3>{'RSI Simple exit' + (f' + stop -{stop}%' if stop else '')} vs actual (date-wise)</h3>",
             "<table><tr><th align=left>Date<th>Trades<th>Actual<th>RSI Simple<th>Diff"]
        for k in sorted(days):
            n, a, s = days[k]
            h.append(f"<tr><td>{k[8:]}/{k[5:7]}<td align=right>{n}"
                     f"<td align=right style='color:{c(a)}'>{f(a)}<td align=right style='color:{c(s)}'>{f(s)}"
                     f"<td align=right style='color:{c(s - a)}'><b>{f(s - a)}</b>")
        tn = sum(v[0] for v in days.values()); ta = sum(v[1] for v in days.values()); ts = sum(v[2] for v in days.values())
        h.append(f"<tr style='border-top:2px solid var(--muted)'><td><b>TOTAL</b><td align=right>{tn}"
                 f"<td align=right style='color:{c(ta)}'><b>{f(ta)}</b><td align=right style='color:{c(ts)}'><b>{f(ts)}</b>"
                 f"<td align=right style='color:{c(ts - ta)}'><b>{f(ts - ta)}</b></table>")
        h.append(f"<p class=mut>Gross, before costs. {skipped} closed trade(s) not replayable "
                 f"(alert not logged/measured). Links: <a href='?stop=0'>no stop</a> | <a href='?stop=10'>stop 10%</a> | <a href='?stop=15'>stop 15%</a></p>")
        if request.args.get("trades") == "1":
            h.append("<table><tr><th>#<th>Stock<th>Date<th>Actual<th>RSI")
            h += [f"<tr><td>{i}<td>{sy}<td>{dt}<td align=right>{f(a)}<td align=right>{f(s)}" for i, sy, dt, a, s in rows]
            h.append("</table>")
        return "".join(h)


    # ------------------------------------------------------------------
    # /fib-history : 1st 5-Min FIB levels strategy replayed on every closed
    # trade. FIB runs on the UNDERLYING's price, which the alert log does not
    # store, so each trade-day's 1-minute stock candles are fetched from Upstox
    # (cached) in a background thread; the page refreshes itself until done.
    # ------------------------------------------------------------------
    get_setting, get_key, to_ist = g["get_setting"], g["get_instrument_key"], g["_to_naive_ist"]
    fetch1, fib_targets, fib_stage = g["_fetch_1min_raw"], g["compute_first_5min_fib_targets"], g["fib_stage_transition"]
    state = {"running": False, "done": 0, "total": 0, "result": None, "error": None}
    spot_cache = {}

    def sim_fib(direction, tiers, spot, t0, path, rsi_min):
        """Minute-by-minute replay of the live FIB rules. spot = {'HH:MM' start: (h, l, c)}."""
        stage = 0
        n = len(path)
        for m in range(1, n + 1):
            c = spot.get((t0 + timedelta(minutes=m - 1)).strftime("%H:%M"))
            if c:
                hi, lo, _cl = c
                fav, adv = (hi, lo) if direction == "Buy" else (lo, hi)
                new, out = fib_stage(direction, stage, tiers, fav)       # best price of the minute first
                if out is None and new == stage:
                    new, out = fib_stage(direction, stage, tiers, adv)   # then the worst (reversal)
                if out == "target":
                    return m, path[m - 1], f"T{new} target"
                if out == "reversed":
                    return m, path[m - 1], f"reversed T{new}"
                if new > stage:
                    stage = new
                    continue
            if stage == 0 and rsi_min and m >= rsi_min:
                return m, path[m - 1], "RSI before T1"
        return n, path[n - 1], "end of path"

    def sim_fib_close(direction, tiers, spot, t0, path, rsi_min):
        """Same ratchet, but a fall back to the floor only exits if the 5-min candle
        that just CLOSED (and ended after the floor was reached) closed at/through it."""
        stage, reach, n = 0, None, len(path)
        for m in range(1, n + 1):
            cstart = t0 + timedelta(minutes=m - 1)
            c = spot.get(cstart.strftime("%H:%M"))
            if c:
                fav = c[0] if direction == "Buy" else c[1]
                new, out = fib_stage(direction, stage, tiers, fav)
                if out == "target":
                    return m, path[m - 1], f"T{new} target"
                if new > stage:
                    stage, reach = new, cstart
            end = t0 + timedelta(minutes=m)
            if stage >= 1 and end.minute % 5 == 0 and end > reach:
                last = spot.get((end - timedelta(minutes=1)).strftime("%H:%M"))
                floor = tiers[stage - 1]
                if last and ((last[2] <= floor) if direction == "Buy" else (last[2] >= floor)):
                    return m, path[m - 1], f"5m close through T{stage}"
            if stage == 0 and rsi_min and m >= rsi_min:
                return m, path[m - 1], "RSI before T1"
        return n, path[n - 1], "end of path"

    def get_spot(symbol, day, token):
        k = (symbol, day)
        if k not in spot_cache:
            key = get_key(symbol)
            spot_cache[k] = None
            if key:
                rows = fetch1(key, token, day=day)
                spot_cache[k] = {to_ist(r[0]).strftime("%H:%M"): (r[2], r[3], r[4]) for r in rows}
        return spot_cache[k]

    def work():
        try:
            token = get_setting("upstox_access_token")
            with get_db() as conn:
                trades = [dict(r) for r in conn.execute(
                    "SELECT * FROM paper_trades WHERE status = 'CLOSED' ORDER BY id").fetchall()]
                state["total"] = len(trades)
                rows, skipped, reasons = [], {}, {}
                for t in trades:
                    state["done"] += 1
                    why = None
                    try:
                        et = datetime.fromisoformat(t["entry_time"])
                        row = conn.execute(
                            "SELECT * FROM volume_alert_log WHERE UPPER(symbol) = ? AND category = ? "
                            "AND alert_time >= ? AND alert_time <= ? ORDER BY alert_time DESC LIMIT 1",
                            ((t["symbol"] or "").upper(), t["direction"],
                             (et - timedelta(minutes=4)).isoformat(), (et + timedelta(minutes=2)).isoformat())).fetchone()
                        if not row or not row["opt_path"] or row["p0"] is None:
                            why = "alert not logged/measured"
                        else:
                            row = dict(row)
                            path = json.loads(row["opt_path"])
                            t0 = datetime.fromisoformat(row["alert_time"]) + IST
                            day = t0.strftime("%Y-%m-%d")
                            spot = get_spot((t["symbol"] or "").upper(), day, token)
                            first = [spot.get(f"09:{15 + i}") for i in range(5)] if spot else []
                            if not spot or not all(first):
                                why = "stock candles unavailable"
                            elif not path:
                                why = "no option path"
                            else:
                                tiers = fib_targets(t["direction"], max(c[0] for c in first), min(c[1] for c in first))
                                m, px, how = sim_fib(t["direction"], tiers, spot, t0, path, row["rsi_simple_min"])
                                m5, px5, how5 = sim_fib_close(t["direction"], tiers, spot, t0, path, row["rsi_simple_min"])
                                vmap = {int(a): (b, c) for a, b, c in json.loads(row["vol_path"] or "[]")}
                                r = sim(spec_rsi, path, row["p0"], vmap, row["vol_ratio"], row["rsi_simple_min"], row["rsi_mom_min"])
                                qty = t.get("original_quantity") or t.get("quantity") or 1
                                rows.append({"id": t["id"], "sym": t["symbol"], "day": day, "a": round(t.get("pnl") or 0),
                                             "f": round(qty * (px - row["p0"])), "f5": round(qty * (px5 - row["p0"])), "how5": how5, "r": round(qty * (r[1] - row["p0"])) if r else None,
                                             "how": how})
                    except Exception as e:
                        why = "error: " + str(e)[:60]
                    if why:
                        skipped[t["id"]] = why
                        reasons[why] = reasons.get(why, 0) + 1
            state["result"] = {"rows": rows, "skipped": len(skipped), "reasons": reasons}
        except Exception as e:
            state["error"] = str(e)
        finally:
            state["running"] = False

    spec_rsi = {"kind": "rsi", "which": "simple", "stop": None}

    @app.route("/fib-history")
    def fib_history_page():
        head = STYLE + "<body>"
        if request.args.get("restart") == "1" and not state["running"]:
            state.update(running=False, done=0, total=0, result=None, error=None)
        if state["result"] is None and state["error"] is None:
            if not state["running"]:
                state.update(running=True, done=0, total=0)
                threading.Thread(target=work, daemon=True, name="fib-history").start()
            return (f"<meta http-equiv=refresh content=4>{head}<h3>1st 5 Min FIB on closed trades</h3>"
                    f"<p>Fetching stock candles and replaying... {state['done']} / {state['total'] or '?'} trades. "
                    "This page refreshes by itself.</p>")
        if state["error"]:
            return head + f"<h3>Failed</h3><p>{state['error']}</p><p>(Is the Upstox token still valid?)</p><a href='?restart=1'>Try again</a>"
        res = state["result"]
        days, how, how5 = {}, {}, {}
        lab = lambda t: t.split(" ")[0] if t.startswith("T") else t
        for r in res["rows"]:
            d = days.setdefault(r["day"], [0, 0, 0, 0, 0])
            d[0] += 1; d[1] += r["a"]; d[2] += r["r"] or 0; d[3] += r["f"]; d[4] += r["f5"]
            how[lab(r["how"])] = how.get(lab(r["how"]), 0) + 1
            how5[lab(r["how5"])] = how5.get(lab(r["how5"]), 0) + 1
        f = lambda v: fmt_inr(v, plus=True)
        c = lambda v: "var(--green)" if v > 0 else "var(--red)" if v < 0 else "var(--muted)"
        cell = lambda v, b=False: f"<td align=right style='color:{c(v)}'>" + (f"<b>{f(v)}</b>" if b else f(v))
        h = [head, "<h3>1st 5 Min FIB exit vs actual (date-wise)</h3>",
             "<table><tr><th align=left>Date<th>Trades<th>Actual<th>RSI Simple<th>FIB touch (old)<th>FIB 5m close (new)<th>New - old"]
        for k in sorted(days):
            n, a, s_, fb, f5 = days[k]
            h.append(f"<tr><td>{k[8:]}/{k[5:7]}<td align=right>{n}" + cell(a) + cell(s_) + cell(fb) + cell(f5, True) + cell(f5 - fb))
        tn = sum(v[0] for v in days.values()); ta = sum(v[1] for v in days.values()); ts = sum(v[2] for v in days.values())
        tf = sum(v[3] for v in days.values()); t5 = sum(v[4] for v in days.values())
        h.append(f"<tr style='border-top:2px solid var(--muted)'><td><b>TOTAL</b><td align=right>{tn}" + cell(ta, True) + cell(ts, True) + cell(tf, True) + cell(t5, True) + cell(t5 - tf, True) + "</table>")
        w, w5 = sum(1 for r in res["rows"] if r["f"] > 0), sum(1 for r in res["rows"] if r["f5"] > 0)
        better = sum(1 for r in res["rows"] if r["f5"] > r["f"]); worse = sum(1 for r in res["rows"] if r["f5"] < r["f"])
        h.append(f"<p>Winners: touch {w} of {tn}, 5m close {w5} of {tn}. Waiting for the 5m close was better on {better} trades, worse on {worse}, same on {tn - better - worse}.</p>")
        h.append("<p class=mut>How it exited - touch: " + ", ".join(f"{k}: {v}" for k, v in sorted(how.items())) + ". 5m close: " + ", ".join(f"{k}: {v}" for k, v in sorted(how5.items())) + ".</p>")
        h.append(f"<p class=mut>Gross, before costs. Not replayable: {res['skipped']} "
                 f"({', '.join(f'{v} {k}' for k, v in res['reasons'].items()) or 'none'}). Uses 1-minute stock candles: for the touch rule the best price of each minute "
                 "is checked first, then the worst, so it is an approximation of the live 5-second checks; the 5m-close rule uses the close of each 5-minute candle. "
                 "<a href='?restart=1'>Recalculate</a></p>")
        if request.args.get("trades") == "1":
            h.append("<table><tr><th>#<th>Stock<th>Date<th>Actual<th>FIB touch<th>Exit<th>FIB 5m close<th>Exit")
            h += [f"<tr><td>{r['id']}<td>{r['sym']}<td>{r['day'][8:]}/{r['day'][5:7]}<td align=right>{f(r['a'])}<td align=right>{f(r['f'])}<td>{r['how']}<td align=right>{f(r['f5'])}<td>{r['how5']}" for r in res["rows"]]
            h.append("</table>")
        return "".join(h)


_register_history_pages(app, globals())

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5000, debug=os.environ.get("FLASK_DEBUG") == "1")
