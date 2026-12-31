"""ADX(14) with +DI / -DI on completed 5-minute candles: alert card badges, First Candle column, and a
forward test / backtest on paper trades. No entry rule uses it. No card fetches while a trade is open."""
import json, threading, time, urllib.parse, urllib.request
from datetime import datetime, timedelta

PERIOD, TTL = 14, 300
_cache: dict = {}
_history: dict = {}
_pending: set = set()
_lock = threading.Lock()
_busy = False
job = {"state": "idle", "total": 0, "checked": 0, "failed": 0, "error": None}


def fetch(g, token, path, pace=0.3):
    req = urllib.request.Request("https://api.upstox.com" + path, headers={
        "Authorization": f"Bearer {g['_mkt_token'](token)}", "Accept": "application/json",
        "User-Agent": g["BROWSER_USER_AGENT"]})
    time.sleep(pace)
    with urllib.request.urlopen(req, timeout=10) as r:
        return (json.loads(r.read().decode()).get("data") or {}).get("candles") or []


def stamp(c):
    return datetime.fromisoformat(c[0]).replace(tzinfo=None)


def day_candles(g, token, symbol, day, pace=0.3):
    """5-minute candles for the week up to `day` (YYYY-MM-DD), oldest first."""
    key = urllib.parse.quote(g["get_instrument_key"](symbol), safe="")
    now = datetime.utcnow() + g["IST_OFFSET"]
    start = datetime.strptime(day, "%Y-%m-%d") - timedelta(days=7)
    is_today = day == now.strftime("%Y-%m-%d")
    end = datetime.strptime(day, "%Y-%m-%d") - timedelta(days=1 if is_today else 0)
    rows = fetch(g, token, f"/v3/historical-candle/{key}/minutes/5/{end:%Y-%m-%d}/{start:%Y-%m-%d}", pace)
    if is_today:
        rows = rows + fetch(g, token, f"/v3/historical-candle/intraday/{key}/minutes/5", pace)
    return sorted(rows, key=lambda c: c[0])


def schema(conn):
    conn.execute("CREATE TABLE IF NOT EXISTS adx_study (trade_id INTEGER PRIMARY KEY, adx DOUBLE PRECISION, "
                 "up INTEGER, move30 DOUBLE PRECISION, move60 DOUBLE PRECISION)")
    conn.execute("CREATE TABLE IF NOT EXISTS adx_daily (date TEXT, symbol TEXT, adx DOUBLE PRECISION, "
                 "PRIMARY KEY (date, symbol))")


def record(g, token, trade_id, symbol, category, when, pace=0.3):
    """Saves ADX as it stood at entry (IST `when`), and the stock's best move once those candles exist."""
    rows = day_candles(g, token, symbol, when.strftime("%Y-%m-%d"), pace)
    done = [c for c in rows if stamp(c) + timedelta(minutes=5) <= when]
    out = adx(done)
    if not out:
        raise ValueError("not enough candles")
    ref, moves = done[-1][4], []
    now = datetime.utcnow() + g["IST_OFFSET"]
    for mins in (30, 60):
        win = [c for c in rows if when <= stamp(c) < when + timedelta(minutes=mins)]
        if not win or now < when + timedelta(minutes=mins + 5):
            moves.append(None)
            continue
        best = max(c[2] for c in win) - ref if category == "Buy" else ref - min(c[3] for c in win)
        moves.append(round(max(best, 0) / ref * 100, 3))
    with g["get_db"]() as conn:
        schema(conn)
        conn.execute("INSERT INTO adx_study (trade_id, adx, up, move30, move60) VALUES (?,?,?,?,?) "
                     "ON CONFLICT (trade_id) DO UPDATE SET move30 = excluded.move30, move60 = excluded.move60",
                     (trade_id, out["v"], 1 if out["up"] else 0, *moves))
        conn.commit()


def at_entry(g, token, symbol):
    """ADX from the candles completed by now, or None."""
    try:
        now = datetime.utcnow() + g["IST_OFFSET"]
        rows = day_candles(g, token, symbol, now.strftime("%Y-%m-%d"), pace=0)
        return adx([c for c in rows if stamp(c) + timedelta(minutes=5) <= now])
    except Exception as e:
        print(f"[adx] gate {symbol}: {type(e).__name__} {getattr(e, 'code', '')}", flush=True)
        return None


def first_readings(g, day):
    try:
        with g["get_db"]() as conn:
            schema(conn)
            return {r["symbol"]: r["adx"] for r in conn.execute(
                "SELECT symbol, adx FROM adx_daily WHERE date = ?", (day,)).fetchall()}
    except Exception:
        return {}


def register(app, g):
    from flask import jsonify, request

    def worker():
        try:
            token = g["get_setting"]("upstox_access_token")
            with g["get_db"]() as conn:
                schema(conn)
                trades = [dict(r) for r in conn.execute(
                    "SELECT t.id, t.symbol, t.direction, t.entry_time FROM paper_trades t LEFT JOIN adx_study s "
                    "ON s.trade_id = t.id WHERE t.direction IN ('Buy','Sell') AND (s.trade_id IS NULL OR s.move60 IS NULL) "
                    "ORDER BY t.id DESC").fetchall()]
            job["total"] = len(trades)
            for t in trades:
                if g["_catchup_has_open"]():
                    job["error"] = "stopped: a trade is open. Click again after it closes"
                    break
                try:
                    record(g, token, t["id"], t["symbol"], t["direction"],
                           datetime.fromisoformat(t["entry_time"]) + g["IST_OFFSET"], pace=1.0)
                except Exception as e:
                    job["failed"] += 1
                    job["error"] = f"{t['symbol']}: {type(e).__name__} {getattr(e, 'code', e)}"[:120]
                job["checked"] += 1
        except Exception as e:
            job["error"] = f"{type(e).__name__}: {e}"[:120]
        finally:
            job["state"] = "done"

    def start():
        if job["state"] != "running":
            job.update(state="running", total=0, checked=0, failed=0, error=None)
            threading.Thread(target=worker, daemon=True).start()
        return jsonify(job)

    def effect():
        with g["get_db"]() as conn:
            schema(conn)
            rows = [dict(r) for r in conn.execute(
                "SELECT t.direction, t.pnl, t.pnl_pct, s.adx, s.up, s.move30, s.move60 FROM adx_study s "
                "JOIN paper_trades t ON t.id = s.trade_id WHERE t.status = 'CLOSED' AND t.pnl IS NOT NULL").fetchall()]
        side = request.args.get("side")
        if side in ("Buy", "Sell"):
            rows = [r for r in rows if r["direction"] == side]
        agrees = lambda r: bool(r["up"]) == (r["direction"] == "Buy")
        def stats(name, rs):
            def avg(k):
                v = [r[k] for r in rs if r[k] is not None]
                return round(sum(v) / len(v), 2) if v else None
            return {"name": name, "trades": len(rs),
                    "win": round(100 * sum(r["pnl"] > 0 for r in rs) / len(rs), 1) if rs else None,
                    "avg": avg("pnl_pct"), "m30": avg("move30"), "m60": avg("move60")}
        out = []
        for band, test in (("ADX above 30", lambda v: v > 30), ("ADX 20 to 30", lambda v: 20 <= v <= 30),
                           ("ADX below 20", lambda v: v < 20)):
            rs = [r for r in rows if test(r["adx"])]
            out += [stats(band, rs), stats(band + " - arrow with the trade", [r for r in rs if agrees(r)]),
                    stats(band + " - arrow against", [r for r in rs if not agrees(r)])]
        for name, test in (("ADX 35 and above (entry gate)", lambda v: v >= 35), ("ADX under 35", lambda v: v < 35)):
            out.append(stats(name, [r for r in rows if test(r["adx"])]))
        return jsonify({"job": job, "rows": out})

    app.add_url_rule("/api/adx-effect", "adx_effect", effect)
    app.add_url_rule("/api/adx-effect/rebuild", "adx_rebuild", start, methods=["POST"])


def adx(candles):
    """candles: oldest first [time, open, high, low, close, ...]. Wilder's method. None if too few."""
    if len(candles) < 2 * PERIOD + 1:
        return None
    tr_s = plus_s = minus_s = 0.0
    value, dxs = None, []
    for i, (p, c) in enumerate(zip(candles, candles[1:])):
        up, down = c[2] - p[2], p[3] - c[3]
        tr = max(c[2] - c[3], abs(c[2] - p[4]), abs(c[3] - p[4]))
        plus = up if up > down and up > 0 else 0.0
        minus = down if down > up and down > 0 else 0.0
        if i < PERIOD:
            tr_s, plus_s, minus_s = tr_s + tr, plus_s + plus, minus_s + minus
            if i < PERIOD - 1:
                continue
        else:
            tr_s, plus_s, minus_s = (s - s / PERIOD + x for s, x in ((tr_s, tr), (plus_s, plus), (minus_s, minus)))
        pdi = 100 * plus_s / tr_s if tr_s else 0.0
        mdi = 100 * minus_s / tr_s if tr_s else 0.0
        dx = 100 * abs(pdi - mdi) / (pdi + mdi) if pdi + mdi else 0.0
        if value is None:
            dxs.append(dx)
            if len(dxs) == PERIOD:
                value = sum(dxs) / PERIOD
        else:
            value = (value * (PERIOD - 1) + dx) / PERIOD
    return None if value is None else {"v": round(value, 1), "up": pdi >= mdi}


def attach(items, g):
    """Puts the cached reading on each card and queues stale symbols."""
    global _busy
    token = g["get_setting"]("upstox_access_token")
    if not token:
        return
    now = time.time()
    today = (datetime.utcnow() + g["IST_OFFSET"]).strftime("%Y-%m-%d")
    with _lock:
        for a in items:
            sym = (a.get("symbol") or "").strip().upper()
            if not sym:
                continue
            hit = _cache.get(sym)
            if hit and hit["date"] == today:
                a["adx"] = hit["out"]
            if not hit or hit["date"] != today or now - hit["at"] >= TTL:
                _pending.add(sym)
        start = bool(_pending) and not _busy and not g["_catchup_has_open"]()
        if start:
            _busy = True
    if start:
        threading.Thread(target=_worker, args=(g, token, today), daemon=True).start()


def _worker(g, token, today):
    global _busy

    def get(path):
        return fetch(g, token, path)

    try:
        while not g["_catchup_has_open"]():
            with _lock:
                if not _pending:
                    return
                sym = _pending.pop()
            out = None
            try:
                key = urllib.parse.quote(g["get_instrument_key"](sym), safe="")
                if _history.get(sym, ("",))[0] != today:
                    day = datetime.strptime(today, "%Y-%m-%d")
                    frm, to = (day - timedelta(days=d) for d in (7, 1))
                    _history[sym] = (today, get(f"/v3/historical-candle/{key}/minutes/5/{to:%Y-%m-%d}/{frm:%Y-%m-%d}"))
                now = datetime.utcnow() + g["IST_OFFSET"]
                live = [c for c in get(f"/v3/historical-candle/intraday/{key}/minutes/5")
                        if datetime.fromisoformat(c[0]).replace(tzinfo=None) + timedelta(minutes=5) <= now]
                out = adx(sorted(_history[sym][1] + live, key=lambda c: c[0]))
            except Exception as e:
                print(f"[adx] {sym}: {type(e).__name__} {getattr(e, 'code', '')}", flush=True)
            _cache[sym] = {"date": today, "at": time.time(), "out": out}
            now = datetime.utcnow() + g["IST_OFFSET"]
            if out and now.weekday() < 5 and "09:20" <= now.strftime("%H:%M") <= "15:30":
                try:
                    with g["get_db"]() as conn:
                        schema(conn)
                        conn.execute("INSERT INTO adx_daily (date, symbol, adx) VALUES (?,?,?) "
                                     "ON CONFLICT (date, symbol) DO NOTHING", (today, sym, out["v"]))
                        conn.commit()
                except Exception as e:
                    print(f"[adx] log {sym}: {type(e).__name__}", flush=True)
    finally:
        with _lock:
            _busy = False
