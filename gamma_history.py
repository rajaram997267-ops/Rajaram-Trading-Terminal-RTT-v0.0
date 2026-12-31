"""Rebuilds the gamma setup score for PAST paper trades and compares results by score.
Upstox stores no historical greeks, so gamma is derived with Black-Scholes from the ATM option price, and the
OI walls come from each strike's 1-minute candles (expired-instruments API, needs Upstox Plus). The same
_gamma_chain_summary / _gamma_score as the live chip then produce the score. Read-only except entry_gamma*."""
import json, math, threading, time, urllib.error, urllib.parse, urllib.request
from datetime import datetime, timedelta
from flask import jsonify, request

API = "https://api.upstox.com"
PACE = 1.0            # seconds between Upstox calls
RATE = 0.065          # risk-free rate used in Black-Scholes
job = {"state": "idle", "total": 0, "checked": 0, "filled": 0, "older": 0, "failed": 0, "error": None}
_cache: dict = {}


def bs_price(s, k, t, v, call):
    d1 = (math.log(s / k) + (RATE + v * v / 2) * t) / (v * math.sqrt(t))
    d2 = d1 - v * math.sqrt(t)
    n = lambda x: 0.5 * (1 + math.erf(x / math.sqrt(2)))
    disc = k * math.exp(-RATE * t)
    return s * n(d1) - disc * n(d2) if call else disc * n(-d2) - s * n(-d1)


def bs_gamma(price, s, k, t, call):
    lo, hi = 0.01, 5.0
    if not bs_price(s, k, t, lo, call) < price < bs_price(s, k, t, hi, call):
        return None
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bs_price(s, k, t, mid, call) < price else (lo, mid)
    v = (lo + hi) / 2
    d1 = (math.log(s / k) + (RATE + v * v / 2) * t) / (v * math.sqrt(t))
    return math.exp(-d1 * d1 / 2) / math.sqrt(2 * math.pi) / (s * v * math.sqrt(t))


class OlderSeries(Exception):
    """The trade belongs to a series whose contracts the app no longer holds."""


def previous_monthly(expiry: str):
    """Last Tuesday of the month before `expiry`; trades up to that day used an earlier series."""
    d = datetime.strptime(expiry, "%Y-%m-%d").date().replace(day=1) - timedelta(days=1)
    return d - timedelta(days=(d.weekday() - 1) % 7)


def register(app, g):
    def get(path):
        if path in _cache:
            return _cache[path]
        token = g["_mkt_token"](g["get_setting"]("upstox_access_token"))
        req = urllib.request.Request(API + path, headers={
            "Authorization": f"Bearer {token}", "Accept": "application/json", "User-Agent": g["BROWSER_USER_AGENT"]})
        for attempt in range(4):
            time.sleep(PACE)          # stays under Upstox's 2000 calls per 30 minutes, shared with the live app
            try:
                with urllib.request.urlopen(req, timeout=20) as r:
                    _cache[path] = json.loads(r.read().decode()).get("data") or []
                return _cache[path]
            except urllib.error.HTTPError as e:
                if e.code != 429 or attempt == 3:
                    raise
                time.sleep(90)

    def market_open():
        now = datetime.utcnow() + g["IST_OFFSET"]
        return now.weekday() < 5 and "09:00" <= now.strftime("%H:%M") < "15:40"

    def last_before(path, when):
        """Last 1-minute candle that had CLOSED by `when` (IST)."""
        rows = (get(path) or {}).get("candles") or []
        done = [c for c in rows if datetime.fromisoformat(c[0]).replace(tzinfo=None) + timedelta(minutes=1) <= when]
        return max(done, key=lambda c: c[0]) if done else None

    def candle_path(u, day):
        today = (datetime.utcnow() + g["IST_OFFSET"]).strftime("%Y-%m-%d")
        return (f"/v3/historical-candle/intraday/{u}/minutes/1" if day == today
                else f"/v3/historical-candle/{u}/minutes/1/{day}/{day}")

    def stock_moves(u, category, when, spot):
        """Best move of the STOCK in the trade's direction, 30 and 60 minutes after entry."""
        rows = (get(candle_path(u, when.strftime("%Y-%m-%d"))) or {}).get("candles") or []
        out = []
        for mins in (30, 60):
            win = [c for c in rows
                   if when <= datetime.fromisoformat(c[0]).replace(tzinfo=None) < when + timedelta(minutes=mins)]
            best = (max(c[2] for c in win) - spot if category == "Buy" else spot - min(c[3] for c in win)) if win else None
            out.append(None if best is None else round(max(best, 0) / spot * 100, 3))
        return out

    def fill_moves():
        """Trades that saved their score live at entry still need the stock move."""
        with g["get_db"]() as conn:
            rows = [dict(r) for r in conn.execute(
                "SELECT t.id, t.symbol, t.direction, t.entry_time FROM gamma_study s JOIN paper_trades t "
                "ON t.id = s.trade_id WHERE s.move60 IS NULL").fetchall()]
        for tr in rows:
            try:
                when = datetime.fromisoformat(tr["entry_time"]) + g["IST_OFFSET"]
                u = urllib.parse.quote(g["get_instrument_key"](tr["symbol"]), safe="")
                spot = last_before(candle_path(u, when.strftime("%Y-%m-%d")), when)[4]
                m30, m60 = stock_moves(u, tr["direction"], when, spot)
                with g["get_db"]() as conn:
                    conn.execute("UPDATE gamma_study SET move30 = ?, move60 = ? WHERE trade_id = ?", (m30, m60, tr["id"]))
                    conn.commit()
            except Exception as e:
                job["error"] = f"{tr['symbol']} move: {type(e).__name__}"

    def score(symbol, category, when):
        """(score WITHOUT the day multiplier, score as the app shows it or None, days to expiry, move30, move60)."""
        key = g["get_instrument_key"](symbol)
        u = urllib.parse.quote(key, safe="")
        day = when.strftime("%Y-%m-%d")
        # contracts the app still holds (no Upstox Plus needed); only their own monthly series can be rebuilt
        contracts = held.get(symbol.strip().upper()) or []
        later = sorted({c["expiry"] for c in contracts if c["expiry"] >= day})
        if not later or when.date() <= previous_monthly(later[0]):
            raise OlderSeries()
        dte = (datetime.strptime(later[0], "%Y-%m-%d") - datetime.strptime(day, "%Y-%m-%d")).days
        stock = candle_path(u, day)
        spot = last_before(stock, when)[4]
        moves = stock_moves(u, category, when, spot)
        chain: dict = {}
        for c in contracts:
            if c["expiry"] != later[0] or abs(c["strike"] / spot - 1) > 0.15:
                continue                   # far strikes are skipped to save calls
            bar = last_before(candle_path(urllib.parse.quote(c["instrument_key"], safe=""), day), when)
            if not bar:
                continue
            side = "call_options" if c["opt_type"].upper() in ("CE", "CALL") else "put_options"
            row = chain.setdefault(c["strike"], {"strike_price": c["strike"], "underlying_spot_price": spot})
            row[side] = {"market_data": {"oi": bar[6]}, "option_greeks": {}, "close": bar[4]}
        if not chain:
            raise ValueError("no option candles")
        k = min(chain, key=lambda x: abs(x - spot))
        expiry_close = datetime.strptime(later[0], "%Y-%m-%d").replace(hour=15, minute=30)
        t = max((expiry_close - when).total_seconds(), 60) / (365 * 86400)
        for side, call in (("call_options", True), ("put_options", False)):
            leg = chain[k].get(side)
            if leg:
                leg["option_greeks"]["gamma"] = bs_gamma(leg["close"], spot, k, t, call)
        summary = g["_gamma_chain_summary"](list(chain.values()))
        raw = g["_gamma_score"](summary, 0, category)          # day 0 multiplier is 1.0 = the unreduced score
        if not raw:
            raise ValueError("score not computable")
        shown = g["_gamma_score"](summary, dte, category)
        return raw["score"], shown["score"] if shown else None, dte, moves[0], moves[1]

    held: dict = {}

    def table():
        with g["get_db"]() as conn:
            g["_gamma_schema"](conn)
            conn.commit()

    def worker():
        try:
            table()
            if not g["_option_chain_cache"]:
                g["_load_instrument_master"]()
            held.clear()
            held.update(g["_option_chain_cache"])      # snapshot: the daily reload drops expired contracts
            fill_moves()
            with g["get_db"]() as conn:
                trades = [dict(r) for r in conn.execute(
                    "SELECT id, symbol, direction, entry_time FROM paper_trades WHERE direction IN ('Buy','Sell') "
                    "AND id NOT IN (SELECT trade_id FROM gamma_study) ORDER BY id DESC").fetchall()]
            job["total"] = len(trades)
            for tr in trades:
                while market_open():
                    job["error"] = "paused during market hours, continues after 15:40"
                    time.sleep(300)
                try:
                    when = datetime.fromisoformat(tr["entry_time"]) + g["IST_OFFSET"]
                    raw, shown, dte, m30, m60 = score(tr["symbol"], tr["direction"], when)
                    with g["get_db"]() as conn:
                        conn.execute("INSERT INTO gamma_study (trade_id, raw, dte, move30, move60) VALUES (?,?,?,?,?) "
                                     "ON CONFLICT (trade_id) DO NOTHING", (tr["id"], raw, dte, m30, m60))
                        if shown is not None and dte <= g["GAMMA_MAX_DTE"]:
                            conn.execute("UPDATE paper_trades SET entry_gamma = ?, entry_gamma_dte = ?, "
                                         "entry_gamma_rebuilt = 1 WHERE id = ? AND entry_gamma IS NULL",
                                         (shown, dte, tr["id"]))
                        conn.commit()
                    job["filled"] += 1
                    job["error"] = None
                except OlderSeries:
                    job["older"] += 1
                except urllib.error.HTTPError as e:
                    job["failed"] += 1
                    job["error"] = f"Upstox HTTP {e.code}"
                    if e.code in (401, 403):
                        break
                except Exception as e:
                    job["failed"] += 1
                    job["error"] = f"{tr['symbol']}: {type(e).__name__}: {e}"[:160]
                job["checked"] += 1
                for p in [p for p in _cache if "candle" in p]:      # keep memory small on the server
                    del _cache[p]
        except Exception as e:
            job["error"] = f"{type(e).__name__}: {e}"[:160]
        finally:
            job["state"] = "done"
            _cache.clear()

    def start():
        if job["state"] != "running":
            job.update(state="running", total=0, checked=0, filled=0, older=0, failed=0, error=None)
            threading.Thread(target=worker, daemon=True).start()
        return jsonify(job)

    def effect():
        table()
        with g["get_db"]() as conn:
            rows = [dict(r) for r in conn.execute(
                "SELECT t.direction, t.pnl, t.pnl_pct, t.entry_time, s.raw, s.dte, s.move30, s.move60, s.gex, s.flip_dist FROM gamma_study s "
                "JOIN paper_trades t ON t.id = s.trade_id WHERE t.status = 'CLOSED' AND t.pnl IS NOT NULL "
                "ORDER BY t.entry_time").fetchall()]
        side = request.args.get("side")
        if side in ("Buy", "Sell"):
            rows = [r for r in rows if r["direction"] == side]
        split = rows[len(rows) // 2]["entry_time"][:10] if rows else ""
        def avg(rs, k):
            v = [r[k] for r in rs if r[k] is not None]
            return round(sum(v) / len(v), 2) if v else None
        out = []
        for group, inday in (("All days", lambda d: True), ("Expiry day", lambda d: d == 0),
                             ("1-2 days before", lambda d: 1 <= d <= 2), ("3+ days before", lambda d: d > 2)):
            for band, lo, hi in (("below 30", 0, 30), ("30-44", 30, 45), ("45-59", 45, 60), ("60-74", 60, 75), ("75+", 75, 101)):
                rs = [r for r in rows if inday(r["dte"]) and lo <= r["raw"] < hi]
                out.append({"group": group, "band": band, "trades": len(rs),
                            "win": round(100 * sum(r["pnl"] > 0 for r in rs) / len(rs), 1) if rs else None,
                            "avg": avg(rs, "pnl_pct"), "m30": avg(rs, "move30"), "m60": avg(rs, "move60"),
                            "older": avg([r for r in rs if r["entry_time"][:10] < split], "pnl_pct"),
                            "newer": avg([r for r in rs if r["entry_time"][:10] >= split], "pnl_pct")})
        gex_rows = []
        for name, test in (("Negative net GEX", lambda r: r["gex"] is not None and r["gex"] < 0),
                           ("Positive net GEX", lambda r: r["gex"] is not None and r["gex"] > 0),
                           ("Within 1% of flip", lambda r: r["flip_dist"] is not None and r["flip_dist"] <= 1),
                           ("More than 1% from flip", lambda r: r["flip_dist"] is not None and r["flip_dist"] > 1),
                           ("All trades with a GEX reading", lambda r: r["gex"] is not None)):
            rs = [r for r in rows if test(r)]
            gex_rows.append({"name": name, "trades": len(rs),
                             "win": round(100 * sum(r["pnl"] > 0 for r in rs) / len(rs), 1) if rs else None,
                             "avg": avg(rs, "pnl_pct"), "m30": avg(rs, "move30"), "m60": avg(rs, "move60")})
        return jsonify({"job": job, "rows": out, "split": split, "gex_rows": gex_rows})

    def csv_file():
        table()
        with g["get_db"]() as conn:
            rows = conn.execute(
                "SELECT t.id, t.symbol, t.direction, t.entry_time, s.raw AS gamma, s.dte, s.move30, s.move60, s.gex, s.flip, "
                "t.pnl, t.pnl_pct, t.status FROM gamma_study s JOIN paper_trades t ON t.id = s.trade_id "
                "ORDER BY t.entry_time").fetchall()
        cols = ["id", "symbol", "direction", "entry_time", "gamma", "dte", "move30", "move60", "gex", "flip", "pnl", "pnl_pct", "status"]
        text = ",".join(cols) + "\n" + "".join(
            ",".join("" if r[c] is None else str(r[c]) for c in cols) + "\n" for r in rows)
        return text, 200, {"Content-Type": "text/csv",
                           "Content-Disposition": "attachment; filename=RTT-gamma-trades.csv"}

    app.add_url_rule("/api/gamma-effect/csv", "gamma_csv", csv_file)
    app.add_url_rule("/api/gamma-effect", "gamma_effect", effect)
    app.add_url_rule("/api/gamma-effect/rebuild", "gamma_rebuild", start, methods=["POST"])
