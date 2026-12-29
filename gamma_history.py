"""Rebuilds the gamma setup score for PAST paper trades and compares results by score.
Upstox stores no historical greeks, so gamma is derived with Black-Scholes from the ATM option price, and the
OI walls come from each strike's 1-minute candles (expired-instruments API, needs Upstox Plus). The same
_gamma_chain_summary / _gamma_score as the live chip then produce the score. Read-only except entry_gamma*."""
import json, math, threading, time, urllib.parse, urllib.request
from datetime import datetime, timedelta
from flask import jsonify

API = "https://api.upstox.com"
RATE = 0.065          # risk-free rate used in Black-Scholes
job = {"state": "idle", "total": 0, "checked": 0, "filled": 0, "far": 0, "failed": 0, "error": None}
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


def register(app, g):
    def get(path):
        token = g["_mkt_token"](g["get_setting"]("upstox_access_token"))
        if path not in _cache:
            req = urllib.request.Request(API + path, headers={
                "Authorization": f"Bearer {token}", "Accept": "application/json", "User-Agent": g["BROWSER_USER_AGENT"]})
            time.sleep(0.15)
            with urllib.request.urlopen(req, timeout=20) as r:
                _cache[path] = json.loads(r.read().decode()).get("data") or []
        return _cache[path]

    def last_before(path, when):
        """Last 1-minute candle that had CLOSED by `when` (IST)."""
        rows = (get(path) or {}).get("candles") or []
        done = [c for c in rows if datetime.fromisoformat(c[0]).replace(tzinfo=None) + timedelta(minutes=1) <= when]
        return max(done, key=lambda c: c[0]) if done else None

    def score(symbol, category, when):
        """(score, dte) or (None, None) when the trade was more than GAMMA_MAX_DTE days from expiry."""
        key = g["get_instrument_key"](symbol)
        u = urllib.parse.quote(key, safe="")
        day = when.strftime("%Y-%m-%d")
        later = sorted(e for e in get(f"/v2/expired-instruments/expiries?instrument_key={u}") if e >= day)
        if not later:
            raise ValueError("expiry not yet in expired data")
        dte = (datetime.strptime(later[0], "%Y-%m-%d") - datetime.strptime(day, "%Y-%m-%d")).days
        if dte > g["GAMMA_MAX_DTE"]:
            return None, None
        spot = last_before(f"/v3/historical-candle/{u}/minutes/1/{day}/{day}", when)[4]
        chain: dict = {}
        for c in get(f"/v2/expired-instruments/option/contract?instrument_key={u}&expiry_date={later[0]}"):
            ek = urllib.parse.quote(c["instrument_key"], safe="")
            bar = last_before(f"/v2/expired-instruments/historical-candle/{ek}/1minute/{day}/{day}", when)
            if not bar:
                continue
            side = "call_options" if c["instrument_type"] == "CE" else "put_options"
            row = chain.setdefault(float(c["strike_price"]), {"strike_price": float(c["strike_price"]),
                                                              "underlying_spot_price": spot})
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
        out = g["_gamma_score"](g["_gamma_chain_summary"](list(chain.values())), dte, category)
        if not out:
            raise ValueError("score not computable")
        return out["score"], dte

    def worker():
        try:
            if not g["_option_chain_cache"]:
                g["_load_instrument_master"]()
            with g["get_db"]() as conn:
                trades = [dict(r) for r in conn.execute(
                    "SELECT id, symbol, direction, entry_time FROM paper_trades "
                    "WHERE entry_gamma IS NULL AND direction IN ('Buy','Sell') ORDER BY id DESC").fetchall()]
            job["total"] = len(trades)
            for tr in trades:
                try:
                    when = datetime.fromisoformat(tr["entry_time"]) + g["IST_OFFSET"]
                    sc, dte = score(tr["symbol"], tr["direction"], when)
                    if sc is None:
                        job["far"] += 1
                    else:
                        with g["get_db"]() as conn:
                            conn.execute("UPDATE paper_trades SET entry_gamma = ?, entry_gamma_dte = ?, "
                                         "entry_gamma_rebuilt = 1 WHERE id = ?", (sc, dte, tr["id"]))
                            conn.commit()
                        job["filled"] += 1
                except urllib.error.HTTPError as e:
                    job["failed"] += 1
                    job["error"] = f"Upstox HTTP {e.code} (expired data needs Upstox Plus)"
                    if e.code in (401, 403):
                        break
                except Exception as e:
                    job["failed"] += 1
                    job["error"] = f"{tr['symbol']}: {type(e).__name__}: {e}"[:160]
                job["checked"] += 1
        except Exception as e:
            job["error"] = f"{type(e).__name__}: {e}"[:160]
        finally:
            job["state"] = "done"
            _cache.clear()

    def start():
        if job["state"] != "running":
            job.update(state="running", total=0, checked=0, filled=0, far=0, failed=0, error=None)
            threading.Thread(target=worker, daemon=True).start()
        return jsonify(job)

    def effect():
        with g["get_db"]() as conn:
            rows = [dict(r) for r in conn.execute(
                "SELECT pnl, pnl_pct, entry_gamma, entry_gamma_dte, entry_gamma_rebuilt FROM paper_trades "
                "WHERE status = 'CLOSED' AND pnl IS NOT NULL").fetchall()]
        def stats(name, rs):
            n = len(rs)
            return {"name": name, "trades": n, "rebuilt": sum(1 for r in rs if r["entry_gamma_rebuilt"]),
                    "win": round(100 * sum(1 for r in rs if r["pnl"] > 0) / n, 1) if n else None,
                    "avg": round(sum(r["pnl_pct"] or 0 for r in rs) / n, 2) if n else None,
                    "pnl": round(sum(r["pnl"] for r in rs))}
        d0 = [r for r in rows if r["entry_gamma"] is not None and r["entry_gamma_dte"] == 0]
        return jsonify({"job": job, "rows": [
            stats("Expiry day: γ 75 and above", [r for r in d0 if r["entry_gamma"] >= 75]),
            stats("Expiry day: γ below 75", [r for r in d0 if r["entry_gamma"] < 75]),
            stats("1-2 days before expiry", [r for r in rows if r["entry_gamma"] is not None and r["entry_gamma_dte"] > 0]),
            stats("No γ (far from expiry or not rebuilt)", [r for r in rows if r["entry_gamma"] is None])]})

    app.add_url_rule("/api/gamma-effect", "gamma_effect", effect)
    app.add_url_rule("/api/gamma-effect/rebuild", "gamma_rebuild", start, methods=["POST"])
