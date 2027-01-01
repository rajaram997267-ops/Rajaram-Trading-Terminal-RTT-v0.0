"""Spot chart with draggable stop / target for an OPEN paper trade. Levels are on the STOCK; a background
thread closes the trade at the stop, and at Target 1 moves the stop to the stock's entry price (full quantity
runs on). PAPER ONLY: a trade with any live order is read-only here and is never closed by these levels."""
import json, math, re, threading, time, urllib.parse
from datetime import datetime, timedelta
from flask import jsonify, request
import adx
from gamma_history import bs_price, RATE


OWN = {"IB_STOP": 5, "LV_STOP": 15}    # trades with their own stock stop/target; value = stop candle minutes


def stop_since(log, stop):
    """IST time from which `stop` has been the stop, from the chart's change log; None if the chart never set it."""
    since = None
    for when, value, _target in reversed(log):
        if abs(value - stop) > 1e-6:
            break
        since = datetime.strptime(when, "%Y-%m-%d %H:%M:%S")
    return since


def judge_from(get_db, trade_id, entry_ist, stop):
    """A stop moved on the chart only judges candles that close AFTER the move, never older ones."""
    try:
        with get_db() as conn:
            row = conn.execute("SELECT log FROM paper_levels WHERE trade_id = ?", (trade_id,)).fetchone()
        since = stop_since(json.loads(row["log"] or "[]"), stop) if row else None
    except Exception:
        since = None
    return max(entry_ist, since) if since else entry_ist


def own_levels(t):
    if t.get("strategy") in OWN and t.get("lv_stop"):
        return {"stop": t["lv_stop"], "target": t.get("lv_target"), "tf": OWN[t["strategy"]]}
    return None


def is_paper_only(t):
    return (t.get("live_status") or "NONE") == "NONE" and not t.get("live_entry_order_id")


def decide(direction, spot, stop, target, entry_spot, target_hit):
    """'stop', 'target' or None."""
    s = 1 if direction == "Buy" else -1
    if stop is not None and s * (spot - stop) <= 0:
        return "stop"
    if target is not None and not target_hit and s * (spot - target) >= 0:
        return "target"
    return None


def implied_vol(price, spot, strike, t, call):
    lo, hi = 0.02, 5.0
    if not bs_price(spot, strike, t, lo, call) < price < bs_price(spot, strike, t, hi, call):
        return None
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bs_price(spot, strike, t, mid, call) < price else (lo, mid)
    return (lo + hi) / 2


def register(app, g):
    def now_ist():
        return datetime.utcnow() + g["IST_OFFSET"]

    def schema(conn):
        conn.execute("CREATE TABLE IF NOT EXISTS paper_levels (trade_id INTEGER PRIMARY KEY, stop DOUBLE PRECISION, "
                     "target DOUBLE PRECISION, entry_spot DOUBLE PRECISION, target_hit INTEGER, active INTEGER, log TEXT)")

    def load(trade_id):
        with g["get_db"]() as conn:
            schema(conn)
            t = conn.execute("SELECT * FROM paper_trades WHERE id = ?", (trade_id,)).fetchone()
            lv = conn.execute("SELECT * FROM paper_levels WHERE trade_id = ?", (trade_id,)).fetchone()
        return (dict(t) if t else None), (dict(lv) if lv else None)

    def price(key, token):
        p = g["get_ws_price"](key)
        return p if p is not None else g["get_ltp"](key, token)

    past: dict = {}      # older candles per (stock, timeframe, day): fetched once, not every refresh

    def chart_candles(token, key, tf, minute_rows):
        """[[date time, o, h, l, c]] for the chosen timeframe: earlier days plus today's forming candle."""
        u, today = urllib.parse.quote(key, safe=""), now_ist().strftime("%Y-%m-%d")
        unit, back = ("days/1", 120) if tf == "D" else (f"minutes/{tf}", {"1": 1, "3": 4, "5": 6, "15": 15}[tf])
        if (key, tf, today) not in past:
            day = now_ist()
            past[(key, tf, today)] = adx.fetch(g, token, f"/v3/historical-candle/{u}/{unit}/"
                                               f"{day - timedelta(days=1):%Y-%m-%d}/{day - timedelta(days=back):%Y-%m-%d}", pace=0)
        if tf == "D":
            live = [[minute_rows[0][0], minute_rows[0][1], max(c[2] for c in minute_rows),
                     min(c[3] for c in minute_rows), minute_rows[-1][4]]]
        elif tf == "1":
            live = minute_rows
        else:
            live = adx.fetch(g, token, f"/v3/historical-candle/intraday/{u}/{unit}", pace=0)
        seen = {c[0][:10] for c in live}
        rows = sorted([c for c in past[(key, tf, today)] if c[0][:10] not in seen] + live, key=lambda c: c[0])
        return [[f"{c[0][:10]} {c[0][11:16]}", c[1], c[2], c[3], c[4]] for c in rows[-160:]]

    def data(trade_id):
        t, lv = load(trade_id)
        if not t or t["status"] != "OPEN":
            return jsonify({"error": "This trade is no longer open.", "closed": True}), 404
        token = g["get_setting"]("upstox_access_token")
        try:
            key = g["get_instrument_key"](t["symbol"])
            rows = adx.fetch(g, token, f"/v3/historical-candle/intraday/{urllib.parse.quote(key, safe='')}/minutes/1", pace=0)
            rows = sorted(rows, key=lambda c: c[0])
            spot = price(key, token) or rows[-1][4]
            entry_ist = datetime.fromisoformat(t["entry_time"]) + g["IST_OFFSET"]
            entry_spot = (lv or {}).get("entry_spot")
            if not entry_spot:
                day = entry_ist.strftime("%Y-%m-%d")
                have = rows if day == now_ist().strftime("%Y-%m-%d") else adx.day_candles(g, token, t["symbol"], day, pace=0)
                before = [c for c in have if adx.stamp(c) <= entry_ist]
                entry_spot = before[-1][4] if before else None
            tf = request.args.get("tf") if request.args.get("tf") in ("1", "3", "5", "15", "D") else "5"
            shown = chart_candles(token, key, tf, rows) if rows else []
            opt_key = t.get("paper_instrument_key")
            option = (price(opt_key, token) if opt_key else None) or t.get("last_checked_price")
        except Exception as e:
            return jsonify({"error": f"Could not read prices: {type(e).__name__}"}), 502
        if not entry_spot or not rows:
            return jsonify({"error": "No stock candles for this trade yet."}), 502
        label = t.get("paper_option_label") or ""
        model = None
        m = re.search(r"\b(CE|PE)\b.*?(\d{4}-\d{2}-\d{2})", label)
        if m and t.get("paper_strike") and option:
            expiry = datetime.strptime(m.group(2), "%Y-%m-%d").replace(hour=15, minute=30)
            yrs = max((expiry - now_ist()).total_seconds(), 3600) / (365 * 86400)
            iv = implied_vol(option, spot, t["paper_strike"], yrs, m.group(1) == "CE")
            if iv:
                model = {"strike": t["paper_strike"], "t": yrs, "iv": iv, "call": m.group(1) == "CE", "rate": RATE}
        return jsonify({"symbol": t["symbol"], "label": label, "direction": t["direction"], "qty": t["quantity"],
                        "optEntry": t["entry_price"], "optNow": option, "spot": spot, "entrySpot": entry_spot,
                        "entryTime": entry_ist.strftime("%H:%M"), "model": model, "editable": is_paper_only(t),
                        "hardStop": t.get("strategy") == "RSI_MOMENTUM_STOP",
                        "own": own_levels(t),
                        "levels": own_levels(t) or (lv if lv and lv["active"] else None),
                        "tf": tf, "candles": shown})

    def save(trade_id):
        t, lv = load(trade_id)
        if not t or t["status"] != "OPEN":
            return jsonify({"error": "This trade is no longer open."}), 404
        if not is_paper_only(t):
            return jsonify({"error": "This trade has a live order, so chart levels are not allowed."}), 400
        body = request.get_json(silent=True) or {}
        try:
            stop, target, entry_spot, spot = (float(body[k]) for k in ("stop", "target", "entrySpot", "spot"))
            key = g["get_instrument_key"](t["symbol"])
            spot = price(key, g["get_setting"]("upstox_access_token")) or spot
        except Exception:
            return jsonify({"error": "Stop and target must be numbers."}), 400
        hit = 1 if lv and lv["target_hit"] else 0
        s = 1 if t["direction"] == "Buy" else -1
        if s * (spot - stop) <= 0 or (not hit and s * (target - spot) <= 0):
            return jsonify({"error": "That would trigger at once: keep the stop and target on opposite sides of the current price."}), 400
        log = json.loads((lv or {}).get("log") or "[]") + [[now_ist().strftime("%Y-%m-%d %H:%M:%S"), stop, target]]
        if own_levels(t):      # edit the trade's own stop/target: same rule, new prices
            with g["get_db"]() as conn:
                conn.execute("UPDATE paper_trades SET lv_stop = ?, lv_target = ? WHERE id = ? AND status = 'OPEN'",
                             (stop, target, trade_id))
                conn.execute("INSERT INTO paper_levels (trade_id, stop, target, entry_spot, target_hit, active, log) "
                             "VALUES (?,?,?,?,0,0,?) ON CONFLICT (trade_id) DO UPDATE SET stop = excluded.stop, "
                             "target = excluded.target, active = 0, log = excluded.log",
                             (trade_id, stop, target, entry_spot, json.dumps(log)))
                conn.commit()
            return jsonify({"ok": True})
        with g["get_db"]() as conn:
            conn.execute("INSERT INTO paper_levels (trade_id, stop, target, entry_spot, target_hit, active, log) "
                         "VALUES (?,?,?,?,?,1,?) ON CONFLICT (trade_id) DO UPDATE SET stop = excluded.stop, "
                         "target = excluded.target, active = 1, log = excluded.log",
                         (trade_id, stop, target, entry_spot, hit, json.dumps(log)))
            if body.get("replaceHardStop") and t.get("strategy") == "RSI_MOMENTUM_STOP":
                # this trade only: keep the RSI Momentum exit, drop its fixed -2% option stop
                conn.execute("UPDATE paper_trades SET strategy = 'RSI_MOMENTUM' WHERE id = ?", (trade_id,))
            conn.commit()
        return jsonify({"ok": True})

    def check_once():
        with g["get_db"]() as conn:
            schema(conn)
            rows = [dict(r) for r in conn.execute(
                "SELECT l.trade_id, l.stop, l.target, l.entry_spot, l.target_hit, t.symbol, t.direction, t.status, "
                "t.live_status, t.live_entry_order_id, t.strategy FROM paper_levels l JOIN paper_trades t ON t.id = l.trade_id "
                "WHERE l.active = 1").fetchall()]
        for r in rows:
            done = r["status"] != "OPEN" or not is_paper_only(r) or r["strategy"] in OWN
            what = None
            if not done:
                spot = price(g["get_instrument_key"](r["symbol"]), g["get_setting"]("upstox_access_token"))
                what = spot and decide(r["direction"], spot, r["stop"], r["target"], r["entry_spot"], r["target_hit"])
            if what == "stop":
                with app.app_context():
                    g["paper_trading_manual_exit"](r["trade_id"])
                with g["get_db"]() as conn:
                    conn.execute("UPDATE paper_trades SET exit_reason = ? WHERE id = ? AND status = 'CLOSED'",
                                 (f"Chart stop: stock {spot:g} reached {r['stop']:g} " +
                                  ("(moved to entry after Target 1)" if r["target_hit"] else "(your saved line)"),
                                  r["trade_id"]))
                    conn.commit()
                continue                      # stays active until the trade shows as closed
            if done or what == "target":
                with g["get_db"]() as conn:
                    if done:
                        conn.execute("UPDATE paper_levels SET active = 0 WHERE trade_id = ?", (r["trade_id"],))
                    else:
                        conn.execute("UPDATE paper_levels SET target_hit = 1, stop = entry_spot WHERE trade_id = ?",
                                     (r["trade_id"],))
                    conn.commit()

    def loop():
        while True:
            try:
                hm = now_ist()
                if hm.weekday() < 5 and "09:15" <= hm.strftime("%H:%M") < "15:30":
                    check_once()
            except Exception as e:
                print(f"[levels] {type(e).__name__}: {e}", flush=True)
            time.sleep(3)

    app.add_url_rule("/api/paper-levels/<int:trade_id>", "paper_levels_data", data)
    app.add_url_rule("/api/paper-levels/<int:trade_id>", "paper_levels_save", save, methods=["POST"])
    threading.Thread(target=loop, daemon=True).start()
    return check_once
