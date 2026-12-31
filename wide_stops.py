"""Replay only: RSI Momentum with a -2/-4/-6% option stop or a stock-candle stop, on past trades.
Uses the per-minute option prices already saved in volume_alert_log (same matching as Exit Lab), so expired
contracts are not needed. Writes only its own table exit_wide; never touches a trade or a live exit."""
import json, threading
from datetime import datetime, timedelta
from flask import jsonify, request
import adx

RULES = (("actual", "What actually ran"), ("mom", "RSI Momentum, no stop"), ("s2", "RSI Momentum + -2% stop"),
         ("s4", "RSI Momentum + -4% stop"), ("s6", "RSI Momentum + -6% stop"),
         ("candle", "RSI Momentum + stock candle stop"))
job = {"state": "idle", "total": 0, "checked": 0, "done_ok": 0, "skipped": 0, "note": None}


def simulate(path, p0, mom_min, candle_min):
    """path[i] = option price i+1 minutes after the alert. {rule: exit % on the option}."""
    end = min(mom_min or len(path), len(path))
    pct = lambda m: round((path[m - 1] / p0 - 1) * 100, 2)
    out = {"mom": pct(end)}
    for p in (2, 4, 6):
        hit = next((i + 1 for i in range(end) if path[i] <= p0 * (1 - p / 100)), None)
        out[f"s{p}"] = pct(hit or end)
    out["candle"] = pct(min(candle_min, end)) if candle_min else pct(end)
    return out


def candle_stop_minute(rows, alert_ist, direction):
    """Minutes after the alert when a 5-min stock candle first CLOSES beyond the last candle completed at the
    alert (below its low for Buy, above its high for Sell). rows = [time, o, h, l, c, ...]. None = never."""
    five = timedelta(minutes=5)
    today = [c for c in rows if adx.stamp(c).date() == alert_ist.date()]
    before = [c for c in today if adx.stamp(c) + five <= alert_ist]
    if not before:
        raise ValueError("no completed candle before the alert")
    level = before[-1][3] if direction == "Buy" else before[-1][2]
    for c in today:
        end = adx.stamp(c) + five
        if end > alert_ist and ((c[4] < level) if direction == "Buy" else (c[4] > level)):
            return max(1, int((end - alert_ist).total_seconds() // 60))
    return None


def register(app, g):
    def schema(conn):
        conn.execute("CREATE TABLE IF NOT EXISTS exit_wide (trade_id INTEGER PRIMARY KEY, results TEXT)")

    def worker():
        try:
            token = g["get_setting"]("upstox_access_token")
            with g["get_db"]() as conn:
                schema(conn)
                trades = [dict(r) for r in conn.execute(
                    "SELECT * FROM paper_trades WHERE status = 'CLOSED' AND direction IN ('Buy','Sell') "
                    "AND id NOT IN (SELECT trade_id FROM exit_wide) ORDER BY id DESC").fetchall()]
            job["total"] = len(trades)
            for t in trades:
                if g["_catchup_has_open"]():
                    job["note"] = "stopped: a trade is open. Click again after it closes"
                    break
                job["checked"] += 1
                try:
                    et = datetime.fromisoformat(t["entry_time"])
                    with g["get_db"]() as conn:
                        row = conn.execute(
                            "SELECT * FROM volume_alert_log WHERE UPPER(symbol) = ? AND category = ? AND alert_time >= ? "
                            "AND alert_time <= ? ORDER BY alert_time DESC LIMIT 1",
                            ((t["symbol"] or "").upper(), t["direction"], (et - timedelta(minutes=4)).isoformat(),
                             (et + timedelta(minutes=2)).isoformat())).fetchone()
                    row = dict(row) if row else {}
                    if not row.get("opt_path") or not row.get("p0") or t.get("pnl_pct") is None:
                        job["skipped"] += 1
                        continue
                    path = json.loads(row["opt_path"])
                    alert_ist = datetime.fromisoformat(row["alert_time"]) + g["IST_OFFSET"]
                    rows = adx.day_candles(g, token, t["symbol"], alert_ist.strftime("%Y-%m-%d"), pace=1.0)
                    res = simulate(path, row["p0"], row.get("rsi_mom_min"),
                                   candle_stop_minute(rows, alert_ist, t["direction"]))
                    res["actual"] = t["pnl_pct"]
                    with g["get_db"]() as conn:
                        conn.execute("INSERT INTO exit_wide (trade_id, results) VALUES (?,?) "
                                     "ON CONFLICT (trade_id) DO NOTHING", (t["id"], json.dumps(res)))
                        conn.commit()
                    job["done_ok"] += 1
                except Exception as e:
                    job["skipped"] += 1
                    job["note"] = f"{t['symbol']}: {type(e).__name__} {e}"[:120]
        except Exception as e:
            job["note"] = f"{type(e).__name__}: {e}"[:120]
        finally:
            job["state"] = "done"

    def start():
        if job["state"] != "running":
            job.update(state="running", total=0, checked=0, done_ok=0, skipped=0, note=None)
            threading.Thread(target=worker, daemon=True).start()
        return jsonify(job)

    def data():
        with g["get_db"]() as conn:
            schema(conn)
            rows = [dict(r) for r in conn.execute(
                "SELECT t.direction, t.entry_time, w.results FROM exit_wide w JOIN paper_trades t ON t.id = w.trade_id").fetchall()]
        side, frm, to = (request.args.get(k) for k in ("side", "from", "to"))
        picked = []
        for r in rows:
            day = (datetime.fromisoformat(r["entry_time"]) + g["IST_OFFSET"]).strftime("%Y-%m-%d")
            if (side in ("Buy", "Sell") and r["direction"] != side) or (frm and day < frm) or (to and day > to):
                continue
            picked.append(json.loads(r["results"]))
        out = []
        for key, name in RULES:
            v = sorted(x[key] for x in picked)
            n = len(v)
            loss = -sum(x for x in v if x < 0)
            out.append({"name": name, "trades": n,
                        "win": round(100 * sum(x > 0 for x in v) / n, 1) if n else None,
                        "avg": round(sum(v) / n, 2) if n else None,
                        "median": round((v[(n - 1) // 2] + v[n // 2]) / 2, 2) if n else None,
                        "worst": v[0] if n else None, "total": round(sum(v), 2) if n else None,
                        "pf": round(sum(x for x in v if x > 0) / loss, 2) if loss else None})
        return jsonify({"job": job, "rows": out})

    app.add_url_rule("/api/exit-wide", "exit_wide", data)
    app.add_url_rule("/api/exit-wide/run", "exit_wide_run", start, methods=["POST"])
