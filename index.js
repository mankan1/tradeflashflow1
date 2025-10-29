import "./instrument-http.js";
import { httpMetrics } from "./instrument-http.js";
import http from "http";
import express from "express";
import cors from "cors";
import compression from "compression";
import morgan from "morgan";
import WebSocket, { WebSocketServer } from "ws";
import { randomUUID, createHash } from "crypto";

/* ================= CONFIG ================= */
const rawMock = (process.env.MOCK ?? "").toString().trim();
export const MOCK = rawMock === "1";
const PORT = process.env.PORT || 8080;

const TRADIER_TOKEN  = process.env.TRADIER_TOKEN; // set me
const AUTOOPT_DTE_DAYS   = Number(process.env.AUTOOPT_DTE_DAYS   || 30); // expirations within ≤ N calendar days
const AUTOOPT_STRIKES_SPAN = Number(process.env.AUTOOPT_STRIKES_SPAN || 30); // #strikes above/below ATM to include
const TRADIER_JSON = { Accept: "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` };

const TRADIER_REST   = process.env.TRADIER_BASE || "https://api.tradier.com";
const TRADIER_BASE   = process.env.TRADIER_BASE || "https://api.tradier.com";
const ALPACA_KEY     = process.env.ALPACA_KEY;    // set me
const ALPACA_SECRET  = process.env.ALPACA_SECRET; // set me

// chain auto-expand
const MAX_STRIKES_AROUND_ATM = 40;   // total (±20)
const MAX_EXPIRY_DAYS        = 30;

// sweep / block thresholds (tune these)
const SWEEP_WINDOW_MS        = 600;  // burst window per contract
const SWEEP_MIN_QTY          = 300;  // total prints qty in window
const SWEEP_MIN_NOTIONAL     = 75000;

const BLOCK_MIN_QTY          = 250;  // single print qty
const BLOCK_MIN_NOTIONAL     = 100000;

// fallback timesales polling
const FALLBACK_IDLE_MS       = 3500; // if no WS prints for a contract this long, poll REST
const FALLBACK_POLL_EVERY_MS = 1500;

/* ================= APP / WS ================= */
const app = express();
app.set("etag", false);
app.use((req, res, next) => {
  res.setHeader("Cache-Control", "no-store");
  next();
});
app.use(cors());
app.use(express.json({ limit: "2mb" }));
app.use(compression());
app.use(morgan("tiny"));

const server = http.createServer(app);
// const wss = new WebSocketServer({ server });

const wss = new WebSocketServer({ noServer: true });

server.on("upgrade", (req, socket, head) => {
  if (req.url === "/ws") {
    wss.handleUpgrade(req, socket, head, (ws) => {
      wss.emit("connection", ws, req);
    });
  } else {
    socket.destroy();
  }
});

// // existing:
// wss.on("connection", (sock) => {
//   sock.on("message", (buf) => {
//     try {
//       const m = JSON.parse(String(buf));
//       if (Array.isArray(m.subscribe)) {
//         for (const t of m.subscribe) {
//           (buffers[t] ?? []).slice(0, 50).forEach(it => sock.send(JSON.stringify(it)));
//         }
//       }
//     } catch {}
//   });
// });

/* ================= BUFFERS ================= */
const MAX_BUFFER = 400;
const buffers = {
  options_ts: [],
  equity_ts: [],
  sweeps:    [],
  blocks:    [],
  chains:    [],
};
const seenIds = Object.fromEntries(Object.keys(buffers).map(t => [t, new Set()]));

/* ================= STATE ================= */
const eqQuote = new Map(); // symbol -> { bid, ask, ts }
const optState = new Map(); // UL|YYYY-MM-DD|strike|right -> { oi_before, vol_today_before, last_reset }
const dayKey = () => new Date().toISOString().slice(0,10);

const alpacaSubs = new Set();               // equities
const tradierOptWatch = { set: new Set() }; // options watch set (JSON strings)
// ---- at top-level ----
const tradierWSState = {
  sock: null,
  sessionId: null,
  subscribed: new Set(),    // OCCs + equities that we've told Tradier about
  pending: new Set(),       // new symbols to add on next subscribe
};
// for fallback poller and sweeps
const optLastPrintTs = new Map(); // occ -> last ts seen
const sweepBuckets   = new Map(); // occ -> { side, startTs, totalQty, notional, prints: [...] }

/* ================= HELPERS ================= */
function getOptState(key) {
  const today = dayKey();
  const s = optState.get(key) ?? { oi_before: 0, vol_today_before: 0, last_reset: today };
  if (s.last_reset !== today) { s.vol_today_before = 0; s.last_reset = today; }
  return s;
}
const setOptOI  = (k, oi) => { const s = getOptState(k); s.oi_before = Number(oi)||0; optState.set(k, s); };
const setOptVol = (k, v)  => { const s = getOptState(k); s.vol_today_before = Math.max(0, Number(v)||0); optState.set(k, s); };
const bumpOptVol = (k, qty) => { const s = getOptState(k); s.vol_today_before += Number(qty)||0; optState.set(k, s); };

// async function getMarketClock() {
//   try {
//     const r = await fetch(`${TRADIER_BASE}/v1/markets/clock`, { headers: TRADIER_JSON });
//     if (!r.ok) return { state: "unknown" };
//     const j = await r.json();
//     // j.example: { clock: { state: "open"|"closed"|"post"|"pre", ... } }
//     return j?.clock ?? { state: "unknown" };
//   } catch {
//     return { state: "unknown" };
//   }
// }

function isoNoMillis(d) {
  // "YYYY-MM-DDTHH:MM:SS" (no Z, no ms)
  const pad = (n) => String(n).padStart(2, "0");
  return `${d.getUTCFullYear()}-${pad(d.getUTCMonth()+1)}-${pad(d.getUTCDate())}`
       + `T${pad(d.getUTCHours())}:${pad(d.getUTCMinutes())}:${pad(d.getUTCSeconds())}`;
}

// last->start calculation with guard rails
function startFrom(lastMs) {
  const base = Number.isFinite(lastMs) ? new Date(lastMs) : new Date(Date.now() - 5 * 60 * 1000);
  return isoNoMillis(new Date(base.getTime() - 1 * 1000)); // back off 1s to avoid gaps
}

function classifyOptionAction(side, qty, oi_before, vol_today_before) {
  if (qty > (oi_before + vol_today_before)) return side === "BUY" ? "BTO" : "STO";
  if (qty <= oi_before)                   return side === "BUY" ? "BTC" : "STC";
  return "UNK";
}
function classifyEquitySide(price, bid, ask) {
  if (Number.isFinite(ask) && price >= ask) return "BUY";
  if (Number.isFinite(bid) && price <= bid) return "SELL";
  return "MID";
}

function stableId(msg) {
  const key = JSON.stringify({
    type: msg.type, provider: msg.provider,
    symbol: msg.symbol ?? msg.underlying,
    occ: msg.occ, side: msg.side,
    price: msg.price, size: msg.size,
    ts: msg.ts ?? msg.time ?? msg.at
  });
  return createHash("sha1").update(key).digest("hex");
}
// function normalizeForFanout(msg) {
//   const now = Date.now();
//   const withTs = { ts: typeof msg.ts === "number" ? msg.ts : now, ...msg };
//   const id = msg.id ?? stableId(withTs) ?? randomUUID();
//   return { id, ...withTs };
// }
const seqByType = Object.fromEntries(Object.keys(buffers).map(t => [t, 0]));

function normalizeForFanout(msg) {
  const now = Date.now();
  const withTs = { ts: typeof msg.ts === "number" ? msg.ts : now, ...msg };
  const base = stableId(withTs);
  const seq = (seqByType[withTs.type] = (seqByType[withTs.type] + 1) % 1e9);
  const id = `${base}-${seq}`; // guaranteed unique over time for that type
  return { id, ...withTs };
}

function broadcast(obj) {
  const s = JSON.stringify(obj);
  for (const c of wss.clients) if (c.readyState === 1) c.send(s);
}
function pushAndFanout(msg) {
  const m = normalizeForFanout(msg);
  const arr = buffers[m.type];
  if (!arr) return;

  const seen = seenIds[m.type] || (seenIds[m.type] = new Set());
  if (seen.has(m.id)) return;

  arr.unshift(m);
  seen.add(m.id);
  while (arr.length > MAX_BUFFER) {
    const dropped = arr.pop();
    if (dropped?.id) seen.delete(dropped.id);
  }
  broadcast(m);
}

function normOptionsPrint(provider, { underlying, option, price, size, side, venue, oi, volToday }) {
  const now = Date.now();
  const key = `${underlying}|${option.expiration}|${option.strike}|${option.right}`;
  if (Number.isFinite(oi)) setOptOI(key, Number(oi));
  if (Number.isFinite(volToday)) setOptVol(key, Number(volToday));
  const s = getOptState(key);
  const action = classifyOptionAction(side, size, s.oi_before, s.vol_today_before);
  bumpOptVol(key, size);
  return {
    id: `${now}-${Math.random().toString(36).slice(2,8)}`,
    ts: now,
    type: "options_ts",
    provider,
    symbol: underlying,
    occ: toOcc(underlying, option.expiration, option.right, option.strike),
    option,
    side,        // BUY | SELL
    qty: size,
    price,
    action,      // BTO | STO | BTC | STC | UNK
    oi_before: s.oi_before,
    vol_before: s.vol_today_before,
    venue: venue ?? null
  };
}
function normEquityPrint(provider, { symbol, price, size }) {
  const now = Date.now();
  const q = eqQuote.get(symbol);
  const side = q ? classifyEquitySide(price, q.bid, q.ask) : "MID";
  return {
    id: `${now}-${Math.random().toString(36).slice(2,8)}`,
    ts: now,
    type: "equity_ts",
    provider,
    symbol,
    side, qty: size, price,
    action: "UNK",
    venue: null
  };
}
// function toOcc(ul, expISO, right, strike) {
//   const yymmdd = expISO.replaceAll("-", "").slice(2);
//   const cp = String(right).toUpperCase().startsWith("C") ? "C" : "P";
//   const k = String(Math.round(Number(strike) * 1000)).padStart(8, "0");
//   return `${ul.toUpperCase()}${yymmdd}${cp}${k}`;
// }

function toOcc(ul, expISO, right, strike) {
  const exp = expISO.replaceAll("-", "").slice(2);
  const rt = String(right).toUpperCase().startsWith("C") ? "C" : "P";
  const k = String(Math.round(Number(strike) * 1000)).padStart(8, "0");
  return `${ul.toUpperCase()}${exp}${rt}${k}`;
}

async function tradierJSON(url, token, params = {}) {
  const r = await fetch(url, {
    method: params.method || "GET",
    headers: { "Accept": "application/json", Authorization: `Bearer ${token}` },
    body: params.body ? JSON.stringify(params.body) : undefined
  });
  if (!r.ok) throw new Error(`${url} -> ${r.status}`);
  return r.json();
}

function daysBetweenUTC(aISO, bISO) {
  const a = Date.parse(aISO), b = Date.parse(bISO);
  const ms = Math.abs(a - b);
  return Math.floor(ms / 86400000);
}

/** Pick expirations with DTE ≤ N days (today inclusive). */
function pickExpirationsWithin(expirations, maxDays) {
  const today = new Date().toISOString().slice(0, 10);
  return expirations
    .map(e => String(e))
    .filter(e => /^\d{4}-\d{2}-\d{2}$/.test(e))
    .filter(e => daysBetweenUTC(e + "T00:00:00Z", today + "T00:00:00Z") <= maxDays);
}

/** Get last price of an underlying from Tradier quotes. */
async function getUnderlyingLast(ul, token) {
  const j = await tradierJSON(`${TRADIER_BASE}/v1/markets/quotes?symbols=${encodeURIComponent(ul)}`, token);
  const q = Array.isArray(j?.quotes?.quote) ? j.quotes.quote[0] : j?.quotes?.quote;
  const last = Number(q?.last ?? q?.close ?? q?.bid ?? q?.ask ?? NaN);
  if (!Number.isFinite(last)) throw new Error(`No last for ${ul}`);
  return last;
}

/** Seed options for one UL: all expirations within ≤N days, ±span strikes around ATM (both C & P). */
async function seedOptionsForUnderlying(ul, dteDays, span, token) {
  // 1) expirations list
  const expJ = await tradierJSON(
    `${TRADIER_BASE}/v1/markets/options/expirations?symbol=${encodeURIComponent(ul)}&includeAllRoots=false&strikes=false`,
    token
  );
  const exps = Array.isArray(expJ?.expirations?.date) ? expJ.expirations.date : [];
  const picked = pickExpirationsWithin(exps, dteDays);
  if (!picked.length) return [];

  // 2) get last to find ATM
  const last = await getUnderlyingLast(ul, token);

  const added = [];
  for (const exp of picked) {
    const chainJ = await tradierJSON(
      `${TRADIER_BASE}/v1/markets/options/chains?symbol=${encodeURIComponent(ul)}&expiration=${exp}`,
      token
    );
    const chain = chainJ?.options?.option || [];
    if (!chain.length) continue;

    // strikes available
    const strikes = Array.from(
      new Set(chain.map(o => Number(o.strike)).filter(Number.isFinite))
    ).sort((a, b) => a - b);
    if (!strikes.length) continue;

    // find ATM strike index (closest to last)
    let atmIdx = 0, bestDiff = Infinity;
    for (let i = 0; i < strikes.length; i++) {
      const d = Math.abs(strikes[i] - last);
      if (d < bestDiff) { bestDiff = d; atmIdx = i; }
    }

    const lo = Math.max(0, atmIdx - span);
    const hi = Math.min(strikes.length - 1, atmIdx + span);
    for (let i = lo; i <= hi; i++) {
      const k = strikes[i];
      for (const rt of ["CALL", "PUT"]) {
        // record into our watch set (server-side)
        const entry = JSON.stringify({
          underlying: ul.toUpperCase(),
          expiration: exp,
          strike: Number(k),
          right: rt
        });
        tradierOptWatch.set.add(entry);

        // mirror OI/Vol seeds (optional: can leave to periodic chains refresh)
        const match = chain.find(o => Number(o.strike) === Number(k) && String(o.option_type).toUpperCase().startsWith(rt[0]));
        if (match) {
          const key = `${ul.toUpperCase()}|${exp}|${Number(k)}|${rt[0]}`;
          if (Number.isFinite(match.open_interest)) setOptOI(key, Number(match.open_interest));
          if (Number.isFinite(match.volume))       setOptVol(key, Number(match.volume));
        }

        added.push({ underlying: ul.toUpperCase(), expiration: exp, strike: Number(k), right: rt });
      }
    }
  }

  // kick polling/WS
  startTradierPoll();
  ensureTradierWS && ensureTradierWS(); // if you have a function that (re)subscribes symbols
  return added;
}

/** Build current symbol list for Tradier WS subscribe. */
function currentTradierSymbols() {
  const equities = Array.from(alpacaSubs);
  const occs = Array.from(tradierOptWatch.set).map(e => {
    const o = JSON.parse(e);
    return toOcc(o.underlying, o.expiration, o.right, o.strike);
  });
  return [...new Set([...equities, ...occs])];
}
/* ================= ALPACA (equities) ================= */
let alpacaWS = null;
async function ensureAlpacaWS() {
  if (MOCK) return;
  if (alpacaWS && alpacaWS.readyState === 1) return;
  if (!ALPACA_KEY || !ALPACA_SECRET) { console.warn("Alpaca keys missing"); return; }

  const url = "wss://stream.data.alpaca.markets/v2/iex";
  alpacaWS = new WebSocket(url);

  alpacaWS.onopen = () => {
    alpacaWS.send(JSON.stringify({ action: "auth", key: ALPACA_KEY, secret: ALPACA_SECRET }));
    if (alpacaSubs.size) {
      alpacaWS.send(JSON.stringify({ action: "subscribe",
        trades: Array.from(alpacaSubs),
        quotes: Array.from(alpacaSubs) }));
    }
  };
  alpacaWS.onmessage = (e) => {
    try {
      const arr = JSON.parse(e.data);
      if (!Array.isArray(arr)) return;
      for (const m of arr) {
        if (m.T === "q") eqQuote.set(m.S, { bid: m.bp, ask: m.ap, ts: Date.parse(m.t) || Date.now() });
        if (m.T === "t") pushAndFanout(normEquityPrint("alpaca", { symbol: m.S, price: m.p, size: m.s || m.z || 0 }));
      }
    } catch {}
  };
  alpacaWS.onclose = () => setTimeout(ensureAlpacaWS, 1200);
  alpacaWS.onerror = () => {};
}

/* ================= TRADIER (equities + options) ================= */
const tradier = { ws: null, sessionId: null, connecting: false };

function buildTradierWsUrl(sessionId, symbols) {
  const params = new URLSearchParams({
    sessionid: sessionId,
    symbols: symbols.join(","),
    filter: ["quote","trade","timesale"].join(","),
    linebreak: "true",
    validOnly: "true",
  });
  return `wss://ws.tradier.com/v1/markets/events?${params.toString()}`;
}
function buildSymbolList() {
  const eq = Array.from(alpacaSubs);
  const occ = Array.from(tradierOptWatch.set).map(JSON.parse).map(o => toOcc(o.underlying, o.expiration, o.right, o.strike));
  return Array.from(new Set([...eq, ...occ]));
}
// --- add near your watchers state ---
const watch = {
  equities: alpacaSubs,                  // Set<string>
  options: tradierOptWatch.set,          // Set<JSON-stringified contract>
};

// Helpers to normalize a single option contract object
function normOpt(o) {
  return JSON.stringify({
    underlying: String(o.underlying).toUpperCase(),
    expiration: String(o.expiration),
    strike: Number(o.strike),
    right: String(o.right).toUpperCase().startsWith("C") ? "C" : "P",
  });
}

// Replace-all watchers (idempotent)
app.post("/watch/alpaca/set", (req, res) => {
  const list = (req.body?.equities || []).map(s => String(s).toUpperCase()).filter(Boolean);
  alpacaSubs.clear();
  for (const s of list) alpacaSubs.add(s);
  if (MOCK) startMock(); else ensureAlpacaWS();
  res.json({ ok: true, watching: { equities: Array.from(alpacaSubs) } });
});

app.post("/watch/tradier/set", (req, res) => {
  const list = Array.isArray(req.body?.options) ? req.body.options : [];
  tradierOptWatch.set.clear();
  for (const o of list) tradierOptWatch.set.add(normOpt(o));
  // if (MOCK) startMock(); else startTradierPoll();
  if (MOCK) startMock(); else ensureTradierWS();
  res.json({ ok: true, watching: { options: Array.from(tradierOptWatch.set).map(JSON.parse) } });
});

// Add/remove single or batched
// app.post("/watch/alpaca/add", (req, res) => {
//   const list = (req.body?.equities || []).map(s => String(s).toUpperCase()).filter(Boolean);
//   for (const s of list) alpacaSubs.add(s);
//   if (MOCK) startMock(); else ensureAlpacaWS();
//   res.json({ ok: true, watching: { equities: Array.from(alpacaSubs) } });
// });

app.post("/watch/alpaca/add", async (req, res) => {
  try {
    const syms = Array.isArray(req.body?.equities) ? req.body.equities : [];
    const normalized = syms.map(s => String(s).toUpperCase()).filter(Boolean);

    for (const s of normalized) alpacaSubs.add(s);

    if (MOCK) startMock(); else await ensureAlpacaWS();

    // Auto-seed options for each equity
    const token = TRADIER_TOKEN;
    const allAdded = [];
    if (!MOCK && token) {
      for (const s of normalized) {
        try {
          const added = await seedOptionsForUnderlying(
            s,
            AUTOOPT_DTE_DAYS,
            AUTOOPT_STRIKES_SPAN,
            token
          );
          allAdded.push(...added);
        } catch (e) {
          console.warn(`[auto-seed] ${s} failed:`, e?.message || e);
        }
      }
      // after seeding, refresh WS subscription to include new OCCs
      if (ensureTradierWS) await ensureTradierWS(true /*forceResub*/);
    }

    res.json({
      ok: true,
      watching: {
        equities: Array.from(alpacaSubs),
        // echo which options we just seeded (useful to show in UI)
        optionsSeeded: allAdded
      }
    });
  } catch (e) {
    console.error("/watch/alpaca/add error", e);
    res.status(500).json({ ok: false, error: String(e?.message || e) });
  }
});

app.post("/watch/alpaca/remove", (req, res) => {
  const list = (req.body?.equities || []).map(s => String(s).toUpperCase()).filter(Boolean);
  for (const s of list) alpacaSubs.delete(s);
  res.json({ ok: true, watching: { equities: Array.from(alpacaSubs) } });
});

// Build full symbol list (equities + watched OCCs)
function buildTradierSymbolList() {
  const syms = new Set();
  for (const s of alpacaSubs) syms.add(s); // equities we want quotes/trades on
  for (const key of tradierOptWatch.set) {
    const o = JSON.parse(key);
    syms.add(toOcc(o.underlying, o.expiration, o.right, o.strike)); // OCC
  }
  return Array.from(syms);
}

// Only send subscribe when the socket is OPEN
function sendTradierSubscribe() {
  const ws = tradierWSState.sock;
  if (!ws || ws.readyState !== 1) return;

  const all = buildTradierSymbolList();
  // de-dupe against what we already told Tradier
  let changed = false;
  for (const s of all) if (!tradierWSState.subscribed.has(s)) { changed = true; break; }
  if (!changed) return;

  // Update cache and send payload
  tradierWSState.subscribed = new Set(all);
  const payload = {
    sessionid: tradierWSState.sessionId ?? undefined,
    symbols: all,
    filter: ["quote","trade","timesale"],
    linebreak: true,
    validOnly: true,
  };
  console.log("[tradier] subscribe payload ->", payload);
  try { ws.send(JSON.stringify(payload)); } catch {}
}

app.post("/watch/tradier/add", (req, res) => {
  const list = Array.isArray(req.body?.options) ? req.body.options : [];
  for (const o of list) tradierOptWatch.set.add(normOpt(o));
  // if (MOCK) startMock(); else startTradierPoll();
  if (MOCK) startMock(); else ensureTradierWS();
  setTimeout(sendTradierSubscribe, 50); // <— ensure we send symbols to Tradier WS
  startFallbackPoller();  
  res.json({ ok: true, watching: { options: Array.from(tradierOptWatch.set).map(JSON.parse) } });
});

app.post("/watch/tradier/remove", (req, res) => {
  const list = Array.isArray(req.body?.options) ? req.body.options : [];
  for (const o of list) tradierOptWatch.set.delete(normOpt(o));
  res.json({ ok: true, watching: { options: Array.from(tradierOptWatch.set).map(JSON.parse) } });
});

// --- Optional: control via WebSocket messages from the client ---
wss.on("connection", (sock) => {
  // console.log("[ws] client connected");
  sock.on("message", (buf) => {
    try {
      const m = JSON.parse(String(buf));

      if (Array.isArray(m.subscribe)) {
        (buffers[m.subscribe[0]] ?? []).slice(0, 50)
          .forEach(it => sock.send(JSON.stringify(it)));
      }

      if (m.watch?.equities) {
        for (const s of m.watch.equities.map(x => String(x).toUpperCase())) alpacaSubs.add(s);
        if (!MOCK) ensureAlpacaWS();
      }
      if (m.unwatch?.equities) {
        for (const s of m.unwatch.equities.map(x => String(x).toUpperCase())) alpacaSubs.delete(s);
      }
      if (m.watch?.options) {
        for (const o of m.watch.options) tradierOptWatch.set.add(normOpt(o));
        // if (!MOCK) startTradierPoll();
        if (!MOCK) ensureTradierWS();
      }
      if (m.unwatch?.options) {
        for (const o of m.unwatch.options) tradierOptWatch.set.delete(normOpt(o));
      }
    } catch {}
  });
});
// const TRADIER_OPTIONS_TSALE = `${TRADIER_BASE}/v1/markets/options/timesales`;
const TRADIER_GENERIC_TSALE = `${TRADIER_BASE}/v1/markets/timesales`;

// try options/timesales; if 404, try markets/timesales
async function fetchTradierOptionTs(params) {
  const headers = { Accept: "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` };

  // 1) options/timesales
  let r = await fetch(`${TRADIER_OPTIONS_TSALE}?${params.toString()}`, { headers });
  if (r.status === 404) {
    // 2) fallback to generic timesales
    r = await fetch(`${TRADIER_GENERIC_TSALE}?${params.toString()}`, { headers });
  }
  return r;
}

// normalize any shape Tradier returns
function extractTimesalesJSON(j) {
  return j?.series?.data ?? j?.timesales?.data ?? j?.data ?? [];
}

async function openTradierWsWith(symbols) {
  if (!TRADIER_TOKEN) { console.warn("[tradier] missing token"); return; }

  const r = await fetch(`${TRADIER_REST}/v1/markets/events/session`, {
    method: "POST",
    headers: { Authorization: `Bearer ${TRADIER_TOKEN}`, Accept: "application/json" }
  });
  const j = await r.json();
  console.log("[tradier] session create ->", j);
  const sid = j?.stream?.sessionid ?? j?.sessionid ?? null;
  if (!sid) { console.warn("[tradier] session id null"); return; }
  tradier.sessionId = sid;

  const url = buildTradierWsUrl(sid, symbols);
  console.log("[tradier] WS open:", url);
  tradier.ws = new WebSocket(url);

  tradier.ws.onopen = () => {
    const payload = {
      sessionid: sid,
      symbols,
      filter: ["quote","trade","timesale"],
      linebreak: true,
      validOnly: true
    };
    console.log("[tradier] subscribe payload ->", payload);
    try { tradier.ws.send(JSON.stringify(payload)); } catch {}
  };

  tradier.ws.onmessage = (ev) => {
    const text = String(ev.data || "");
    const lines = text.split(/\r?\n/).filter(Boolean);
    for (const ln of lines) {
      let msg; try { msg = JSON.parse(ln); } catch { continue; }
      const t = (msg.type || "").toLowerCase();

      // cache equity quotes
      if (t === "quote" && msg.symbol && !/^[A-Z]+(\d{6})([CP])(\d{8})$/.test(msg.symbol)) {
        const bid = Number(msg.bid ?? msg.b ?? msg.bp);
        const ask = Number(msg.ask ?? msg.a ?? msg.ap);
        if (Number.isFinite(bid) || Number.isFinite(ask)) {
          eqQuote.set(msg.symbol, { bid, ask, ts: Date.now() });
        }
        continue;
      }

      // trades / timesales
      if ((t === "trade" || t === "timesale") && msg.symbol) {
        const sym = msg.symbol;

        // OCC -> option
        const m = /^([A-Z]+)(\d{6})([CP])(\d{8})$/.exec(sym);
        if (m) {
          const [ , ul, yymmdd, cp, k ] = m;
          const exp = `20${yymmdd.slice(0,2)}-${yymmdd.slice(2,4)}-${yymmdd.slice(4,6)}`;
          const strike = Number(k)/1000;
          const right = cp === "C" ? "CALL" : "PUT";

          const price = Number(msg.price ?? msg.last ?? msg.p);
          const size  = Number(msg.size  ?? msg.volume ?? msg.s);
          if (!Number.isFinite(price) || !Number.isFinite(size) || size <= 0) continue;
          const side  = String(msg.side || msg.taker_side || "").toUpperCase().includes("SELL") ? "SELL" : "BUY";

          // mark last-seen for fallback
          const occ = sym;
          optLastPrintTs.set(occ, Date.now());

          // normalize + fanout
          const out = normOptionsPrint("tradier", {
            underlying: ul,
            option: { expiration: exp, strike, right },
            price, size, side, venue: msg.exchange || msg.exch
          });
          out.occ = occ;
          pushAndFanout(out);

          // block detection
          const notion = price * size * 100;
          if (size >= BLOCK_MIN_QTY || notion >= BLOCK_MIN_NOTIONAL) {
            pushAndFanout({
              type: "blocks",
              provider: "tradier",
              ts: out.ts,
              symbol: ul,
              occ,
              option: out.option,
              side: out.side,
              qty: out.qty,
              price: out.price,
              notional: notion
            });
          }

          // sweep aggregation (per-contract burst)
          const existing = sweepBuckets.get(occ);
          const now = Date.now();
          if (!existing || (now - existing.startTs > SWEEP_WINDOW_MS) || (existing.side !== side)) {
            sweepBuckets.set(occ, {
              side, startTs: now, totalQty: size, notional: notion,
              prints: [{ ts: out.ts, qty: size, price, venue: out.venue }]
            });
          } else {
            existing.totalQty += size;
            existing.notional += notion;
            existing.prints.push({ ts: out.ts, qty: size, price, venue: out.venue });
          }
          const bucket = sweepBuckets.get(occ);
          if (bucket && (bucket.totalQty >= SWEEP_MIN_QTY || bucket.notional >= SWEEP_MIN_NOTIONAL)) {
            pushAndFanout({
              type: "sweeps",
              provider: "tradier",
              ts: now,
              symbol: ul,
              occ,
              option: out.option,
              side: bucket.side,
              totalQty: bucket.totalQty,
              notional: bucket.notional,
              prints: bucket.prints
            });
            sweepBuckets.delete(occ); // emit once per burst
          }
          continue;
        }

        // equity trade
        const price = Number(msg.price ?? msg.last ?? msg.p);
        const size  = Number(msg.size  ?? msg.volume ?? msg.s);
        if (!Number.isFinite(price) || !Number.isFinite(size) || size <= 0) continue;
        pushAndFanout(normEquityPrint("tradier", { symbol: sym, price, size }));
      }
    }
  };

  tradier.ws.onclose = () => {
    console.warn("[tradier] WS close -> reconnect");
    tradier.ws = null;
    tradier.sessionId = null;
    setTimeout(ensureTradierWS, 800);
  };
  tradier.ws.onerror = (e) => console.warn("[tradier] WS error", e?.message || e);
}

// async function ensureTradierWS(forceResub = false) {
//   if (MOCK) return;
//   const symbols = buildSymbolList();
//   if (!symbols.length) return;

//   if (!tradier.ws || tradier.ws.readyState !== 1) {
//     if (tradier.connecting) return;
//     tradier.connecting = true;
//     try { await openTradierWsWith(symbols); }
//     finally { tradier.connecting = false; }
//     return;
//   }
//   if (forceResub) {
//     const payload = {
//       sessionid: tradier.sessionId,
//       symbols,
//       filter: ["quote","trade","timesale"],
//       linebreak: true,
//       validOnly: true
//     };
//     console.log("[tradier] resubscribe payload ->", payload);
//     try { tradier.ws.send(JSON.stringify(payload)); } catch (e) {
//       console.warn("[tradier] resubscribe send failed, reopening", e?.message || e);
//       try { tradier.ws.close(); } catch {}
//       setTimeout(() => ensureTradierWS(false), 250);
//     }
//   }
// }
let tradierWS = null, tradierSessionId = null, resubTimer = null;

async function ensureTradierWS(forceResub = false) {
  if (MOCK) return;

  // (re)create session if missing
  if (!tradierSessionId) {
    const j = await tradierJSON(`${TRADIER_BASE}/v1/markets/events/session`, TRADIER_TOKEN, { method: "POST" });
    tradierSessionId = j?.stream?.sessionid || null;
    tradierWSState.sessionId = tradierSessionId;
  }

  const want = currentTradierSymbols(); // equities + OCCs

  // if socket exists and open, try to resub or rebuild
  if (tradierWS && tradierWS.readyState === 1 && !forceResub) {
    // Send a subscribe payload again (Tradier supports updating)
    try {
      tradierWS.send(JSON.stringify({
        sessionid: tradierSessionId,
        symbols: want,
        filter: ["quote","trade","timesale"],
        linebreak: true,
        validOnly: true
      }));
      return;
    } catch (_) {}
  }

  // else recreate socket
  if (tradierWS) try { tradierWS.close(); } catch {}
  const wsURL = `wss://ws.tradier.com/v1/markets/events?sessionid=${encodeURIComponent(tradierSessionId)}&linebreak=true&validOnly=true`;
  tradierWS = new WebSocket(wsURL);
  tradierWSState.sock = tradierWS;

  tradierWS.onopen = () => {
    const payload = {
      sessionid: tradierSessionId,
      symbols: want,
      filter: ["quote","trade","timesale"],
      linebreak: true,
      validOnly: true
    };
    tradierWS.send(JSON.stringify(payload));
  };

  tradierWS.onmessage = (ev) => {
    // parse event lines (linebreak=true)
    const lines = String(ev.data).split(/\r?\n/).filter(Boolean);
    for (const line of lines) {
      let msg;
      try { msg = JSON.parse(line); } catch { continue; }

      // timesale/trade/quote for both equities and options come here
      // you likely already normalize equity quotes -> eqQuote, equity trades -> normEquityPrint
      // For options prints, call normOptionsPrint with side/qty/price mapping from Tradier message
      // (Your existing handler can remain; the critical change is that OCCs are now in `symbols`)
    }
  };

  tradierWS.onclose = () => {
    clearTimeout(resubTimer);
    resubTimer = setTimeout(() => ensureTradierWS(true), 1000);
  };
  tradierWS.onerror = () => {};
}
// const lastPollCursor  = new Map(); // OCC -> ISO cursor (string)
// const TRADIER_JSON = { Accept: "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` };

function isoNoMillisUTC(d) {
  // "YYYY-MM-DDTHH:MM:SS" in UTC, no 'Z', no ms (Tradier is picky)
  const pad = (n) => String(n).padStart(2, "0");
  return `${d.getUTCFullYear()}-${pad(d.getUTCMonth()+1)}-${pad(d.getUTCDate())}` +
         `T${pad(d.getUTCHours())}:${pad(d.getUTCMinutes())}:${pad(d.getUTCSeconds())}`;
}
// compute a safe start cursor from last timestamp (ms) with a 1s overlap
function startCursorFrom(lastMs) {
  const base = Number.isFinite(lastMs) ? new Date(lastMs) : new Date(Date.now() - 5*60*1000);
  return isoNoMillisUTC(new Date(base.getTime() - 1000));
}
// ---- sweep/block knobs (tune) ----
// const FALLBACK_IDLE_MS      = 10_000;        // if WS silent this long, poll once
// const BLOCK_MIN_QTY         = 5_000;         // equity-like block threshold (notional also checked)
// const BLOCK_MIN_NOTIONAL    = 250_000;       // $ value for an options block: price * 100 * qty
// const SWEEP_WINDOW_MS       = 2_000;         // bucket window for sweeps
// const SWEEP_MIN_QTY         = 200;           // options sweep min contracts
// const SWEEP_MIN_NOTIONAL    = 50_000;        // or min notional

// const optLastPrintTs  = new Map(); // OCC -> last print ts (ms) seen (from WS or poller)
// const sweepBuckets    = new Map(); // OCC -> { side, startTs, totalQty, notional, prints[] }
/* ================= FALLBACK TIMESALES POLLER ================= */
// async function pollTimesalesOnce() {
//   if (MOCK || !TRADIER_TOKEN || tradierOptWatch.set.size === 0) return;

//   const now = Date.now();

//   // Build the OCC watch list once
//   const occs = Array.from(tradierOptWatch.set).map(JSON.parse)
//     .map(o => toOcc(o.underlying, o.expiration, o.right, o.strike));

//   // Decide interval based on market clock
//   const clock = await getMarketClock();
//   const isOpenLike = clock.state === "open"; // treat only "open" as tick-safe

//   for (const occ of occs) {
//     // Skip if WS recently delivered something for this OCC
//     const lastFromAnySource = optLastPrintTs.get(occ) || 0;
//     if (now - lastFromAnySource < FALLBACK_IDLE_MS) continue;

//     // Cursor handling (Tradier wants ISO without Z/ms)
//     const startISO = startCursorFrom(lastPollCursor.has(occ) ? Date.parse(lastPollCursor.get(occ)) : undefined);

//     // Primary query (tick only during OPEN; else 1min)
//     const interval        = isOpenLike ? "tick" : "1min";
//     const session_filter  = isOpenLike ? "open" : "all";

//     let url = `${TRADIER_BASE}/v1/markets/timesales?` + new URLSearchParams({
//       symbol: occ,
//       interval,
//       start: startISO,
//       session_filter
//     }).toString();

//     let prints = [];
//     try {
//       let r = await fetch(url, { headers: TRADIER_JSON });
//       if (!r.ok) {
//         // Common failure: tick when not truly open or thin symbols -> retry with 1min/all
//         const retryURL = `${TRADIER_BASE}/v1/markets/timesales?` + new URLSearchParams({
//           symbol: occ, interval: "1min", start: startISO, session_filter: "all"
//         }).toString();
//         r = await fetch(retryURL, { headers: TRADIER_JSON });
//         if (!r.ok) continue;
//       }
//       const j = await r.json();                     // always JSON (no XML)
//       prints = j?.series?.data || j?.data || [];
//     } catch {
//       continue; // network hiccup; try next symbol
//     }

//     let maxTs = Date.parse(startISO) || 0;

//     for (const p of prints) {
//       const price = Number(p.price ?? p.last ?? p.p ?? 0);
//       const size  = Number(p.size  ?? p.volume ?? p.s ?? 0);
//       if (!Number.isFinite(price) || !Number.isFinite(size) || size <= 0) continue;

//       const ts = p.timestamp ? Date.parse(p.timestamp)
//                : (p.time ? Date.parse(p.time) : Date.now());
//       if (!Number.isFinite(ts)) continue;
//       if (ts > maxTs) maxTs = ts;

//       // parse OCC -> UL, exp, right, strike
//       const m = /^([A-Z]+)(\d{6})([CP])(\d{8})$/.exec(occ);
//       if (!m) continue;
//       const [, ul, yymmdd, cp, k] = m;
//       const expISO  = `20${yymmdd.slice(0,2)}-${yymmdd.slice(2,4)}-${yymmdd.slice(4,6)}`;
//       const strike  = Number(k) / 1000;
//       const right   = cp === "C" ? "CALL" : "PUT";
//       const side    = (p.side || p.taker_side || "").toUpperCase().includes("SELL") || (p.side === "S")
//                         ? "SELL" : "BUY";

//       const out = normOptionsPrint("tradier", {
//         underlying: ul,
//         option: { expiration: expISO, strike, right },
//         price, size, side, venue: p.exch || p.venue
//       });
//       out.ts  = ts;
//       out.occ = occ;

//       pushAndFanout(out);
//       optLastPrintTs.set(occ, ts); // keep this “fresh” so we don’t hammer poller

//       // ---- Synthesize blocks (by size or notional) ----
//       const notional = price * size * 100;
//       if (size >= BLOCK_MIN_QTY || notional >= BLOCK_MIN_NOTIONAL) {
//         pushAndFanout({
//           id: out.id + "-blk",
//           ts: out.ts,
//           type: "blocks",
//           provider: "tradier",
//           symbol: ul,
//           occ,
//           option: out.option,
//           side: out.side,
//           qty: out.qty,
//           price: out.price,
//           notional
//         });
//       }

//       // ---- Sweep aggregation (per-OCC windowed bucket) ----
//       const existing = sweepBuckets.get(occ);
//       if (!existing || (ts - existing.startTs > SWEEP_WINDOW_MS) || (existing.side !== side)) {
//         sweepBuckets.set(occ, {
//           side,
//           startTs: ts,
//           totalQty: size,
//           notional,
//           prints: [{ ts, qty: size, price, venue: out.venue }]
//         });
//       } else {
//         existing.totalQty += size;
//         existing.notional += notional;
//         existing.prints.push({ ts, qty: size, price, venue: out.venue });
//       }

//       const bucket = sweepBuckets.get(occ);
//       if (bucket && (bucket.totalQty >= SWEEP_MIN_QTY || bucket.notional >= SWEEP_MIN_NOTIONAL)) {
//         pushAndFanout({
//           id: out.id + "-swp",
//           ts,
//           type: "sweeps",
//           provider: "tradier",
//           symbol: ul,
//           occ,
//           option: out.option,
//           side: bucket.side,
//           totalQty: bucket.totalQty,
//           notional: bucket.notional,
//           prints: bucket.prints
//         });
//         sweepBuckets.delete(occ);
//       }
//     }

//     if (maxTs) {
//       // advance the poll cursor slightly past last seen
//       const nextISO = isoNoMillisUTC(new Date(maxTs + 1000));
//       lastPollCursor.set(occ, nextISO);
//     }
//   }
// }
/* ================= FALLBACK TIMESALES POLLER ================= */
// const lastPollCursor = new Map();   // occ -> 'YYYY-MM-DD HH:MM' (ET)
// const optLastPrintTs = new Map();   // occ -> last print epoch ms we saw via WS or REST

const TRADIER_OPTIONS_TSALE = `${TRADIER_BASE}/v1/markets/options/timesales`; // <-- options endpoint

async function getMarketClock() {
  try {
    const r = await fetch(`${TRADIER_BASE}/v1/markets/clock`, {
      headers: { Accept: "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` }
    });
    if (!r.ok) return { state: "closed" };
    const j = await r.json();
    // Shape is usually { clock: { state: 'open'|'closed'|'pre'|'post', ... } }
    const state = j?.clock?.state || j?.state || "closed";
    return { state };
  } catch { return { state: "closed" }; }
}
// ----- Time helpers for Tradier timesales -----
function toEasternDate(d = new Date()) {
  // returns a Date-like object with same instant, formatted in America/New_York
  // we only need formatted string in that zone, so do it via Intl
  return new Date(d.getTime());
}
function formatNY_MM(d) {
  // Format: YYYY-MM-DD HH:MM in America/New_York (no seconds, no TZ)
  const f = new Intl.DateTimeFormat("en-US", {
    timeZone: "America/New_York",
    year: "numeric", month: "2-digit", day: "2-digit",
    hour: "2-digit", minute: "2-digit", hour12: false,
  }).formatToParts(d);
  const parts = Object.fromEntries(f.map(p => [p.type, p.value]));
  const yyyy = parts.year;
  const mm   = parts.month;
  const dd   = parts.day;
  const hh   = parts.hour;
  const mi   = parts.minute;
  return `${yyyy}-${mm}-${dd} ${hh}:${mi}`;
}

// async function pollTimesalesOnce() {
//   if (MOCK || !TRADIER_TOKEN || tradierOptWatch.set.size === 0) return;

//   const now = Date.now();
//   const occs = Array.from(tradierOptWatch.set).map(JSON.parse)
//     .map(o => toOcc(o.underlying, o.expiration, o.right, o.strike));

//   const clock = await getMarketClock();
//   const marketOpenish = (clock.state === "open"); // you can include 'pre'/'post' if you like

//   for (const occ of occs) {
//     // If WS recently delivered a print, skip polling this symbol
//     const lastWsTs = optLastPrintTs.get(occ) || 0;
//     if (now - lastWsTs < FALLBACK_IDLE_MS) continue;

//     // Build a proper ET cursor: default to "now - 2 minutes" floored to minute
//     let cursor = lastPollCursor.get(occ);
//     if (!cursor) {
//       const d = new Date(now - 2*60*1000);
//       d.setSeconds(0,0);
//       cursor = formatNY_MM(d);
//     }

//     // Pick interval: tick during open (if your plan allows), else 1min buckets
//     const interval = marketOpenish ? "tick" : "1min";

//     const params = new URLSearchParams({
//       symbol: occ,
//       interval,
//       start: cursor,
//       session_filter: "all"
//     });
//     const url = `${TRADIER_OPTIONS_TSALE}?${params.toString()}`;

//     const r = await fetch(url, {
//       headers: { Accept: "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` }
//     });

//     if (!r.ok) {
//       // Helpful diagnostics
//       const txt = await r.text().catch(() => "");
//       console.warn(`[fallback] ${occ} ${r.status}: ${txt.slice(0,200)}`);
//       continue;
//     }

//     const j = await r.json().catch(() => ({}));

//     // Tradier returns different shapes depending on interval / instrument:
//     const prints =
//       j?.series?.data ??
//       j?.timesales?.data ??
//       j?.data ??
//       [];

//     // Track newest minute we processed so the next cursor jumps ahead
//     let latestEpoch = 0;

//     for (const p of prints) {
//       const price = Number(p.price ?? p.last ?? p.p);
//       const size  = Number(p.size  ?? p.volume ?? p.s);
//       if (!Number.isFinite(price) || !Number.isFinite(size) || size <= 0) continue;

//       // Parse timestamp; some payloads use 'time', some 'timestamp'
//       const ts = p.timestamp ? Date.parse(p.timestamp)
//                : p.time      ? Date.parse(p.time)
//                : Date.now();
//       if (Number.isFinite(ts)) latestEpoch = Math.max(latestEpoch, ts);

//       // Parse the OCC back into UL/exp/strike/right for your normalizer
//       const m = /^([A-Z]+)(\d{6})([CP])(\d{8})$/.exec(occ);
//       if (!m) continue;
//       const [, ul, yymmdd, cp, strikeStr] = m;
//       const exp = `20${yymmdd.slice(0,2)}-${yymmdd.slice(2,4)}-${yymmdd.slice(4,6)}`;
//       const strike = Number(strikeStr)/1000;
//       const right = cp === "C" ? "CALL" : "PUT";

//       // Side: Tradier sometimes gives 'type' or 'side' – default BUY if unknown
//       const sideRaw = String(p.side ?? p.type ?? "").toUpperCase();
//       const side = sideRaw.includes("SELL") ? "SELL" : "BUY";

//       const out = normOptionsPrint("tradier", {
//         underlying: ul,
//         option: { expiration: exp, strike, right },
//         price, size, side, venue: p.exch || p.venue
//       });
//       out.ts = ts;
//       out.occ = occ;
//       pushAndFanout(out);

//       // Optional: blocks & sweeps detection (same as your WS path)
//       const notion = price * size * 100;
//       if (size >= BLOCK_MIN_QTY || notion >= BLOCK_MIN_NOTIONAL) {
//         pushAndFanout({
//           type: "blocks",
//           provider: "tradier",
//           ts: out.ts,
//           symbol: ul,
//           occ,
//           option: out.option,
//           side: out.side,
//           qty: out.qty,
//           price: out.price,
//           notional: notion
//         });
//       }

//       const existing = sweepBuckets.get(occ);
//       if (!existing || (ts - existing.startTs > SWEEP_WINDOW_MS) || (existing.side !== side)) {
//         sweepBuckets.set(occ, {
//           side, startTs: ts, totalQty: size, notional: notion,
//           prints: [{ ts, qty: size, price, venue: out.venue }]
//         });
//       } else {
//         existing.totalQty += size;
//         existing.notional += notion;
//         existing.prints.push({ ts, qty: size, price, venue: out.venue });
//       }
//       const bucket = sweepBuckets.get(occ);
//       if (bucket && (bucket.totalQty >= SWEEP_MIN_QTY || bucket.notional >= SWEEP_MIN_NOTIONAL)) {
//         pushAndFanout({
//           type: "sweeps",
//           provider: "tradier",
//           ts,
//           symbol: ul,
//           occ,
//           option: out.option,
//           side: bucket.side,
//           totalQty: bucket.totalQty,
//           notional: bucket.notional,
//           prints: bucket.prints
//         });
//         sweepBuckets.delete(occ);
//       }
//     }

//     if (latestEpoch) {
//       // Next cursor: move to the next minute in ET, no seconds
//       const next = new Date(latestEpoch + 1000);
//       next.setSeconds(0,0);
//       lastPollCursor.set(occ, formatNY_MM(next));
//       optLastPrintTs.set(occ, latestEpoch);
//     }
//   }
// }
const lastPollCursor = new Map(); // occ -> 'YYYY-MM-DD HH:MM' ET
// const optLastPrintTs = new Map(); // occ -> last epoch ms via WS/REST
// const FALLBACK_IDLE_MS = 8000;

async function pollTimesalesOnce() {
  if (MOCK || !TRADIER_TOKEN || tradierOptWatch.set.size === 0) return;

  const now = Date.now();
  const occs = Array.from(tradierOptWatch.set).map(JSON.parse)
    .map(o => toOcc(o.underlying, o.expiration, o.right, o.strike));

  for (const occ of occs) {
    // WS active recently? skip
    const lastWsTs = optLastPrintTs.get(occ) || 0;
    if (now - lastWsTs < FALLBACK_IDLE_MS) continue;

    // cursor: default to now-2m, floored to minute
    let cursor = lastPollCursor.get(occ);
    if (!cursor) {
      const d = new Date(now - 2*60*1000);
      d.setSeconds(0,0);
      cursor = formatNY_MM(d);
    }

    // off-hours → 1min is safer; on-hours "tick" if you’re entitled
    const interval = "1min"; // safe default; change to "tick" if you wish

    const params = new URLSearchParams({
      symbol: occ,
      interval,
      start: cursor,
      session_filter: "all"
    });

    const r = await fetchTradierOptionTs(params);
    if (!r.ok) {
      const txt = await r.text().catch(() => "");
      console.warn(`[fallback] ${occ} ${r.status}: ${txt.slice(0,200)}`);
      continue;
    }

    const j = await r.json().catch(() => ({}));
    const prints = extractTimesalesJSON(j);

    let latestTs = 0;

    for (const p of prints) {
      const price = Number(p.price ?? p.last ?? p.p);
      const size  = Number(p.size  ?? p.volume ?? p.s);
      if (!Number.isFinite(price) || !Number.isFinite(size) || size <= 0) continue;

      const ts = p.timestamp ? Date.parse(p.timestamp)
               : p.time      ? Date.parse(p.time)
               : Date.now();
      latestTs = Math.max(latestTs, ts);

      // parse OCC → UL/exp/strike/right
      const m = /^([A-Z]+)(\d{6})([CP])(\d{8})$/.exec(occ);
      if (!m) continue;
      const [, ul, yymmdd, cp, k] = m;
      const exp = `20${yymmdd.slice(0,2)}-${yymmdd.slice(2,4)}-${yymmdd.slice(4,6)}`;
      const strike = Number(k)/1000;
      const right = cp === "C" ? "CALL" : "PUT";

      const sideRaw = String(p.side ?? p.type ?? "").toUpperCase();
      const side = sideRaw.includes("SELL") ? "SELL" : "BUY";

      const out = normOptionsPrint("tradier", {
        underlying: ul,
        option: { expiration: exp, strike, right },
        price, size, side, venue: p.exch || p.venue
      });
      out.ts = ts;
      out.occ = occ;
      pushAndFanout(out);

      // ---- your existing block/sweep logic can remain here ----
      const notional = price * size * 100;
      if (size >= BLOCK_MIN_QTY || notional >= BLOCK_MIN_NOTIONAL) {
        pushAndFanout({
          type: "blocks",
          provider: "tradier",
          ts: out.ts,
          symbol: ul, occ,
          option: out.option,
          side: out.side,
          qty: out.qty,
          price: out.price,
          notional
        });
      }

      const existing = sweepBuckets.get(occ);
      if (!existing || (ts - existing.startTs > SWEEP_WINDOW_MS) || (existing.side !== side)) {
        sweepBuckets.set(occ, {
          side, startTs: ts, totalQty: size, notional,
          prints: [{ ts, qty: size, price, venue: out.venue }]
        });
      } else {
        existing.totalQty += size;
        existing.notional += notional;
        existing.prints.push({ ts, qty: size, price, venue: out.venue });
      }
      const bucket = sweepBuckets.get(occ);
      if (bucket && (bucket.totalQty >= SWEEP_MIN_QTY || bucket.notional >= SWEEP_MIN_NOTIONAL)) {
        pushAndFanout({
          type: "sweeps",
          provider: "tradier",
          ts,
          symbol: ul, occ,
          option: out.option,
          side: bucket.side,
          totalQty: bucket.totalQty,
          notional: bucket.notional,
          prints: bucket.prints
        });
        sweepBuckets.delete(occ);
      }
    }

    if (latestTs) {
      const next = new Date(latestTs + 1000);
      next.setSeconds(0,0);
      lastPollCursor.set(occ, formatNY_MM(next));
      optLastPrintTs.set(occ, latestTs);
    }
  }
}
function startTradierPoll() {
  if (MOCK) return;
  if (!tradierOptWatch.pollTimer) {
    tradierOptWatch.pollTimer = setInterval(pollTimesalesOnce, 3000);
  }
}
// setInterval(pollTimesalesOnce, FALLBACK_POLL_EVERY_MS);

/* ================= CHAIN AUTO-EXPAND ================= */
async function getUlPrice(ul) {
  const url = `${TRADIER_REST}/v1/markets/quotes?symbols=${encodeURIComponent(ul)}`;
  const r = await fetch(url, { headers: { "Accept": "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` } });
  if (!r.ok) return null;
  const j = await r.json();
  const q = j?.quotes?.quote;
  if (!q) return null;
  const last = Number(q.last ?? q.close ?? q.price);
  return Number.isFinite(last) ? last : null;
}

async function getExpirations(ul) {
  const url = `${TRADIER_REST}/v1/markets/options/expirations?symbol=${encodeURIComponent(ul)}&includeAllRoots=true&strikes=false`;
  const r = await fetch(url, { headers: { "Accept": "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` } });
  if (!r.ok) return [];
  const j = await r.json();
  return (j?.expirations?.date || []).map(String);
}

function within30Days(dISO) {
  const t = Date.parse(dISO);
  if (!Number.isFinite(t)) return false;
  const now = Date.now();
  return (t - now) <= MAX_EXPIRY_DAYS * 24 * 3600 * 1000 && (t > now);
}

async function expandAndWatchChain(ul) {
  if (!TRADIER_TOKEN) return;
  const last = await getUlPrice(ul);
  const exps = (await getExpirations(ul)).filter(within30Days);
  if (!exps.length) return;

  for (const exp of exps) {
    const url = `${TRADIER_REST}/v1/markets/options/chains?symbol=${ul}&expiration=${exp}`;
    const r = await fetch(url, { headers: { "Accept": "application/json", Authorization: `Bearer ${TRADIER_TOKEN}` } });
    if (!r.ok) continue;
    const j = await r.json();
    const list = j?.options?.option || [];
    if (!list.length) continue;

    // pick ATM +/- around last price; if no last, center by median strike
    const strikes = Array.from(new Set(list.map(o => Number(o.strike)))).sort((a,b)=>a-b);
    const center = Number.isFinite(last) ? last : strikes[Math.floor(strikes.length/2)] || 0;
    const best = strikes
      .map(s => ({ s, d: Math.abs(s - center) }))
      .sort((a,b)=>a.d - b.d)
      .slice(0, Math.min(MAX_STRIKES_AROUND_ATM, strikes.length))
      .map(x => x.s)
      .sort((a,b)=>a-b);

    // add both calls & puts for those strikes
    for (const k of best) {
      for (const right of ["CALL","PUT"]) {
        const entry = JSON.stringify({ underlying: ul.toUpperCase(), expiration: exp, strike: k, right });
        tradierOptWatch.set.add(entry);
      }
    }

    // push a chain snapshot for UI
    pushAndFanout({
      type: "chains",
      provider: "tradier",
      ts: Date.now(),
      symbol: ul.toUpperCase(),
      expiration: exp,
      strikes: best,
      strikesCount: best.length
    });
  }

  // refresh WS with expanded list
  ensureTradierWS(true);
}

/* ================= WS BOOTSTRAP ================= */
wss.on("connection", (sock) => {
  sock.on("message", (buf) => {
    try {
      const m = JSON.parse(String(buf));
      if (Array.isArray(m.subscribe)) {
        for (const t of m.subscribe) {
          (buffers[t] ?? []).slice(0, 50).forEach(it => sock.send(JSON.stringify(it)));
        }
      }
    } catch {}
  });
});

// Push a test equity print
app.post("/debug/push/equity", (req, res) => {
  pushAndFanout({
    id: String(Date.now()),
    ts: Date.now(),
    type: "equity_ts",
    provider: "debug",
    symbol: req.body?.symbol || "AAPL",
    side: "BUY",
    qty: Number(req.body?.qty) || 123,
    price: Number(req.body?.price) || 100.12,
  });
  res.json({ ok: true });
});

// Push a test options print
app.post("/debug/push/option", (req, res) => {
  const symbol = req.body?.underlying || "AAPL";
  const option = req.body?.option || { expiration: "2025-10-31", strike: 200, right: "CALL" };
  pushAndFanout({
    id: String(Date.now()),
    ts: Date.now(),
    type: "options_ts",
    provider: "debug",
    symbol,
    option,
    side: "BUY",
    qty: Number(req.body?.qty) || 10,
    price: Number(req.body?.price) || 1.23,
    action: "BTO",
  });
  res.json({ ok: true });
});

// Introspect server watch state
app.get("/watch/state", (_req, res) => {
  res.json({
    equities: Array.from(alpacaSubs),
    options: Array.from(tradierOptWatch.set).map(JSON.parse),
    subscribed: Array.from(tradierWSState?.subscribed ?? []),
    mock: MOCK,
  });
});

/* ================= WATCH ENDPOINTS ================= */
app.post("/watch/alpaca", (req, res) => {
  const equities = new Set([...(req.body?.equities || [])].map(s => String(s).toUpperCase()).filter(Boolean));
  let added = 0;
  for (const s of equities) if (!alpacaSubs.has(s)) { alpacaSubs.add(s); added++; }
  if (!MOCK) { ensureAlpacaWS(); ensureTradierWS(true); }
  res.json({ ok: true, watching: { equities: Array.from(alpacaSubs) }, added });
});

app.post("/watch/tradier", async (req, res) => {
  const options = Array.isArray(req.body?.options) ? req.body.options : [];
  let added = 0;

  // Explicit contracts
  for (const o of options) {
    const entry = JSON.stringify({
      underlying: String(o.underlying).toUpperCase(),
      expiration: String(o.expiration),
      strike: Number(o.strike),
      right: String(o.right).toUpperCase()
    });
    if (!tradierOptWatch.set.has(entry)) { tradierOptWatch.set.add(entry); added++; }
  }

  // Auto-expand full chain window for any underlyings passed in equities or in options list
  const uls = new Set();
  for (const o of options) if (o?.underlying) uls.add(String(o.underlying).toUpperCase());
  // also: if no options provided, read equities being watched and expand those too if desired
  if (uls.size === 0 && alpacaSubs.size) for (const s of alpacaSubs) uls.add(s);

  if (!MOCK && TRADIER_TOKEN) {
    for (const ul of uls) await expandAndWatchChain(ul);
  }

  if (!MOCK) ensureTradierWS(true);
  res.json({
    ok: true,
    watching: { options: Array.from(tradierOptWatch.set).map(JSON.parse) },
    added
  });
});

/* ================= DEBUG ================= */
app.get("/debug/state", (_req, res) => {
  const occs = Array.from(tradierOptWatch.set).map(JSON.parse)
    .map(o => toOcc(o.underlying, o.expiration, o.right, o.strike));
  res.json({
    mock: MOCK,
    alpacaSubs: Array.from(alpacaSubs),
    watchedOptions: Array.from(tradierOptWatch.set).map(JSON.parse),
    tradierSymbols: Array.from(new Set([...alpacaSubs, ...occs])),
    tradierSessionId: tradier.sessionId,
    tradierWsReady: !!tradier.ws && tradier.ws.readyState === 1
  });
});

/* ================= BACKFILL REST ================= */
// app.get("/api/flow/options_ts", (_, res) => res.json(buffers.options_ts));
// app.get("/api/flow/equity_ts",  (_, res) => res.json(buffers.equity_ts));
// app.get("/api/flow/sweeps",     (_, res) => res.json(buffers.sweeps));
// app.get("/api/flow/blocks",     (_, res) => res.json(buffers.blocks));
// app.get("/api/flow/chains",     (_, res) => res.json(buffers.chains));
app.get("/api/flow/options_ts", (_, res) => res.type("application/json").send(JSON.stringify(buffers.options_ts)));
app.get("/api/flow/equity_ts",  (_, res) => res.type("application/json").send(JSON.stringify(buffers.equity_ts)));
app.get("/api/flow/sweeps",     (_, res) => res.type("application/json").send(JSON.stringify(buffers.sweeps)));
app.get("/api/flow/blocks",     (_, res) => res.type("application/json").send(JSON.stringify(buffers.blocks)));
app.get("/api/flow/chains",     (_, res) => res.type("application/json").send(JSON.stringify(buffers.chains)));

app.get("/health",               (_, res) => res.json({ ok: true }));
app.get("/debug/metrics",        (_req, res) => res.json({ mock: MOCK, count: httpMetrics.length, last5: httpMetrics.slice(-5) }));

/* ================= START ================= */
server.listen(PORT, () => console.log(`HTTP+WS @ :${PORT}  MOCK=${MOCK ? "on" : "off"}`));
