// Didine Fighter online server v2 — hardened (Cloudflare Worker + Durable Object "Room")
// v2.1 (ads): /ads/ssv has its own rate bucket (Google callbacks are no longer throttled by the shared 60/min eco bucket),
//            AdMob key re-fetch is throttled to once/minute, and the ads ledger is purged every 12 h (alarm in __ECON__).
// ------------------------------------------------------------------------------------------------
// Routes
//   WS   /room/CODE            1v1 (default) | ?m=4 (2v2) | ?t=N (create tournament 4-10) | ?j=1 (join tournament)
//   WS   /presence?code=XXXXXX friends-online presence
//   GET  /presence/status?codes=A,B,C
//   POST /auth/anon            issue / refresh an anonymous signed player token  {tok?} -> {pid,tok,exp}
//   POST /iap/verify           verify a Google Play purchase server-side          (Bearer token)
//   POST /iap/ack              the game confirms a consumable grant was applied (token can never grant again)
//   POST /iap/sync             entitlement state (revocations after refunds)      (Bearer token)
//   POST /iap/rtdn             Google Play Real-time Developer Notifications (Pub/Sub push, OIDC verified)
//   GET  /ads/ssv              AdMob rewarded-ad Server-Side Verification callback (ECDSA verified)
//   POST /ads/begin            announce a rewarded ad (server-side timing)       (Bearer token)
//   POST /ads/claim            claim a verified rewarded-ad grant once           (Bearer token)
//   POST /wallet/sync          server-side coin reconciliation {c} -> {c,clamped,ent}  (Bearer token)
//
// Secrets / variables (Cloudflare dashboard -> Worker -> Settings -> Variables):
//   AUTH_SECRET       (secret, >=32 random chars)  enables STRICT mode (signed tokens, tickets, evidence)
//   ALLOW_LEGACY      ("1" = also accept old clients without tokens; use only during rollout)
//   ALLOWED_ORIGINS   (optional, comma list; e.g. "null,https://dhia2001.github.io")
//   GOOGLE_SA_JSON    (secret) Play Developer API service-account JSON (for /iap/*)
//   PLAY_PACKAGE      (default com.didine.fighter)
//   RTDN_AUDIENCE     (URL configured on the Pub/Sub push subscription) and RTDN_SA_EMAIL (push SA e-mail)
//   ADS_LENIENT       ("1" = temporarily grant Android ad rewards without SSV; use until the AdMob SSV URL is configured)
//   ALLOW_SIM_ADS     ("0" = disable the timed simulated ads used by the iPhone/web version)   AD_COINS (default 120)
//   ADMIN_TOKEN (>=24 chars; enables GET /admin/config, a read-only deployment self-check)   WALLET_DAILY_CAP (default 40000 coins/day from non-verified earning)
//   ALLOW_UNBOUND_PURCHASES ("1" = temporarily accept purchases without an obfuscated account id; default: refused)
//   WALLET_RATE (coins/s earned, default 3)  WALLET_BURST (default 5000)  WALLET_FIRST_MAX (default 50000)
//   ADMOB_UNIT_ID     (default ca-app-pub-1189548369540004/2530992549)
// ------------------------------------------------------------------------------------------------

/* ============================== small utilities ============================== */
const AL = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"; // 32 chars -> no modulo bias with bytes
const rnd = (n) => { const b = new Uint8Array(n); crypto.getRandomValues(b); let s = ""; for (let i = 0; i < n; i++) s += AL[b[i] % 32]; return s; };
const clean = (s) => String(s == null ? "" : s).replace(/[<>&"'\u0000-\u001f\u007f‎‏‪-‮⁦-⁩]/g, "").trim().slice(0, 12);
const shuf = (a) => { const b = new Uint8Array(a.length); crypto.getRandomValues(b); for (let i = a.length - 1; i > 0; i--) { const j = b[i] % (i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const rint = (n) => { const b = new Uint32Array(1); crypto.getRandomValues(b); return b[0] % n; };
const enc = new TextEncoder();
const isInt = (v, lo, hi) => Number.isInteger(v) && v >= lo && v <= hi;
const isNum = (v, lo, hi) => typeof v === "number" && Number.isFinite(v) && v >= lo && v <= hi;
const b01 = (v) => (v === 1 || v === true ? 1 : 0);
const GENERIC = /^(لاعب|Player)\s*\d*$/i;

// ---- synchronous SHA-256 / HMAC (so tokens & tickets can be built/verified without async plumbing) ----
const K256 = (() => { const k = []; let n = 2; while (k.length < 64) { let p = true; for (let i = 2; i * i <= n; i++) if (n % i === 0) { p = false; break; } if (p) k.push((Math.cbrt(n) % 1 * 4294967296) >>> 0); n++; } return new Uint32Array(k); })();
const rotr = (x, n) => (x >>> n) | (x << (32 - n));
function sha256(m) {
  const H = new Uint32Array([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]);
  const l = m.length, n = ((l + 9 + 63) >> 6) << 6, b = new Uint8Array(n); b.set(m); b[l] = 0x80;
  const dv = new DataView(b.buffer); dv.setUint32(n - 8, Math.floor(l / 0x20000000)); dv.setUint32(n - 4, (l << 3) >>> 0);
  const w = new Uint32Array(64);
  for (let o = 0; o < n; o += 64) {
    for (let i = 0; i < 16; i++) w[i] = dv.getUint32(o + i * 4);
    for (let i = 16; i < 64; i++) {
      const a = w[i - 15], c = w[i - 2];
      w[i] = (w[i - 16] + (rotr(a, 7) ^ rotr(a, 18) ^ (a >>> 3)) + w[i - 7] + (rotr(c, 17) ^ rotr(c, 19) ^ (c >>> 10))) >>> 0;
    }
    let a = H[0], bb = H[1], c = H[2], d = H[3], e = H[4], f = H[5], g = H[6], h = H[7];
    for (let i = 0; i < 64; i++) {
      const t1 = (h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + w[i]) >>> 0;
      const t2 = ((rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & bb) ^ (a & c) ^ (bb & c))) >>> 0;
      h = g; g = f; f = e; e = (d + t1) >>> 0; d = c; c = bb; bb = a; a = (t1 + t2) >>> 0;
    }
    H[0] += a; H[1] += bb; H[2] += c; H[3] += d; H[4] += e; H[5] += f; H[6] += g; H[7] += h;
  }
  const out = new Uint8Array(32); const od = new DataView(out.buffer); for (let i = 0; i < 8; i++) od.setUint32(i * 4, H[i]); return out;
}
function hmac(key, msg) {
  let k = typeof key === "string" ? enc.encode(key) : key; if (k.length > 64) k = sha256(k);
  const ip = new Uint8Array(64 + msg.length), op = new Uint8Array(96);
  for (let i = 0; i < 64; i++) { const kb = k[i] || 0; ip[i] = kb ^ 0x36; op[i] = kb ^ 0x5c; }
  ip.set(msg, 64); op.set(sha256(ip), 64); return sha256(op);
}
const b64u = (u8) => { let s = ""; for (let i = 0; i < u8.length; i++) s += String.fromCharCode(u8[i]); return btoa(s).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, ""); };
const unb64u = (s) => { s = String(s).replace(/-/g, "+").replace(/_/g, "/"); while (s.length % 4) s += "="; const r = atob(s), u = new Uint8Array(r.length); for (let i = 0; i < r.length; i++) u[i] = r.charCodeAt(i); return u; };
const hex = (u8) => [...u8].map((x) => x.toString(16).padStart(2, "0")).join("");
const sign = (secret, msg) => b64u(hmac(secret, enc.encode(msg)));
const teq = (a, b) => { if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) return false; let r = 0; for (let i = 0; i < a.length; i++) r |= a.charCodeAt(i) ^ b.charCodeAt(i); return r === 0; };
const shortHash = (s) => hex(sha256(enc.encode(String(s)))).slice(0, 24);

/* ---- anonymous player tokens: v1.<pid>.<exp>.<sig> ---- */
const TOKEN_TTL = 60 * 86400 * 1000;
function mkToken(secret, pid, now) { const exp = now + TOKEN_TTL, body = "v1." + pid + "." + exp; return { tok: body + "." + sign(secret, body), exp }; }
function chkToken(secret, tok, now, grace) {
  if (!secret || typeof tok !== "string" || tok.length > 120) return null;
  const p = tok.split("."); if (p.length !== 4 || p[0] !== "v1" || !/^[A-Za-z0-9]{16}$/.test(p[1])) return null;
  const exp = +p[2]; if (!Number.isFinite(exp) || exp + (grace || 0) < now) return null;
  return teq(sign(secret, p[0] + "." + p[1] + "." + p[2]), p[3]) ? { pid: p[1], exp } : null;
}
/* ---- match tickets (tournament match rooms): signed seat assignment ---- */
const TICKET_TTL = 20 * 60 * 1000;
function mkTicket(secret, rm, seat, pid, parent, now) {
  const exp = now + TICKET_TTL, body = ["m1", rm, seat, pid, parent, exp].join("|");
  return b64u(enc.encode(body)) + "." + sign(secret, body);
}
function chkTicket(secret, t, rm, now) {
  if (!secret || typeof t !== "string" || t.length > 200) return null;
  const [b, s] = t.split("."); if (!b || !s) return null;
  let body; try { body = new TextDecoder().decode(unb64u(b)); } catch (e) { return null; }
  if (!teq(sign(secret, body), s)) return null;
  const f = body.split("|"); if (f.length !== 6 || f[0] !== "m1" || f[1] !== rm || !(+f[5] > now)) return null;
  const seat = +f[2]; if (seat !== 1 && seat !== 2) return null;
  return { seat, pid: f[3], parent: f[4] };
}

const CORS = { "access-control-allow-origin": "*", "access-control-allow-headers": "authorization,content-type", "access-control-allow-methods": "GET,POST,OPTIONS", "access-control-max-age": "86400" };
const jres = (obj, status, extra) => new Response(JSON.stringify(obj), { status: status || 200, headers: Object.assign({ "content-type": "application/json", "cache-control": "no-store" }, CORS, extra || {}) });
const ipOf = (req) => shortHash("ip|" + (req.headers.get("CF-Connecting-IP") || req.headers.get("x-forwarded-for") || "0"));
const strictMode = (env) => !!env.AUTH_SECRET && env.ALLOW_LEGACY !== "1";
// Without AUTH_SECRET the server refuses to serve rooms/economy at all (fail-closed). ALLOW_LEGACY=1 is an explicit, local-dev-only opt-out.
const unsafeBoot = (env) => !env.AUTH_SECRET && env.ALLOW_LEGACY !== "1";
const originOK = (env, req) => {
  if (!env.ALLOWED_ORIGINS) return true;
  const o = req.headers.get("Origin"); if (o == null) return true; // native/non-browser clients
  return env.ALLOWED_ORIGINS.split(",").map((s) => s.trim()).includes(o);
};
async function guard(env, key, limit, win, peek) {
  try {
    const r = await env.ROOM.get(env.ROOM.idFromName("__GUARD__")).fetch("https://internal/__g/hit?k=" + encodeURIComponent(key) + "&l=" + limit + "&w=" + win + (peek ? "&p=1" : ""));
    return r.status === 200;            // 429 = over limit, any other status (500, ...) = limiter fault => refuse
  } catch (e) { return false; } // FAIL-CLOSED: if the limiter cannot answer, the request is refused (never let traffic through unchecked)
}
const bearer = (req) => { const h = req.headers.get("authorization") || ""; return h.startsWith("Bearer ") ? h.slice(7).trim() : ""; };

/* ============================== front Worker ============================== */
export default {
  async fetch(request, env) {
    const url = new URL(request.url), p = url.pathname;
    if (request.method === "OPTIONS") return new Response(null, { status: 204, headers: CORS });
    const ip = ipOf(request);

    if (p === "/admin/config") {                                              // read-only self-check of the deployment (only exists if you set a long ADMIN_TOKEN secret)
      if (!env.ADMIN_TOKEN || String(env.ADMIN_TOKEN).length < 24) return jres({ e: "not-found" }, 404);
      if (!(await guard(env, "adm:" + ip, 10, 3600e3))) return jres({ e: "rate" }, 429);
      if (!teq(String(request.headers.get("authorization") || "").replace(/^Bearer /, ""), String(env.ADMIN_TOKEN))) return jres({ e: "auth" }, 401);
      const W = [], f = { auth_secret: !!env.AUTH_SECRET, legacy: env.ALLOW_LEGACY === "1", ads_lenient: env.ADS_LENIENT === "1", sim_ads: env.ALLOW_SIM_ADS !== "0", unbound_purchases: env.ALLOW_UNBOUND_PURCHASES === "1", play_api: !!env.GOOGLE_SA_JSON, rtdn: !!(env.RTDN_AUDIENCE && env.RTDN_SA_EMAIL), origins: !!env.ALLOWED_ORIGINS, admob_unit: !!env.ADMOB_UNIT_ID };
      if (!f.auth_secret) W.push("AUTH_SECRET missing: rooms/economy are refused (503)"); else if (String(env.AUTH_SECRET).length < 32) W.push("AUTH_SECRET shorter than 32 chars");
      if (f.legacy) W.push("ALLOW_LEGACY=1: unauthenticated clients are accepted - REMOVE in production");
      if (f.ads_lenient) W.push("ADS_LENIENT=1: ad rewards without Google SSV - REMOVE in production");
      if (f.unbound_purchases) W.push("ALLOW_UNBOUND_PURCHASES=1: purchases without account binding accepted - remove after legacy restores");
      if (!f.play_api) W.push("GOOGLE_SA_JSON missing: real purchases cannot be verified");
      if (!f.rtdn) W.push("RTDN not configured: refunds/chargebacks are not revoked automatically");
      if (!f.origins) W.push("ALLOWED_ORIGINS not set");
      f.games_link = !!(env.GAMES_CLIENT_ID && env.GAMES_CLIENT_SECRET);
      if (!f.games_link) W.push("info: Google account linking disabled (set GAMES_CLIENT_ID and the GAMES_CLIENT_SECRET secret)");
      if (f.sim_ads) W.push("info: simulated (iPhone/web) ad rewards are enabled (ALLOW_SIM_ADS=0 disables them)");
      return jres({ ok: W.filter((x) => !x.startsWith("info")).length === 0, flags: f, warnings: W });
    }

    if (p === "/auth/anon") {
      if (request.method !== "POST") return jres({ e: "method" }, 405);
      if (!env.AUTH_SECRET) return jres({ e: "auth-disabled" }, 503);
      if (!(await guard(env, "auth:" + ip, 20, 3600e3))) return jres({ e: "rate" }, 429);
      let body = {}; try { body = await request.json(); } catch (e) {}
      const now = Date.now(), old = chkToken(env.AUTH_SECRET, body && body.tok, now, 7 * 86400e3);
      const pid = old ? old.pid : rnd(16), t = mkToken(env.AUTH_SECRET, pid, now);
      return jres({ pid, tok: t.tok, exp: t.exp });
    }
    // Fail-closed boot check: runs BEFORE any route (presence, economy, rooms) is handled.
    if ((p === "/presence" || p === "/presence/status" || p.startsWith("/iap/") || p.startsWith("/ads/") || p.startsWith("/wallet/") || p.startsWith("/stats/") || p.startsWith("/room/")) && unsafeBoot(env)) return jres({ e: "server-not-configured" }, 503);
    if (p === "/presence" || p === "/presence/status") {
      if (p === "/presence/status" && strictMode(env) && !chkToken(env.AUTH_SECRET, bearer(request), Date.now(), 0)) return jres({ e: "auth" }, 401);   // friend-status queries need a signed session
      if (p === "/presence/status" && !(await guard(env, "ps:" + ip, 40, 60e3))) return jres({ e: "rate" }, 429);
      if (p === "/presence/status" && strictMode(env)) { const sa = chkToken(env.AUTH_SECRET, bearer(request), Date.now(), 0); if (sa && !(await guard(env, "psp:" + sa.pid, 30, 60e3))) return jres({ e: "rate" }, 429); }   // per-player budget (anti-enumeration)
      if (p === "/presence" && !(await guard(env, "pw:" + ip, 20, 60e3))) return new Response("rate", { status: 429 });
      return env.ROOM.get(env.ROOM.idFromName("__PRESENCE__")).fetch(request);
    }
    if (p.startsWith("/iap/") || p.startsWith("/ads/") || p.startsWith("/wallet/") || p.startsWith("/stats/")) {
      const okRate = p === "/ads/ssv" ? await guard(env, "ssv:" + ip, 600, 60e3) : await guard(env, "eco:" + ip, 60, 60e3);   // SSV is protected by Google's signature, not by a tight per-IP limit
      if (!okRate) return jres({ e: "rate" }, 429);
      return env.ROOM.get(env.ROOM.idFromName("__ECON__")).fetch(request);
    }
    const m = p.match(/^\/room\/([A-Za-z0-9]{3,8})$/);
    if (!m) return new Response("Didine Fighter server OK");
    if (request.headers.get("Upgrade") !== "websocket") return new Response("Expected WebSocket", { status: 426 });
    if (!originOK(env, request)) return new Response("Forbidden", { status: 403 });
    if (!(await guard(env, "ws:" + ip, 60, 60e3))) return new Response("Too many connections", { status: 429 });
    return env.ROOM.get(env.ROOM.idFromName(m[1].toUpperCase())).fetch(request);
  },
};

/* ============================== validation of relayed messages ============================== */
const TS = [30, 60, 90];
const MAXHIT = 75;            // single hit damage cap (max legit ≈ 34*1.3*1.45)
const HITS_PER_SEC = 12;      // number of hit events per second
const DMG_PER_SEC = 160;      // total damage per second (multi-hit supers are ~90 in 0.2s)
const HOLD_MS = 12000;
const TOUR_HOLD_MS = 25000;

/* ============================== Durable Object ============================== */
export class Room {
  constructor(state, env) {
    this.state = state; this.env = env;
    this.cap = 2;
    this.slots = new Map();   // slot -> WebSocket
    this.pids = new Map();    // slot -> player id (STRICT) / "L"+random (legacy)
    this.holds = new Map();   // slot -> timer (reconnect grace)
    this.tks = new Map();     // slot -> rotating reconnect token
    this.tm = false; this.started = false; this.pl = new Map(); this.rounds = []; this.ri = 0; this.tok = ""; this.champ = null;
    this.timers = new Map(); this.names = null; this.lg = false; this.res = []; this.pts = null; this.nL = 0;
    this.mt = null;           // match-room metadata (tournament matches)
    this.ev = null;           // match evidence recorded by the server
    this.fight = null;        // 1v1 combat-validation context
    this.restored = state.blockConcurrencyWhile ? state.blockConcurrencyWhile(() => this.restore()) : null;
  }
  get secret() { return this.env.AUTH_SECRET || ""; }
  get strict() { return strictMode(this.env); }

  broadcast(obj, except) { const s = JSON.stringify(obj); for (const [k, w] of this.slots) if (k !== except) { try { w.send(s); } catch (e) {} } }
  send(slot, obj) { const w = this.slots.get(slot); if (w) { try { w.send(JSON.stringify(obj)); } catch (e) {} } }

  /* ---------------- persistence (tournaments survive a Worker restart) ---------------- */
  persist() {
    if (!this.tm || !this.state.storage) return;
    try {
      this.state.storage.put("tour", JSON.stringify({
        cap: this.cap, started: this.started, pl: [...this.pl], rounds: this.rounds, ri: this.ri, tok: this.tok, champ: this.champ, names: this.names,
        lg: this.lg, nL: this.nL, res: this.res, pts: this.pts ? [...this.pts] : null, pids: [...this.pids], tks: [...this.tks],
      }));
    } catch (e) {}
  }
  async restore() {
    try {
      const raw = this.state.storage && (await this.state.storage.get("tour"));
      if (!raw) return;
      const o = JSON.parse(raw);
      if (!o.started || o.champ != null) { await this.state.storage.delete("tour"); return; }
      this.tm = true; this.cap = o.cap; this.started = true; this.pl = new Map(o.pl); this.rounds = o.rounds; this.ri = o.ri; this.tok = o.tok;
      this.champ = o.champ; this.names = o.names; this.lg = o.lg; this.nL = o.nL; this.res = o.res; this.pts = o.pts ? new Map(o.pts) : null;
      this.pids = new Map(o.pids); this.tks = new Map(o.tks);
      // sockets are gone after a restart: keep every seat on hold so players can reconnect with their token
      for (const s of this.pl.keys()) this.holdSeat(s, TOUR_HOLD_MS * 2, null);
    } catch (e) {}
  }

  /* ---------------- tournament ---------------- */
  host() { let h = 0; for (const k of this.pl.keys()) if (this.slots.has(k) && (!h || k < h)) h = k; if (!h) for (const k of this.slots.keys()) if (!h || k < h) h = k; return h; }
  plObj() { const o = {}; if (this.names) Object.assign(o, this.names); for (const [k, v] of this.pl) o[k] = v; return o; }
  lobby() { this.broadcast({ t: "lobby", pl: this.plObj(), cap: this.cap, host: this.host() }); }
  here(s) { return this.slots.has(s); }
  standings() {
    const wins = new Map(); for (const [k, v] of this.pts || []) wins.set(k, v.w);
    const arr = [...(this.pts || new Map())].map(([s, v]) => {
      let bh = 0; for (const [w, l] of this.res) if (w === s) bh += wins.get(l) || 0;
      return { s, p: v.p, w: v.w, l: v.l, bh, r: Math.random() };
    });
    arr.sort((x, y) => y.p - x.p || y.w - x.w || y.bh - x.bh || x.r - y.r);
    return arr.map(({ s, p, w, l }) => ({ s, p, w, l }));
  }
  setW(m, w) {
    if (m.w != null) return;
    m.w = w;
    if (this.lg && !m.fin && w != null) {
      const l = w === m.a ? m.b : m.a;
      const a = this.pts.get(w); if (a) { a.p += 3; a.w++; }
      const b = this.pts.get(l); if (b) b.l++;
      this.res.push([w, l]);
    }
  }
  bracket() {
    this.broadcast({ t: "br", lg: this.lg ? 1 : 0, nL: this.nL, st: this.lg ? this.standings() : undefined, rounds: this.rounds.map((r) => r.map((m) => ({ a: m.a, b: m.b, w: m.w, rm: m.rm }))), ri: this.ri, pl: this.plObj() });
    this.persist();
  }
  startTour() {
    const ids = shuf([...this.pl.keys()]);
    const arr = ids.slice(); if (arr.length % 2) arr.push(null);
    const k = arr.length, rounds = [];
    for (let r = 0; r < k - 1; r++) {
      const rd = [];
      for (let i = 0; i < k / 2; i++) { const x = arr[i], y = arr[k - 1 - i]; if (x != null && y != null) rd.push({ a: x, b: y, w: null, rep: {}, rm: "", try: 0 }); }
      rounds.push(rd);
      arr.splice(1, 0, arr.pop());
    }
    this.lg = true; this.nL = rounds.length; this.rounds = rounds; this.res = [];
    this.names = this.plObj();
    this.pts = new Map(ids.map((i) => [i, { p: 0, w: 0, l: 0 }]));
    this.started = true;
    this.tok = rnd(3);
    this.ri = 0;
    this.runRound();
  }
  mkRm(m, i) { return "T" + this.tok + this.ri + i + (m.try ? "XYZ"[m.try - 1] : ""); }
  runRound() {
    const r = this.rounds[this.ri];
    r.forEach((m, i) => { if (m.w == null) this.startMatch(m, i); });
    this.bracket();
    this.checkRound();
  }
  startMatch(m, i) {
    if (!this.here(m.a) && !this.here(m.b)) { this.setW(m, rint(2) ? m.a : m.b); return; }
    if (!this.here(m.a)) { this.setW(m, m.b); return; }
    if (!this.here(m.b)) { this.setW(m, m.a); return; }
    m.rep = {}; m.rm = this.mkRm(m, i); m.t0 = Date.now();
    const now = Date.now(), parent = this.code || "";
    const tt = (seat, slot) => (this.secret ? mkTicket(this.secret, m.rm, seat, this.pids.get(slot) || "", parent, now) : undefined);
    this.send(m.a, { t: "m", rm: m.rm, o: m.b, tt: tt(1, m.a) });
    this.send(m.b, { t: "m", rm: m.rm, o: m.a, tt: tt(2, m.b) });
    clearTimeout(this.timers.get(m.rm)); clearTimeout(this.timers.get(m.rm + "n"));
    // Safety net: a match that never reports is decided by evidence (or at random) after 8 minutes.
    this.timers.set(m.rm, setTimeout(() => this.settle(m, true).catch(() => {}), 8 * 60 * 1000));
    // No-show: if one side never even connected to the match room, the other side wins after 90 s.
    if (this.secret) this.timers.set(m.rm + "n", setTimeout(() => this.settle(m, false).catch(() => {}), Number(this.env.NOSHOW_MS) || 90 * 1000));
  }
  resolve(m, w) {
    if (m.w != null) return;
    this.setW(m, w);
    clearTimeout(this.timers.get(m.rm)); this.timers.delete(m.rm); clearTimeout(this.timers.get(m.rm + "n")); this.timers.delete(m.rm + "n");
    this.bracket();
    this.checkRound();
  }
  checkRound() {
    const r = this.rounds[this.ri];
    if (!r || r.some((m) => m.w == null)) return;
    if (this.ri < this.nL - 1) { this.ri++; this.runRound(); return; }
    if (this.ri === this.nL - 1) {
      const st = this.standings();
      let top = st.filter((x) => this.here(x.s)).slice(0, 2);
      if (top.length < 2) top = st.slice(0, 2);
      this.rounds.push([{ a: top[0].s, b: top[1].s, w: null, rep: {}, rm: "", try: 0, fin: 1 }]);
      this.ri++; this.runRound(); return;
    }
    this.champ = r[0].w; this.bracket(); this.broadcast({ t: "champ", w: this.champ });
    try { this.state.storage && this.state.storage.delete("tour"); } catch (e) {}
  }
  /* server-side evidence from the match room (STRICT mode only) */
  async evid(mt) {
    if (!this.secret || !mt.rm) return null;
    try {
      const r = await this.env.ROOM.get(this.env.ROOM.idFromName(mt.rm)).fetch("https://internal/__ev?rm=" + mt.rm, { headers: { "x-int": sign(this.secret, "ev|" + mt.rm) } });
      if (!r.ok) return null; return await r.json();
    } catch (e) { return null; }
  }
  /* who does the evidence say won?  A player's own telemetry (hp reaching 0, once per round) is an admission of a lost round. */
  verdict(mt, ev) {
    if (!ev || !ev.d) return null;
    const WN = 2, da = ev.d["1"] | 0, db = ev.d["2"] | 0;
    if (da >= WN && db < WN) return mt.b; if (db >= WN && da < WN) return mt.a; return null;
  }
  /* decide a match from reports + evidence.  final=true is the 8-minute safety net. */
  async settle(mt, final) {
    if (mt.w != null || !this.started) return;
    const A = mt.a, B = mt.b, ra = mt.rep[A], rb = mt.rep[B];
    const ev = await this.evid(mt);
    if (mt.w != null) return;
    // 1) a concession is always trusted
    // (a stats credit needs the server's OWN evidence to agree with the result: verdict(), i.e. the loser really lost 2 rounds)
    const v0 = this.verdict(mt, ev);
    if (ra && ra.w === 0) { if (v0 === B) this.award(mt, B); return this.resolve(mt, B); }
    if (rb && rb.w === 0) { if (v0 === A) this.award(mt, A); return this.resolve(mt, A); }
    // 2) evidence recorded by the server beats any claim
    const v = v0; if (v != null) { this.award(mt, v); return this.resolve(mt, v); }
    // 3) no-show / walk-over evidence. "Never connected" only counts once the no-show window has really elapsed
    //    (otherwise a player could claim a walk-over the instant the match is announced); "left the room" counts at once.
    const nsw = Number(this.env.NOSHOW_MS) || 90 * 1000, waited = Date.now() - (mt.t0 || 0) >= nsw - 50;
    const out = (seat) => !!(ev && (ev.left[seat] || (!ev.conn[seat] && (waited || final))));
    if (ev) {
      if (out("2") && !out("1") && ev.conn["1"]) return this.resolve(mt, A);
      if (out("1") && !out("2") && ev.conn["2"]) return this.resolve(mt, B);
      if (!ev.conn["1"] && !ev.conn["2"] && final) return this.resolve(mt, rint(2) ? A : B);
    }
    // 4) claims
    const ca = ra && ra.w === 1, cb = rb && rb.w === 1;
    if (ca && cb) {                       // both claim victory but the evidence is inconclusive: replay (max 3), then random
      if (mt.try >= 3) return this.resolve(mt, rint(2) ? A : B);
      clearTimeout(this.timers.get(mt.rm)); this.timers.delete(mt.rm); clearTimeout(this.timers.get(mt.rm + "n")); this.timers.delete(mt.rm + "n");
      mt.try++; mt.rep = {}; const i = this.rounds[this.ri].indexOf(mt); this.startMatch(mt, i); this.bracket(); return;
    }
    if (ca || cb) {
      const who = ca ? A : B, r = ca ? ra : rb, other = ca ? B : A;
      if (!ev) return this.resolve(mt, who);                                  // legacy mode: accept after the 20 s grace
      const oseat = ca ? "2" : "1";
      if (r.ff) { if (!this.here(other) || out(oseat)) return this.resolve(mt, who); return; }   // forfeit claims need proof (left the room / absent past the no-show window)
      if (ev.rd >= 2 && ev.ready) return this.resolve(mt, who);                // a played match, opponent silent, own telemetry clean
      return;                                                                  // a "win" with no real fight behind it is ignored
    }
    if (final) {                                                              // nobody reported: fall back on telemetry, else random
      const da = ev ? ev.d["1"] | 0 : 0, db = ev ? ev.d["2"] | 0 : 0;
      return this.resolve(mt, da < db ? A : db < da ? B : (rint(2) ? A : B));
    }
  }
  /* achievements/stats: ONLY a match that the server itself decided from its own evidence (the loser's two lost rounds, path 2 of settle) is credited.
     Concessions, walk-overs, no-shows, forfeits, random/replayed decisions and unproven claims are never credited. */
  award(mt, w) {
    try {
      if (!this.secret) return;
      const l = w === mt.a ? mt.b : mt.a, wp = this.pids.get(w), lp = this.pids.get(l);
      if (!wp || !lp || wp === lp || wp[0] === "~" || lp[0] === "~") return;
      const key = String(mt.rm) + ":" + (mt.try | 0);
      this.env.ROOM.get(this.env.ROOM.idFromName("__ECON__")).fetch("https://internal/stats/award", { method: "POST", headers: { "x-int": sign(this.secret, "aw|" + key + "|" + wp + "|" + lp), "content-type": "application/json" }, body: JSON.stringify({ k: key, w: wp, l: lp }) }).catch(() => {});
    } catch (e) {}
  }
  report(slot, m) {
    const r = this.rounds[this.ri];
    if (!this.started || !r) return;
    const i = r.findIndex((x) => x.rm === m.rm && x.w == null);
    if (i < 0) return;
    const mt = r[i];
    if (slot !== mt.a && slot !== mt.b) return;
    const first = !mt.rep[slot];
    if (!first) return;                                       // one report per player per match attempt (no re-sending / overwriting)
    mt.rep[slot] = { w: m.w ? 1 : 0, ff: m.ff ? 1 : 0 };
    const other = slot === mt.a ? mt.b : mt.a;
    if (mt.rep[slot].w === 0 || mt.rep[other]) { this.settle(mt, false).catch(() => {}); return; }
    // one claim so far: re-evaluate after 20 s if the other side stays silent
    clearTimeout(this.timers.get(mt.rm));
    this.timers.set(mt.rm, setTimeout(() => this.settle(mt, false).catch(() => {}), Number(this.env.CLAIM_MS) || 20000));
  }
  tourGone(slot) {
    this.pl.delete(slot);
    if (!this.started) { this.lobby(); return; }
    const r = this.rounds[this.ri];
    if (r) r.forEach((m) => {
      if (m.w == null && (m.a === slot || m.b === slot)) {
        const o = m.a === slot ? m.b : m.a;
        if (o != null && this.here(o)) this.resolve(m, o);
        else this.resolve(m, o == null ? slot : (rint(2) ? m.a : m.b));
      }
    });
    this.persist();
  }
  tmsg(slot, server, m, ctx) {
    if (m.t === "join") {
      if (this.started || ctx.joined) return;
      let n = clean(m.n) || "لاعب";
      if (this.strict && (n.length < 2 || GENERIC.test(n))) { try { server.send(JSON.stringify({ t: "rej", r: "name" })); } catch (e) {} return; }
      const low = new Set([...this.pl.values()].map((v) => v.n.toLowerCase()));
      for (let k = 2; low.has(n.toLowerCase()) && k < 20; k++) n = n.slice(0, 12 - String(k).length) + k;   // no duplicate/impersonated names
      ctx.joined = true;
      this.pl.set(slot, { n, c: isInt(m.c, 0, 63) ? m.c : 0, l: isInt(m.l, 1, 10) ? m.l : 1 });
      this.lobby();
    } else if (m.t === "go") {
      if (this.started || slot !== this.host() || this.pl.size < 4) return;   // only the host (lowest seated slot) can start
      this.startTour();
    } else if (m.t === "sync") {                                              // a reconnected player asks for the bracket and (if needed) its open match
      if (!this.started) return;
      this.bracket();
      if (m.need) {
        const r = this.rounds[this.ri], mt = r && r.find((x) => x.w == null && x.rm && (x.a === slot || x.b === slot));
        if (mt) { const seat = mt.a === slot ? 1 : 2, o = seat === 1 ? mt.b : mt.a; this.send(slot, { t: "m", rm: mt.rm, o, tt: this.secret ? mkTicket(this.secret, mt.rm, seat, this.pids.get(slot) || "", this.code || "", Date.now()) : undefined }); }
      }
    } else if (m.t === "res") {
      if (typeof m.rm === "string" && /^[A-Z0-9]{3,8}$/.test(m.rm) && (m.w === 0 || m.w === 1 || m.w === true || m.w === false)) this.report(slot, { rm: m.rm, w: b01(m.w), ff: b01(m.ff) });
    }
  }

  /* ---------------- match evidence / combat validation (1v1) ---------------- */
  initFight() { this.fight = { rd: { 1: 0, 2: 0 }, ts: { 1: 0, 2: 0 }, hp: { 1: 100, 2: 100 }, hits: [], dmg: { 1: 0, 2: 0 }, t0: { 1: 0, 2: 0 }, seq: { 1: 0, 2: 0 }, lastRm: {}, lastE: {} }; }
  evidence() {
    const e = this.ev; if (!e) return { ready: false, rd: 0, d: { 1: 0, 2: 0 }, conn: {}, left: {} };
    const bothS = !!(e.s[1] && e.s[2]);
    return { ready: bothS, rd: Math.max(e.maxRd[1], e.maxRd[2]), d: { 1: e.dead[1].size, 2: e.dead[2].size }, conn: { 1: !!e.conn[1], 2: !!e.conn[2] }, left: { 1: !!e.left[1], 2: !!e.left[2] }, t: e.t0 ? Math.round((Date.now() - e.t0) / 1000) : 0 };
  }
  /* returns a sanitised message to relay, or null to drop */
  vmsg(m, slot, ctx) {
    const f = this.fight || (this.initFight(), this.fight), now = Date.now();
    switch (m.t) {
      case "c": {
        if (!isInt(m.c, 0, 63)) return null;
        const o = { t: "c", c: m.c, l: isInt(m.l, 1, 10) ? m.l : 1, n: clean(m.n) };
        if (isInt(m.v, 0, 255)) o.v = m.v; return o;
      }
      case "i": {
        const o = { t: "i", l: b01(m.l), r: b01(m.r), j: b01(m.j), b: b01(m.b) };
        if (m.p) o.p = 1; if (m.k) o.k = 1; if (m.s) o.s = 1; if (m.h) o.h = 1; return o;
      }
      case "s": {
        if (!isInt(m.rd, 0, 99) || !isNum(m.x, -300, 1100) || !isNum(m.y, -400, 700) || !isNum(m.vx, -5000, 5000) || !isNum(m.vy, -5000, 5000) || !isNum(m.hp, 0, 100) || !isNum(m.e, 0, 200)) return null;
        if (m.rd < f.rd[slot]) return null;                                  // stale / replayed state from an older round
        let hp = m.hp;
        if (m.rd === f.rd[slot] && f.ts[slot]) {                             // hp cannot refill faster than game rules allow
          const dt = Math.min(5, (now - f.ts[slot]) / 1000), lim = f.hp[slot] + 35 + 20 * dt;
          if (hp > lim) hp = lim;
        }
        if (m.rd !== f.rd[slot]) { f.rd[slot] = m.rd; f.dmg[slot] = 0; f.t0[slot] = now; }
        {                                                                    // anti-immortality: hp cannot stay above what credited damage allows (block keeps >=10% of a hit; heals are time-limited)
          const el = Math.min(120, (now - (f.t0[slot] || now)) / 1000), ceil = 100 - 0.1 * (f.dmg[slot] || 0) + 35 + 3 * el;
          if (hp > ceil) hp = Math.max(0, ceil);
        }
        f.hp[slot] = hp; f.ts[slot] = now;
        const o = { t: "s", rd: m.rd, x: m.x, y: m.y, vx: m.vx, vy: m.vy, hp, e: m.e };
        if (slot === 1 && isNum(m.tm, 0, 400)) o.tm = m.tm;                  // only slot 1 owns the round clock
        if (this.ev) {                                                       // evidence: a player reporting hp 0 admits losing that round
          const e = this.ev; e.s[slot] = 1; if (!e.t0) e.t0 = now; if (m.rd > e.maxRd[slot]) e.maxRd[slot] = m.rd;
          if (hp <= 0 && m.rd >= 1) e.dead[slot].add(m.rd);
        }
        return o;
      }
      case "h": {                                                            // attacker-reported damage (1v1 only), the victim applies it => must be bounded
        if (this.cap !== 2) return null;
        const o = slot === 1 ? 2 : 1;
        if (!f.ts[1] || !f.ts[2] || now - f.ts[1] > 4000 || now - f.ts[2] > 4000 || f.rd[1] !== f.rd[2] || f.rd[1] < 1) return null;   // only inside a live round
        if (!isNum(m.d, 0.1, 1e6)) return null;           // absurd values are clamped below, not trusted
        let d = Math.min(m.d, MAXHIT);
        f.hits = f.hits.filter((h) => now - h.t < 1000);
        const mine = f.hits.filter((h) => h.s === slot);
        if (mine.length >= HITS_PER_SEC) return null;
        const spent = mine.reduce((a, h) => a + h.d, 0); if (spent >= DMG_PER_SEC) return null;
        d = Math.min(d, DMG_PER_SEC - spent); f.hits.push({ t: now, s: slot, d });
        f.dmg[o] = (f.dmg[o] || 0) + d;                                     // damage credited against the victim this round
        return { t: "h", d: Math.round(d * 10) / 10, s: b01(m.s), k: b01(m.k) };
      }
      case "rm": {
        if (now - (f.lastRm[slot] || 0) < 400) return null; f.lastRm[slot] = now;
        // the round accounting is reset only for a MUTUAL rematch; a lone "rm" is relayed but must not refill an attacker's hp ceiling
        f.rmAt = f.rmAt || {}; f.rmAt[slot] = now; const oth = slot === 1 ? 2 : 1;
        if (f.rmAt[oth] && now - f.rmAt[oth] < 30000) { f.rmAt = {}; f.rd = { 1: 0, 2: 0 }; f.ts = { 1: 0, 2: 0 }; f.hp = { 1: 100, 2: 100 }; f.dmg = { 1: 0, 2: 0 }; f.t0 = { 1: 0, 2: 0 }; }
        return { t: "rm" };
      }
      case "e": { if (!isInt(m.i, 0, 31) || now - (f.lastE[slot] || 0) < 250) return null; f.lastE[slot] = now; return { t: "e", i: m.i }; }
      case "cfg": {
        if (slot !== 1) return null;                                          // only the room creator sets the rules
        if (this.mt) return { t: "cfg", w: 2, s: 60, a: -1 };                 // tournament matches: fixed server rules
        return { t: "cfg", w: [1, 2, 3].includes(m.w) ? m.w : 2, s: TS.includes(m.s) ? m.s : 60, a: isInt(m.a, -1, 7) ? m.a : -1 };
      }
      default: return null;
    }
  }

  /* ---------------- presence ---------------- */
  async presenceWS(request) {
    if (request.headers.get("Upgrade") !== "websocket") return new Response("Expected WebSocket", { status: 426 });
    if (!originOK(this.env, request)) return new Response("Forbidden", { status: 403 });
    const q = new URL(request.url).searchParams;
    const code = String(q.get("code") || "").toUpperCase();
    if (!/^[A-Z0-9]{6}$/.test(code)) return new Response("bad code", { status: 400 });
    let owner = "";
    if (this.strict) {
      const a = chkToken(this.secret, q.get("a"), Date.now(), 0); if (!a) return new Response("auth", { status: 401 });
      owner = a.pid;
      // a friend code is bound to the first player that claims it, nobody else can hijack/spoof it
      const key = "pc:" + code, cur = await this.state.storage.get(key), nw = Date.now(), TTL = 60 * 864e5;
      if (cur && cur.pid !== owner && nw - cur.t < TTL) return new Response("taken", { status: 409 });
      if (!cur || cur.pid !== owner) {                                         // new (or expired-and-reclaimed) code: at most 3 live codes per player
        const lk = "pm:" + owner, live = [];
        for (const c of ((await this.state.storage.get(lk)) || [])) { if (c === code) continue; const r = await this.state.storage.get("pc:" + c); if (r && r.pid === owner && nw - r.t < TTL) live.push(c); }
        if (live.length >= 3) return new Response("too many codes", { status: 429 });
        live.push(code); await this.state.storage.put(lk, live);
        await this.state.storage.put(key, { pid: owner, t: nw });
      } else if (nw - cur.t > 864e5) await this.state.storage.put(key, { pid: owner, t: nw });   // keep an active code alive
    }
    const pair = new WebSocketPair();
    const client = pair[0], server = pair[1];
    server.accept();
    if (!this.presence) this.presence = new Map();
    const old = this.presence.get(code);
    if (old && old.ws) { try { old.ws.close(1000, "replaced"); } catch (e) {} }
    this.presence.set(code, { ws: server, last: Date.now() });
    let n = 0, w0 = Date.now();
    server.addEventListener("message", (ev) => {
      const now = Date.now(); if (now - w0 > 10000) { w0 = now; n = 0; } if (++n > 20) { try { server.close(1008, "rate"); } catch (e) {} return; }
      const e = this.presence.get(code); if (e && e.ws === server) e.last = now;
    });
    const cleanup = () => { const e = this.presence.get(code); if (e && e.ws === server) this.presence.delete(code); };
    server.addEventListener("close", cleanup);
    server.addEventListener("error", cleanup);
    return new Response(null, { status: 101, webSocket: client });
  }
  presenceStatus(request) {
    const q = new URL(request.url).searchParams;
    const codes = (q.get("codes") || "").split(",").map((s) => s.trim().toUpperCase()).filter((c) => /^[A-Z0-9]{6}$/.test(c)).slice(0, 60);
    const now = Date.now(), out = {};
    for (const c of codes) { const e = this.presence && this.presence.get(c); out[c] = !!(e && now - e.last < 40000); }
    return jres(out);
  }

  /* ---------------- seats / holds ---------------- */
  holdSeat(slot, ms, server) {
    clearTimeout(this.holds.get(slot));
    this.holds.set(slot, setTimeout(() => {
      this.holds.delete(slot);
      if (server && this.slots.get(slot) !== server) return;
      this.slots.delete(slot); this.pids.delete(slot); this.tks.delete(slot);
      if (this.ev) this.ev.left[slot] = 1;
      if (this.tm) { this.tourGone(slot); this.lobbyIfNeeded(); return; }
      this.broadcast({ t: "left", f: slot });
      this.broadcast({ t: "n", n: this.slots.size, cap: this.cap });
    }, ms));
  }
  lobbyIfNeeded() { if (!this.started) this.lobby(); }

  /* ---------------- WebSocket entry ---------------- */
  async fetch(request) {
    const url = new URL(request.url), p = url.pathname;
    if (this.restored) await this.restored;
    if (p === "/__g/hit") return this.guardHit(url);
    if (p === "/__ev") return this.evidenceReq(request, url);
    if (p === "/presence/status") return this.presenceStatus(request);
    if (p === "/presence") return this.presenceWS(request);
    if (p.startsWith("/iap/") || p.startsWith("/ads/") || p.startsWith("/wallet/") || p.startsWith("/stats/")) return this.econ(request, url);
    if (request.headers.get("Upgrade") !== "websocket") return new Response("Expected WebSocket", { status: 426 });
    return this.roomWS(request, url);
  }
  guardHit(url) {
    const k = url.searchParams.get("k") || "", l = +url.searchParams.get("l") || 60, w = +url.searchParams.get("w") || 60000, now = Date.now();
    if (!this.gm) this.gm = new Map();
    let e = this.gm.get(k); if (!e || now - e.t > w) { e = { t: now, n: 0 }; this.gm.set(k, e); }
    if (url.searchParams.get("p") !== "1") e.n++;
    if (this.gm.size > 20000) { for (const [kk, v] of this.gm) if (now - v.t > 3600e3) this.gm.delete(kk); if (this.gm.size > 20000) this.gm.clear(); }
    return new Response(null, { status: (url.searchParams.get("p") === "1" ? e.n >= l : e.n > l) ? 429 : 200 });
  }
  evidenceReq(request, url) {
    const rm = url.searchParams.get("rm") || "";
    if (!this.secret || !teq(request.headers.get("x-int") || "", sign(this.secret, "ev|" + rm))) return new Response("no", { status: 403 });
    return jres(this.evidence());
  }

  async roomWS(request, url) {
    const q = url.searchParams, code = p3(url.pathname).toUpperCase(), now = Date.now(), ip = ipOf(request);
    if (!originOK(this.env, request)) return new Response("Forbidden", { status: 403 });
    const strict = this.strict;
    let pid = "";
    if (strict) {
      const a = chkToken(this.secret, q.get("a"), now, 0);
      if (!a) return new Response("Unauthorized", { status: 401 });
      pid = a.pid;
    } else if (this.secret) {
      const a = chkToken(this.secret, q.get("a"), now, 0); pid = a ? a.pid : "";
    }
    if (!pid) pid = "~L" + rnd(8);               // legacy (unauthenticated) client: ephemeral id, never matches a real one
    if (!(await guard(this.env, "fj:" + ip, 25, 600e3, true))) return new Response("Too many failed attempts", { status: 429 });   // blocks room-code guessing
    const reject = async (status, msg) => { await guard(this.env, "fj:" + ip, 25, 600e3); return new Response(msg, { status }); };

    const idle = this.slots.size === 0 && this.holds.size === 0 && !(this.started && this.champ == null);
    const tt = q.get("tt");
    let tick = null;
    if (strict && tt) { tick = chkTicket(this.secret, tt, code, now); if (!tick || tick.pid !== pid) return reject(403, "Bad ticket"); }
    if (this.mt && !tick && strict) return reject(403, "Match room");

    if (idle) {
      // The first player in an empty room decides the room type and size.
      this.tm = false; this.started = false; this.pl = new Map(); this.rounds = []; this.champ = null; this.names = null; this.lg = false; this.res = []; this.pts = null; this.nL = 0;
      for (const h of this.holds.values()) clearTimeout(h); this.holds.clear(); this.tks.clear(); this.pids.clear(); this.mt = null; this.ev = null; this.fight = null;
      const t = parseInt(q.get("t"), 10), creating = q.get("c") === "1" || (t >= 4 && t <= 10), isQM = /^QM[1-8]$/.test(code);
      if (strict && !creating && !isQM && !tick) return reject(404, "No such room");      // joining a room that does not exist (code guessing)
      if (strict && tick) { this.mt = { parent: tick.parent }; this.ev = { s: {}, maxRd: { 1: 0, 2: 0 }, dead: { 1: new Set(), 2: new Set() }, conn: {}, left: {}, t0: 0 }; }
      if (t >= 4 && t <= 10) { this.tm = true; this.cap = t; this.code = code; }
      else if (q.get("j") === "1") return new Response("No tournament", { status: 404 });
      else this.cap = q.get("m") === "4" ? 4 : 2;
      if (!this.mt && !this.tm && this.cap === 2) this.initFight();
      this.code = code;
    } else if (q.get("j") === "1" && !this.tm) {
      return reject(404, "Not a tournament");
    }
    if (this.tm && this.started && !q.get("rs")) return new Response("Tournament already started", { status: 403 });

    // ----- seat selection -----
    let slot = 0, rejoin = false;
    const rs = parseInt(q.get("rs"), 10), k = q.get("k") || "";
    const samePid = (s) => this.pids.get(s) === pid || (pid[0] === "~" && String(this.pids.get(s) || "")[0] === "~");   // legacy clients have no stable id
    if (rs >= 1 && rs <= this.cap && this.tks.has(rs) && teq(this.tks.get(rs), k) && samePid(rs)) {
      if (this.holds.has(rs) || this.slots.has(rs)) {                       // valid reconnect (also replaces a half-dead old socket)
        slot = rs; rejoin = true;
        clearTimeout(this.holds.get(rs)); this.holds.delete(rs);
        const old = this.slots.get(rs); if (old) { this.slots.delete(rs); try { old.close(1000, "replaced"); } catch (e) {} }
      }
    } else if (q.get("rs")) { await guard(this.env, "fj:" + ip, 25, 600e3); }
    if (!slot && tick) {                                                      // ticket = fixed seat; the same player may take over a stale socket / held seat
      const s = tick.seat;
      if (this.slots.has(s) || this.holds.has(s)) {
        if (this.pids.get(s) !== pid) return reject(403, "Seat taken");
        slot = s; rejoin = true; clearTimeout(this.holds.get(s)); this.holds.delete(s);
        const old = this.slots.get(s); if (old) { this.slots.delete(s); try { old.close(1000, "replaced"); } catch (e) {} }
      } else slot = s;
    } else if (!slot) for (let i = 1; i <= this.cap; i++) if (!this.slots.has(i) && !this.holds.has(i)) { slot = i; break; }
    if (!slot) return new Response("Room full", { status: 403 });
    if (this.tm && this.started && !rejoin) return new Response("Tournament already started", { status: 403 });
    const tk = rnd(16);                                                      // token rotates on every (re)connect: a stolen/old one is useless
    this.tks.set(slot, tk); this.pids.set(slot, pid);

    const pair = new WebSocketPair();
    const client = pair[0], server = pair[1];
    server.accept();
    this.slots.set(slot, server);
    if (this.ev) { this.ev.conn[slot] = 1; delete this.ev.left[slot]; }
    const ctx = { win: now, cnt: 0, flood: 0, bad: 0, bw: now, joined: false };

    setTimeout(() => {
      try { server.send(JSON.stringify({ t: "hello", slot, cap: this.cap, tm: this.tm ? 1 : 0, tk, rj: rejoin ? 1 : 0 })); } catch (e) {}
      if (rejoin) {
        this.broadcast({ t: "back", f: slot }, slot);
        if (this.tm) { this.lobbyIfNeeded(); if (this.started) this.bracket(); }
        return;
      }
      if (this.tm) return;
      this.broadcast({ t: "n", n: this.slots.size, cap: this.cap });
      if (this.slots.size === this.cap) this.broadcast({ t: "start" });
    }, 0);

    server.addEventListener("message", (ev) => {
      const t = Date.now();
      if (t - ctx.win > 1000) { ctx.win = t; ctx.cnt = 0; }
      if (++ctx.cnt > 90) { if (ctx.cnt === 91 && ++ctx.flood >= 3) try { server.close(1008, "flood"); } catch (e) {} return; }
      if (typeof ev.data !== "string") { try { server.close(1003, "text only"); } catch (e) {} return; }
      if (ev.data.length > 2000) { if (ev.data.length > 16000) try { server.close(1009, "too big"); } catch (e) {} return; }
      if (ev.data.length < 2) return;
      let m; try { m = JSON.parse(ev.data); } catch (e) { return bad(); }
      if (!m || typeof m !== "object" || Array.isArray(m) || typeof m.t !== "string") return bad();
      if (m.t === "bye") { ctx.bye = true; return; }
      if (m.t === "p") { try { server.send(JSON.stringify({ t: "q", ts: isNum(m.ts, 0, 4e12) ? m.ts : 0 })); } catch (e) {} return; }
      if (this.slots.get(slot) !== server) return;                           // a replaced (stale) socket can no longer act
      if (this.tm) { this.tmsg(slot, server, m, ctx); return; }
      const o = this.vmsg(m, slot, ctx);
      if (!o) { if (!["h", "rm", "e", "s"].includes(m.t)) bad(); return; }
      o.f = slot;                                                            // sender slot is set by the server, never trusted from the client
      this.broadcast(o, slot);
    });
    const bad = () => { const t = Date.now(); if (t - ctx.bw > 60000) { ctx.bw = t; ctx.bad = 0; } if (++ctx.bad > 40) try { server.close(1008, "protocol"); } catch (e) {} };

    const gone = () => {
      if (this.slots.get(slot) !== server || this.holds.has(slot)) return;
      const inGame = this.tm ? this.started : this.slots.size === this.cap;
      if (!ctx.bye && inGame) {
        // Connection dropped in the middle of a game: keep the seat so the player can reconnect with the rotating token.
        this.broadcast({ t: "hold", f: slot }, slot);
        this.holdSeat(slot, Number(this.env.HOLD_MS) || (this.tm ? TOUR_HOLD_MS : HOLD_MS), server);
        return;
      }
      this.slots.delete(slot); this.pids.delete(slot); this.tks.delete(slot);
      if (this.ev) this.ev.left[slot] = 1;
      if (this.tm) { this.tourGone(slot); this.lobbyIfNeeded(); return; }
      this.broadcast({ t: "left", f: slot });
      this.broadcast({ t: "n", n: this.slots.size, cap: this.cap });
    };
    server.addEventListener("close", gone);
    server.addEventListener("error", gone);

    return new Response(null, { status: 101, webSocket: client });
  }

  /* ============================== economy: Google Play purchases + AdMob SSV ============================== */
  async econ(request, url) {
    const p = url.pathname, env = this.env;
    if (!this.alOn) { this.alOn = 1; try { if (!(await this.state.storage.getAlarm())) await this.state.storage.setAlarm(Date.now() + 3600e3); } catch (e) {} }   // ledger purge, see alarm()
    try {
      if (p === "/ads/ssv") return await this.adsSsv(request, url);
      if (p === "/iap/rtdn") return await this.rtdn(request);
      if (p === "/stats/award") return await this.statAward(request);          // internal only (HMAC), called by the tournament room
      if (request.method !== "POST") return jres({ e: "method" }, 405);
      const a = chkToken(this.secret, bearer(request), Date.now(), 0);
      if (!a) return jres({ e: "auth" }, 401);
      let body = {}; try { body = await request.json(); } catch (e) {}
      if (!body || typeof body !== "object") body = {};
      if (p === "/iap/verify") return await this.iapVerify(a.pid, body);
      if (p === "/iap/sync") return await this.iapSync(a.pid);
      if (p === "/iap/ack") return await this.iapAck(a.pid, body);
      if (p === "/ads/begin") return await this.adsBegin(a.pid, body);
      if (p === "/ads/claim") return await this.adsClaim(a.pid, body, ipOf(request));
      if (p === "/wallet/sync") return await this.walletSync(a.pid, body);
      if (p === "/wallet/link") return await this.accLink(a.pid, body, ipOf(request));
      if (p === "/stats/me") return await this.statMe(a.pid);
    } catch (e) { return jres({ e: "server" }, 500); }
    return jres({ e: "notfound" }, 404);
  }
  /* ---- player stats behind the Play Games achievements (written ONLY by statAward, never by a client) ---- */
  achOf(st) { return { first: st.w >= 1, pro: st.w >= 10, legend: st.w >= 50, champ: st.w >= 100, unbeat: st.bs >= 10 }; }
  async statAward(request) {
    let b = {}; try { b = await request.json(); } catch (e) {}
    const k = String(b.k || ""), w = String(b.w || ""), l = String(b.l || "");
    if (!this.secret || !k || !teq(request.headers.get("x-int") || "", sign(this.secret, "aw|" + k + "|" + w + "|" + l))) return jres({ e: "forbidden" }, 403);
    if (!w || !l || w === l || w[0] === "~" || l[0] === "~") return jres({ ok: 0 });
    const st = this.state.storage, mk = "sm:" + k;
    if (await st.get(mk)) return jres({ ok: 1, dup: 1 });                                  // the same match is never counted twice
    await st.put(mk, 1);
    const day = Math.floor(Date.now() / 864e5), pk = "sp:" + w + ":" + l + ":" + day, n = ((await st.get(pk)) | 0);
    if (n >= 5) return jres({ ok: 0, cap: 1 });                                            // farming guard: at most 5 credited wins per pair of players per day
    await st.put(pk, n + 1);
    const z = (o) => Object.assign({ w: 0, m: 0, cs: 0, bs: 0 }, o || {});
    const sw = z(await st.get("st:" + w)), sl = z(await st.get("st:" + l));
    sw.w++; sw.m++; sw.cs++; if (sw.cs > sw.bs) sw.bs = sw.cs;
    sl.m++; sl.cs = 0;
    await st.put("st:" + w, sw); await st.put("st:" + l, sl);
    return jres({ ok: 1 });
  }
  async statMe(pid) {
    const st = Object.assign({ w: 0, m: 0, cs: 0, bs: 0 }, (await this.state.storage.get("st:" + pid)) || {});
    return jres({ w: st.w, m: st.m, cs: st.cs, bs: st.bs, ach: this.achOf(st) });
  }
  /* ---- Google OAuth for the Play Developer API (service account, RS256 JWT) ---- */
  async gToken(scope) {
    const env = this.env; if (!env.GOOGLE_SA_JSON) throw new Error("no-sa");
    this.gt = this.gt || {}; const c = this.gt[scope]; if (c && c.exp > Date.now() + 60000) return c.tok;
    const sa = JSON.parse(env.GOOGLE_SA_JSON), now = Math.floor(Date.now() / 1000);
    const head = b64u(enc.encode(JSON.stringify({ alg: "RS256", typ: "JWT" }))), claim = b64u(enc.encode(JSON.stringify({ iss: sa.client_email, scope, aud: "https://oauth2.googleapis.com/token", iat: now, exp: now + 3300 })));
    const pem = sa.private_key.replace(/-----[^-]+-----/g, "").replace(/\s+/g, "");
    const key = await crypto.subtle.importKey("pkcs8", unb64u(pem.replace(/\+/g, "-").replace(/\//g, "_")), { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" }, false, ["sign"]);
    const sig = b64u(new Uint8Array(await crypto.subtle.sign("RSASSA-PKCS1-v1_5", key, enc.encode(head + "." + claim))));
    const r = await fetch(env.GOOGLE_TOKEN_URL || "https://oauth2.googleapis.com/token", { method: "POST", headers: { "content-type": "application/x-www-form-urlencoded" }, body: "grant_type=" + encodeURIComponent("urn:ietf:params:oauth:grant-type:jwt-bearer") + "&assertion=" + head + "." + claim + "." + sig });
    if (!r.ok) throw new Error("oauth " + r.status);
    const j = await r.json(); this.gt[scope] = { tok: j.access_token, exp: Date.now() + (j.expires_in || 3000) * 1000 }; return j.access_token;
  }
  get products() { return { coins_pack_1: { consumable: true, coins: 3000 }, legendary_costume: { consumable: false, item: "legend" } }; }
  async iapVerify(pid, b) {
    // Requests for the same purchase token run one after another: the Google lookup (fetch) lets other requests interleave,
    // so without this two concurrent calls could both see "unknown token" and both credit the wallet.
    const lk = shortHash(String(b.token || "")); if (!this.pvl) this.pvl = new Map();
    const run = (this.pvl.get(lk) || Promise.resolve()).catch(() => {}).then(() => this.iapVerify1(pid, b));
    this.pvl.set(lk, run);
    try { return await run; } finally { if (this.pvl.get(lk) === run) this.pvl.delete(lk); }
  }
  async iapVerify1(pid, b) {
    const env = this.env, sku = String(b.sku || ""), token = String(b.token || ""), prod = this.products[sku];
    if (!prod) return jres({ e: "sku" }, 400);
    if (!/^[\w.\-]{20,400}$/.test(token)) return jres({ e: "token" }, 400);
    const key = "pt:" + shortHash(token), rec = await this.state.storage.get(key), acctHash = typeof b.acct === "string" && /^[A-Za-z0-9_-]{8,64}$/.test(b.acct) ? b.acct : "";
    const needAcct = strictMode(env) && env.ALLOW_UNBOUND_PURCHASES !== "1";      // full account binding (set ALLOW_UNBOUND_PURCHASES=1 only temporarily, to restore purchases made before account binding existed)
    if (needAcct && !acctHash) return jres({ e: "acct-required" }, 400);
    if (rec) {
      if (rec.state === "voided") return jres({ e: "voided" }, 410);          // refunded / revoked (also when the refund notice arrived first)
      if (rec.sku !== sku) return jres({ e: "mismatch" }, 409);
      const sameOwner = rec.pid === pid || (rec.acct && rec.acct === acctHash);
      if (!sameOwner) return jres({ e: "owned" }, 409);                       // purchase token already belongs to another player
      if (prod.consumable && rec.fin) return jres({ ok: 1, dup: 1, gid: rec.gid, sku, grant: null });   // already granted AND consumed
      if (rec.pid !== pid) { rec.pid = pid; await this.state.storage.put(key, rec); await this.state.storage.put("pp:" + pid + ":" + sku, key); }
      return jres({ ok: 1, dup: 1, gid: rec.gid, sku, grant: prod.consumable ? { coins: prod.coins } : { item: prod.item } });
    }
    // ask Google (never trust the device)
    const pkg = env.PLAY_PACKAGE || "com.didine.fighter", base = env.PLAY_API_BASE || "https://androidpublisher.googleapis.com";
    let tokn; try { tokn = await this.gToken("https://www.googleapis.com/auth/androidpublisher"); } catch (e) { return jres({ e: "verifier-unavailable" }, 503); }
    const r = await fetch(base + "/androidpublisher/v3/applications/" + encodeURIComponent(pkg) + "/purchases/products/" + encodeURIComponent(sku) + "/tokens/" + encodeURIComponent(token), { headers: { authorization: "Bearer " + tokn } });
    if (r.status === 404 || r.status === 400 || r.status === 410) return jres({ e: "invalid" }, 403);
    if (!r.ok) return jres({ e: "verifier-error" }, 502);
    const g = await r.json();
    if (g.purchaseState !== 0) return jres({ e: "not-purchased", st: g.purchaseState }, 402);                  // 0 purchased, 1 canceled, 2 pending
    if (prod.consumable && g.consumptionState !== 0) return jres({ e: "already-consumed" }, 409);              // replay of an old purchase
    if (g.purchaseType === 0 && env.ALLOW_TEST_PURCHASES !== "1") { /* license-tester purchase: allowed, but flagged */ }
    const acct = g.obfuscatedExternalAccountId || "";
    if (needAcct && !acct) return jres({ e: "unbound" }, 403);                   // the purchase was not made through our account-bound flow
    if (acct && acctHash && acct !== acctHash) return jres({ e: "account" }, 403);
    const gid = "g" + rnd(12), nrec = { pid, sku, gid, state: "granted", t: Date.now(), order: g.orderId || "", acct: acct || acctHash || "", fin: 0 };
    await this.state.storage.put(key, nrec);
    await this.state.storage.put("pp:" + pid + ":" + sku, key);
    if (prod.consumable) await this.credit(pid, prod.coins);                      // the wallet check lets exactly these coins through
    return jres({ ok: 1, gid, sku, grant: prod.consumable ? { coins: prod.coins } : { item: prod.item } });
  }
  /* ---- server-side wallet reconciliation ---- */
  async credit(pid, n) { const k = "wg:" + pid; await this.state.storage.put(k, ((await this.state.storage.get(k)) | 0) + (n | 0)); }
  async walletSync(pid, b) {
    const env = this.env, now = Date.now();
    const rate = Number(env.WALLET_RATE) || 3, burst = Number(env.WALLET_BURST) || 5000, firstMax = Number(env.WALLET_FIRST_MAX) || 50000, dayCap = Number(env.WALLET_DAILY_CAP) || 40000;
    const day = Math.floor(now / 864e5);
    if (!isInt(b.c, 0, 1e9)) return jres({ e: "coins" }, 400);
    const key = "wl:" + pid, gk = "wg:" + pid;
    let rec = await this.state.storage.get(key), g = (await this.state.storage.get(gk)) | 0, c = b.c, clamped = 0;
    if (!rec) {                                                                // first sync of this player: accept the existing local balance up to a generous ceiling
      const allow = firstMax + g; if (c > allow) { c = allow; clamped = 1; }
      g = Math.max(0, g - Math.max(0, c - firstMax)); rec = { c, t: now, b: burst, fr: clamped, dk: day, de: 0 };
    } else {
      const dt = Math.max(0, Math.min(21600, (now - rec.t) / 1000)), bucket = Math.floor(Math.min(burst, rec.b + rate * dt));   // token bucket: sustained earning is limited by real time
      const inc = c - rec.c; let nb = bucket, de = rec.dk === day ? (rec.de || 0) : 0;   // de = coins earned today (verified grants excluded)
      if (inc > 0) {
        const fe = Math.min(inc, bucket, Math.max(0, dayCap - de)), fg = Math.min(inc - fe, g), over = inc - fe - fg;
        if (over > 0) { c = rec.c + fe + fg; clamped = 1; rec.fr = (rec.fr || 0) + 1; }
        nb = bucket - fe; g -= fg; de += fe;
      }
      rec = { c, t: now, b: nb, fr: rec.fr || 0, dk: day, de };
    }
    await this.state.storage.put(key, rec); await this.state.storage.put(gk, g);
    const ent = JSON.parse(await (await this.iapSync(pid)).text()).p;
    return jres({ ok: 1, c, clamped, ent });
  }
  /* Link this player id to a REAL Google Play Games account. The phone sends a one-time server auth code; WE exchange it with Google
     (needs the GAMES_CLIENT_ID / GAMES_CLIENT_SECRET secrets) and read the verified playerId - the client can never just claim an id.
     One Google account <-> one game id (both directions). On a new install the same Google account gets its old id (and last synced coins) back. */
  async accLink(pid, b, ip) {
    const env = this.env;
    if (!env.GAMES_CLIENT_ID || !env.GAMES_CLIENT_SECRET) return jres({ e: "link-not-configured" }, 501);
    const code = String(b.code || ""); if (!/^[\w\-./~+=]{10,2048}$/.test(code)) return jres({ e: "code" }, 400);
    if (!(await guard(env, "lnk:" + pid, 10, 3600e3)) || !(await guard(env, "lnki:" + ip, 30, 3600e3))) return jres({ e: "rate" }, 429);
    let gid = "";
    try {
      const r = await fetch(env.GAMES_OAUTH_URL || "https://oauth2.googleapis.com/token", { method: "POST", headers: { "content-type": "application/x-www-form-urlencoded" },
        body: new URLSearchParams({ code, client_id: String(env.GAMES_CLIENT_ID), client_secret: String(env.GAMES_CLIENT_SECRET), grant_type: "authorization_code", redirect_uri: "" }).toString() });   // empty redirect_uri, as in Google's documented server-side-access sample
      if (!r.ok) return jres({ e: "code-rejected" }, 401);
      const at = (await r.json()).access_token; if (!at) return jres({ e: "code-rejected" }, 401);
      const pr = await fetch((env.GAMES_API_BASE || "https://www.googleapis.com") + "/games/v1/players/me", { headers: { authorization: "Bearer " + at } });
      if (!pr.ok) return jres({ e: "google" }, 502);
      gid = String((await pr.json()).playerId || "");
    } catch (e) { return jres({ e: "google" }, 502); }
    if (!/^[A-Za-z0-9_\-]{6,64}$/.test(gid)) return jres({ e: "google" }, 502);
    const st = this.state.storage, gk = "gp:" + gid, qk = "gq:" + pid, now = Date.now();
    const owner = await st.get(gk), mine = await st.get(qk);          // no await on foreign I/O between these reads and the writes below
    if (owner === pid) return jres({ ok: 1, linked: 1, restored: 0 });
    if (owner) {                                                      // this Google account already has a game id: hand it to this device
      const t = mkToken(this.secret, owner, now), rec = await st.get("wl:" + owner);
      return jres({ ok: 1, linked: 1, restored: 1, pid: owner, tok: t.tok, exp: t.exp, c: rec ? rec.c | 0 : 0 });
    }
    if (mine) return jres({ e: "already-linked" }, 409);              // this install's id is bound to a different Google account
    await st.put(gk, pid); await st.put(qk, gid);
    return jres({ ok: 1, linked: 1, restored: 0 });
  }
  /* the game confirms it applied a consumable grant: afterwards the same purchase token can never grant again */
  async iapAck(pid, b) {
    const token = String(b.token || ""); if (!/^[\w.\-]{20,400}$/.test(token)) return jres({ e: "token" }, 400);
    const key = "pt:" + shortHash(token), rec = await this.state.storage.get(key);
    if (!rec || rec.pid !== pid || rec.sku !== String(b.sku || "")) return jres({ e: "unknown" }, 404);
    if (!rec.fin) { rec.fin = 1; await this.state.storage.put(key, rec); }
    return jres({ ok: 1 });
  }
  async iapSync(pid) {
    const out = {}; for (const sku of Object.keys(this.products)) {
      const k = await this.state.storage.get("pp:" + pid + ":" + sku); if (!k) continue;
      const rec = await this.state.storage.get(k); if (rec) out[sku] = rec.state === "voided" ? "voided" : "granted";
    }
    return jres({ ok: 1, p: out });
  }
  /* ---- Google Play RTDN (Pub/Sub push) ---- */
  async verifyGoogleJwt(jwt) {
    const env = this.env, p = String(jwt || "").split("."); if (p.length !== 3) return null;
    let h, c; try { h = JSON.parse(new TextDecoder().decode(unb64u(p[0]))); c = JSON.parse(new TextDecoder().decode(unb64u(p[1]))); } catch (e) { return null; }
    if (h.alg !== "RS256" || !h.kid) return null;
    if (!env.RTDN_AUDIENCE || !env.RTDN_SA_EMAIL) return null;                // not configured => refuse everything (fail closed), no network call
    let jwk; try { const jr = await fetch(env.GOOGLE_JWKS_URL || "https://www.googleapis.com/oauth2/v3/certs"); if (!jr.ok) return null; jwk = ((await jr.json()).keys || []).find((k) => k.kid === h.kid); } catch (e) { return null; }
    if (!jwk) return null;
    const key = await crypto.subtle.importKey("jwk", jwk, { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" }, false, ["verify"]);
    if (!(await crypto.subtle.verify("RSASSA-PKCS1-v1_5", key, unb64u(p[2]), enc.encode(p[0] + "." + p[1])))) return null;
    const now = Math.floor(Date.now() / 1000);
    if (!(c.exp > now - 30) || !(c.iat < now + 300)) return null;
    if (!["https://accounts.google.com", "accounts.google.com"].includes(c.iss)) return null;
    if (!env.RTDN_AUDIENCE || c.aud !== env.RTDN_AUDIENCE) return null;
    if (!env.RTDN_SA_EMAIL || c.email !== env.RTDN_SA_EMAIL || c.email_verified !== true) return null;
    return c;
  }
  async rtdn(request) {
    if (request.method !== "POST") return jres({ e: "method" }, 405);
    const c = await this.verifyGoogleJwt(bearer(request)); if (!c) return jres({ e: "auth" }, 401);
    let body; try { body = await request.json(); } catch (e) { return jres({ e: "json" }, 400); }
    const msg = body && body.message, mid = msg && msg.messageId; if (!msg || !msg.data) return jres({ e: "msg" }, 400);
    if (mid && (await this.state.storage.get("rt:" + mid))) return jres({ ok: 1, dup: 1 });                  // Pub/Sub redelivery
    let n; try { n = JSON.parse(new TextDecoder().decode(unb64u(msg.data))); } catch (e) { return jres({ e: "data" }, 400); }
    if ((n.packageName || "") !== (this.env.PLAY_PACKAGE || "com.didine.fighter")) return jres({ ok: 1, ignored: 1 });
    let token = "", why = "";
    if (n.voidedPurchaseNotification) { token = n.voidedPurchaseNotification.purchaseToken; why = "void"; }
    else if (n.oneTimeProductNotification) { const o = n.oneTimeProductNotification; if (o.notificationType === 2) { token = o.purchaseToken; why = "cancel"; } }
    if (token) {
      const key = "pt:" + shortHash(token), rec = await this.state.storage.get(key);
      if (rec) { rec.state = "voided"; rec.why = why; await this.state.storage.put(key, rec); }
      else await this.state.storage.put(key, { pid: "", sku: "", gid: "", state: "voided", why, t: Date.now() });      // refund arrived before the purchase was verified: block it
    }
    if (mid) await this.state.storage.put("rt:" + mid, 1);
    return jres({ ok: 1 });
  }
  /* Housekeeping of the ads ledger (scheduled only by the __ECON__ object). AdMob callbacks older than 1 h are refused anyway,
     so nonces / transaction ids older than 2 days can never be replayed; per-day counters older than yesterday are useless. */
  async alarm() {
    const st = this.state.storage, now = Date.now(), TTL = 2 * 86400e3, today = Math.floor(now / 864e5);
    try {
      for (const pre of ["ab:", "an:", "ax:", "ac:", "abn:", "ai:"]) {
        let after, seen = 0;
        while (seen < 20000) {
          const m = await st.list({ prefix: pre, startAfter: after, limit: 500 });
          if (!m.size) break;
          const del = [];
          for (const [k, v] of m) {
            after = k; seen++;
            let old;
            if (pre === "ab:" || pre === "an:") old = !(v && v.t > now - TTL);
            else if (pre === "ax:") old = !(typeof v === "number" && v > now - TTL);      // legacy entries (value 1) have no age: safe to drop, the nonce record still blocks re-arming
            else old = (+k.split(":").pop() || 0) < today - 1;                              // ac: / abn: / ai: end with the day number
            if (old) del.push(k);
          }
          for (let i = 0; i < del.length; i += 128) await st.delete(del.slice(i, i + 128));
        }
      }
    } catch (e) {}
    try { await st.setAlarm(Date.now() + 12 * 3600e3); } catch (e) {}
  }
  /* ---- AdMob rewarded Server-Side Verification ---- */
  async admobKeys() {
    const env = this.env, now = Date.now(); if (this.ak && this.ak.exp > now) return this.ak.keys;
    const r = await fetch(env.ADMOB_KEYS_URL || "https://www.gstatic.com/admob/reward/verifier-keys.json"); if (!r.ok) throw new Error("keys");
    const j = await r.json(), keys = {};
    for (const k of j.keys || []) keys[String(k.keyId)] = k.base64; this.ak = { keys, exp: now + 6 * 3600e3, t: now }; return keys;
  }
  async adsSsv(request, url) {
    const env = this.env, qs = url.search.slice(1), si = qs.indexOf("&signature=");
    if (si < 0) return new Response("bad", { status: 400 });
    const msg = qs.slice(0, si), q = url.searchParams, sig = q.get("signature"), kid = q.get("key_id");
    // Google signs everything before "&signature=" (the last two params are signature & key_id)
    const keys = await this.admobKeys(); let der = keys[kid];
    if (!der && this.ak && Date.now() - (this.ak.t || 0) > 60e3) { this.ak.exp = 0; der = (await this.admobKeys())[kid]; }   // refresh at most once a minute
    if (!der || !sig) return new Response("bad key", { status: 400 });
    const pub = await crypto.subtle.importKey("spki", unb64u(der.replace(/\+/g, "-").replace(/\//g, "_")), { name: "ECDSA", namedCurve: "P-256" }, false, ["verify"]);
    const ok = await crypto.subtle.verify({ name: "ECDSA", hash: "SHA-256" }, pub, der2raw(unb64u(sig)), enc.encode(msg));
    if (!ok) return new Response("bad signature", { status: 403 });
    const unit = (env.ADMOB_UNIT_ID || "ca-app-pub-1189548369540004/2530992549").split("/").pop();
    if (String(q.get("ad_unit")) !== unit) return new Response("ignored", { status: 200 });
    const tx = q.get("transaction_id") || "", pid = q.get("user_id") || "", nonce = q.get("custom_data") || "";
    let ts = +q.get("timestamp") || 0; if (ts > 1e14) ts = Math.floor(ts / 1000);   // AdMob may send microseconds
    if (!tx || !/^[A-Za-z0-9]{16}$/.test(pid) || !/^[A-Za-z0-9_-]{8,40}$/.test(nonce)) return new Response("ignored", { status: 200 });
    if (!ts || Date.now() - ts > 3600e3) return new Response("stale", { status: 400 });
    if (await this.state.storage.get("ax:" + tx)) return new Response("ok", { status: 200 });                    // duplicate callback: acknowledged, not rewarded twice
    await this.state.storage.put("ax:" + tx, Date.now());
    if (await this.state.storage.get("an:" + pid + ":" + nonce)) return new Response("ok", { status: 200 });                // this nonce was already rewarded/armed: never re-arm it
    const day = Math.floor(Date.now() / 864e5), ck = "ac:" + pid + ":" + day, cnt = (await this.state.storage.get(ck)) | 0;
    if (cnt >= 5) return new Response("ok", { status: 200 });                                                    // server-side daily cap (same as the in-game cap)
    await this.state.storage.put(ck, cnt + 1);
    await this.state.storage.put("an:" + pid + ":" + nonce, { coins: Number(env.AD_COINS) || 120, t: Date.now(), done: 0 });
    return new Response("ok", { status: 200 });
  }
  /* the game announces a rewarded ad it is about to show (server remembers the start time) */
  async adsBegin(pid, b) {
    const nonce = String(b.nonce || ""); if (!/^[A-Za-z0-9_-]{8,40}$/.test(nonce)) return jres({ e: "nonce" }, 400);
    const day = Math.floor(Date.now() / 864e5), bk = "abn:" + pid + ":" + day, n = (await this.state.storage.get(bk)) | 0;
    if (n >= 20) return jres({ e: "rate" }, 429);
    await this.state.storage.put(bk, n + 1);
    await this.state.storage.put("ab:" + pid + ":" + nonce, { t: Date.now() });
    return jres({ ok: 1 });
  }
  /* claim a reward once.  Real ads: only after Google's signed SSV callback.  Web/PWA "simulated" ads (and the optional
     ADS_LENIENT=1 rollout mode): server-timed (>=14 s / >=5 s after begin) and capped per player and per IP per day. */
  async adsClaim(pid, b, ip) {
    const env = this.env, nonce = String(b.nonce || ""); if (!/^[A-Za-z0-9_-]{8,40}$/.test(nonce)) return jres({ e: "nonce" }, 400);
    const key = "an:" + pid + ":" + nonce, r = await this.state.storage.get(key);
    if (r) {
      if (r.done) return jres({ ok: 0, dup: 1 });
      r.done = 1; await this.state.storage.put(key, r); await this.credit(pid, r.coins);
      return jres({ ok: 1, coins: r.coins, gid: "a" + nonce, via: "ssv" });
    }
    const sim = b.sim === 1 || b.sim === true, lenient = env.ADS_LENIENT === "1" || (sim && env.ALLOW_SIM_ADS !== "0");   // real ads need Google's signed SSV unless ADS_LENIENT=1 is set on purpose
    const bg = await this.state.storage.get("ab:" + pid + ":" + nonce);
    if (!lenient || !bg) return jres({ ok: 0, pending: 1 });                                                     // SSV callback not received (yet)
    const wait = sim ? 14000 : 5000, el = Date.now() - bg.t;
    if (el < wait) return jres({ ok: 0, pending: 1, wait: wait - el });
    const day = Math.floor(Date.now() / 864e5), ck = "ac:" + pid + ":" + day, cnt = (await this.state.storage.get(ck)) | 0, ik = "ai:" + ip + ":" + day, icnt = (await this.state.storage.get(ik)) | 0;
    const cap = env.ADS_LENIENT === "1" ? 5 : 3, icap = env.ADS_LENIENT === "1" ? 10 : 6;   // unverified (simulated) rewards get tighter daily caps than SSV-verified ones
    if (cnt >= cap || icnt >= icap) return jres({ ok: 0, cap: 1 });
    await this.state.storage.put(ck, cnt + 1); await this.state.storage.put(ik, icnt + 1);
    const coins = Number(env.AD_COINS) || 120;
    await this.state.storage.put(key, { coins, t: Date.now(), done: 1, via: "lenient" }); await this.credit(pid, coins);
    return jres({ ok: 1, coins, gid: "a" + nonce, via: "lenient" });
  }
}
function p3(path) { return path.split("/")[2] || ""; }
/* ECDSA signature: ASN.1 DER (AdMob) -> raw r||s (WebCrypto) */
function der2raw(d) {
  let i = 2; if (d[1] & 0x80) i += d[1] & 0x7f;
  const rl = d[i + 1]; let r = d.slice(i + 2, i + 2 + rl); i += 2 + rl;
  const sl = d[i + 1]; let s = d.slice(i + 2, i + 2 + sl);
  const fix = (x) => { while (x.length > 32 && x[0] === 0) x = x.slice(1); const o = new Uint8Array(32); o.set(x, 32 - x.length); return o; };
  const out = new Uint8Array(64); out.set(fix(r), 0); out.set(fix(s), 32); return out;
}
