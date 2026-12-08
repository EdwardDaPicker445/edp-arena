/*
 * BAKERSFIELD OPS - multiplayer server v2 (no npm packages needed, Node 18+).
 *
 *   node server.js            -> http://localhost:3000   (PORT=8080 node server.js to change)
 *
 * Same protocol as v1, so the game needs no changes:
 *   client -> server  {t:'join', room, name[, map, tint, tracer]}   {t:'net', d:{...}[, to]}   legacy: s / shot / hit / respawn / heal
 *   server -> client  welcome / net / join / leave / host / full / reset   legacy: snap / shot / hp / kill / end / respawn
 *
 * v2 over v1
 *  STABILITY  - one bad message can no longer take the whole server down (every handler is guarded, and the process logs
 *               and keeps running on an unexpected error instead of restarting and dropping every match)
 *             - clean shutdown when Render deploys or restarts it: players get "server restarting" (1012) and the game reconnects
 *  LIMITS     - message flood control per player (relay spam is dropped, a player who keeps flooding is disconnected)
 *             - caps on total connections, connections per IP and rooms; sockets that never join are closed after 15 s
 *             - optional ALLOWED_ORIGINS (comma separated) so other websites cannot use this server
 *  FIXES      - room names up to 64 characters (v1 cut them to 20, so long room names like clan bases could end up sharing a room)
 *             - 'hit' accepts the player id as a number or a string
 *  SPEED      - relayed packets are forwarded without being re-encoded (v1 did this too); join/leave/host frames are built once;
 *               positions skip receivers that are behind; the per-player pending-write queue has a hard ceiling
 *  INSIGHT    - /status also shows connections, peak players, messages per second and dropped messages
 */
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

/* ---------------- settings (environment variables override) ---------------- */
const env = (k, d) => (process.env[k] != null && process.env[k] !== '' ? process.env[k] : d);
const PORT = +env('PORT', 3000);
const ROOT = __dirname;
const GOAL = 15, MAX_PLAYERS = +env('MAX_PLAYERS', 8), TICK_MS = 33, RESTART_MS = 10000, PROTECT_MS = 2000, MIN_DEAD_MS = 2000;
const DMG_BODY = 25, DMG_HEAD = 60;
const MAX_MSG = 12 * 1024 * 1024;        // a join may carry a whole custom map
const MAX_NET = 256 * 1024;              // largest relayed game packet
const BACKLOG = 32 * 1024;               // receiver this far behind: skip stale position data for it
const HARD_BACKLOG = 8 * 1024 * 1024;    // receiver this far behind has stopped reading: drop it
const MAX_CONNS = +env('MAX_CONNS', 600);
const MAX_PER_IP = +env('MAX_PER_IP', 24);   // schools share one IP, so this is generous
const MAX_ROOMS = +env('MAX_ROOMS', 300);
const JOIN_TIMEOUT_MS = 15000, IDLE_MS = 45000, PING_MS = 15000;
const RATE_MSGS = +env('RATE_MSGS', 150);            // messages per second a player may send (burst: 2 s worth)
const RATE_BYTES = +env('RATE_BYTES', 1024 * 1024);  // bytes per second
const FLOOD_KICK = 25;                               // this many over-limit seconds in a row: disconnect
const ORIGINS = String(env('ALLOWED_ORIGINS', '')).split(',').map(s => s.trim().toLowerCase()).filter(Boolean);
/* Fast-changing relayed packets: when a receiver is behind they are dropped instead of queued (a late position is worse
   than a missing one: it causes rubber-banding). */
const VOLATILE = new Set(['pos', 'state', 'move', 'p', 's', 'snap', 'look', 'anim']);
const STARTED_AT = Date.now();
const stats = {msgs: 0, bytesIn: 0, dropped: 0, kicked: 0, peakPlayers: 0, rate: 0, rateBytes: 0};
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);

/* ---------------- static files (cached in memory, re-read when they change) ---------------- */
const MIME = {'.html': 'text/html; charset=utf-8', '.mp3': 'audio/mpeg', '.ogg': 'audio/ogg', '.wav': 'audio/wav',
              '.js': 'text/javascript', '.json': 'application/json', '.png': 'image/png', '.ico': 'image/x-icon'};
const fileCache = new Map(); const FILE_CACHE_MAX = 64 * 1024 * 1024; let fileCacheBytes = 0;
function serveFile(req, res, file) {
  fs.stat(file, (err, st) => {
    if (err || !st.isFile()) { res.writeHead(404); return res.end('Not found'); }
    const hit = fileCache.get(file);
    const send = c => {
      const h = {'Content-Type': MIME[path.extname(file).toLowerCase()] || 'application/octet-stream', 'Cache-Control': 'no-cache', 'ETag': c.etag};
      if (req.headers['if-none-match'] === c.etag) { res.writeHead(304, h); return res.end(); }
      h['Content-Length'] = c.data.length; res.writeHead(200, h); res.end(req.method === 'HEAD' ? undefined : c.data);
    };
    if (hit && hit.mtimeMs === st.mtimeMs && hit.size === st.size) return send(hit);
    fs.readFile(file, (err2, data) => {
      if (err2) { res.writeHead(404); return res.end('Not found'); }
      const c = {mtimeMs: st.mtimeMs, size: st.size, data, etag: '"' + st.size.toString(36) + '-' + Math.floor(st.mtimeMs).toString(36) + '"'};
      if (hit) fileCacheBytes -= hit.data.length;
      if (data.length < 16 * 1024 * 1024 && fileCacheBytes + data.length <= FILE_CACHE_MAX) { fileCache.set(file, c); fileCacheBytes += data.length; }
      else if (hit) fileCache.delete(file);
      send(c);
    });
  });
}
const server = http.createServer((req, res) => {
  let p;
  try { p = decodeURIComponent((req.url || '/').split('?')[0]); } catch (e) { res.writeHead(400); return res.end('Bad request'); }
  if (p === '/') p = '/index.html';
  if (p === '/health') { res.writeHead(200, {'Content-Type': 'text/plain', 'Cache-Control': 'no-store'}); return res.end('ok'); }   // uptime pingers
  if (p === '/status') {   // admin panel "Server status" box (no player names)
    let players = 0, activeRooms = 0;
    for (const r of rooms.values()) if (r.players.size) { activeRooms++; players += r.players.size; }
    res.writeHead(200, {'Content-Type': 'application/json', 'Cache-Control': 'no-store', 'Access-Control-Allow-Origin': '*'});
    return res.end(JSON.stringify({ok: true, version: 2, started_at: new Date(STARTED_AT).toISOString(), uptime_s: Math.round(process.uptime()),
      players, rooms: activeRooms, connections: conns.size, peak_players: stats.peakPlayers, msgs_per_s: stats.rate, kb_in_per_s: Math.round(stats.rateBytes / 1024),
      dropped_msgs: stats.dropped, kicked: stats.kicked, node: process.version, memory_mb: Math.round(process.memoryUsage().rss / 1048576)}));
  }
  const okPath = p === '/index.html' || p.startsWith('/sounds/');
  const file = path.normalize(path.join(ROOT, p));
  if (!okPath || !file.startsWith(ROOT + path.sep)) { res.writeHead(404); return res.end('Not found'); }
  serveFile(req, res, file);
});
server.keepAliveTimeout = 65000; server.headersTimeout = 66000;   // longer than Render's proxy idle time, so it never sees a half-closed socket
server.requestTimeout = 30000;

/* ---------------- minimal WebSocket (RFC 6455) ---------------- */
const GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
/** A complete server->client frame. Encode once, write the same buffer to any number of sockets. */
function encodeFrame(op, data) {
  const isStr = typeof data === 'string';
  const n = isStr ? Buffer.byteLength(data, 'utf8') : data.length;
  const hl = n < 126 ? 2 : n < 65536 ? 4 : 10;
  const buf = Buffer.allocUnsafe(hl + n);
  buf[0] = 0x80 | op;
  if (n < 126) buf[1] = n; else if (n < 65536) { buf[1] = 126; buf.writeUInt16BE(n, 2); } else { buf[1] = 127; buf.writeBigUInt64BE(BigInt(n), 2); }
  if (isStr) buf.write(data, hl, 'utf8'); else data.copy(buf, hl);
  return buf;
}
const textFrame = s => encodeFrame(0x1, s);
const PING_FRAME = encodeFrame(0x9, Buffer.alloc(0));
function unmask(buf, mask) {   // 4 bytes at a time
  const n = buf.length, m32 = mask.readUInt32LE(0); let i = 0;
  for (const end = n - (n & 3); i < end; i += 4) buf.writeUInt32LE((buf.readUInt32LE(i) ^ m32) >>> 0, i);
  for (; i < n; i++) buf[i] ^= mask[i & 3];
}
function uncorkConn(c) { c.corked = false; try { c.socket.uncork(); } catch (e) {} }
const conns = new Set(); const perIp = new Map();
class Conn {
  constructor(socket, ip) {
    this.socket = socket; this.ip = ip; this.buf = Buffer.alloc(0); this.pend = []; this.pendLen = 0; this.frag = []; this.fragLen = 0; this.need = 0;
    this.open = true; this.onmessage = null; this.onclose = null; this.lastSeen = Date.now(); this.joined = false;
    this.tokens = RATE_MSGS * 2; this.bytes = RATE_BYTES * 2; this.floodSecs = 0; this.floodedThisSec = false;
    socket.on('data', d => { try { this._data(d); } catch (e) { log('frame error:', e.message); this.terminate(); } });
    socket.on('close', () => this._closed());
    socket.on('error', () => { try { socket.destroy(); } catch (e) {} this._closed(); });
    socket.setNoDelay(true); socket.setKeepAlive(true, 15000);
    conns.add(this); perIp.set(ip, (perIp.get(ip) || 0) + 1);
  }
  _closed() {
    if (!this.open) return; this.open = false; conns.delete(this);
    const n = (perIp.get(this.ip) || 1) - 1; if (n > 0) perIp.set(this.ip, n); else perIp.delete(this.ip);
    try { this.onclose && this.onclose(); } catch (e) { log('close handler error:', e.message); }
  }
  /** flood control: true = this message may be handled */
  _allow(len) {
    this.tokens -= 1; this.bytes -= len;
    if (this.tokens >= 0 && this.bytes >= 0) return true;
    stats.dropped++; this.floodedThisSec = true; return false;
  }
  _data(d) {
    this.lastSeen = Date.now();   // any frame (incl. the browser's automatic pong) proves the client is still there
    this.pend.push(d); this.pendLen += d.length;
    if (this.need && this.pendLen < this.need) return;
    this.need = 0;
    this.buf = this.pend.length > 1 || this.buf.length ? Buffer.concat([this.buf, ...this.pend]) : this.pend[0];
    this.pend = []; this.pendLen = 0;
    for (;;) {
      if (!this.open) return;
      const b = this.buf;
      if (b.length < 2) return;
      const fin = (b[0] & 0x80) !== 0, op = b[0] & 0x0f, masked = (b[1] & 0x80) !== 0;
      let len = b[1] & 0x7f, off = 2;
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
      else if (len === 127) { if (b.length < 10) return; const big = b.readBigUInt64BE(2); if (big > BigInt(MAX_MSG)) return this.close(1009); len = Number(big); off = 10; }
      if (len > MAX_MSG || !masked) return this.close(1009);
      if (b.length < off + 4 + len) { this.need = off + 4 + len - b.length; return; }
      const mask = b.subarray(off, off + 4);
      const payload = Buffer.from(b.subarray(off + 4, off + 4 + len));
      unmask(payload, mask);
      this.buf = b.subarray(off + 4 + len);
      if (op === 0x8) return this.close(1000);
      if (op === 0x9) { this.sendFrame(encodeFrame(0xA, payload)); continue; }
      if (op === 0xA) continue;
      if (op === 0x1 || op === 0x2 || op === 0x0) {
        if (op !== 0x0) { this.frag = []; this.fragLen = 0; }
        this.frag.push(payload); this.fragLen += payload.length;
        if (this.fragLen > MAX_MSG) return this.close(1009);
        if (fin) {
          const msg = (this.frag.length === 1 ? this.frag[0] : Buffer.concat(this.frag)).toString('utf8'); this.frag = []; this.fragLen = 0;
          stats.msgs++; stats.bytesIn += msg.length;
          if (!this._allow(this.joined ? msg.length : 0)) continue;   // a first join may carry a big custom map
          if (this.onmessage) { try { this.onmessage(msg); } catch (e) { log('message handler error:', e && e.stack ? e.stack.split('\n').slice(0, 3).join(' | ') : e); } }
        }
      }
    }
  }
  /** Write an already-encoded frame. A client that has stopped reading is dropped instead of buffering without limit. */
  sendFrame(frame) {
    if (!this.open) return;
    if (this.socket.writableLength > HARD_BACKLOG) { log('dropping a client that stopped reading (' + (this.socket.writableLength >> 20) + ' MB queued)'); return this.terminate(); }
    if (!this.corked) { this.corked = true; this.socket.cork(); process.nextTick(uncorkConn, this); }   // one write per player per event-loop turn
    try { this.socket.write(frame); } catch (e) {}
  }
  send(str) { this.sendFrame(textFrame(str)); }
  get backlog() { return this.socket.writableLength || 0; }
  terminate() { try { this.socket.destroy(); } catch (e) {} this._closed(); }
  close(code) {
    if (!this.open) return;
    const p = Buffer.alloc(2); p.writeUInt16BE(code || 1000, 0);
    try { this.socket.write(encodeFrame(0x8, p)); } catch (e) {}
    try { this.socket.end(); } catch (e) {}
    const s = this.socket; setTimeout(() => { try { s.destroy(); } catch (e) {} }, 3000).unref();   // a client that never finishes closing cannot hold the socket
    this._closed();
  }
}
const clientIp = (req, socket) => String(req.headers['cf-connecting-ip'] || String(req.headers['x-forwarded-for'] || '').split(',')[0] || socket.remoteAddress || '?').trim();
let shuttingDown = false;
server.on('upgrade', (req, socket) => {
  const reject = (code, why) => { try { socket.end('HTTP/1.1 ' + code + ' ' + why + '\r\nConnection: close\r\nContent-Length: 0\r\n\r\n'); } catch (e) {} };
  socket.on('error', () => {});
  const key = req.headers['sec-websocket-key'];
  if (!key || (req.url || '').split('?')[0] !== '/ws' || String(req.headers.upgrade || '').toLowerCase() !== 'websocket') return reject(400, 'Bad Request');
  if (shuttingDown) return reject(503, 'Restarting');
  if (ORIGINS.length) {
    const o = String(req.headers.origin || '').toLowerCase();
    if (!ORIGINS.some(a => o === a || o.endsWith('.' + a.replace(/^https?:\/\//, '')) || o === 'https://' + a || o === 'http://' + a)) return reject(403, 'Forbidden');
  }
  const ip = clientIp(req, socket);
  if (conns.size >= MAX_CONNS) return reject(503, 'Server Full');
  if ((perIp.get(ip) || 0) >= MAX_PER_IP) return reject(429, 'Too Many Connections');
  const accept = crypto.createHash('sha1').update(key + GUID).digest('base64');
  socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
  onConnection(new Conn(socket, ip));
});

/* ---------------- game rooms ---------------- */
const rooms = new Map();   // name -> {name, players:Map, map, mapJson, over, timer, hostId}
let nextId = 1;
const num = v => (typeof v === 'number' && isFinite(v)) ? v : 0;
const rgb = v => (Number.isInteger(v) && v >= 0 && v <= 0xffffff) ? v : null;
const clean = (s, n, d) => (String(s == null ? '' : s).replace(/[^\w .\-]/g, '').trim().slice(0, n)) || d;
function getRoom(name) {
  let r = rooms.get(name);
  if (!r) { r = {name, players: new Map(), map: null, mapJson: 'null', over: false, timer: null, hostId: null}; rooms.set(name, r); }
  return r;
}
/** Send one message to everyone in the room (except one player). Encoded once for all receivers. */
function bcast(room, obj, except) {
  let frame = null;
  for (const p of room.players.values()) if (p !== except && p.conn.open) p.conn.sendFrame(frame || (frame = textFrame(typeof obj === 'string' ? obj : JSON.stringify(obj))));
}
const pubInfo = p => ({id: p.id, name: p.name, color: p.color, tint: p.tint, tracer: p.tracer, alive: p.alive, kills: p.kills, deaths: p.deaths, x: p.x, y: p.y, z: p.z, yaw: p.yaw});
function freeColor(room) { const used = new Set(); for (const p of room.players.values()) used.add(p.color); for (let i = 0; i < MAX_PLAYERS; i++) if (!used.has(i)) return i; return 0; }
const board = room => [...room.players.values()].map(p => ({id: p.id, name: p.name, kills: p.kills, deaths: p.deaths})).sort((a, b) => b.kills - a.kills || a.deaths - b.deaths);
function resetRoom(room) {
  room.over = false;
  for (const p of room.players.values()) { p.kills = 0; p.deaths = 0; p.hp = 100; p.alive = true; p.protectUntil = Date.now() + PROTECT_MS; }
  bcast(room, {t: 'reset'});
}
function countPlayers() { let n = 0; for (const r of rooms.values()) n += r.players.size; return n; }

function onConnection(conn) {
  let me = null, room = null;
  const joinTimer = setTimeout(() => { if (!me && conn.open) conn.close(1008); }, JOIN_TIMEOUT_MS);
  conn.onmessage = raw => {
    // Anything but a join (which may carry a custom map) has a hard size limit: reject it BEFORE parsing it.
    if (raw.length > MAX_NET && !(me === null && raw.startsWith('{"t":"join"'))) { stats.dropped++; return; }
    let m; try { m = JSON.parse(raw); } catch (e) { return; }
    if (!m || typeof m !== 'object' || typeof m.t !== 'string') return;
    const now = Date.now();

    if (m.t === 'join') {
      if (me) return;
      const rname = clean(m.room, 64, 'lobby').toLowerCase();
      if (!rooms.has(rname) && rooms.size >= MAX_ROOMS) { conn.send('{"t":"full"}'); return conn.close(1013); }
      room = getRoom(rname);
      if (room.players.size >= MAX_PLAYERS) { conn.send('{"t":"full"}'); return conn.close(1000); }
      if (room.players.size === 0) {
        room.over = false;
        if (m.map && typeof m.map === 'object' && Array.isArray(m.map.assets)) { room.map = m.map; room.mapJson = JSON.stringify(m.map); }   // first player picks the map
      }
      clearTimeout(joinTimer); conn.joined = true;
      me = {id: nextId++, conn, name: clean(m.name, 16, 'Player'), color: freeColor(room), tint: rgb(m.tint), tracer: rgb(m.tracer),
            x: 0, y: 0, z: 0, yaw: 0, pitch: 0, g: true, hp: 100, alive: true, kills: 0, deaths: 0, protectUntil: now + PROTECT_MS, lastHit: 0, deadAt: 0, hasPos: false};
      me.fromTail = ',"from":"' + me.id + '"}';
      const names = new Set(); for (const p of room.players.values()) names.add(p.name);
      if (names.has(me.name)) { let i = 2; while (names.has(me.name + ' ' + i)) i++; me.name += ' ' + i; }
      const others = [...room.players.values()].map(pubInfo);
      room.players.set(me.id, me);
      if (room.hostId === null || !room.players.has(room.hostId)) room.hostId = me.id;   // first player is the room "host"
      conn.send('{"t":"welcome","id":' + me.id + ',"name":' + JSON.stringify(me.name) + ',"color":' + me.color + ',"room":' + JSON.stringify(room.name) +
        ',"map":' + room.mapJson + ',"goal":' + GOAL + ',"players":' + JSON.stringify(others) + ',"over":' + room.over + ',"host":' + (room.hostId === me.id) + '}');
      bcast(room, {t: 'join', p: pubInfo(me)}, me);
      const n = countPlayers(); if (n > stats.peakPlayers) stats.peakPlayers = n;
      log(`[${room.name}] ${me.name} joined (${room.players.size})`);
      return;
    }
    if (!me) return;

    if (m.t === 'net') {   // generic relay: the game's own protocol passes through untouched
      if (!m.d || typeof m.d !== 'object') return;
      // forward the client's own JSON with the server's "from" added LAST (the last duplicate key wins, so "from" cannot be faked)
      const body = raw.trimEnd();
      if (body.charCodeAt(body.length - 1) !== 125) return;
      const out = body.slice(0, -1) + me.fromTail;
      if (m.to != null) {
        const v = room.players.get(Number(m.to));
        if (v && v !== me && v.conn.open) v.conn.send(out);
        return;
      }
      const vol = VOLATILE.has(m.d.t) || VOLATILE.has(m.d.type);
      let frame = null;
      for (const p of room.players.values()) {
        if (p === me || !p.conn.open) continue;
        if (vol && p.conn.backlog > BACKLOG) { stats.dropped++; continue; }
        p.conn.sendFrame(frame || (frame = textFrame(out)));
      }
      return;
    }

    if (m.t === 's') {   // legacy position update
      if (!me.alive) return;
      me.hasPos = true; me.x = num(m.x); me.y = num(m.y); me.z = num(m.z); me.yaw = num(m.yaw); me.pitch = num(m.pitch); me.g = !!m.g;
    } else if (m.t === 'shot') {
      if (!me.alive || room.over) return;
      bcast(room, {t: 'shot', id: me.id, ex: num(m.ex), ey: num(m.ey), ez: num(m.ez)}, me);
    } else if (m.t === 'hit') {
      const v = room.players.get(Number(m.id));
      if (!v || v === me || !me.alive || !v.alive || room.over) return;
      if (now < v.protectUntil || now - me.lastHit < 60) return;
      me.lastHit = now;
      const head = !!m.head;
      v.hp -= head ? DMG_HEAD : DMG_BODY;
      if (v.hp > 0) { if (v.conn.open) v.conn.send(JSON.stringify({t: 'hp', hp: v.hp, by: me.name})); return; }
      v.hp = 0; v.alive = false; v.deadAt = now; v.deaths++; me.kills++;
      bcast(room, {t: 'kill', killer: me.id, victim: v.id, head, killerName: me.name, victimName: v.name, kills: me.kills, deaths: v.deaths});
      if (me.kills >= GOAL) {
        room.over = true;
        bcast(room, {t: 'end', winner: me.id, winnerName: me.name, board: board(room)});
        clearTimeout(room.timer);
        room.timer = setTimeout(() => { if (rooms.get(room.name) === room) resetRoom(room); }, RESTART_MS);
      }
    } else if (m.t === 'respawn') {
      if (me.alive || now - me.deadAt < MIN_DEAD_MS - 200) return;
      me.alive = true; me.hp = 100; me.protectUntil = now + PROTECT_MS; me.x = num(m.x); me.y = num(m.y); me.z = num(m.z);
      conn.send(JSON.stringify({t: 'hp', hp: 100}));
      bcast(room, {t: 'respawn', id: me.id, x: me.x, y: me.y, z: me.z});
    } else if (m.t === 'heal') {
      if (!me.alive || me.hp >= 100) return;
      me.hp = Math.min(100, me.hp + 40);
      conn.send(JSON.stringify({t: 'hp', hp: me.hp}));
    }
  };
  conn.onclose = () => {
    clearTimeout(joinTimer);
    if (!me || !room) return;
    const r = room, gone = me; me = null;
    r.players.delete(gone.id);
    bcast(r, {t: 'leave', id: gone.id, name: gone.name});
    if (r.hostId === gone.id) {   // host migration: oldest remaining player takes over
      const next = r.players.values().next().value;
      r.hostId = next ? next.id : null;
      if (next) bcast(r, {t: 'host', id: next.id});
    }
    log(`[${r.name}] ${gone.name} left (${r.players.size})`);
    if (r.players.size === 0) { clearTimeout(r.timer); rooms.delete(r.name); }
  };
}

/* legacy position snapshots ~30x a second (only rooms that use the 's' protocol send anything) */
const r2 = v => Math.round(v * 100) / 100, r3 = v => Math.round(v * 1000) / 1000;
setInterval(() => {
  for (const room of rooms.values()) {
    if (room.players.size < 2) continue;
    let body = '';
    for (const p of room.players.values()) if (p.alive && p.hasPos)
      body += (body ? ',' : '') + '[' + p.id + ',' + r2(p.x) + ',' + r2(p.y) + ',' + r2(p.z) + ',' + r3(p.yaw) + ',' + r3(p.pitch) + ',' + (p.g ? 1 : 0) + ']';
    if (!body) continue;
    const frame = textFrame('{"t":"snap","ts":' + Date.now() + ',"p":[' + body + ']}');
    for (const p of room.players.values()) if (p.conn.open && p.conn.backlog <= BACKLOG) p.conn.sendFrame(frame);
  }
}, TICK_MS);
/* every second: refill flood-control allowances, count rates, disconnect players who keep flooding */
let lastMsgs = 0, lastBytes = 0;
setInterval(() => {
  stats.rate = stats.msgs - lastMsgs; lastMsgs = stats.msgs; stats.rateBytes = stats.bytesIn - lastBytes; lastBytes = stats.bytesIn;
  for (const c of conns) {
    c.tokens = Math.min(RATE_MSGS * 2, c.tokens + RATE_MSGS); c.bytes = Math.min(RATE_BYTES * 2, c.bytes + RATE_BYTES);
    if (c.floodedThisSec) { c.floodedThisSec = false; if (++c.floodSecs >= FLOOD_KICK) { stats.kicked++; log('disconnecting a flooding client', c.ip); c.close(1008); } }
    else if (c.floodSecs) c.floodSecs--;
  }
}, 1000);
/* keep-alive: ping every 15 s; a client silent for 45 s (school Wi-Fi roaming, lid shut) is removed so ghosts never fill a room */
setInterval(() => {
  const now = Date.now();
  for (const c of [...conns]) { if (now - c.lastSeen > IDLE_MS) c.terminate(); else c.sendFrame(PING_FRAME); }
}, PING_MS);

/* ---------------- stay up, shut down cleanly ---------------- */
process.on('uncaughtException', e => log('UNCAUGHT (kept running):', e && e.stack || e));
process.on('unhandledRejection', e => log('UNHANDLED REJECTION (kept running):', e && e.stack || e));
function shutdown(sig) {
  if (shuttingDown) return; shuttingDown = true;
  log(sig + ': closing ' + conns.size + ' connections');
  server.close();
  for (const c of [...conns]) c.close(1012);   // 1012 = "service restart": the game reconnects by itself
  setTimeout(() => process.exit(0), 1500).unref();
}
process.on('SIGTERM', () => shutdown('SIGTERM'));
process.on('SIGINT', () => shutdown('SIGINT'));

server.listen(PORT, () => log(`Bakersfield Ops multiplayer server v2 on http://localhost:${PORT}` + (ORIGINS.length ? ' (origins: ' + ORIGINS.join(', ') + ')' : '')));
