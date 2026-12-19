'use strict';
/* VKI Scan – Dokumente und Visitenkarten scannen. Alles läuft im Gerät, kein Server. */
const VERSION = '1.3.0';
const $ = s => document.querySelector(s);
const $$ = s => [...document.querySelectorAll(s)];
const TEST = new URLSearchParams(location.search).has('test');
const IOS = /iPad|iPhone|iPod/.test(navigator.userAgent) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1);
const COLORS = ['#111418', '#1f5fbf', '#d52b1e', '#2f8a3a', '#f2c200'];
const HOLD = 700;            // ms ruhige Erkennung bis zur Auslösung
const FP_T = 0.5;            // Schwelle "andere Seite" im Fingerabdruck

/* ================= Einstellungen ================= */
const DEF = { auto: true, ocr: true, clientId: '', tenant: '', folder: 'Scans' };
let S = Object.assign({}, DEF, safeJson(localStorage.getItem('vkiscan.set')));
function safeJson(s) { try { return JSON.parse(s) || {}; } catch (e) { return {}; } }
const saveSet = () => localStorage.setItem('vkiscan.set', JSON.stringify(S));

/* ================= Speicher (IndexedDB) ================= */
const DB = (() => {
  let p;
  const open = () => p || (p = new Promise((res, rej) => {
    const r = indexedDB.open('vkiscan', 1);
    r.onupgradeneeded = () => { const db = r.result; db.createObjectStore('pages', { keyPath: 'id' }); db.createObjectStore('kv'); };
    r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error);
  }));
  const tx = async (store, mode, fn) => {
    const db = await open();
    return new Promise((res, rej) => {
      const t = db.transaction(store, mode); const req = fn(t.objectStore(store));
      t.oncomplete = () => res(req ? req.result : undefined); t.onerror = () => rej(t.error); t.onabort = () => rej(t.error);
    });
  };
  return {
    put: v => tx('pages', 'readwrite', s => s.put(v)),
    del: id => tx('pages', 'readwrite', s => s.delete(id)),
    all: () => tx('pages', 'readonly', s => s.getAll()),
    clear: () => tx('pages', 'readwrite', s => s.clear()),
    get: k => tx('kv', 'readonly', s => s.get(k)),
    set: (k, v) => tx('kv', 'readwrite', s => s.put(v, k)),
    rm: k => tx('kv', 'readwrite', s => s.delete(k)),
  };
})();

/* ================= Hilfen ================= */
const sleep = ms => new Promise(r => setTimeout(r, ms));
const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
const pad = n => String(n).padStart(2, '0');
function stamp(d) { return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}_${pad(d.getHours())}-${pad(d.getMinutes())}-${pad(d.getSeconds())}`; }
function canvasBlob(cv, type = 'image/jpeg', q = 0.9) {
  return new Promise((res, rej) => cv.toBlob(b => b ? res(b) : rej(new Error('Bild konnte nicht erzeugt werden')), type, q));
}
async function loadImg(blob) {
  if (window.createImageBitmap) { try { return await createImageBitmap(blob); } catch (e) { /* Rückfall */ } }
  const url = URL.createObjectURL(blob);
  try {
    const im = new Image(); im.src = url; await im.decode(); return im;
  } finally { setTimeout(() => URL.revokeObjectURL(url), 1000); }
}
function mkCanvas(w, h) { const c = document.createElement('canvas'); c.width = Math.max(1, Math.round(w)); c.height = Math.max(1, Math.round(h)); return c; }
let toastTimer = 0;
function toast(text, btn, fn, ms = 3500) {
  $('#toastText').textContent = text;
  const b = $('#toastBtn');
  if (btn) { b.textContent = btn; b.hidden = false; b.onclick = () => { hideToast(); fn(); }; } else b.hidden = true;
  $('#toast').hidden = false; clearTimeout(toastTimer); toastTimer = setTimeout(hideToast, ms);
}
function hideToast() { $('#toast').hidden = true; }
function vibrate(ms) { try { navigator.vibrate && navigator.vibrate(ms); } catch (e) { } }

/* ================= Geometrie ================= */
function solve(A, b) {               // Gauss mit Pivotsuche
  const n = b.length;
  for (let i = 0; i < n; i++) {
    let m = i; for (let r = i + 1; r < n; r++) if (Math.abs(A[r][i]) > Math.abs(A[m][i])) m = r;
    [A[i], A[m]] = [A[m], A[i]]; [b[i], b[m]] = [b[m], b[i]];
    const p = A[i][i] || 1e-12;
    for (let r = i + 1; r < n; r++) { const f = A[r][i] / p; if (!f) continue; for (let c = i; c < n; c++) A[r][c] -= f * A[i][c]; b[r] -= f * b[i]; }
  }
  const x = new Array(n);
  for (let i = n - 1; i >= 0; i--) { let s = b[i]; for (let c = i + 1; c < n; c++) s -= A[i][c] * x[c]; x[i] = s / (A[i][i] || 1e-12); }
  return x;
}
function homography(src, dst) {      // bildet src-Punkte auf dst-Punkte ab
  const A = [], b = [];
  for (let i = 0; i < 4; i++) {
    const [u, v] = src[i], [x, y] = dst[i];
    A.push([u, v, 1, 0, 0, 0, -u * x, -v * x]); b.push(x);
    A.push([0, 0, 0, u, v, 1, -u * y, -v * y]); b.push(y);
  }
  return solve(A, b);
}
function applyH(h, u, v) { const z = h[6] * u + h[7] * v + 1; return [(h[0] * u + h[1] * v + h[2]) / z, (h[3] * u + h[4] * v + h[5]) / z]; }
function cross(o, a, b) { return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]); }
function hull(pts) {
  pts.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const lo = [], up = [];
  for (const p of pts) { while (lo.length >= 2 && cross(lo[lo.length - 2], lo[lo.length - 1], p) <= 0) lo.pop(); lo.push(p); }
  for (let i = pts.length - 1; i >= 0; i--) { const p = pts[i]; while (up.length >= 2 && cross(up[up.length - 2], up[up.length - 1], p) <= 0) up.pop(); up.push(p); }
  up.pop(); lo.pop(); return lo.concat(up);
}
function polyArea(q) { let a = 0; for (let i = 0; i < q.length; i++) { const p = q[i], r = q[(i + 1) % q.length]; a += p[0] * r[1] - r[0] * p[1]; } return Math.abs(a) / 2; }
function orderQuad(q) {              // oben links, oben rechts, unten rechts, unten links
  const cx = q.reduce((s, p) => s + p[0], 0) / 4, cy = q.reduce((s, p) => s + p[1], 0) / 4;
  const s = q.slice().sort((a, b) => Math.atan2(a[1] - cy, a[0] - cx) - Math.atan2(b[1] - cy, b[0] - cx));
  let k = 0, best = Infinity;
  s.forEach((p, i) => { if (p[0] + p[1] < best) { best = p[0] + p[1]; k = i; } });
  return [0, 1, 2, 3].map(i => s[(k + i) % 4]);
}
function quadFromHull(H) {
  const n = H.length; if (n < 4) return null;
  let ia = 0, ic = 0, dm = -1;
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const d = dist(H[i], H[j]); if (d > dm) { dm = d; ia = i; ic = j; } }
  const side = (i, s) => { let bi = -1, bd = 0; for (let k = 0; k < n; k++) { const c = cross(H[ia], H[ic], H[k]) * s; if (c > bd) { bd = c; bi = k; } } return bi; };
  const ib = side(0, 1), id = side(0, -1);
  if (ib < 0 || id < 0) return null;
  let idx = [ia, ib, ic, id];
  for (let it = 0; it < 3; it++) {
    for (let c = 0; c < 4; c++) {
      let best = idx[c], ba = -1;
      for (let k = 0; k < n; k++) {
        const t = idx.slice(); t[c] = k; const a = polyArea(orderQuad(t.map(i => H[i])));
        if (a > ba) { ba = a; best = k; }
      }
      idx[c] = best;
    }
  }
  return orderQuad(idx.map(i => H[i].slice()));
}
function angleOk(q, lo, hi) {
  for (let i = 0; i < 4; i++) {
    const a = q[(i + 3) % 4], b = q[i], c = q[(i + 1) % 4];
    const v1 = [a[0] - b[0], a[1] - b[1]], v2 = [c[0] - b[0], c[1] - b[1]];
    const ang = Math.acos(Math.max(-1, Math.min(1, (v1[0] * v2[0] + v1[1] * v2[1]) / (Math.hypot(...v1) * Math.hypot(...v2) || 1)))) * 180 / Math.PI;
    if (ang < lo || ang > hi) return false;
  }
  for (let i = 0; i < 4; i++) if (cross(q[i], q[(i + 1) % 4], q[(i + 2) % 4]) <= 0) return false;
  return true;
}

/* ================= Seitenerkennung ================= */
const DET_LONG = 256;
const detCv = mkCanvas(1, 1);
let detCtx = null;
function detectFrom(src, sw, sh, mode) {
  const s = DET_LONG / Math.max(sw, sh), w = Math.round(sw * s), h = Math.round(sh * s);
  if (detCv.width !== w || detCv.height !== h) { detCv.width = w; detCv.height = h; detCtx = null; }
  const ctx = detCtx || (detCtx = detCv.getContext('2d', { willReadFrequently: true }));
  ctx.drawImage(src, 0, 0, w, h);
  const d = ctx.getImageData(0, 0, w, h).data, n = w * h;
  const v = new Uint8Array(n), g = new Uint8Array(n), hist = new Uint32Array(256);
  for (let i = 0, j = 0; i < n; i++, j += 4) {
    const r = d[j], gg = d[j + 1], b = d[j + 2];
    g[i] = (r * 77 + gg * 150 + b * 29) >> 8;
    const mn = Math.min(r, gg, b), mx = Math.max(r, gg, b);
    const x = mn - ((mx - mn) >> 1); v[i] = x < 0 ? 0 : x; hist[v[i]]++;
  }
  const out = { quad: null, g, w, h, inv: sw / w, diag: Math.hypot(w, h) };
  // Otsu-Schwelle
  let sum = 0; for (let i = 0; i < 256; i++) sum += i * hist[i];
  let sb = 0, wb = 0, best = 0, t = 128;
  for (let i = 0; i < 256; i++) {
    wb += hist[i]; if (!wb) continue; const wf = n - wb; if (!wf) break;
    sb += i * hist[i]; const mb = sb / wb, mf = (sum - sb) / wf, bt = wb * wf * (mb - mf) * (mb - mf);
    if (bt > best) { best = bt; t = i; }
  }
  t = Math.max(t, 60);
  let a1 = 0, n1 = 0, a0 = 0, n0 = 0;
  for (let i = 0; i < 256; i++) { if (i > t) { a1 += i * hist[i]; n1 += hist[i]; } else { a0 += i * hist[i]; n0 += hist[i]; } }
  if (!n1 || !n0 || a1 / n1 - a0 / n0 < 35) return out;
  // Maske, Öffnen (Erodieren + Dehnen) gegen Brücken und Flecken
  let m = new Uint8Array(n); for (let i = 0; i < n; i++) m[i] = v[i] > t ? 1 : 0;
  const morph = (src, er) => {
    const o = new Uint8Array(n);
    for (let y = 1; y < h - 1; y++) for (let x = 1; x < w - 1; x++) {
      const i = y * w + x, s4 = src[i - 1] + src[i + 1] + src[i - w] + src[i + w] + src[i];
      o[i] = er ? (s4 === 5 ? 1 : 0) : (s4 > 0 ? 1 : 0);
    }
    return o;
  };
  m = morph(morph(m, true), false);
  // Zusammenhängende Flächen
  const lab = new Int32Array(n), stack = new Int32Array(n);
  let nl = 0, bestL = 0, bestScore = 0;
  const info = [null];
  for (let i = 0; i < n; i++) {
    if (!m[i] || lab[i]) continue;
    nl++; let sp = 0; stack[sp++] = i; lab[i] = nl;
    let area = 0, x0 = w, x1 = 0, y0 = h, y1 = 0;
    while (sp) {
      const k = stack[--sp]; area++;
      const x = k % w, y = (k / w) | 0;
      if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y;
      if (x > 0 && m[k - 1] && !lab[k - 1]) { lab[k - 1] = nl; stack[sp++] = k - 1; }
      if (x < w - 1 && m[k + 1] && !lab[k + 1]) { lab[k + 1] = nl; stack[sp++] = k + 1; }
      if (y > 0 && m[k - w] && !lab[k - w]) { lab[k - w] = nl; stack[sp++] = k - w; }
      if (y < h - 1 && m[k + w] && !lab[k + w]) { lab[k + w] = nl; stack[sp++] = k + w; }
    }
    const borders = (x0 <= 1) + (x1 >= w - 2) + (y0 <= 1) + (y1 >= h - 2);
    info.push({ area, x0, x1, y0, y1 });
    if (borders >= 3) continue;
    const center = x0 < w / 2 && x1 > w / 2 && y0 < h / 2 && y1 > h / 2 ? 1 : 0.6;
    const sc = area * center;
    if (sc > bestScore) { bestScore = sc; bestL = nl; }
  }
  if (!bestL) return out;
  const I = info[bestL];
  const minFrac = mode === 'card' ? 0.05 : 0.10;
  if (I.area < n * minFrac * 0.8) return out;
  // Randpunkte je Zeile und Spalte, Flächeninhalt inklusive Löcher (Schrift)
  const pts = []; let spanArea = 0;
  for (let y = I.y0; y <= I.y1; y++) {
    let l = -1, r = -1;
    for (let x = I.x0; x <= I.x1; x++) if (lab[y * w + x] === bestL) { if (l < 0) l = x; r = x; }
    if (l >= 0) { pts.push([l, y], [r + 1, y]); spanArea += r - l + 1; }
  }
  for (let x = I.x0; x <= I.x1; x++) {
    let tp = -1, bt = -1;
    for (let y = I.y0; y <= I.y1; y++) if (lab[y * w + x] === bestL) { if (tp < 0) tp = y; bt = y; }
    if (tp >= 0) pts.push([x, tp], [x, bt + 1]);
  }
  const H = hull(pts); const q = quadFromHull(H); if (!q) return out;
  const qa = polyArea(q);
  if (qa < n * minFrac) return out;
  if (spanArea / qa < 0.86) return out;
  if (!angleOk(q, 55, 125)) return out;
  const sA = (dist(q[0], q[1]) + dist(q[2], q[3])) / 2, sB = (dist(q[1], q[2]) + dist(q[3], q[0])) / 2;
  const ratio = Math.min(sA, sB) / Math.max(sA, sB);
  if (mode === 'card' ? (ratio < 0.45 || ratio > 0.85) : ratio < 0.4) return out;
  out.quad = q; return out;
}
function fingerprint(g, w, h, q) {
  const H = homography([[0, 0], [1, 0], [1, 1], [0, 1]], q), GX = 12, GY = 16, f = new Float32Array(GX * GY);
  let k = 0, mean = 0;
  for (let j = 0; j < GY; j++) for (let i = 0; i < GX; i++) {
    let s = 0, c = 0;
    for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
      const [x, y] = applyH(H, 0.08 + 0.84 * (i + 0.5 + dx / 3) / GX, 0.08 + 0.84 * (j + 0.5 + dy / 3) / GY);
      const xi = Math.min(w - 1, Math.max(0, x | 0)), yi = Math.min(h - 1, Math.max(0, y | 0));
      s += g[yi * w + xi]; c++;
    }
    f[k] = s / c; mean += f[k]; k++;
  }
  mean /= f.length; let sd = 0; for (const x of f) sd += (x - mean) ** 2; sd = Math.sqrt(sd / f.length) || 1;
  for (let i = 0; i < f.length; i++) f[i] = (f[i] - mean) / sd;
  return f;
}
function fpDiff(a, b) { let s = 0; for (let i = 0; i < a.length; i++) s += Math.abs(a[i] - b[i]); return s / a.length; }

/* ================= Entzerren und Aufhellen ================= */
function warp(srcData, sw, sh, q, cap) {
  const [tl, tr, br, bl] = q;
  let W = Math.max(dist(tl, tr), dist(bl, br)), H = Math.max(dist(tl, bl), dist(tr, br));
  const f = Math.min(1, cap / Math.max(W, H)); W = Math.max(16, Math.round(W * f)); H = Math.max(16, Math.round(H * f));
  const h = homography([[0, 0], [W, 0], [W, H], [0, H]], q);
  const out = new ImageData(W, H), od = out.data, d = srcData, mx = sw - 1.001, my = sh - 1.001, row = sw * 4;
  let k = 0;
  for (let y = 0; y < H; y++) {
    const vy = y + 0.5;
    let X = h[0] * 0.5 + h[1] * vy + h[2], Y = h[3] * 0.5 + h[4] * vy + h[5], Z = h[6] * 0.5 + h[7] * vy + 1;
    for (let x = 0; x < W; x++, k += 4) {
      const iz = 1 / Z; let fx = X * iz - 0.5, fy = Y * iz - 0.5;
      X += h[0]; Y += h[3]; Z += h[6];
      if (fx < 0) fx = 0; else if (fx > mx) fx = mx;
      if (fy < 0) fy = 0; else if (fy > my) fy = my;
      const x0 = fx | 0, y0 = fy | 0, ax = fx - x0, ay = fy - y0;
      const i = (y0 * sw + x0) * 4, j = i + row;
      const w00 = (1 - ax) * (1 - ay), w10 = ax * (1 - ay), w01 = (1 - ax) * ay, w11 = ax * ay;
      od[k] = d[i] * w00 + d[i + 4] * w10 + d[j] * w01 + d[j + 4] * w11;
      od[k + 1] = d[i + 1] * w00 + d[i + 5] * w10 + d[j + 1] * w01 + d[j + 5] * w11;
      od[k + 2] = d[i + 2] * w00 + d[i + 6] * w10 + d[j + 2] * w01 + d[j + 6] * w11;
      od[k + 3] = 255;
    }
  }
  return out;
}
function enhance(img) {               // Papier weiß, Schrift satt; keine Regler
  const d = img.data, hist = new Uint32Array(256); let n = 0;
  for (let i = 0; i < d.length; i += 16) { hist[(d[i] * 77 + d[i + 1] * 150 + d[i + 2] * 29) >> 8]++; n++; }
  const pct = p => { let c = 0; for (let i = 0; i < 256; i++) { c += hist[i]; if (c >= n * p) return i; } return 255; };
  const hi = pct(0.90); let lo = Math.min(pct(0.015), 70);
  if (hi - lo < 60 || hi < 90) return img;
  const lut = new Uint8ClampedArray(256), sc = 250 / (hi - lo);
  for (let i = 0; i < 256; i++) lut[i] = (i - lo) * sc;
  for (let i = 0; i < d.length; i += 4) { d[i] = lut[d[i]]; d[i + 1] = lut[d[i + 1]]; d[i + 2] = lut[d[i + 2]]; }
  return img;
}

/* ================= Seiten ================= */
const pages = [];          // Dokumentseiten des laufenden Scans
let card = null;           // aktuelle Visitenkarte
let camMode = 'doc';
let changeTick = 0;        // ändert sich bei jeder Änderung, für die PDF-Vorbereitung
const newId = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 7);

async function rawCanvasOf(p) { const im = await loadImg(p.rawBlob); const c = mkCanvas(p.rawW, p.rawH); c.getContext('2d').drawImage(im, 0, 0, p.rawW, p.rawH); im.close && im.close(); return c; }
async function rewarp(p, rawCv) {
  const cv = rawCv || await rawCanvasOf(p);
  const sd = cv.getContext('2d').getImageData(0, 0, cv.width, cv.height);
  const out = enhance(warp(sd.data, cv.width, cv.height, p.quad, p.kind === 'card' ? 1800 : 2200));
  const oc = mkCanvas(out.width, out.height); oc.getContext('2d').putImageData(out, 0, 0);
  p.warpedBlob = await canvasBlob(oc, 'image/jpeg', 0.9); p.ww = out.width; p.wh = out.height;
  p.ocr = null; p.ver = (p.ver || 0) + 1;
}
async function orientedCanvas(p, withAnnots, maxSide = 0) {
  const im = await loadImg(p.warpedBlob);
  const rot = p.rot % 4, sw = p.ww, sh = p.wh;
  let W = rot % 2 ? sh : sw, H = rot % 2 ? sw : sh;
  const f = maxSide ? Math.min(1, maxSide / Math.max(W, H)) : 1;
  const c = mkCanvas(W * f, H * f), x = c.getContext('2d');
  x.save(); x.scale(c.width / W, c.height / H);
  x.translate(W / 2, H / 2); x.rotate(rot * Math.PI / 2); x.drawImage(im, -sw / 2, -sh / 2, sw, sh); x.restore();
  im.close && im.close();
  if (withAnnots && p.annots && p.annots.length) drawAnnots(x, c.width, c.height, p.annots);
  return c;
}
async function refreshThumb(p) {
  const c = await orientedCanvas(p, true, 360);
  const b = await canvasBlob(c, 'image/jpeg', 0.8);
  if (p.thumb) URL.revokeObjectURL(p.thumb);
  p.thumb = URL.createObjectURL(b);
}
function persist(p) {
  if (p.kind === 'card') return Promise.resolve();
  const { id, n, rawBlob, rawW, rawH, quad, warpedBlob, ww, wh, rot, annots, ocr, ver } = p;
  return DB.put({ id, n, rawBlob, rawW, rawH, quad, warpedBlob, ww, wh, rot, annots, ocr, ver }).catch(e => console.warn('Speichern', e));
}
async function pageChanged(p, opts = {}) {
  changeTick++;
  if (opts.ocr) { p.ocr = null; }
  await refreshThumb(p);
  await persist(p);
  if (p.kind !== 'card') { renderCamStrip(); if (screen === 'done') renderGrid(); queueOcr(); }
}
function rotateAnnots(list) {          // 90 Grad im Uhrzeigersinn
  const t = ([x, y]) => [1 - y, x];
  for (const a of list) {
    if (a.pts) a.pts = a.pts.map(t);
    if (a.a) a.a = t(a.a); if (a.b) a.b = t(a.b); if (a.p) a.p = t(a.p);
  }
}

/* ================= Markierungen ================= */
function drawAnnots(x, W, H, list, extra) {
  const U = (W + H) / 2;
  const all = extra ? list.concat([extra]) : list;
  for (const a of all) {
    x.save();
    x.strokeStyle = x.fillStyle = a.c; x.lineCap = 'round'; x.lineJoin = 'round';
    if (a.t === 'marker') { x.globalAlpha = 0.38; x.globalCompositeOperation = 'multiply'; }
    x.lineWidth = a.w * U;
    if (a.t === 'pen' || a.t === 'marker') {
      x.beginPath(); a.pts.forEach(([u, v], i) => i ? x.lineTo(u * W, v * H) : x.moveTo(u * W, v * H));
      if (a.pts.length === 1) x.lineTo(a.pts[0][0] * W + 0.1, a.pts[0][1] * H);
      x.stroke();
    } else if (a.t === 'line') {
      x.beginPath(); x.moveTo(a.a[0] * W, a.a[1] * H); x.lineTo(a.b[0] * W, a.b[1] * H); x.stroke();
    } else if (a.t === 'ellipse') {
      const cx = (a.a[0] + a.b[0]) / 2 * W, cy = (a.a[1] + a.b[1]) / 2 * H;
      const rx = Math.abs(a.a[0] - a.b[0]) / 2 * W, ry = Math.abs(a.a[1] - a.b[1]) / 2 * H;
      x.beginPath(); x.ellipse(cx, cy, Math.max(rx, 1), Math.max(ry, 1), 0, 0, Math.PI * 2); x.stroke();
    } else if (a.t === 'text') {
      x.font = `600 ${a.s * U}px -apple-system, "Segoe UI", Roboto, sans-serif`; x.textBaseline = 'middle';
      x.fillText(a.text, a.p[0] * W, a.p[1] * H);
    }
    x.restore();
  }
}

/* ================= Texterkennung (OCR) ================= */
let ocrWorker = null, ocrInit = null, ocrRunning = false, ocrBroken = false;
function getWorker() {
  if (ocrWorker) return Promise.resolve(ocrWorker);
  if (!ocrInit) {
    ocrInit = (async () => {
      for (let i = 0; i < 50 && !window.Tesseract; i++) await sleep(100);
      if (!window.Tesseract) throw new Error('OCR-Baustein fehlt');
      const base = new URL('vendor/', location.href).href;
      const w = await Tesseract.createWorker('deu', 1, {
        workerPath: base + 'worker.min.js', corePath: base + 'core/', langPath: base + 'lang',
        gzip: true, workerBlobURL: false,
      });
      ocrWorker = w; return w;
    })().catch(e => { ocrBroken = true; ocrInit = null; throw e; });
  }
  return ocrInit;
}
function flattenOcr(data) {
  let lines = data.lines, words = data.words;
  if ((!lines || !lines.length) && data.blocks) {
    lines = []; words = [];
    for (const b of data.blocks) for (const p of b.paragraphs || []) for (const l of p.lines || []) { lines.push(l); for (const w of l.words || []) words.push(w); }
  }
  return { lines: lines || [], words: words || [], text: data.text || '', conf: data.confidence || 0 };
}
async function ocrCanvas(c) {
  const w = await getWorker();
  // als JPEG-Datei übergeben: Kodieren und Dekodieren laufen dann nicht auf dem Bedien-Faden
  const blob = await canvasBlob(c, 'image/jpeg', 0.92);
  const r = await w.recognize(blob, {}, { blocks: true, text: true });
  return flattenOcr(r.data);
}
async function queueOcr() {
  if (ocrRunning) return;
  if (!S.ocr || ocrBroken) { updateDoneStatus(); return; }
  ocrRunning = true;
  try {
    for (; ;) {
      const p = pages.find(x => !x.ocr && !x.pending && x.warpedBlob);
      if (!p) break;
      const ver = p.ver; updateDoneStatus();
      try {
        const c = await orientedCanvas(p, false, 2200);
        const r = await ocrCanvas(c);
        if (p.ver !== ver || !pages.includes(p)) continue;
        p.ocr = {
          words: r.words.filter(w => w.text && w.text.trim()).map(w => ({
            t: w.text.trim(), x0: w.bbox.x0 / c.width, y0: w.bbox.y0 / c.height, x1: w.bbox.x1 / c.width, y1: w.bbox.y1 / c.height,
          })),
        };
        changeTick++; persist(p);
      } catch (e) {
        console.warn('OCR', e);
        if (ocrBroken) { toast('Texterkennung nicht verfügbar, PDF ohne Text'); break; }
        p.ocr = { words: [], err: true };
      }
    }
  } finally { ocrRunning = false; updateDoneStatus(); }
}

/* ================= PDF ================= */
const WIN = { '€': 0x80, '‚': 0x82, '„': 0x84, '…': 0x85, '‘': 0x91, '’': 0x92, '“': 0x93, '”': 0x94, '•': 0x95, '–': 0x96, '—': 0x97 };
function pdfStr(s) {
  let o = '(';
  for (const ch of s) {
    let c = ch.codePointAt(0);
    if (WIN[ch]) c = WIN[ch]; else if (c > 255 || (c > 126 && c < 160)) c = 63;
    if (c === 40 || c === 41 || c === 92) o += '\\' + ch;
    else if (c < 32 || c > 126) o += '\\' + c.toString(8).padStart(3, '0');
    else o += ch;
  }
  return o + ')';
}
function bytes(s) { const b = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i) & 255; return b; }
function buildPdf(items, title) {
  const chunks = []; let len = 0; const offs = [];
  const push = b => { if (typeof b === 'string') b = bytes(b); chunks.push(b); len += b.length; };
  const obj = (num, body) => { offs[num] = len; push(`${num} 0 obj\n`); if (typeof body === 'string') push(body); else body(); push('\nendobj\n'); };
  push('%PDF-1.4\n'); push(new Uint8Array([37, 226, 227, 207, 211, 10]));
  const N = items.length, kids = [];
  for (let i = 0; i < N; i++) kids.push(`${5 + i * 3} 0 R`);
  const d = new Date();
  const dstr = `D:${d.getFullYear()}${pad(d.getMonth() + 1)}${pad(d.getDate())}${pad(d.getHours())}${pad(d.getMinutes())}${pad(d.getSeconds())}`;
  obj(1, '<< /Type /Catalog /Pages 2 0 R >>');
  obj(2, `<< /Type /Pages /Count ${N} /Kids [${kids.join(' ')}] >>`);
  obj(3, '<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>');
  obj(4, `<< /Title ${pdfStr(title)} /Producer (VKI Scan ${VERSION}) /CreationDate (${dstr}) >>`);
  items.forEach((it, i) => {
    const po = 5 + i * 3, co = po + 1, io = po + 2;
    const sc = 842 / Math.max(it.w, it.h), pw = +(it.w * sc).toFixed(2), ph = +(it.h * sc).toFixed(2);
    let cs = `q ${pw} 0 0 ${ph} 0 0 cm /Im0 Do Q\n`;
    if (it.words && it.words.length) {
      cs += 'BT 3 Tr\n';
      for (const w of it.words) {
        const hgt = (w.y1 - w.y0) * ph, wid = (w.x1 - w.x0) * pw;
        if (hgt <= 0 || wid <= 0) continue;
        const size = Math.max(1, hgt * 0.9), tz = Math.max(1, Math.min(1000, 100 * wid / (w.t.length * 0.5 * size)));
        const x = w.x0 * pw, y = ph - w.y1 * ph + hgt * 0.18;
        cs += `/F1 ${size.toFixed(2)} Tf ${tz.toFixed(1)} Tz 1 0 0 1 ${x.toFixed(2)} ${y.toFixed(2)} Tm ${pdfStr(w.t + ' ')} Tj\n`;
      }
      cs += 'ET\n';
    }
    const csb = bytes(cs);
    obj(po, `<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ${pw} ${ph}] /Resources << /XObject << /Im0 ${io} 0 R >> /Font << /F1 3 0 R >> >> /Contents ${co} 0 R >>`);
    obj(co, () => { push(`<< /Length ${csb.length} >>\nstream\n`); push(csb); push('\nendstream'); });
    obj(io, () => {
      push(`<< /Type /XObject /Subtype /Image /Width ${it.w} /Height ${it.h} /ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length ${it.jpeg.length} >>\nstream\n`);
      push(it.jpeg); push('\nendstream');
    });
  });
  const total = 5 + N * 3, xref = len;
  let x = `xref\n0 ${total}\n0000000000 65535 f \n`;
  for (let i = 1; i < total; i++) x += String(offs[i]).padStart(10, '0') + ' 00000 n \n';
  push(x); push(`trailer\n<< /Size ${total} /Root 1 0 R /Info 4 0 R >>\nstartxref\n${xref}\n%%EOF\n`);
  return new Blob(chunks, { type: 'application/pdf' });
}
async function makePdf() {
  const items = [];
  for (const p of pages) {
    const c = await orientedCanvas(p, true, 2200);
    const jb = await canvasBlob(c, 'image/jpeg', 0.85);
    items.push({ jpeg: new Uint8Array(await jb.arrayBuffer()), w: c.width, h: c.height, words: p.ocr ? p.ocr.words : [] });
  }
  return buildPdf(items, $('#dnName').value || 'VKI-Scan');
}

/* ================= Kamera ================= */
const video = $('#video');
let stream = null, track = null, camBusy = false, wakeLock = null, screen = 'cam';
async function startCamera() {
  if (stream || camBusy || document.hidden) return;
  camBusy = true;
  try {
    if (TEST) stream = testStream();
    else {
      if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) throw new Error('Diese Seite braucht HTTPS und einen aktuellen Browser.');
      stream = await navigator.mediaDevices.getUserMedia({ audio: false, video: { facingMode: { ideal: 'environment' }, width: { ideal: 4096 }, height: { ideal: 3072 } } });
    }
    track = stream.getVideoTracks()[0];
    video.srcObject = stream;
    await video.play().catch(() => { });
    tuneTrack();
    $('#camerr').hidden = true;
    lockWake();
  } catch (e) {
    stream = null; track = null;
    $('#camerrText').textContent = (e && e.name === 'NotAllowedError') ? 'Kamerazugriff wurde nicht erlaubt. In den Einstellungen der Seite die Kamera freigeben.' : 'Kamera nicht verfügbar: ' + (e.message || e);
    $('#camerr').hidden = false;
  }
  camBusy = false;
}
function stopCamera() {
  if (stream) stream.getTracks().forEach(t => t.stop());
  stream = null; track = null; video.srcObject = null; torchOn = false;
}
let torchOn = false;
function tuneTrack() {
  if (!track || !track.getCapabilities) { $('#btnTorch').hidden = true; return; }
  const caps = track.getCapabilities();
  const adv = [];
  if (caps.focusMode && caps.focusMode.includes('continuous')) adv.push({ focusMode: 'continuous' });
  if (caps.exposureMode && caps.exposureMode.includes('continuous')) adv.push({ exposureMode: 'continuous' });
  if (adv.length) track.applyConstraints({ advanced: adv }).catch(() => { });
  $('#btnTorch').hidden = !caps.torch;
}
async function lockWake() { try { if ('wakeLock' in navigator && !wakeLock) { wakeLock = await navigator.wakeLock.request('screen'); wakeLock.addEventListener('release', () => wakeLock = null); } } catch (e) { } }

/* Testquelle ohne Kamera: ?test=1 */
function testStream() {
  const c = mkCanvas(1280, 960), x = c.getContext('2d'); let t0 = performance.now();
  const draw = () => {
    const t = (performance.now() - t0) / 1000, k = Math.floor(t / 5) % 3;
    x.fillStyle = '#4a3423'; x.fillRect(0, 0, 1280, 960);
    x.fillStyle = '#5a4030'; for (let i = 0; i < 960; i += 24) x.fillRect(0, i, 1280, 6);
    const isCard = camMode === 'card';
    x.save(); x.translate(640 + Math.sin(t * 0.3) * 4, 480); x.rotate(-0.08 + k * 0.03);
    const W = isCard ? 680 : 600, H = isCard ? 400 : 820;
    x.shadowColor = 'rgba(0,0,0,.5)'; x.shadowBlur = 30; x.fillStyle = '#f4f1ea'; x.fillRect(-W / 2, -H / 2, W, H); x.shadowBlur = 0;
    x.fillStyle = '#1b1d22';
    if (isCard) {
      x.font = 'bold 40px Arial'; x.fillText('Dr. Anna Beispiel', -300, -120);
      x.font = '26px Arial'; x.fillText('Geschäftsführerin', -300, -78);
      x.fillText('Muster Immobilien GmbH', -300, -36);
      x.font = '24px Arial'; x.fillText('Hauptstraße 12, 07743 Jena', -300, 30);
      x.fillText('Tel. 03641 123456', -300, 70); x.fillText('Mobil 0171 9876543', -300, 105);
      x.fillText('anna.beispiel@muster-immo.de', -300, 140); x.fillText('www.muster-immo.de', -300, 175);
    } else {
      x.font = 'bold 44px Arial'; x.fillText('VKI Scan Testseite ' + (k + 1), -250, -330);
      x.font = '24px Arial';
      for (let i = 0; i < 18; i++) x.fillText((k === 1 ? 'Rechnung Position ' : 'Mietvertrag Absatz ') + (i + 1) + ' Lorem ipsum dolor', -250, -260 + i * 36 + (k === 2 ? 40 : 0));
    }
    x.restore();
  };
  setInterval(draw, 66); draw();
  return c.captureStream(15);
}

/* ================= Erkennungsschleife ================= */
const ov = $('#ov'), ovx = ov.getContext('2d');
const det = { sm: null, since: 0, lost: 0, armed: true, capAt: 0, hits: 0, capQuad: null, capFp: null, res: null, has: false };
let capturing = false;
function resizeOverlay() {
  const dpr = Math.min(2, window.devicePixelRatio || 1), w = ov.clientWidth * dpr, h = ov.clientHeight * dpr;
  if (ov.width !== Math.round(w) || ov.height !== Math.round(h)) { ov.width = Math.round(w); ov.height = Math.round(h); }
}
function toScreen(r, p) {               // Erkennungs-Koordinaten -> Bildschirm (object-fit: cover)
  const vw = video.videoWidth, vh = video.videoHeight, cw = ov.width, ch = ov.height;
  const s = Math.max(cw / vw, ch / vh), ox = (cw - vw * s) / 2, oy = (ch - vh * s) / 2;
  return [p[0] * r.inv * s + ox, p[1] * r.inv * s + oy];
}
function drawOverlay(q, r) {
  ovx.clearRect(0, 0, ov.width, ov.height);
  if (!q || !r) return;
  const P = q.map(p => toScreen(r, p));
  ovx.beginPath(); P.forEach((p, i) => i ? ovx.lineTo(...p) : ovx.moveTo(...p)); ovx.closePath();
  ovx.fillStyle = det.armed ? 'rgba(217,178,94,.16)' : 'rgba(120,200,140,.18)'; ovx.fill();
  ovx.lineWidth = 4; ovx.strokeStyle = det.armed ? '#f1d58e' : '#8fdca0';
  ovx.shadowColor = 'rgba(241,213,142,.8)'; ovx.shadowBlur = 12; ovx.stroke(); ovx.shadowBlur = 0;
  ovx.fillStyle = '#f1d58e'; P.forEach(p => { ovx.beginPath(); ovx.arc(p[0], p[1], 7, 0, Math.PI * 2); ovx.fill(); });
}
function setProgress(p) { $('#btnShutter').style.setProperty('--p', p.toFixed(3)); }
let lastHint = '';
function hint(t) { if (t !== lastHint) { lastHint = t; $('#hint').textContent = t; } }
function arm(now) { det.armed = true; det.since = now; }
function loop() {
  const t0 = performance.now();
  try { tick(t0); } catch (e) { console.error(e); }
  setTimeout(() => requestAnimationFrame(loop), Math.max(0, 80 - (performance.now() - t0)));
}
function tick(now) {
  if (screen !== 'cam') return;
  resizeOverlay();
  if (!stream || !video.videoWidth || video.readyState < 2) { drawOverlay(null); setProgress(0); return; }
  const r = detectFrom(video, video.videoWidth, video.videoHeight, camMode);
  const q = r.quad; det.res = r; det.has = !!q;
  const what = camMode === 'card' ? 'Visitenkarte' : 'Seite';
  if (q) {
    det.lost = 0; det.lostN = 0;
    if (!det.sm) { det.sm = q.map(p => p.slice()); det.since = now; det.steady = 0; }
    else {
      let dev = 0; for (let i = 0; i < 4; i++) dev = Math.max(dev, dist(q[i], det.sm[i]));
      if (dev / r.diag > 0.025) { det.since = now; det.steady = 0; } else det.steady++;
      for (let i = 0; i < 4; i++) { det.sm[i][0] += (q[i][0] - det.sm[i][0]) * 0.55; det.sm[i][1] += (q[i][1] - det.sm[i][1]) * 0.55; }
    }
    if (!det.armed && now - det.capAt > 1200) {      // neue Seite erst nach Pause und anhaltender Änderung
      let moved = 0; if (det.capQuad) for (let i = 0; i < 4; i++) moved = Math.max(moved, dist(q[i], det.capQuad[i]));
      const fpd = det.capFp ? fpDiff(fingerprint(r.g, r.w, r.h, q), det.capFp) : 0;
      det.hits = (moved / r.diag > 0.12 || fpd > FP_T) ? (det.hits || 0) + 1 : 0;
      if (det.hits >= 5) { det.hits = 0; arm(now); }
    }
    // Automatik: Zeit UND mindestens 6 ruhige Bilder in Folge, und erst wenn die vorige Seite fertig ist
    const busy = capWorking || capQueue.length > 0;
    const prog = det.armed && S.auto && !busy ? Math.min(1, (now - det.since) / HOLD, det.steady / 6) : 0;
    setProgress(prog);
    hint(!det.armed ? (camMode === 'card' ? 'Nächste Karte auflegen' : 'Nächste Seite auflegen') : S.auto ? 'Ruhig halten …' : what + ' erkannt · Auslöser drücken');
    if (prog >= 1 && !capturing) capture();
    drawOverlay(det.sm, r);
  } else {
    if (!det.lost) det.lost = now;
    det.lostN = (det.lostN || 0) + 1;
    // als "Blatt weg" gilt erst: über 350 ms UND mindestens 4 Bilder in Folge ohne Erkennung
    if (now - det.lost > 350 && det.lostN >= 4) { det.sm = null; det.steady = 0; if (!det.armed && now - det.capAt > 600) arm(now); }
    setProgress(0);
    hint(camMode === 'card' ? 'Visitenkarte auf dunklen Grund legen' : 'Dokument ins Bild halten');
    drawOverlay(det.lost && now - det.lost < 350 ? det.sm : null, r);
  }
}

/* ================= Aufnahme ================= */
function defaultQuad(w, h) { const mx = w * 0.08, my = h * 0.08; return [[mx, my], [w - mx, my], [w - mx, h - my], [mx, h - my]]; }
function visibleQuad(vw, vh) {          // genau der Ausschnitt, den der Bildschirm zeigt (object-fit: cover)
  const cw = ov.clientWidth || vw, ch = ov.clientHeight || vh, s = Math.max(cw / vw, ch / vh);
  const w = Math.min(vw, cw / s), h = Math.min(vh, ch / s), x = (vw - w) / 2, y = (vh - h) / 2;
  return [[x, y], [x + w, y], [x + w, y + h], [x, y + h]];
}
/* Auslösen nimmt nur das Bild und kehrt sofort zurück; die Verarbeitung läuft danach in einer Warteschlange.
   So reagiert der Knopf immer, auch wenn die vorige Seite noch verarbeitet wird. */
const capQueue = []; let capWorking = false;
const RAW_MAX = 2560;                     // Arbeitsauflösung: reicht für A4 mit rund 220 dpi, 3x schneller als volle Sensorgröße
function capture(manual) {
  if (capturing || !video.videoWidth) return;
  capturing = true; setTimeout(() => { capturing = false; }, 250);
  try {
    const vw0 = video.videoWidth, vh0 = video.videoHeight, k = Math.min(1, RAW_MAX / Math.max(vw0, vh0));
    const vw = Math.round(vw0 * k), vh = Math.round(vh0 * k);
    const raw = mkCanvas(vw, vh); raw.getContext('2d').drawImage(video, 0, 0, vw, vh);
    const fl = $('#flash'); fl.classList.add('go'); setTimeout(() => fl.classList.remove('go'), 60);
    vibrate(30);
    const r = det.res; let quad = null;
    if (det.has && det.sm && r) {
      quad = det.sm.map(p => [p[0] * r.inv * k, p[1] * r.inv * k]);
      det.capQuad = det.sm.map(p => p.slice()); det.capFp = fingerprint(r.g, r.w, r.h, det.sm);
    } else { det.capQuad = null; det.capFp = null; }
    det.armed = false; det.capAt = performance.now(); det.hits = 0;
    quad = quad || visibleQuad(vw, vh);
    const p = { id: newId(), kind: camMode, rawW: vw, rawH: vh, quad, rot: 0, annots: [], ocr: null, ver: 0, pending: true };
    // Sofort-Vorschau aus dem Ausschnitt, damit Zähler und Bild unten links gleich stimmen
    const xs = quad.map(q => q[0]), ys = quad.map(q => q[1]);
    const bx = Math.max(0, Math.min(...xs)), by = Math.max(0, Math.min(...ys)), bw = Math.min(vw, Math.max(...xs)) - bx, bh = Math.min(vh, Math.max(...ys)) - by;
    const tf = 200 / Math.max(bw, bh), tc = mkCanvas(bw * tf, bh * tf);
    tc.getContext('2d').drawImage(raw, bx, by, bw, bh, 0, 0, tc.width, tc.height);
    p.thumb = tc.toDataURL('image/jpeg', 0.7);
    if (camMode === 'card') toast('Visitenkarte wird gelesen …', null, null, 2500);
    else {
      p.n = (pages.reduce((m, x) => Math.max(m, x.n || 0), 0)) + 1;
      pages.push(p); changeTick++; renderCamStrip();
      toast(`Seite ${pages.length} erfasst${quad && det.capQuad ? '' : ' (ganzer Ausschnitt)'}`, 'Korrigieren', () => openEditor(p, 'crop'), 2800);
    }
    capQueue.push({ raw, p, found: !!det.capQuad, mode: camMode });
    processQueue();
  } catch (e) { console.error(e); toast('Aufnahme fehlgeschlagen: ' + (e.message || e)); }
}
async function processQueue() {
  if (capWorking) return; capWorking = true;
  try {
    while (capQueue.length) {
      const j = capQueue.shift();
      try { await processCapture(j); } catch (e) { console.error(e); toast('Aufnahme fehlgeschlagen: ' + (e.message || e)); }
    }
  } finally { capWorking = false; }
}
async function processCapture(j) {
  const p = j.p;
  p.rawBlob = await canvasBlob(j.raw, 'image/jpeg', 0.9);
  await rewarp(p, j.raw);
  j.raw.width = j.raw.height = 1;      // Speicher freigeben
  p.pending = false;
  if (j.mode === 'card') {
    card = p; await refreshThumb(p); openCard();
    if (!j.found) openEditor(p, 'crop');
    return;
  }
  if (!pages.includes(p)) return;       // inzwischen gelöscht
  await pageChanged(p);
  if (ed.waitFor === p) { ed.waitFor = null; openEditor(p, 'crop'); }
}
function renderCamStrip() {
  const n = pages.length;
  $('#count').textContent = n === 1 ? '1 Seite' : n + ' Seiten';
  $('#thumbN').textContent = n;
  const last = pages[n - 1];
  if (last && last.thumb) $('#lastThumb').src = last.thumb; else $('#lastThumb').removeAttribute('src');
  $('#btnFinish').disabled = !n;
}

/* ================= Bildschirme ================= */
let editReturn = 'cam';
function show(name) {
  screen = name;
  $$('.screen').forEach(s => s.classList.toggle('on', s.id === name));
  if (name === 'cam') { startCamera(); det.since = performance.now(); }
  hideToast();
}

/* ================= Bearbeiten ================= */
const ecv = $('#edcv'), ex = ecv.getContext('2d');
const ed = { p: null, mode: 'crop', img: null, quad: null, quad0: null, fit: null, drag: null, tool: 'pen', color: 1, base: null, cur: null, annDirty: false, textAt: null };
async function openEditor(p, mode) {
  if (p.pending) { ed.waitFor = p; toast('Seite wird noch verarbeitet, öffnet gleich …', null, null, 2000); return; }
  editReturn = screen === 'edit' ? editReturn : screen;
  ed.p = p; ed.annDirty = false; ed.cur = null; ed.drag = null;
  ed.img = await loadImg(p.rawBlob);
  ed.quad = p.quad.map(q => q.slice()); ed.quad0 = JSON.stringify(p.quad);
  $('#edDel').hidden = p.kind === 'card';
  $('.seg [data-mode=mark]').hidden = p.kind === 'card';
  show('edit');
  await setEditMode(mode || 'crop');
}
async function setEditMode(m) {
  if (m === 'mark' && ed.mode === 'crop') await applyCrop();
  ed.mode = m;
  $$('.seg button').forEach(b => b.classList.toggle('on', b.dataset.mode === m));
  $('#cropTools').hidden = m !== 'crop'; $('#markTools').hidden = m !== 'mark';
  if (m === 'mark') ed.base = await orientedCanvas(ed.p, false, 2400);
  edResize();
}
function edResize() {
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  ecv.width = Math.round(ecv.clientWidth * dpr); ecv.height = Math.round(ecv.clientHeight * dpr);
  edDraw();
}
function fitRect(iw, ih) {
  const pad = 24 * Math.min(2, window.devicePixelRatio || 1), cw = ecv.width - pad * 2, ch = ecv.height - pad * 2;
  const s = Math.min(cw / iw, ch / ih); return { s, ox: (ecv.width - iw * s) / 2, oy: (ecv.height - ih * s) / 2, iw, ih };
}
function edDraw() {
  ex.clearRect(0, 0, ecv.width, ecv.height);
  if (!ed.p) return;
  const dpr = Math.min(2, window.devicePixelRatio || 1);
  if (ed.mode === 'crop') {
    const im = ed.img, f = ed.fit = fitRect(ed.p.rawW, ed.p.rawH);
    ex.drawImage(im, f.ox, f.oy, f.iw * f.s, f.ih * f.s);
    const P = ed.quad.map(p => [f.ox + p[0] * f.s, f.oy + p[1] * f.s]);
    ex.save(); ex.beginPath(); ex.rect(0, 0, ecv.width, ecv.height); P.forEach((p, i) => i ? ex.lineTo(...p) : ex.moveTo(...p)); ex.closePath();
    ex.fillStyle = 'rgba(4,10,23,.55)'; ex.fill('evenodd'); ex.restore();
    ex.beginPath(); P.forEach((p, i) => i ? ex.lineTo(...p) : ex.moveTo(...p)); ex.closePath();
    ex.lineWidth = 2.5 * dpr; ex.strokeStyle = '#f1d58e'; ex.stroke();
    for (let i = 0; i < 4; i++) {
      const a = P[i], b = P[(i + 1) % 4], m = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
      ex.save(); ex.translate(...m); ex.rotate(Math.atan2(b[1] - a[1], b[0] - a[0]));
      ex.fillStyle = '#f1d58e'; ex.beginPath(); ex.roundRect ? ex.roundRect(-16 * dpr, -5 * dpr, 32 * dpr, 10 * dpr, 5 * dpr) : ex.rect(-16 * dpr, -5 * dpr, 32 * dpr, 10 * dpr); ex.fill(); ex.restore();
    }
    P.forEach(p => { ex.beginPath(); ex.arc(p[0], p[1], 13 * dpr, 0, Math.PI * 2); ex.fillStyle = 'rgba(241,213,142,.35)'; ex.fill(); ex.lineWidth = 3 * dpr; ex.strokeStyle = '#f1d58e'; ex.stroke(); });
    if (ed.drag && ed.drag.pt) drawLoupe(ed.drag.pt, P);
  } else {
    const b = ed.base, f = ed.fit = fitRect(b.width, b.height);
    ex.drawImage(b, f.ox, f.oy, b.width * f.s, b.height * f.s);
    ex.save(); ex.translate(f.ox, f.oy);
    ex.beginPath(); ex.rect(0, 0, b.width * f.s, b.height * f.s); ex.clip();
    drawAnnots(ex, b.width * f.s, b.height * f.s, ed.p.annots, ed.cur);
    ex.restore();
  }
}
function drawLoupe(pt, P) {               // Lupe beim Ziehen, oben links bzw. rechts vom Finger weg
  const dpr = Math.min(2, window.devicePixelRatio || 1), R = 62 * dpr, Z = 2.5, f = ed.fit;
  const sx = f.ox + pt[0] * f.s, sy = f.oy + pt[1] * f.s;
  const cx = sx < ecv.width / 2 ? ecv.width - R - 16 * dpr : R + 16 * dpr, cy = R + 16 * dpr;
  ex.save(); ex.beginPath(); ex.arc(cx, cy, R, 0, Math.PI * 2); ex.clip();
  ex.fillStyle = '#000'; ex.fillRect(cx - R, cy - R, 2 * R, 2 * R);
  ex.translate(cx - sx * Z, cy - sy * Z); ex.scale(Z, Z);
  ex.drawImage(ed.img, f.ox, f.oy, f.iw * f.s, f.ih * f.s);
  ex.beginPath(); P.forEach((p, i) => i ? ex.lineTo(...p) : ex.moveTo(...p)); ex.closePath();
  ex.lineWidth = 1.2 * dpr; ex.strokeStyle = '#f1d58e'; ex.stroke();
  ex.restore();
  ex.beginPath(); ex.arc(cx, cy, R, 0, Math.PI * 2); ex.lineWidth = 3 * dpr; ex.strokeStyle = '#d9b25e'; ex.stroke();
  ex.beginPath(); ex.moveTo(cx - 10 * dpr, cy); ex.lineTo(cx + 10 * dpr, cy); ex.moveTo(cx, cy - 10 * dpr); ex.lineTo(cx, cy + 10 * dpr); ex.lineWidth = 1.5 * dpr; ex.strokeStyle = '#fff'; ex.stroke();
}
function evPt(e) { const r = ecv.getBoundingClientRect(), k = ecv.width / r.width; return [(e.clientX - r.left) * k, (e.clientY - r.top) * k]; }
function clampPt(p) { return [Math.min(ed.p.rawW, Math.max(0, p[0])), Math.min(ed.p.rawH, Math.max(0, p[1]))]; }
ecv.addEventListener('pointerdown', e => {
  if (!ed.p || !ed.fit) return;
  ecv.setPointerCapture(e.pointerId);
  const [sx, sy] = evPt(e), f = ed.fit, dpr = Math.min(2, window.devicePixelRatio || 1);
  if (ed.mode === 'crop') {
    const P = ed.quad.map(p => [f.ox + p[0] * f.s, f.oy + p[1] * f.s]);
    let best = null, bd = 34 * dpr;
    P.forEach((p, i) => { const d = Math.hypot(p[0] - sx, p[1] - sy); if (d < bd) { bd = d; best = { c: i }; } });
    if (!best) {
      let be = 30 * dpr;
      for (let i = 0; i < 4; i++) {
        const a = P[i], b = P[(i + 1) % 4], d = Math.hypot((a[0] + b[0]) / 2 - sx, (a[1] + b[1]) / 2 - sy);
        if (d < be) { be = d; best = { e: i }; }
      }
    }
    if (best) { best.last = [(sx - f.ox) / f.s, (sy - f.oy) / f.s]; ed.drag = best; }
  } else {
    const W = ed.base.width * f.s, H = ed.base.height * f.s;
    const u = (sx - f.ox) / W, v = (sy - f.oy) / H;
    if (u < -0.02 || u > 1.02 || v < -0.02 || v > 1.02) return;
    const c = COLORS[ed.color];
    if (ed.tool === 'text') { ed.textAt = [u, v]; openTextBox(); return; }
    if (ed.tool === 'pen') ed.cur = { t: 'pen', c, w: 0.0045, pts: [[u, v]] };
    else if (ed.tool === 'marker') ed.cur = { t: 'marker', c, w: 0.028, pts: [[u, v]] };
    else ed.cur = { t: ed.tool, c, w: 0.005, a: [u, v], b: [u, v] };
    edDraw();
  }
});
ecv.addEventListener('pointermove', e => {
  if (!ed.p || !ed.fit) return;
  const [sx, sy] = evPt(e), f = ed.fit;
  if (ed.mode === 'crop' && ed.drag) {
    const ip = [(sx - f.ox) / f.s, (sy - f.oy) / f.s];
    if (ed.drag.c !== undefined) { ed.quad[ed.drag.c] = clampPt(ip); ed.drag.pt = ed.quad[ed.drag.c]; }
    else {
      const i = ed.drag.e, j = (i + 1) % 4, dx = ip[0] - ed.drag.last[0], dy = ip[1] - ed.drag.last[1];
      ed.quad[i] = clampPt([ed.quad[i][0] + dx, ed.quad[i][1] + dy]); ed.quad[j] = clampPt([ed.quad[j][0] + dx, ed.quad[j][1] + dy]);
      ed.drag.last = ip; ed.drag.pt = [(ed.quad[i][0] + ed.quad[j][0]) / 2, (ed.quad[i][1] + ed.quad[j][1]) / 2];
    }
    edDraw();
  } else if (ed.mode === 'mark' && ed.cur) {
    const W = ed.base.width * f.s, H = ed.base.height * f.s, u = (sx - f.ox) / W, v = (sy - f.oy) / H;
    if (ed.cur.pts) ed.cur.pts.push([u, v]); else ed.cur.b = [u, v];
    edDraw();
  }
});
const endPtr = () => {
  if (ed.mode === 'crop' && ed.drag) { ed.drag = null; edDraw(); }
  if (ed.mode === 'mark' && ed.cur) {
    const c = ed.cur; ed.cur = null;
    const tiny = c.a && Math.hypot(c.a[0] - c.b[0], c.a[1] - c.b[1]) < 0.004;
    if (!tiny) { ed.p.annots.push(c); ed.annDirty = true; }
    edDraw();
  }
};
ecv.addEventListener('pointerup', endPtr); ecv.addEventListener('pointercancel', endPtr);

async function applyCrop() {
  const p = ed.p; if (!p) return;
  if (JSON.stringify(ed.quad) === ed.quad0) return;
  if (!angleOk(orderQuad(ed.quad.map(q => q.slice())), 15, 165)) { toast('Ecken überkreuzt, bitte neu setzen'); ed.quad = JSON.parse(ed.quad0); edDraw(); return; }
  p.quad = orderQuad(ed.quad.map(q => q.slice())); ed.quad = p.quad.map(q => q.slice()); ed.quad0 = JSON.stringify(p.quad);
  await rewarp(p);
  await pageChanged(p, { ocr: true });
  if (p.kind === 'card') cardOcr();
}
async function closeEditor() {
  if (ed.mode === 'crop') await applyCrop();
  if (ed.annDirty) { await pageChanged(ed.p); ed.annDirty = false; }
  ed.img && ed.img.close && ed.img.close();
  ed.img = null; ed.base = null;
  const back = ed.p && ed.p.kind === 'card' ? 'card' : editReturn;
  if (back === 'card') renderCardImg();
  ed.p = null;
  show(back === 'edit' ? 'cam' : back);
  if (back === 'done') { renderGrid(); prepare(); }
}
function openTextBox() { $('#textBox').hidden = false; const i = $('#textIn'); i.value = ''; setTimeout(() => i.focus(), 50); }
function commitText() {
  const t = $('#textIn').value.trim(); $('#textBox').hidden = true; $('#textIn').blur();
  if (t && ed.textAt) { ed.p.annots.push({ t: 'text', c: COLORS[ed.color], s: 0.032, p: ed.textAt, text: t }); ed.annDirty = true; edDraw(); }
  ed.textAt = null;
}

/* ================= Abschluss ================= */
let prepared = null, preparing = false, skipOcr = false, savedOnce = false;
function openDone(name) {
  if (!pages.length) return;
  $('#dnName').value = typeof name === 'string' ? name : 'VKI-Scan_' + stamp(new Date());
  savedOnce = false; skipOcr = false; $('#dnNew').hidden = true;
  show('done'); stopCamera(); renderGrid(); prepare();
}
function renderGrid() {
  const g = $('#grid'); g.innerHTML = '';
  pages.forEach((p, i) => {
    const b = document.createElement('div'); b.className = 'tile'; b.setAttribute('role', 'button');
    b.innerHTML = `<img alt=""><b>${i + 1}</b><i>${p.ocr ? (p.ocr.err ? 'ohne Text' : 'Text') : S.ocr ? 'OCR …' : ''}</i>` +
      `<button class="x" aria-label="Seite ${i + 1} löschen"><svg viewBox="0 0 24 24"><path d="M6 6l12 12M18 6 6 18"/></svg></button>`;
    b.querySelector('img').src = p.thumb || '';
    b.onclick = () => openEditor(p, 'crop');
    b.querySelector('.x').onclick = e => { e.stopPropagation(); removePage(p); };
    g.appendChild(b);
  });
}
async function removePage(p) {             // sofort löschen, mit Rückgängig
  const i = pages.indexOf(p); if (i < 0) return;
  pages.splice(i, 1); changeTick++;
  await DB.del(p.id).catch(() => { });
  renderCamStrip();
  if (!pages.length) { show('cam'); }
  else { renderGrid(); prepare(); }
  toast(`Seite ${i + 1} gelöscht`, 'Rückgängig', async () => {
    pages.splice(Math.min(i, pages.length), 0, p); changeTick++;
    if (!p.pending) await persist(p); renderCamStrip();
    if (screen !== 'done') openDone(); else { renderGrid(); prepare(); }
  }, 5000);
}
function ocrPending() { return S.ocr && !ocrBroken && !skipOcr && pages.some(p => !p.ocr && !p.pending); }
const anyPending = () => pages.some(p => p.pending);
function updateDoneStatus() {
  if (screen !== 'done') return;
  const st = $('#dnStatus');
  const done = pages.filter(p => p.ocr).length;
  if (!anyPending() && ocrPending()) { st.textContent = `Texterkennung ${done} von ${pages.length} Seiten …`; st.className = 'status'; $('#dnSkipOcr').hidden = false; }
  else $('#dnSkipOcr').hidden = true;
  renderGridBadges();
  if (!ocrPending()) prepare();
}
function renderGridBadges() { $$('#grid .tile i').forEach((el, i) => { const p = pages[i]; if (p) el.textContent = p.ocr ? (p.ocr.err ? 'ohne Text' : 'Text') : S.ocr && !skipOcr ? 'OCR …' : ''; }); }
async function prepare() {
  if (screen !== 'done' || preparing) return;
  const sig = changeTick + ':' + pages.length;
  if (prepared && prepared.sig === sig) { setReady(true); return; }
  setReady(false);
  if (anyPending()) { const n = pages.filter(p => p.pending).length; $('#dnStatus').textContent = `${n} ${n === 1 ? 'Seite wird' : 'Seiten werden'} verarbeitet …`; $('#dnStatus').className = 'status'; return; }
  if (ocrPending()) { if (!ocrRunning) queueOcr(); return; }
  preparing = true;
  try {
    $('#dnStatus').textContent = 'PDF wird erstellt …'; $('#dnStatus').className = 'status';
    const blob = await makePdf();
    prepared = { sig, blob };
    if (changeTick + ':' + pages.length !== sig) { preparing = false; return prepare(); }
    const mb = (blob.size / 1048576).toFixed(1).replace('.', ',');
    $('#dnStatus').textContent = savedOnce ? 'In OneDrive gespeichert' : `${pages.length} ${pages.length === 1 ? 'Seite' : 'Seiten'} · ${mb} MB · bereit`;
    $('#dnStatus').className = savedOnce ? 'status ok' : 'status';
    setReady(true);
  } catch (e) {
    console.error(e); $('#dnStatus').textContent = 'PDF fehlgeschlagen: ' + (e.message || e);
  } finally { preparing = false; }
}
function setReady(on) { $('#dnSave').disabled = !on; $('#dnShare').disabled = !on; }
function pdfFile() {
  const name = ($('#dnName').value.trim() || 'VKI-Scan_' + stamp(new Date())).replace(/[\\/:*?"<>|]+/g, '-') + '.pdf';
  return new File([prepared.blob], name, { type: 'application/pdf' });
}
function shareFile(file, title) {     // muss direkt aus dem Klick heraus laufen
  if (navigator.canShare && navigator.canShare({ files: [file] })) {
    return navigator.share({ files: [file], title }).then(() => true, e => { if (e.name !== 'AbortError') downloadFile(file); return false; });
  }
  downloadFile(file); return Promise.resolve(false);
}
function downloadFile(file) {
  const a = document.createElement('a'); a.href = URL.createObjectURL(file); a.download = file.name;
  document.body.appendChild(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(a.href), 60000);
}
async function newScan() {
  for (const p of pages) if (p.thumb) URL.revokeObjectURL(p.thumb);
  pages.length = 0; prepared = null; changeTick++;
  await DB.clear().catch(() => { });
  renderCamStrip(); show('cam');
}
function afterSaved() { savedOnce = true; $('#dnNew').hidden = false; $('#dnStatus').textContent = 'In OneDrive gespeichert'; $('#dnStatus').className = 'status ok'; }

/* ================= OneDrive direkt =================
   Speichert ohne Rückfrage in OneDrive/<Zielordner> des angemeldeten Kontos. Anmeldung einmal je Gerät;
   danach erneuert die App die Anmeldung selbst (still, ohne Eingabe, solange die Microsoft-Sitzung besteht). */
const APP_CLIENT = 'cc568c31-2b07-4657-be2f-1e1306d3d954';                                      // App-Kennung VKI Scan (Entra)
const APP_TENANT = '4bf5d1c2-6e85-4bae-9a5c-82f67c578c00';    // Mandant
const CID = () => S.clientId || APP_CLIENT;
const TEN = () => (S.tenant && S.tenant !== 'organizations') ? S.tenant : APP_TENANT;
const REDIRECT = location.origin + location.pathname.replace(/index\.html$/, '');
const SCOPE = 'Files.ReadWrite offline_access openid profile';
const b64url = buf => btoa(String.fromCharCode(...new Uint8Array(buf))).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
const tok = () => safeJson(localStorage.getItem('vkiscan.tok'));
async function login(silent) {
  if (!CID()) { toast('OneDrive-Anbindung fehlt (App-Kennung)'); return; }
  const verifier = b64url(crypto.getRandomValues(new Uint8Array(48)));
  const challenge = b64url(await crypto.subtle.digest('SHA-256', new TextEncoder().encode(verifier)));
  const state = b64url(crypto.getRandomValues(new Uint8Array(16)));
  const pk = JSON.stringify({ verifier, state, silent: !!silent });
  sessionStorage.setItem('vkiscan.pkce', pk); localStorage.setItem('vkiscan.pkce', pk);
  const q = new URLSearchParams({ client_id: CID(), response_type: 'code', redirect_uri: REDIRECT, response_mode: 'query', scope: SCOPE, code_challenge: challenge, code_challenge_method: 'S256', state });
  if (silent) q.set('prompt', 'none');
  location.href = `https://login.microsoftonline.com/${encodeURIComponent(TEN())}/oauth2/v2.0/authorize?${q}`;
}
async function tokenRequest(params) {
  const r = await fetch(`https://login.microsoftonline.com/${encodeURIComponent(TEN())}/oauth2/v2.0/token`, {
    method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
    body: new URLSearchParams(Object.assign({ client_id: CID(), scope: SCOPE }, params)),
  });
  const j = await r.json();
  if (!r.ok) throw new Error(j.error_description || j.error || 'Anmeldung fehlgeschlagen');
  const t = { access: j.access_token, refresh: j.refresh_token || tok().refresh, exp: Date.now() + (j.expires_in || 3600) * 1000, had: true };
  localStorage.setItem('vkiscan.tok', JSON.stringify(t)); return t;
}
async function handleRedirect() {
  const u = new URL(location.href), code = u.searchParams.get('code'), err = u.searchParams.get('error');
  if (!code && !err) return;
  history.replaceState(null, '', REDIRECT + (TEST ? '?test=1' : ''));
  const pk = safeJson(sessionStorage.getItem('vkiscan.pkce') || localStorage.getItem('vkiscan.pkce'));
  localStorage.removeItem('vkiscan.pkce'); sessionStorage.removeItem('vkiscan.pkce');
  if (err) {
    // stille Anmeldung nicht möglich: einmal mit Eingabe anmelden, die Datei wartet im Gerätespeicher
    if (pk.silent && /login_required|interaction_required|consent_required|no_account|AADSTS50058/i.test(err + ' ' + (u.searchParams.get('error_description') || ''))) { login(false); return 'redirect'; }
    toast('Anmeldung abgebrochen: ' + (u.searchParams.get('error_description') || err).slice(0, 120)); return;
  }
  if (!pk.verifier || pk.state !== u.searchParams.get('state')) { toast('Anmeldung ungültig, bitte erneut'); return; }
  try {
    await tokenRequest({ grant_type: 'authorization_code', code, redirect_uri: REDIRECT, code_verifier: pk.verifier });
    const pend = await DB.get('pending').catch(() => null);
    if (pend && pend.blob) {
      await DB.rm('pending');
      await uploadFile(new File([pend.blob], pend.name, { type: 'application/pdf' }));
      return pend.name.replace(/\.pdf$/i, '');
    }
    toast('Mit OneDrive verbunden');
  } catch (e) { toast('OneDrive: ' + e.message); }
}
async function accessToken() {
  const t = tok();
  if (t.access && t.exp - 60000 > Date.now()) return t.access;
  if (t.refresh) { try { return (await tokenRequest({ grant_type: 'refresh_token', refresh_token: t.refresh })).access; } catch (e) { } }
  return null;
}
async function uploadFile(file) {
  const at = await accessToken();
  if (!at) { await DB.set('pending', { blob: file, name: file.name }); $('#dnStatus').textContent = 'Anmeldung bei OneDrive …'; await sleep(300); return login(!!tok().had); }
  const path = (S.folder || 'Scans').replace(/^\/+|\/+$/g, '').split('/').map(encodeURIComponent).join('/');
  const base = `https://graph.microsoft.com/v1.0/me/drive/root:/${path}/${encodeURIComponent(file.name)}:`;
  $('#dnStatus').textContent = 'Lade in OneDrive …';
  if (file.size < 4 * 1048576) {
    const r = await fetch(base + '/content?@microsoft.graph.conflictBehavior=rename', { method: 'PUT', headers: { Authorization: 'Bearer ' + at, 'Content-Type': 'application/pdf' }, body: file });
    if (!r.ok) throw new Error('OneDrive ' + r.status);
  } else {
    const r = await fetch(base + '/createUploadSession', { method: 'POST', headers: { Authorization: 'Bearer ' + at, 'Content-Type': 'application/json' }, body: JSON.stringify({ item: { '@microsoft.graph.conflictBehavior': 'rename' } }) });
    if (!r.ok) throw new Error('OneDrive ' + r.status);
    const { uploadUrl } = await r.json(); const CH = 327680 * 10;
    for (let o = 0; o < file.size; o += CH) {
      const end = Math.min(file.size, o + CH);
      const q = await fetch(uploadUrl, { method: 'PUT', headers: { 'Content-Range': `bytes ${o}-${end - 1}/${file.size}` }, body: file.slice(o, end) });
      if (!q.ok && q.status !== 202) throw new Error('OneDrive ' + q.status);
      $('#dnStatus').textContent = `Lade in OneDrive … ${Math.round(end / file.size * 100)} %`;
    }
  }
  afterSaved(); toast(`Gespeichert: OneDrive/${S.folder}/${file.name}`, null, null, 4500);
}

/* ================= Visitenkarte ================= */
const CF = ['given', 'family', 'prefix', 'title', 'org', 'mobile', 'phone', 'fax', 'email', 'url', 'street', 'zip', 'city', 'country'];
let cardVcf = null;
// Einheit: frei eingeben; benutzte Kennwoerter merkt sich nur dieses Geraet und schlaegt sie vor (nie im Quelltext).
const units = () => { try { return JSON.parse(localStorage.getItem('vkiscan-units') || '[]'); } catch (e) { return []; } };
function renderUnits() { const l = $('#unitList'); l.textContent = ''; units().forEach(u => { const o = document.createElement('option'); o.value = u; l.appendChild(o); }); }
function rememberUnit() {
  const u = $('#cf_unit').value.trim(); if (!u) return;
  try { localStorage.setItem('vkiscan-units', JSON.stringify([u, ...units().filter(x => x !== u)].slice(0, 40))); } catch (e) { }
  renderUnits();
}
function openCard() {
  CF.forEach(k => $('#cf_' + k).value = ''); $('#cf_unit').value = ''; renderUnits();
  cardVcf = null; $('#cdSave').disabled = true; $('#cdShare').disabled = true;
  renderCardImg(); show('card'); stopCamera(); cardOcr();
}
function renderCardImg() { if (card && card.thumb) $('#cdImg').src = card.thumb; }
async function cardOcr() {
  if (!card) return;
  const p = card, ver = p.ver, st = $('#cdStatus');
  st.textContent = 'Texterkennung läuft …'; st.className = 'status';
  try {
    let c = await orientedCanvas(p, false), up = 2000 / Math.max(c.width, c.height);
    if (up > 1) { const u = mkCanvas(c.width * up, c.height * up), x = u.getContext('2d'); x.imageSmoothingQuality = 'high'; x.drawImage(c, 0, 0, u.width, u.height); c = u; }
    let r = await ocrCanvas(c);
    if (r.conf < 45) {                 // Karte steht vielleicht auf dem Kopf
      const u = mkCanvas(c.width, c.height), x = u.getContext('2d'); x.translate(u.width, u.height); x.rotate(Math.PI); x.drawImage(c, 0, 0);
      const r2 = await ocrCanvas(u);
      if (r2.conf > r.conf + 8) { r = r2; p.rot = (p.rot + 2) % 4; await refreshThumb(p); renderCardImg(); }
    }
    if (p !== card || p.ver !== ver) return;
    const f = parseCard(r);
    CF.forEach(k => { $('#cf_' + k).value = f[k] || ''; });
    const found = CF.filter(k => f[k]).length;
    st.textContent = found ? 'Bitte prüfen und speichern' : 'Kein Text erkannt, Felder bitte ausfüllen'; st.className = found ? 'status ok' : 'status';
  } catch (e) {
    console.warn(e); st.textContent = 'Texterkennung nicht möglich, Felder bitte ausfüllen';
  }
  await buildVcf();
}
const COMPANY = /\b(GmbH|mbH|AG|KG|KGaA|SE|UG|OHG|GbR|PartG|e\.\s?K\.|e\.\s?V\.|Ltd\.?|LLC|LLP|Inc\.?|Corp\.?|S\.?r\.?l\.?|S\.?p\.?A\.?|S\.?A\.?|B\.?V\.?|Holding|Group|Gruppe|Bank|Sparkasse|Kanzlei|Steuerberatung|Rechtsanw[aä]lte|Partners?|Consulting|Immobilien|Verwaltung|Versicherung|Stiftung|Klinik|Praxis|TOB|ТОВ)\b/i;
const TITLE = /(Geschäftsführ|Gesch\.\s?führ|Inhaber|Vorstand|Prokurist|CEO|CFO|COO|CTO|CIO|Managing|Director|Direktor|Leiter|Leitung|Head\b|Manager|Partner\b|Berater|Consultant|Rechtsanw[aä]lt|Steuerberater|Wirtschaftsprüfer|Notar|Sales|Vertrieb|Assist|Referent|President|Präsident|Founder|Gründer|Associate|Architekt|Ingenieur|Makler|Facharzt|Fachärzt|Arzt|Ärztin|Officer|Chairman|Gesellschafter|Projekt|Sachbearbeit|Account|Engineer|Developer|Analyst|Kaufm)/i;
const PREFIX = /^((?:Prof\.|Dr\.(?:\s?(?:med|jur|rer\.?\s?nat|phil|oec|h\.?\s?c|med\.?\s?dent|-Ing)\.?)?|Dipl\.-\s?[\wäöü]+\.?|Mag\.|MBA|Ing\.)\s*)+/i;
const PARTICLE = /^(von|van|de|der|zu|di|da|del|du|la|le|ten|ter)$/i;
function normPhone(s) {
  let t = s.replace(/\(0\)/g, '').replace(/[^\d+]/g, '');
  if (t.startsWith('00')) t = '+' + t.slice(2);
  else if (t.startsWith('0')) t = '+49' + t.slice(1);
  else if (!t.startsWith('+')) t = '+49' + t;
  const cc = /^\+(380|420|352|353|351)/.test(t) ? 4 : /^\+1/.test(t) ? 2 : 3;
  return t.slice(0, cc) + ' ' + t.slice(cc);
}
function isMobileNum(n) { const d = n.replace(/\s/g, ''); return /^\+49(15|16|17)/.test(d) || /^\+41(7[5-9])/.test(d) || /^\+393/.test(d) || /^\+43(6[5-9])/.test(d) || /^\+380(39|5|6|7|9)/.test(d); }
function parseCard(r) {
  const f = {};
  let lines = (r.lines && r.lines.length ? r.lines.map(l => ({ t: l.text, h: l.bbox ? l.bbox.y1 - l.bbox.y0 : 0 })) : r.text.split('\n').map(t => ({ t, h: 0 })));
  lines = lines.map(l => ({ t: l.t.replace(/[|]/g, ' ').replace(/\s+/g, ' ').trim(), h: l.h })).filter(l => l.t.length > 1);
  const segs = [];
  for (const l of lines) for (const s of l.t.split(/\s[•·|]\s|\s{2,}|;\s/)) if (s.trim().length > 1) segs.push({ t: s.trim(), h: l.h });
  const all = segs.map(s => s.t).join('\n');
  const used = new Set();
  const em = all.match(/[A-Za-z0-9._%+\-]+\s?@\s?[A-Za-z0-9\-]+(?:\.[A-Za-z0-9\-]+)*\.[A-Za-z]{2,}/);
  if (em) f.email = em[0].replace(/\s/g, '').toLowerCase();
  const ur = all.match(/\b(?:https?:\/\/)?www\.[^\s,;]+/i) || all.match(/https?:\/\/[^\s,;]+/i);
  if (ur) f.url = ur[0].replace(/[.,]$/, '');
  segs.forEach((s, i) => {
    if (/@/.test(s.t) || /www\.|https?:/i.test(s.t)) { used.add(i); return; }
    const nums = s.t.match(/(?:\+|00)?\d[\d\s\/\-().]{5,}\d/g);
    if (!nums) return;
    for (const raw of nums) {
      const digits = raw.replace(/\D/g, '');
      if (digits.length < 7 || digits.length > 15) continue;
      if (/^\d{4,5}$/.test(raw.trim())) continue;
      const n = normPhone(raw), lab = s.t.toLowerCase();
      if (/fax/.test(lab)) { f.fax = f.fax || n; }
      else if (/mobil|mobile|handy|cell|\bmob\b|\bm\s?[:.]|\bm\s\+|whatsapp/.test(lab) || isMobileNum(n)) { f.mobile = f.mobile || n; }
      else { f.phone = f.phone || n; }
      used.add(i);
    }
  });
  segs.forEach((s, i) => {
    if (used.has(i)) return;
    const zm = s.t.match(/(?:^|[\s,])(?:(D|CH|A|I|DE|IT|AT)[-\s])?(\d{4,5})\s+([A-ZÄÖÜ][A-Za-zÄÖÜäöüß.\-\s]{1,40})$/);
    if (zm && !f.zip) {
      f.zip = zm[2]; f.city = zm[3].trim();
      const cc = (zm[1] || '').toUpperCase();
      f.country = cc === 'CH' ? 'Schweiz' : cc === 'A' || cc === 'AT' ? 'Österreich' : cc === 'I' || cc === 'IT' ? 'Italien' : zm[2].length === 5 ? 'Deutschland' : '';
      const before = s.t.slice(0, zm.index).replace(/[,\s]+$/, '');
      if (before && /\d/.test(before)) f.street = before;
      else if (i > 0 && !used.has(i - 1) && /\d/.test(segs[i - 1].t) && !/@/.test(segs[i - 1].t)) { f.street = segs[i - 1].t; used.add(i - 1); }
      used.add(i);
    }
  });
  if (!f.street) segs.forEach((s, i) => {
    if (!f.street && !used.has(i) && /(stra(ß|ss)e|str\.|weg|platz|allee|gasse|ring|damm|ufer|chaussee|markt|via|piazza|corso|vulytsya|вул)\b.*\d/i.test(s.t)) { f.street = s.t; used.add(i); }
  });
  segs.forEach((s, i) => { if (!f.org && !used.has(i) && COMPANY.test(s.t)) { f.org = s.t; used.add(i); } });
  segs.forEach((s, i) => { if (!f.title && !used.has(i) && !/\d/.test(s.t) && TITLE.test(s.t) && s.t.split(' ').length <= 6) { f.title = s.t; used.add(i); } });
  const cands = segs.map((s, i) => ({ s, i })).filter(({ s, i }) => {
    if (used.has(i) || /\d|@|www/.test(s.t)) return false;
    const w = s.t.replace(PREFIX, '').trim().split(' ');
    return w.length >= 2 && w.length <= 4 && w.every(x => PARTICLE.test(x) || /^[A-ZÄÖÜА-ЯІЇЄ][a-zäöüßа-яіїє'\-]+\.?$|^[A-ZÄÖÜ][A-ZÄÖÜ\-]+$/.test(x));
  });
  let nm = null;
  if (cands.length) nm = cands.reduce((a, b) => (b.s.h > a.s.h + 2 ? b : a));
  if (nm) {
    used.add(nm.i);
    const pm = nm.s.t.match(PREFIX); if (pm) f.prefix = pm[0].trim();
    const w = nm.s.t.replace(PREFIX, '').trim().split(' ').map(x => /^[A-ZÄÖÜ\-]{3,}$/.test(x) ? x[0] + x.slice(1).toLowerCase() : x);
    let k = w.length - 1; while (k > 1 && PARTICLE.test(w[k - 1])) k--;
    f.given = w.slice(0, k).join(' '); f.family = w.slice(k).join(' ');
  } else if (f.email) {
    const lp = f.email.split('@')[0].split(/[._\-]/).filter(x => x.length > 1 && !/\d/.test(x));
    if (lp.length >= 2) { const cap = x => x[0].toUpperCase() + x.slice(1); f.given = cap(lp[0]); f.family = cap(lp[lp.length - 1]); }
  }
  if (f.url && !/^https?:/i.test(f.url)) f.url = 'https://' + f.url.replace(/^\/+/, '');
  return f;
}
function vEsc(s) { return String(s || '').replace(/\\/g, '\\\\').replace(/\n/g, '\\n').replace(/,/g, '\\,').replace(/;/g, '\\;'); }
function vFold(line) {                 // Zeilen über 75 Byte falten
  const enc = new TextEncoder(); if (enc.encode(line).length <= 75) return line;
  let out = '', cur = '', first = true;
  for (const ch of line) {
    const lim = first ? 75 : 74;
    if (enc.encode(cur + ch).length > lim) { out += (first ? '' : '\r\n ') + cur; cur = ch; first = false; } else cur += ch;
  }
  return out + (first ? '' : '\r\n ') + cur;
}
async function buildVcf() {
  const v = {}; CF.concat('unit').forEach(k => v[k] = $('#cf_' + k).value.trim());
  const fn = [v.prefix, v.given, v.family].filter(Boolean).join(' ') || v.org || 'Visitenkarte';
  const L = ['BEGIN:VCARD', 'VERSION:3.0',
    `N:${vEsc(v.family)};${vEsc(v.given)};;${vEsc(v.prefix)};`, `FN:${vEsc(fn)}`];
  if (v.org || v.unit) L.push(`ORG:${vEsc(v.org)}${v.unit ? ';' + vEsc(v.unit) : ''}`);   // zweiter Teil = Abteilung
  if (v.title) L.push(`TITLE:${vEsc(v.title)}`);
  if (v.mobile) L.push(`TEL;TYPE=CELL:${vEsc(v.mobile)}`);
  if (v.phone) L.push(`TEL;TYPE=WORK,VOICE:${vEsc(v.phone)}`);
  if (v.fax) L.push(`TEL;TYPE=WORK,FAX:${vEsc(v.fax)}`);
  if (v.email) L.push(`EMAIL;TYPE=INTERNET,WORK:${vEsc(v.email)}`);
  if (v.url) L.push(`URL:${vEsc(v.url)}`);
  if (v.street || v.city || v.zip || v.country) L.push(`ADR;TYPE=WORK:;;${vEsc(v.street)};${vEsc(v.city)};;${vEsc(v.zip)};${vEsc(v.country)}`);
  const d = new Date();
  L.push(`NOTE:${vEsc(`Visitenkarte erfasst am ${pad(d.getDate())}.${pad(d.getMonth() + 1)}.${d.getFullYear()} mit VKI Scan`)}`);
  if (card) {
    try {
      const c = await orientedCanvas(card, false, 640);
      const b = await canvasBlob(c, 'image/jpeg', 0.72);
      const bin = new Uint8Array(await b.arrayBuffer()); let s = '';
      for (let i = 0; i < bin.length; i += 8192) s += String.fromCharCode(...bin.subarray(i, i + 8192));
      L.push('PHOTO;ENCODING=b;TYPE=JPEG:' + btoa(s));
    } catch (e) { }
  }
  L.push('REV:' + d.toISOString().replace(/[-:]/g, '').replace(/\.\d+/, ''), 'END:VCARD');
  const text = L.map(vFold).join('\r\n') + '\r\n';
  const name = ('Kontakt_' + fn).replace(/[\\/:*?"<>|]+/g, '-').replace(/\s+/g, '_').slice(0, 80) + '.vcf';
  cardVcf = new File([text], name, { type: 'text/vcard' });
  $('#cdSave').disabled = false; $('#cdShare').disabled = false;
}
let vcfTimer = 0;
CF.concat('unit').forEach(k => $('#cf_' + k).addEventListener('input', () => { $('#cdSave').disabled = true; clearTimeout(vcfTimer); vcfTimer = setTimeout(buildVcf, 250); }));
function saveContact() {
  if (!cardVcf) return;
  rememberUnit();
  if (IOS) {                          // iOS zeigt die Kontaktkarte mit "Neuen Kontakt erstellen"
    const url = URL.createObjectURL(cardVcf);
    const a = document.createElement('a'); a.href = url; a.target = '_blank'; a.rel = 'noopener';
    document.body.appendChild(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(url), 120000);
    return;
  }
  shareFile(cardVcf, 'Kontakt');      // Android: "Kontakte" wählen; sonst Datei öffnen
}

/* ================= Einstellungen ================= */
function openSettings() {
  $('#setAuto').checked = S.auto; $('#setOcr').checked = S.ocr;
  $('#setClient').value = S.clientId; $('#setTenant').value = S.tenant; $('#setFolder').value = S.folder;
  $('#setVer').textContent = 'Version ' + VERSION;
  const t = tok(); $('#setAcct').textContent = CID() ? (t.refresh ? 'verbunden' : 'nicht angemeldet') : 'Anbindung fehlt';
  $('#set').hidden = false;
}
function closeSettings() {
  S.auto = $('#setAuto').checked; S.ocr = $('#setOcr').checked;
  const cid = $('#setClient').value.trim(); if (cid !== S.clientId) localStorage.removeItem('vkiscan.tok');
  S.clientId = cid; S.tenant = $('#setTenant').value.trim(); S.folder = $('#setFolder').value.trim() || 'Scans';
  saveSet(); $('#set').hidden = true; syncAuto(); queueOcr();
}
function syncAuto() { $('#btnAuto').classList.toggle('on', S.auto); $('#btnAuto').textContent = S.auto ? 'AUTO' : 'MANUELL'; }

/* ================= Verdrahtung ================= */
// pointerdown statt click: löst beim Antippen aus, ohne die Verzögerung des Klick-Ereignisses
$('#btnShutter').addEventListener('pointerdown', e => { e.preventDefault(); capture(true); });
$('#btnShutter').addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); capture(true); } });
$('#btnFinish').onclick = openDone;
$('#btnThumbs').onclick = () => { if (pages.length) openDone(); };
$('#btnAuto').onclick = () => { S.auto = !S.auto; saveSet(); syncAuto(); det.since = performance.now(); };
$('#btnSet').onclick = openSettings;
$('#setClose').onclick = closeSettings;
$('#setLogin').onclick = () => { closeSettings(); login(false); };
$('#setLogout').onclick = () => { localStorage.removeItem('vkiscan.tok'); $('#setAcct').textContent = 'abgemeldet'; };
$('#btnCamRetry').onclick = () => { stopCamera(); startCamera(); };
$('#btnTorch').onclick = () => { if (!track) return; torchOn = !torchOn; track.applyConstraints({ advanced: [{ torch: torchOn }] }).catch(() => { }); $('#btnTorch').classList.toggle('pill', torchOn); };
$$('.modes button').forEach(b => b.onclick = () => {
  camMode = b.dataset.cm; $$('.modes button').forEach(x => x.classList.toggle('on', x === b));
  $('#btnFinish').style.visibility = camMode === 'card' ? 'hidden' : ''; $('#btnThumbs').style.visibility = camMode === 'card' ? 'hidden' : '';
  det.sm = null; det.armed = true; det.capFp = null; det.capQuad = null;
});
$$('.seg button').forEach(b => b.onclick = () => setEditMode(b.dataset.mode));
$('#edDone').onclick = closeEditor;
$('#edRot').onclick = async () => {
  const p = ed.p; if (!p) return;
  if (ed.mode === 'crop') await applyCrop();
  p.rot = (p.rot + 1) % 4; rotateAnnots(p.annots);
  await pageChanged(p, { ocr: true });
  if (p.kind === 'card') { renderCardImg(); cardOcr(); }
  if (ed.mode === 'mark') ed.base = await orientedCanvas(p, false, 2400);
  else toast('Gedreht', null, null, 1200);
  edDraw();
};
$('#edDel').onclick = async () => {
  const p = ed.p; if (!p || !confirm('Diese Seite löschen?')) return;
  const i = pages.indexOf(p); if (i >= 0) pages.splice(i, 1);
  if (p.thumb) URL.revokeObjectURL(p.thumb);
  await DB.del(p.id).catch(() => { }); changeTick++;
  ed.p = null; ed.img = null; ed.base = null; renderCamStrip();
  if (editReturn === 'done' && pages.length) { show('done'); renderGrid(); prepare(); } else show('cam');
};
$('#cropFull').onclick = () => { ed.quad = [[0, 0], [ed.p.rawW, 0], [ed.p.rawW, ed.p.rawH], [0, ed.p.rawH]]; edDraw(); };
$('#cropAuto').onclick = () => {
  const r = detectFrom(ed.img, ed.p.rawW, ed.p.rawH, ed.p.kind);
  if (r.quad) { ed.quad = r.quad.map(p => [p[0] * r.inv, p[1] * r.inv]); edDraw(); } else toast('Keine Kante gefunden, bitte von Hand ziehen');
};
$$('.tools button').forEach(b => b.onclick = () => { ed.tool = b.dataset.tool; $$('.tools button').forEach(x => x.classList.toggle('on', x === b)); });
const colBox = $('.colors');
COLORS.forEach((c, i) => {
  const b = document.createElement('button'); b.style.background = c; b.setAttribute('aria-label', 'Farbe ' + (i + 1));
  if (i === ed.color) b.classList.add('on');
  b.onclick = () => { ed.color = i; $$('.colors button').forEach(x => x.classList.toggle('on', x === b)); };
  colBox.appendChild(b);
});
$('#markUndo').onclick = () => { if (ed.p && ed.p.annots.length) { ed.p.annots.pop(); ed.annDirty = true; edDraw(); } };
$('#textOk').onclick = commitText;
$('#textNo').onclick = () => { $('#textBox').hidden = true; ed.textAt = null; };
$('#textIn').addEventListener('keydown', e => { if (e.key === 'Enter') commitText(); });
$('#dnBack').onclick = () => show('cam');
$('#dnDiscard').onclick = () => { if (confirm('Diesen Scan mit allen Seiten verwerfen?')) newScan(); };
$('#dnNew').onclick = newScan;
$('#dnSkipOcr').onclick = () => { skipOcr = true; updateDoneStatus(); prepare(); };
$('#dnSave').onclick = () => {
  if (!prepared) return;
  const f = pdfFile();
  if (!CID()) { toast('OneDrive-Anbindung fehlt noch, bitte Teilen nutzen', 'Teilen', () => shareFile(f, f.name), 6000); return; }
  $('#dnSave').disabled = true;
  uploadFile(f).catch(e => {
    $('#dnStatus').textContent = 'Nicht gespeichert: ' + e.message; $('#dnStatus').className = 'status';
    toast('OneDrive nicht erreichbar', 'Teilen', () => shareFile(f, f.name), 8000);
  }).finally(() => { $('#dnSave').disabled = !prepared; });
};
$('#dnShare').onclick = () => { if (prepared) { const f = pdfFile(); shareFile(f, f.name).then(ok => { if (ok) $('#dnNew').hidden = false; }); } };
$('#cdBack').onclick = () => { card = null; show('cam'); };
$('#cdNext').onclick = () => { card = null; show('cam'); };
$('#cdCrop').onclick = () => { if (card) openEditor(card, 'crop'); };
$('#cdSave').onclick = saveContact;
$('#cdShare').onclick = () => { rememberUnit(); if (cardVcf) shareFile(cardVcf, 'Kontakt'); };

window.addEventListener('resize', () => { if (screen === 'edit') edResize(); });
document.addEventListener('visibilitychange', () => {
  if (document.hidden) { stopCamera(); }
  else { if (screen === 'cam') startCamera(); if (wakeLock === null && screen === 'cam') lockWake(); }
});

/* ================= Start ================= */
(async function init() {
  syncAuto();
  try {
    const saved = (await DB.all()).sort((a, b) => (a.n || 0) - (b.n || 0));
    for (const s of saved) { const p = Object.assign({ kind: 'doc', annots: [], rot: 0 }, s); pages.push(p); await refreshThumb(p); }
    if (pages.length) toast(`Laufender Scan mit ${pages.length} ${pages.length === 1 ? 'Seite' : 'Seiten'} fortgesetzt`, 'Verwerfen', () => { if (confirm('Verwerfen?')) newScan(); }, 5000);
  } catch (e) { console.warn('Wiederherstellen', e); }
  renderCamStrip();
  const back = await handleRedirect();
  if (back === 'redirect') return;                       // Anmeldung läuft weiter
  if (back && pages.length) { openDone(back); afterSaved(); }
  else show('cam');
  loop();
  if (S.ocr) getWorker().catch(e => console.warn('OCR', e));   // vorwärmen
  queueOcr();
  if ('serviceWorker' in navigator && !TEST && location.protocol === 'https:') {
    const hadCtl = !!navigator.serviceWorker.controller;
    navigator.serviceWorker.register('sw.js').catch(() => { });
    // neue Fassung übernommen: einmal neu laden, sobald die Kamera ruhig ist (Seiten liegen im Gerätespeicher)
    navigator.serviceWorker.addEventListener('controllerchange', () => {
      if (!hadCtl) return;
      const go = () => (screen === 'cam' && !capWorking && !capQueue.length) ? location.reload() : setTimeout(go, 2000);
      go();
    });
  }
})();
