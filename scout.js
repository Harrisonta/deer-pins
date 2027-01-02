// Private-land scout: the public-land pin model (deerpins/model.py) ported to the browser so it can run
// for any dropped pin. Runs as a Web Worker; nothing about the property is sent to our own site.
"use strict";
const CELL = 8;            // ground meters per grid cell
const CONTEXT_M = 800;     // ground modeled beyond the property, since deer don't stop at the line
const M2YD = 1.0936;
const R_EARTH = 6378137;
const D16 = "N NNE NE ENE E ESE SE SSE S SSW SW WSW W WNW NW NNW".split(" ");
const D8 = ["N", "NE", "E", "SE", "S", "SW", "W", "NW"];
const b16 = d => D16[Math.floor((((d % 360) + 360) % 360 + 11.25) / 22.5) % 16];
const b8 = d => D8[Math.floor((((d % 360) + 360) % 360 + 22.5) / 45) % 8];
const clip = (v, a, b) => v < a ? a : v > b ? b : v;
const yd = m => `${Math.round(m * M2YD).toLocaleString("en-US")} yd`;
const px = m => m / CELL;

const toMerc = (lat, lon) => [R_EARTH * lon * Math.PI / 180, R_EARTH * Math.log(Math.tan(Math.PI / 4 + lat * Math.PI / 360))];
const toLL = (x, y) => [(2 * Math.atan(Math.exp(y / R_EARTH)) - Math.PI / 2) * 180 / Math.PI, x / R_EARTH * 180 / Math.PI];

// ------------------------------------------------------------------ grid helpers (square n x n, row 0 = north)
const refl = (i, n) => { while (i < 0 || i >= n) i = i < 0 ? -i - 1 : 2 * n - i - 1; return i; };
function gauss(a, n, sigma) {
  const r = Math.max(1, Math.round(4 * sigma)), k = new Float64Array(2 * r + 1); let sum = 0;
  for (let i = -r; i <= r; i++) sum += k[i + r] = Math.exp(-i * i / (2 * sigma * sigma));
  const t = new Float32Array(n * n), o = new Float32Array(n * n);
  for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) { let s = 0; for (let i = -r; i <= r; i++) s += k[i + r] * a[y * n + refl(x + i, n)]; t[y * n + x] = s / sum; }
  for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) { let s = 0; for (let i = -r; i <= r; i++) s += k[i + r] * t[refl(y + i, n) * n + x]; o[y * n + x] = s / sum; }
  return o;
}
function box(a, n, size) {  // uniform filter, odd size, reflected edges
  const r = size >> 1, t = new Float32Array(n * n), o = new Float32Array(n * n);
  const run = (src, dst, at) => { for (let l = 0; l < n; l++) {
    let s = 0; for (let i = -r; i <= r; i++) s += src[at(l, refl(i, n))];
    for (let i = 0; i < n; i++) { dst[at(l, i)] = s / size; s += src[at(l, refl(i + r + 1, n))] - src[at(l, refl(i - r, n))]; }
  } };
  run(a, t, (l, i) => l * n + i); run(t, o, (l, i) => i * n + l);
  return o;
}
function distTo(mask, n) {  // exact euclidean distance (m) to nearest true cell
  const INF = 1e12, f = new Float64Array(n * n); let any = false;
  for (let i = 0; i < n * n; i++) { f[i] = mask[i] ? 0 : INF; any = any || !!mask[i]; }
  const out = new Float32Array(n * n); if (!any) return out.fill(1e5);
  const v = new Int32Array(n), z = new Float64Array(n + 1), g = new Float64Array(n);
  const pass = at => { for (let l = 0; l < n; l++) {
    for (let i = 0; i < n; i++) g[i] = f[at(l, i)];
    let k = 0; v[0] = 0; z[0] = -Infinity; z[1] = Infinity;
    for (let q = 1; q < n; q++) {
      let s; do { const p = v[k]; s = ((g[q] + q * q) - (g[p] + p * p)) / (2 * q - 2 * p); } while (s <= z[k] && --k >= 0);
      k++; v[k] = q; z[k] = s; z[k + 1] = Infinity;
    }
    k = 0; for (let q = 0; q < n; q++) { while (z[k + 1] < q) k++; f[at(l, q)] = (q - v[k]) ** 2 + g[v[k]]; }
  } };
  pass((l, i) => i * n + l); pass((l, i) => l * n + i);
  for (let i = 0; i < n * n; i++) out[i] = Math.min(1e5, Math.sqrt(f[i]) * CELL);
  return out;
}
function pctl(vals, p) { const s = Float32Array.from(vals).sort(); return s.length ? s[clip(Math.round(p / 100 * (s.length - 1)), 0, s.length - 1)] : 0; }
function norm(a, mask, lo, hi) {
  const v = []; for (let i = 0; i < a.length; i++) if (mask[i]) v.push(a[i]);
  const L = pctl(v, lo), H = pctl(v, hi);
  return Float32Array.from(a, x => clip((x - L) / (H - L + 1e-9), 0, 1));
}
class Heap {
  constructor() { this.k = []; this.v = []; }
  get size() { return this.k.length; }
  push(key, val) { const { k, v } = this; let i = k.length; k.push(key); v.push(val);
    while (i) { const p = (i - 1) >> 1; if (k[p] <= key) break; k[i] = k[p]; v[i] = v[p]; i = p; } k[i] = key; v[i] = val; }
  pop() { const { k, v } = this, top = [k[0], v[0]], key = k.pop(), val = v.pop(), m = k.length; if (m) { let i = 0;
    for (;;) { let c = 2 * i + 1; if (c >= m) break; if (c + 1 < m && k[c + 1] < k[c]) c++; if (k[c] >= key) break; k[i] = k[c]; v[i] = v[c]; i = c; } k[i] = key; v[i] = val; } return top; }
}
const NB = [[-1, 0, 1], [1, 0, 1], [0, -1, 1], [0, 1, 1], [-1, -1, Math.SQRT2], [-1, 1, Math.SQRT2], [1, -1, Math.SQRT2], [1, 1, Math.SQRT2]];
function dijkstra(cost, n, src, max) {
  const cum = new Float64Array(n * n).fill(Infinity), from = new Int32Array(n * n).fill(-1), h = new Heap();
  for (const i of src) if (isFinite(cost[i])) { cum[i] = 0; h.push(0, i); }
  while (h.size) {
    const [d, i] = h.pop(); if (d > cum[i]) continue; if (d > max) break;
    const y = (i / n) | 0, x = i % n;
    for (const [dy, dx, w] of NB) { const yy = y + dy, xx = x + dx; if (yy < 0 || xx < 0 || yy >= n || xx >= n) continue;
      const j = yy * n + xx; if (!isFinite(cost[j])) continue;
      const nd = d + w * (cost[i] + cost[j]) / 2; if (nd < cum[j]) { cum[j] = nd; from[j] = i; h.push(nd, j); } }
  }
  return { cum, from };
}
function creeks(dem, n, minCells) {  // priority-flood fill + D8 flow accumulation
  const N = n * n, fill = Float64Array.from(dem), to = new Int32Array(N).fill(-1), seen = new Uint8Array(N), order = [], h = new Heap();
  for (let i = 0; i < N; i++) { const y = (i / n) | 0, x = i % n; if (!y || !x || y === n - 1 || x === n - 1) { seen[i] = 1; h.push(fill[i], i); } }
  while (h.size) { const [, i] = h.pop(); order.push(i); const y = (i / n) | 0, x = i % n;
    for (const [dy, dx] of NB) { const yy = y + dy, xx = x + dx; if (yy < 0 || xx < 0 || yy >= n || xx >= n) continue;
      const j = yy * n + xx; if (seen[j]) continue; seen[j] = 1; to[j] = i; fill[j] = Math.max(fill[j], fill[i] + 1e-4); h.push(fill[j], j); } }
  const acc = new Float32Array(N).fill(1);
  for (let q = order.length - 1; q >= 0; q--) { const i = order[q]; if (to[i] >= 0) acc[to[i]] += acc[i]; }
  return Uint8Array.from(acc, a => a >= minCells ? 1 : 0);
}
function rng(seed) { return () => { seed = (seed + 0x6D2B79F5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }

// ------------------------------------------------------------------ rasterize vectors
function burnLines(g, lines, out) {
  for (const line of lines) for (let k = 1; k < line.length; k++) {
    const [c0, r0] = g.cr(line[k - 1][1], line[k - 1][0]), [c1, r1] = g.cr(line[k][1], line[k][0]);
    const s = Math.min(20000, Math.ceil(Math.max(Math.abs(c1 - c0), Math.abs(r1 - r0)) * 2)) || 1;
    for (let q = 0; q <= s; q++) { const c = Math.floor(c0 + (c1 - c0) * q / s), r = Math.floor(r0 + (r1 - r0) * q / s); if (c >= 0 && r >= 0 && c < g.n && r < g.n) out[r * g.n + c] = 1; }
  }
}
function burnPoly(g, rings, out) {  // one polygon: rings of [lon, lat], holes honored (even-odd) by cell centre
  const Ps = rings.map(r => r.map(p => g.cr(p[1], p[0])));
  let lo = Infinity, hi = -Infinity; for (const P of Ps) for (const p of P) { lo = Math.min(lo, p[1]); hi = Math.max(hi, p[1]); }
  for (let r = Math.max(0, Math.floor(lo)); r < Math.min(g.n, Math.ceil(hi)); r++) {
    const y = r + .5, xs = [];
    for (const P of Ps) for (let i = 0, j = P.length - 1; i < P.length; j = i++) if ((P[i][1] > y) !== (P[j][1] > y)) xs.push(P[i][0] + (y - P[i][1]) / (P[j][1] - P[i][1]) * (P[j][0] - P[i][0]));
    xs.sort((a, b) => a - b);
    for (let k = 0; k + 1 < xs.length; k += 2) for (let c = Math.max(0, Math.ceil(xs[k] - .5)); c < Math.min(g.n, xs[k + 1] - .5); c++) out[r * g.n + c] = 1;
  }
}

// ------------------------------------------------------------------ inputs
function makeGrid(lat, lon, radius) {
  const n = 2 * Math.ceil((radius + CONTEXT_M) / CELL) + 1, [mx, my] = toMerc(lat, lon), step = CELL / Math.cos(lat * Math.PI / 180);
  const x0 = mx - n / 2 * step, y1 = my + n / 2 * step;
  return { n, step, bbox: [x0, y1 - n * step, x0 + n * step, y1],
    cr(la, lo) { const [x, y] = toMerc(la, lo); return [(x - x0) / step, (y1 - y) / step]; },
    ll(r, c) { return toLL(x0 + (c + .5) * step, y1 - (r + .5) * step); } };
}
async function get(url, ms, kind) {
  let err; for (let k = 0; k < 2; k++) try {
    const r = await fetch(url, { signal: AbortSignal.timeout(ms) }); if (!r.ok) throw new Error(`HTTP ${r.status}`);
    return kind === "json" ? await r.json() : await r.arrayBuffer();
  } catch (e) { err = e; } throw err;
}
const LF = "https://lfps.usgs.gov/arcgis/rest/services/Landfire_LF2024/LF2024_";
function exportUrl(base, g, type, interp) {
  return `${base}/ImageServer/exportImage?bbox=${g.bbox.join(",")}&bboxSR=3857&imageSR=3857&size=${g.n},${g.n}&format=bsq&pixelType=${type}&interpolation=${interp}&f=image`;
}
async function demUSGS(g) {
  const b = await get(exportUrl("https://elevation.nationalmap.gov/arcgis/rest/services/3DEPElevation", g, "F32", "RSP_BilinearInterpolation"), 30000);
  if (b.byteLength < g.n * g.n * 4) throw new Error("short elevation response");
  const a = new Float32Array(b, 0, g.n * g.n); let bad = 0; for (const v of a) if (!(v > -200 && v < 5000)) bad++;
  if (bad) throw new Error("elevation has gaps"); return a;
}
async function demTiles(g) {  // fallback: public terrain tiles
  const z = 14, N = 2 ** z, W = 2 * Math.PI * R_EARTH, tx = x => (x / W + .5) * N, ty = y => (.5 - y / W) * N, tiles = new Map(), jobs = [];
  for (let X = Math.floor(tx(g.bbox[0])); X <= Math.floor(tx(g.bbox[2])); X++) for (let Y = Math.floor(ty(g.bbox[3])); Y <= Math.floor(ty(g.bbox[1])); Y++)
    jobs.push((async () => { const bm = await createImageBitmap(new Blob([await get(`https://s3.amazonaws.com/elevation-tiles-prod/terrarium/${z}/${X}/${Y}.png`, 20000)]), { colorSpaceConversion: "none", premultiplyAlpha: "none" });
      const c = new OffscreenCanvas(256, 256).getContext("2d"); c.drawImage(bm, 0, 0); tiles.set(X + "," + Y, c.getImageData(0, 0, 256, 256).data); })());
  await Promise.all(jobs);
  const at = (PX, PY) => { const t = tiles.get(Math.floor(PX / 256) + "," + Math.floor(PY / 256)); if (!t) return NaN; const i = ((PY & 255) * 256 + (PX & 255)) * 4; return t[i] * 256 + t[i + 1] + t[i + 2] / 256 - 32768; };
  const o = new Float32Array(g.n * g.n);
  for (let r = 0; r < g.n; r++) for (let c = 0; c < g.n; c++) {
    const X = tx(g.bbox[0] + (c + .5) * g.step) * 256 - .5, Y = ty(g.bbox[3] - (r + .5) * g.step) * 256 - .5, x = Math.floor(X), y = Math.floor(Y), fx = X - x, fy = Y - y;
    const q = (a, b) => isNaN(a) ? b : a, v = at(x, y), v1 = q(at(x + 1, y), v), v2 = q(at(x, y + 1), v), v3 = q(at(x + 1, y + 1), v);
    o[r * g.n + c] = (v * (1 - fx) + v1 * fx) * (1 - fy) + (v2 * (1 - fx) + v3 * fx) * fy;
  } return o;
}
async function landfire(g, prod) {
  const b = await get(exportUrl(`${LF}${prod}_CONUS`, g, "S16", "RSP_NearestNeighbor"), 30000);
  if (b.byteLength < g.n * g.n * 2) throw new Error("short vegetation response");
  return new Int16Array(b, 0, g.n * g.n);
}
async function forestLoss(g, lat, lon) {  // Hansen year of forest loss (0 = none), 30 m
  const lib = self.GeoTIFF, T = Math.ceil(lat / 10) * 10, Lf = Math.floor(lon / 10) * 10;
  const tile = `${String(Math.abs(T)).padStart(2, "0")}${T >= 0 ? "N" : "S"}_${String(Math.abs(Lf)).padStart(3, "0")}${Lf >= 0 ? "E" : "W"}`;
  const tif = await lib.fromUrl(`https://storage.googleapis.com/earthenginepartners-hansen/GFC-2025-v1.13/Hansen_GFC-2025-v1.13_lossyear_${tile}.tif`), img = await tif.getImage();
  const [laS, loW] = toLL(g.bbox[0], g.bbox[1]), [laN, loE] = toLL(g.bbox[2], g.bbox[3]), res = 0.00025;
  const c0 = clip(Math.floor((loW - Lf) / res), 0, 39999), c1 = clip(Math.ceil((loE - Lf) / res), 1, 40000), r0 = clip(Math.floor((T - laN) / res), 0, 39999), r1 = clip(Math.ceil((T - laS) / res), 1, 40000);
  const [d] = await img.readRasters({ window: [c0, r0, c1, r1] }), o = new Uint8Array(g.n * g.n);
  for (let r = 0; r < g.n; r++) for (let c = 0; c < g.n; c++) { const [la, lo] = g.ll(r, c); const R = clip(Math.floor((T - la) / res) - r0, 0, r1 - r0 - 1), C = clip(Math.floor((lo - Lf) / res) - c0, 0, c1 - c0 - 1); o[r * g.n + c] = d[R * (c1 - c0) + C]; }
  return o;
}
async function features(layer, g, fields, ms) {
  const out = []; for (let off = 0; off < 20000;) {
    const j = await get(`${layer}/query?where=1%3D1&geometry=${g.bbox.join(",")}&geometryType=esriGeometryEnvelope&inSR=3857&outSR=4326&spatialRel=esriSpatialRelIntersects&outFields=${fields}&returnGeometry=true&resultOffset=${off}&f=geojson`, ms, "json");
    if (!j.features) throw new Error("bad feature response"); out.push(...j.features);
    if (!j.features.length || !(j.exceededTransferLimit || j.properties?.exceededTransferLimit)) return out; off += j.features.length;
  } return out;
}
const linesOf = f => !f.geometry ? [] : f.geometry.type === "MultiLineString" ? f.geometry.coordinates : f.geometry.type === "LineString" ? [f.geometry.coordinates] : [];
const ringsOf = f => !f.geometry ? [] : f.geometry.type === "MultiPolygon" ? f.geometry.coordinates.map(p => p[0]) : f.geometry.type === "Polygon" ? [f.geometry.coordinates[0]] : [];

// Use the main source, but start the backup if it fails or hasn't answered in `ms`. First good answer wins.
function hedge(main, ms, backup) {
  return Promise.any([main, Promise.race([main.then(() => new Promise(() => {}), () => {}), new Promise(r => setTimeout(r, ms))]).then(backup)]);
}
// Census roads, or the USGS copy if Census fails or is slow. Resolves { paved, local }.
function roadsFrom(g) {
  const from = async (base, paved, local) => { const all = await Promise.all([...paved, ...local].map(i => features(base + i, g, "OBJECTID", 14000))); return { paved: all.slice(0, paved.length).flat(), local: all.slice(paved.length).flat() }; };
  const census = from("https://tigerweb.geo.census.gov/arcgis/rest/services/TIGERweb/Transportation/MapServer/", [2, 6], [8]);
  return hedge(census, 4000, () => from("https://carto.nationalmap.gov/arcgis/rest/services/transportation/MapServer/", [29, 30], [31, 32, 33]));
}
async function gather(g, lat, lon, tell) {
  const wait = new Set(["terrain", "vegetation", "tree height", "recent clearcuts", "roads", "houses"]), say = label => { wait.delete(label); if (wait.size) tell([...wait].join(", ")); };
  const missing = [], opt = (p, label) => p.then(v => (say(label), v), () => (missing.push(label), say(label), null));
  const need = (p, label) => p.then(v => (say(label), v), () => { throw new Error(`Couldn't load ${label} for this spot. Check your signal and try again.`); });
  const [dem, evt, evh, loss, roads, buildings] = await Promise.all([
    need(hedge(demUSGS(g), 7000, () => demTiles(g)), "terrain"), need(landfire(g, "EVT"), "vegetation"), need(landfire(g, "EVH"), "tree height"),
    opt(forestLoss(g, lat, lon), "recent clearcuts"),
    opt(roadsFrom(g), "roads"),
    opt(features("https://services2.arcgis.com/FiaPA4ga0iQKduv3/arcgis/rest/services/USA_Structures_View/FeatureServer/0", g, "OBJECTID", 30000), "houses"),
  ]);
  return { dem, evt, evh, loss, roads, buildings, missing };
}

const hogTalk = t => t.replace("modeled deer travel", "modeled hog travel").replace("bump bedded deer", "bump bedded hogs").replace("steep rock pushes deer to the breaks", "steep rock pushes hogs around it").replace("deer stage in the woods before dark", "hogs come out to root near dark");

// ------------------------------------------------------------------ model
function analyze(g, inp, req, evtMap, seasonYear) {
  const hog = req.animal === "hog", turkey = req.animal === "turkey";  // anything else is deer
  const n = g.n, N = n * n, { dem, evt, evh, loss } = inp, arr = f => { const o = new Float32Array(N); for (let i = 0; i < N; i++) o[i] = f(i); return o; }, bit = f => { const o = new Uint8Array(N); for (let i = 0; i < N; i++) o[i] = f(i) ? 1 : 0; return o; };
  const code = new Map(); for (const [k, vs] of Object.entries(evtMap)) for (const v of vs) code.set(v, k);
  const cls = Array.from(evt, v => code.get(v) || "other"), H = arr(i => evh[i] > 100 && evh[i] < 200 ? evh[i] - 100 : 0);

  // terrain
  const sm = gauss(dem, n, 1), slope = new Float32Array(N), aspect = new Float32Array(N);
  for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) { const i = y * n + x, xa = Math.max(0, x - 1), xb = Math.min(n - 1, x + 1), ya = Math.max(0, y - 1), yb = Math.min(n - 1, y + 1);
    const gx = (sm[y * n + xb] - sm[y * n + xa]) / ((xb - xa) * CELL), gy = (sm[yb * n + x] - sm[ya * n + x]) / ((yb - ya) * CELL);
    slope[i] = Math.atan(Math.hypot(gx, gy)) * 180 / Math.PI; aspect[i] = (Math.atan2(-gx, gy) * 180 / Math.PI + 360) % 360; }
  const tpi = m => { const b = box(dem, n, Math.trunc(px(2 * m)) | 1); return arr(i => dem[i] - b[i]); }, tMid = tpi(200), tBig = tpi(600);
  const s4 = gauss(dem, n, px(32)), sad = new Float32Array(N);
  for (let y = 1; y < n - 1; y++) for (let x = 1; x < n - 1; x++) { const i = y * n + x, a = s4[i - 1] + s4[i + 1] - 2 * s4[i], b = s4[i - n] + s4[i + n] - 2 * s4[i], c = (s4[i + n + 1] + s4[i - n - 1] - s4[i + n - 1] - s4[i - n + 1]) / 4;
    const t = a + b, det = a * b - c * c, d = Math.sqrt(Math.max(t * t / 4 - det, 0)), l1 = t / 2 - d, l2 = t / 2 + d; sad[i] = l1 < 0 && l2 > 0 ? Math.sqrt(-l1 * l2) / CELL ** 2 : 0; }
  const sadT = pctl(sad.filter(v => v > 0), 97), sAround = box(slope, n, Math.trunc(px(120)) | 1);
  const saddle = bit(i => sad[i] > sadT && tBig[i] > 12 && tMid[i] > -3 && slope[i] < 12), bench = bit(i => slope[i] < 7 && sAround[i] > 20 && tBig[i] > -20 && tMid[i] < 4 && tMid[i] > -6);
  const bluff = bit(i => slope[i] > 42), ridge = bit(i => tMid[i] > 10 && slope[i] < 18), creek = creeks(dem, n, 2500);  // ~40 acres of drainage

  // people + property
  const paved = new Uint8Array(N), local = new Uint8Array(N), house = new Uint8Array(N), inside = new Uint8Array(N);
  if (inp.roads) { inp.roads.paved.forEach(f => burnLines(g, linesOf(f), paved)); inp.roads.local.forEach(f => burnLines(g, linesOf(f), local)); }
  if (inp.buildings) for (const f of inp.buildings) for (const ring of ringsOf(f)) { burnLines(g, [ring], house); burnPoly(g, [ring], house); }
  if (req.polys) for (const rings of req.polys) burnPoly(g, rings, inside);
  for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) { const near = Math.hypot(r - (n - 1) / 2, c - (n - 1) / 2) * CELL <= req.radius; if (!near) inside[r * n + c] = 0; else if (!req.polys) inside[r * n + c] = 1; }
  const dRoad = distTo(bit(i => paved[i] || local[i]), n), dHouse = distTo(house, n), dOut = distTo(bit(i => !inside[i]), n);
  const dPeople = arr(i => Math.min(dRoad[i], dHouse[i])), quiet = i => clip((dPeople[i] - 60) / 400, 0, 1);

  // habitat
  const is = (i, ...k) => k.includes(cls[i]), age = arr(i => loss && loss[i] ? seasonYear - 2000 - loss[i] : NaN), water = bit(i => is(i, "water"));
  const field = bit(i => is(i, "ag", "grass")), dField = distTo(field, n), dWoods = distTo(bit(i => !field[i]), n), young = bit(i => age[i] >= 3 && age[i] <= 12);
  const thickPine = bit(i => is(i, "plantation", "pine") && H[i] < 14), oak = bit(i => is(i, "oak") && H[i] >= 15);
  const cover = arr(i => { if (is(i, "water", "developed", "ag", "grass")) return 0; let v = 0;
    if (young[i]) v = 1 - Math.abs(age[i] - 7) / 12; if (thickPine[i]) v = Math.max(v, .85); if (is(i, "plantation", "pine", "mixed")) v = Math.max(v, .55);
    if (is(i, "shrub", "riparian")) v = Math.max(v, .6); if (is(i, "oak", "mesic_hw")) v = Math.max(v, .25); return v; });
  const dCreek = distTo(creek, n), wet = i => is(i, "riparian") ? 1 : clip(1 - dCreek[i] / 150, 0, 1);
  if (hog) for (let i = 0; i < N; i++) if (is(i, "riparian")) cover[i] = Math.max(cover[i], .85);  // wet tangles are where hogs lay up
  const bed = hog ? arr(i => cover[i] * (.4 + .4 * wet(i) + .2 * clip(.5 - tBig[i] / 20, 0, 1)) * (.35 + .65 * quiet(i))) : arr(i => { const lee = clip(Math.cos((aspect[i] - 150) * Math.PI / 180) * .5 + .5, 0, 1), up = clip((tBig[i] + 5) / 40, 0, 1), w = clip(1 - Math.abs(slope[i] - 12) / 25, 0, 1);
    let t = .45 * up + .3 * lee + .25 * w; if (bench[i] || ridge[i]) t = Math.max(t, .85); return cover[i] * (.55 + .45 * t) * (.35 + .65 * quiet(i)); });
  const food = hog ? arr(i => is(i, "water", "developed") ? 0 : is(i, "ag") ? 1 : field[i] ? .7 : dField[i] < 40 ? .75 : oak[i] ? (slope[i] < 8 ? .8 : .5) : is(i, "riparian") ? .6 : is(i, "mesic_hw") ? .45 : 0) : arr(i => { if (is(i, "water", "developed")) return 0; let v = 0; if (oak[i]) v = slope[i] < 12 ? .75 : .55; if (is(i, "mesic_hw")) v = Math.max(v, .35); if (age[i] < 4) v = Math.max(v, .8); if (!field[i] && dField[i] < 60) v = Math.max(v, .8); if (field[i]) v = Math.max(v, .6); return v; });

  if (turkey) return turkeySits();

  // deer movement: simulated bedding-to-food trips
  const base = hog ? arr(i => { let r = 1 + (slope[i] / 15) ** 2; if (bluff[i]) r = 60; r *= 1 - .35 * cover[i]; if (dCreek[i] <= 40) r *= .6; if (field[i]) r *= 2.2; if (is(i, "developed")) r *= 15; if (local[i]) r += 2; if (paved[i]) r += 12; if (house[i]) r += 40; return water[i] ? Infinity : r; }) : arr(i => { let r = 1 + (slope[i] / 22) ** 2; if (bluff[i]) r = 60; r *= 1 - .35 * cover[i]; if (field[i]) r *= 2.5; if (is(i, "developed")) r *= 15; if (creek[i]) r += 1.5; if (local[i]) r += 2; if (paved[i]) r += 12; if (house[i]) r += 40; if (water[i]) return Infinity; return bench[i] || saddle[i] ? r * .7 : r; });
  let foodSrc = []; for (let i = 0; i < N; i++) if (food[i] >= .7 && isFinite(base[i])) foodSrc.push(i);
  if (foodSrc.length < 50) { const t = pctl(food, 92); foodSrc = []; for (let i = 0; i < N; i++) if (food[i] > 0 && food[i] >= t && isFinite(base[i])) foodSrc.push(i); }
  let cut = .45, weak = false; const nb = () => bed.reduce((s, v, i) => s + (v >= cut && isFinite(base[i]) ? 1 : 0), 0);
  if (nb() < 150) { cut = Math.max(.05, pctl(bed.filter(v => v > 0), 85)); weak = true; }
  const cumW = new Float64Array(N); let tot = 0; for (let i = 0; i < N; i++) cumW[i] = tot += bed[i] >= cut && isFinite(base[i]) ? bed[i] : 0;
  const dens = new Float32Array(N), rand = rng(7); let trips = 0;
  if (tot && foodSrc.length) for (let run = 0; run < 5; run++) {
    let noise = gauss(arr(() => Math.sqrt(-2 * Math.log(1 - rand())) * Math.cos(2 * Math.PI * rand())), n, 6); const sd = Math.sqrt(noise.reduce((s, v) => s + v * v, 0) / N) || 1;
    const { cum, from } = dijkstra(arr(i => base[i] * Math.exp(.35 * noise[i] / sd)), n, foodSrc, 900);
    for (let k = 0; k < 700; k++) { const u = rand() * tot; let lo = 0, hi = N - 1; while (lo < hi) { const m = (lo + hi) >> 1; if (cumW[m] > u) hi = m; else lo = m + 1; }
      if (!isFinite(cum[lo])) continue; const path = []; for (let j = lo; j >= 0; j = from[j]) path.push(j); if (path.length < 6) continue; trips++; for (const j of path) dens[j]++; }
  }
  // Cover-to-cover travel between bedding areas: how deer use broken farm country, and how bucks cruise in the rut.
  const pick = () => { const u = rand() * tot; let lo = 0, hi = N - 1; while (lo < hi) { const m = (lo + hi) >> 1; if (cumW[m] > u) hi = m; else lo = m + 1; } return lo; };
  if (tot) for (let run = 0; run < 12; run++) {
    const { cum, from } = dijkstra(base, n, [pick()], 450);
    for (let k = 0; k < 150; k++) { const e = pick(); if (!isFinite(cum[e])) continue; const path = []; for (let j = e; j >= 0; j = from[j]) path.push(j); if (path.length < 15) continue; trips++; for (const j of path) dens[j] += .7; }
  }
  const move = gauss(dens.map(Math.log1p), n, px(16));

  // Field entry: simulated trips from cover out into open ground to feed. Where each trip first steps into the open is
  // where a hunter sees deer "come out". Field corners collect the most, because woods funnel to them from two sides.
  const open = bit(i => field[i] || age[i] < 3), dWood = distTo(bit(i => !open[i]), n), enter = new Float32Array(N), feed = [];
  for (let i = 0; i < N; i++) if (open[i] && dWood[i] >= 24 && isFinite(base[i])) feed.push(i);
  if (feed.length > 60) {
    const cw = new Float64Array(N); let ct = 0; for (let i = 0; i < N; i++) cw[i] = ct += !open[i] && isFinite(base[i]) ? (cover[i] * (.6 + .4 * quiet(i))) ** 2 : 0;
    const walk = arr(i => open[i] ? base[i] / (field[i] ? 2.5 : 1) : base[i]);  // at dusk deer will step into the open
    if (ct) for (let run = 0; run < 4; run++) {
      const noise = gauss(arr(() => Math.sqrt(-2 * Math.log(1 - rand())) * Math.cos(2 * Math.PI * rand())), n, 6), sd = Math.sqrt(noise.reduce((q, v) => q + v * v, 0) / N) || 1;
      const { cum, from } = dijkstra(arr(i => walk[i] * Math.exp(.35 * noise[i] / sd)), n, feed, 120);
      for (let k = 0; k < 4000; k++) { const u = rand() * ct; let lo = 0, hi = N - 1; while (lo < hi) { const m = (lo + hi) >> 1; if (cw[m] > u) hi = m; else lo = m + 1; }
        if (!isFinite(cum[lo])) continue; for (let j = lo; j >= 0; j = from[j]) if (open[j]) { enter[j]++; break; } }
    }
  }
  const spill = gauss(enter, n, px(28)), seen = arr(i => open[i] && inside[i] ? spill[i] : 0);  // deer mill around near where they step out

  // stand score
  const margin = req.polys && !req.approx ? 37 : 0;  // ~40 yd inside a known line
  const ok = bit(i => inside[i] && dOut[i] >= margin && !water[i] && !is(i, "developed") && !bluff[i] && dRoad[i] >= 70 && dHouse[i] >= 137 && !(field[i] && dWoods[i] > 16));
  const acre = CELL * CELL / 4046.86, count = a => a.reduce((s, v) => s + v, 0), acres = count(inside) * acre, usable = count(ok) * acre;
  const mix = { woods: 0, pine: 0, field: 0, other: 0 }; for (let i = 0; i < N; i++) if (inside[i]) mix[is(i, "oak", "mesic_hw", "riparian") ? "woods" : is(i, "pine", "plantation", "mixed") ? "pine" : field[i] ? "field" : "other"]++;
  const coverage = norm(gauss(move, n, px(45)), ok, 5, 99.9).map(v => .04 + .96 * v);
  const view = gauss(arr(i => field[i] ? .6 : thickPine[i] ? .3 : young[i] ? .2 : is(i, "oak", "mesic_hw") && H[i] >= 15 ? .75 : .45), n, px(40));
  const near = gauss(bed, n, px(30)), b80 = gauss(bed, n, px(80)), b220 = gauss(bed, n, px(220)), staging = norm(arr(i => b220[i] - .3 * b80[i]), ok, 2, 98);
  const land = hog ? dCreek : distTo(bit(i => saddle[i] || bench[i]), n);
  const score = arr(i => !ok[i] ? 0 : coverage[i] ** .45 * (1 - Math.exp(-dPeople[i] / 150)) ** .25 * view[i] ** .15 * (.5 + .5 * staging[i]) ** .15 * (land[i] <= 80 ? 1.12 : 1) * (1 - .6 * clip((near[i] - .55) / .3, 0, 1)));

  // pick stands
  const want = clip(Math.round(acres / 25) + 2, 3, 10), sp = px(acres < 60 ? 120 : 180), left = Float32Array.from(score), pins = []; let top = 0;
  while (pins.length < want) { let b = 0; for (let i = 1; i < N; i++) if (left[i] > left[b]) b = i; if (!pins.length) top = left[b]; if (!(left[b] > .3 * top) || !top) break;
    pins.push(b); const y = (b / n) | 0, x = b % n; for (let r = Math.max(0, Math.ceil(y - sp)); r <= Math.min(n - 1, y + sp); r++) for (let c = Math.max(0, Math.ceil(x - sp)); c <= Math.min(n - 1, x + sp); c++) if (Math.hypot(r - y, c - x) <= sp) left[r * n + c] = 0; }
  // Long-view boxes: open ground that can watch the most field entry inside 300 yd. Woods and rises block the view.
  const RANGE = 274, okV = bit(i => inside[i] && open[i] && dOut[i] >= Math.max(margin, 24) && dRoad[i] >= 70 && dHouse[i] >= 137), far = d => d < 30 ? 0 : d < 60 ? (d - 30) / 30 : d <= 150 ? 1 : 1 - .5 * (d - 150) / (RANGE - 150);
  const look = (i, fn) => { const y = (i / n) | 0, x = i % n, eye = dem[i] + 3.5; for (let a = 0; a < 360; a += 3) { const sx = Math.sin(a * Math.PI / 180), sy = -Math.cos(a * Math.PI / 180); let top = -1e9;
    for (let d = CELL; d <= RANGE; d += CELL) { const X = Math.round(x + sx * d / CELL), Y = Math.round(y + sy * d / CELL); if (X < 0 || Y < 0 || X >= n || Y >= n) break; const j = Y * n + X; if (!open[j] || house[j]) break;
      const t = (dem[j] + 1 - eye) / d; if (t >= top - 1e-4) fn(j, d, a, d / CELL * (3 * Math.PI / 180)); top = Math.max(top, (dem[j] - eye) / d); } } };
  const views = [], cand = []; let vTop = 0;
  if (feed.length > 60) {
    for (let y = 0; y < n; y += 2) for (let x = 0; x < n; x += 2) { const i = y * n + x; if (okV[i]) { let ac = 0; look(i, (j, d, a, w) => { ac += w; }); if (ac * acre >= 4) cand.push([i, Infinity]); } }
    const left = Float32Array.from(seen), cap = clip(Math.round(count(bit(i => open[i] && inside[i])) * acre / 30) + 1, 1, 5), worth = i => { let q = 0; look(i, (j, d, a, w) => { q += left[j] * far(d) * w; }); return q; };
    while (views.length < cap && cand.length) {  // lazy greedy: each box is worth only the entry ground earlier boxes don't already cover
      for (;;) { cand.sort((p, q) => q[1] - p[1]); const top = cand[0]; if (top[2] === views.length) break; for (const c of cand) if (c[1] >= (cand.find(z => z[2] === views.length)?.[1] ?? 0) && c[2] !== views.length) { c[1] = worth(c[0]); c[2] = views.length; } }
      const [i, q] = cand.shift(); if (!vTop) vTop = q; if (!(q > .18 * vTop)) break;
      views.push([i, q / vTop]); for (let k = cand.length - 1; k >= 0; k--) if (Math.hypot((cand[k][0] % n) - (i % n), ((cand[k][0] / n) | 0) - ((i / n) | 0)) * CELL < 200) cand.splice(k, 1);
      look(i, (j, d) => { left[j] *= 1 - .9 * Math.min(1, far(d) * 1.2); });
    }
  }

  const mv = []; for (let i = 0; i < N; i++) if (ok[i]) mv.push(move[i]); const m97 = pctl(mv, 97), m85 = pctl(mv, 85);

  const around = (i, rad, fn) => { const y = (i / n) | 0, x = i % n, k = Math.ceil(px(rad)); for (let r = Math.max(0, y - k); r <= Math.min(n - 1, y + k); r++) for (let c = Math.max(0, x - k); c <= Math.min(n - 1, x + k); c++) { const d = Math.hypot(r - y, c - x) * CELL; if (d <= rad) fn(r * n + c, d, (Math.atan2(c - x, y - r) * 180 / Math.PI + 360) % 360); } };
  const nearest = (i, mask, rad) => { let b = null; around(i, rad, (j, d, a) => { if (mask[j] && (!b || d < b.d)) b = { d, a, j }; }); return b; };
  const describe = (i, rank) => {
    const reasons = [], cautions = []; let q, mx = 0, oaks = 0, all = 0; around(i, 90, j => { mx = Math.max(mx, move[j]); }); around(i, 110, j => { all++; oaks += oak[j]; });
    if (trips && mx > 0 && mx >= m97) reasons.push("Heaviest modeled deer travel on this property: routes between bedding, food and cover converge here"); else if (trips && mx > 0 && mx >= m85) reasons.push("Strong modeled deer travel through here");
    if (!hog && nearest(i, saddle, 80)) reasons.push("Saddle in the ridge within 90 yd: a natural crossing point");
    if (!hog && nearest(i, bench, 80)) reasons.push("Side-hill bench within 90 yd: deer trails follow benches");
    if (q = nearest(i, bluff, 150)) reasons.push(`Bluff line ${yd(q.d)} ${b8(q.a)}: steep rock pushes deer to the breaks`);
    if (q = nearest(i, young, 350)) reasons.push(`Thick regrowth (cleared ~${2000 + loss[q.j]}) ${q.d < 12 ? "right here" : yd(q.d) + " " + b8(q.a)}: likely bedding`);
    else if (q = nearest(i, thickPine, 300)) reasons.push(`Young or short pines ${q.d < 12 ? "right here" : yd(q.d) + " " + b8(q.a)}: likely bedding cover`);
    if (oaks / all > .4) reasons.push("Mature oak/hickory hardwoods: acorns in a good mast year");
    if (field[i]) reasons.push("Field edge right here: sit just inside the woods and watch the opening"); else if (q = nearest(i, field, 300)) reasons.push(`Field edge ${yd(q.d)} ${b8(q.a)}: deer stage in the woods before dark`);
    if (q = nearest(i, creek, 80)) reasons.push("Creek or drain within 90 yd: look for the crossing");
    let vy = 0, vx = 0, W = 0, el = 0; around(i, 400, (j, d, a) => { if (d > 90) { const w = bed[j] ** 3; W += w; vy += w * d * Math.cos(a * Math.PI / 180); vx += w * d * Math.sin(a * Math.PI / 180); el += w * dem[j]; } });
    const bd = W > 1e-6 ? (Math.atan2(vx, vy) * 180 / Math.PI + 360) % 360 : null, de = W > 1e-6 ? el / W - dem[i] : 0, hill = bd == null ? null : de > 8 ? "up" : de < -8 ? "down" : "level";
    const thermal = { up: "Bedding sits uphill: evening air sinks, so this is the better evening sit.", down: "Bedding sits downhill: morning rising air carries your scent up, away from deer.", level: "Bedding is level with you; plain wind rules." }[hill] || "";

    let shot = null; const ring = []; around(i, 110, (j, d, a) => { if (d >= 18) ring.push([move[j], d, a]); });
    const p40 = pctl(ring.map(v => v[0]), 40), sec = new Float64Array(16); for (const v of ring) { v[3] = Math.max(0, v[0] - p40) ** 2; sec[Math.floor(v[2] / 22.5) % 16] += v[3]; }
    const pk = sec.indexOf(Math.max(...sec)); if (sec[pk] > 0) { let lo = pk, hi = pk; const S = k => sec[(k + 32) % 16]; while (hi - lo < 5 && S(lo - 1) >= .45 * sec[pk]) lo--; while (hi - lo < 5 && S(hi + 1) >= .45 * sec[pk]) hi++;
      const start = (lo * 22.5 + 360) % 360, width = (hi - lo + 1) * 22.5, inC = a => ((a - start) % 360 + 360) % 360 <= width; let sw = 0, sd = 0; for (const v of ring) if (inC(v[2])) { sw += v[3]; sd += v[3] * v[1]; }
      const warn = [], hit = (mask, label) => { let b = null; around(i, 274, (j, d, a) => { if (mask[j] && inC(a) && (b == null || d < b)) b = d; }); if (b != null) warn.push(`${label} ${yd(b)} out in the shot direction`); };
      if (req.polys && !req.approx) hit(bit2(inside), "Property line"); hit(house, "House or building"); hit(paved, "Road"); hit(local, "Road");
      const uniq = warn.filter((w, k) => warn.findIndex(x => x.split(" ")[0] === w.split(" ")[0]) === k);
      shot = { start: Math.round(start), end: Math.round(start + width) % 360, width, center: Math.round(start + width / 2) % 360, dir: width > 22.5 ? `${b16(start + 11.25)}–${b16(start + width - 11.25)}` : b16(start + width / 2), dist_yd: Math.round((sw ? sd / sw : 60) * M2YD / 5) * 5, warn: uniq }; cautions.push(...uniq); }
    if (near[i] > .64) cautions.push("Heavy cover right at the stand: slip in quietly or you'll bump bedded deer");
    const [la, lo] = g.ll((i / n) | 0, i % n);
    if (hog) { for (const list of [reasons, cautions]) list.forEach((t, k) => { list[k] = hogTalk(t); }); if (is(i, "riparian") || dCreek[i] < 60) reasons.push("Wet ground close by: check for wallows, mud-rubbed trees and fresh rooting"); }
    return { type: "Feature", geometry: { type: "Point", coordinates: [+lo.toFixed(6), +la.toFixed(6)] }, properties: { rank, score: +score[i].toFixed(3), walk_mi: null, private: true, approach: bd == null ? null : b8(bd + 180),
      best_wind: bd == null ? [] : [b8(bd - 45), b8(bd), b8(bd + 45)], bedding_dir: bd == null ? null : b8(bd), bed_deg: bd == null ? null : Math.round(bd), bed_uphill: hill, thermal, reasons, cautions, elev_ft: Math.round(dem[i] * 3.281), shot } };
  };
  const bit2 = m => bit(i => !m[i]), notIn = bit2(inside);
  const describeView = (i, q) => {
    const sec = new Float64Array(16), vis = []; let ac = 0, vx = 0, vy = 0, W = 0; look(i, (j, d, a, w) => { const v = seen[j] * far(d) * w; ac += w; W += v; vx += v * Math.sin(a * Math.PI / 180); vy += v * Math.cos(a * Math.PI / 180); sec[Math.floor(a / 22.5) % 16] += v; vis.push([v / w, d, a, j]); });
    const outs = []; for (const v of vis.sort((p, r) => r[0] - p[0])) { if (outs.length === 3 || v[0] < .35 * vis[0][0]) break; if (outs.every(o => Math.hypot((o[3] % n) - (v[3] % n), ((o[3] / n) | 0) - ((v[3] / n) | 0)) * CELL > 90)) outs.push(v); }
    const dir = Math.hypot(vx, vy) > .3 * W ? (Math.atan2(vx, vy) * 180 / Math.PI + 360) % 360 : null, pk = sec.indexOf(Math.max(...sec)), S = k => sec[(k + 32) % 16]; let lo = pk, hi = pk; while (hi - lo < 7 && S(lo - 1) >= .4 * sec[pk]) lo--; while (hi - lo < 7 && S(hi + 1) >= .4 * sec[pk]) hi++;
    const start = (lo * 22.5 + 360) % 360, width = (hi - lo + 1) * 22.5, inC = a => ((a - start) % 360 + 360) % 360 <= width; let sw = 0, sd = 0; for (const v of vis) if (inC(v[2])) { sw += v[0]; sd += v[0] * v[1]; }
    const warn = [], hit = (mask, label) => { let b = null; around(i, 550, (j, d, a) => { if (mask[j] && inC(a) && (b == null || d < b)) b = d; }); if (b != null && !warn.some(w => w.startsWith(label.split(" ")[0]))) warn.push(`${label} ${yd(b)} out in the shot direction`); };
    if (req.polys && !req.approx) hit(notIn, "Property line"); hit(house, "House or building"); hit(paved, "Road"); hit(local, "Road");
    const reasons = [`Long view: about ${Math.round(ac * acre)} acres of open ground in sight within 300 yd`, `${hog ? "Hogs" : "Deer"} likely step out ${outs.map(o => `${yd(o[1])} ${b8(o[2])}`).join(", ")}`], [la, loo] = g.ll((i / n) | 0, i % n);
    return { type: "Feature", geometry: { type: "Point", coordinates: [+loo.toFixed(6), +la.toFixed(6)] }, properties: { kind: "view", score: +(q * .95 * (top || 1)).toFixed(3), walk_mi: null, private: true, approach: dir == null ? null : b8(dir + 180), best_wind: dir == null ? [] : [b8(dir - 45), b8(dir), b8(dir + 45)], bedding_dir: dir == null ? null : b8(dir), bed_deg: dir == null ? null : Math.round(dir), bed_uphill: "level", thermal: hog ? "Best right at last light. Hogs feed mostly at night." : "Best as a raised box in the last hour of light, when deer step out to feed.", reasons, cautions: [...warn], elev_ft: Math.round(dem[i] * 3.281),
      shot: { start: Math.round(start), end: Math.round(start + width) % 360, width, center: Math.round(start + width / 2) % 360, dir: width > 22.5 ? `${b16(start + 11.25)}–${b16(start + width - 11.25)}` : b16(start + width / 2), dist_yd: Math.round((sw ? sd / sw : 150) * M2YD / 5) * 5, range_m: RANGE, warn } } };
  };
  const feats = [...pins.map(i => describe(i, 0)), ...views.map(v => describeView(...v))].sort((p, q) => q.properties.score - p.properties.score);
  feats.forEach((f, k) => { f.properties.rank = k + 1; });
  const any = bit(() => 1), sp97 = pctl(spill.filter(v => v > 0), 97) || 1, mvn = norm(move, any, 60, 99.8);
  return { n, feats, acres: Math.round(acres), usable: Math.round(usable), weak: weak || !trips, mix: Object.fromEntries(Object.entries(mix).map(([k, v]) => [k, Math.round(100 * v / Math.max(1, count(inside)))])),
    layers: { score: norm(score, ok, 30, 99.7), movement: arr(i => Math.max(mvn[i], clip(spill[i] / sp97, 0, 1) * .8)), bedding: bed }, ok, debug: { slope, tBig, bed, food, move, cls, spill, views, okV } };

  // ---------------------------------------------------------------- spring turkey
  // Roost in big timber near water or high ground, fly down at first light, walk open routes to strut zones.
  // Hunted by calling at shotgun range, so a setup needs to be near that route and hidden, not long-range.
  function turkeySits() {
    const around = (i, rad, fn) => { const y = (i / n) | 0, x = i % n, k = Math.ceil(px(rad)); for (let r = Math.max(0, y - k); r <= Math.min(n - 1, y + k); r++) for (let c = Math.max(0, x - k); c <= Math.min(n - 1, x + k); c++) { const d = Math.hypot(r - y, c - x) * CELL; if (d <= rad) fn(r * n + c, d, (Math.atan2(c - x, y - r) * 180 / Math.PI + 360) % 360); } };
    const nearest = (i, mask, rad) => { let b = null; around(i, rad, (j, d, a) => { if (mask[j] && (!b || d < b.d)) b = { d, a, j }; }); return b; };
    const thick = bit(i => young[i] || thickPine[i] || is(i, "shrub")), big = i => H[i] >= 16 ? is(i, "oak", "mesic_hw", "riparian") ? 1 : is(i, "pine", "mixed") ? .85 : is(i, "plantation") ? .65 : 0 : 0;
    const openBig = distTo(bit(i => field[i] || age[i] < 3), n);
    const roost = arr(i => big(i) * (.45 + .3 * clip(1 - dCreek[i] / 200, 0, 1) + .25 * clip((tBig[i] + (slope[i] > 8 ? 10 : 0)) / 25, 0, 1)) * (.25 + .75 * clip((dPeople[i] - 80) / 250, 0, 1)) * (openBig[i] < 500 ? 1 : .7));
    const strut = arr(i => is(i, "water", "developed") ? 0 : field[i] ? (dWoods[i] <= 120 ? 1 : .3) : age[i] < 3 ? .6 : oak[i] && slope[i] < 12 ? .45 : 0);
    const cost = arr(i => { let r = 1 + (slope[i] / 30) ** 2; if (bluff[i]) r = 40; if (thick[i]) r *= 3; else if (!field[i] && H[i] >= 15) r *= .9; if (ridge[i] || saddle[i] || bench[i]) r *= .8; if (is(i, "developed")) r *= 10; if (creek[i]) r += 5; if (local[i]) r += 1; if (paved[i]) r += 8; if (house[i]) r += 40; return water[i] ? Infinity : r; });
    const pos = roost.filter(v => v > 0), coreT = Math.max(.3, pctl(pos, 80)), core = bit(i => roost[i] >= coreT), dRoost = distTo(core, n);
    let goal = []; for (let i = 0; i < N; i++) if (strut[i] >= .9 && dWoods[i] >= 16 && isFinite(cost[i])) goal.push(i);
    const woodsOnly = goal.length < 60; if (woodsOnly) { goal = []; for (let i = 0; i < N; i++) if (strut[i] >= .45 && (ridge[i] || slope[i] < 6) && dRoost[i] > 120 && isFinite(cost[i])) goal.push(i); }
    const cw = new Float64Array(N), dens = new Float32Array(N), rand = rng(11); let tot = 0, trips = 0; for (let i = 0; i < N; i++) cw[i] = tot += core[i] && isFinite(cost[i]) ? roost[i] : 0;
    if (tot && goal.length) for (let run = 0; run < 5; run++) { const noise = gauss(arr(() => Math.sqrt(-2 * Math.log(1 - rand())) * Math.cos(2 * Math.PI * rand())), n, 6), sd = Math.sqrt(noise.reduce((q, v) => q + v * v, 0) / N) || 1;
      const { cum, from } = dijkstra(arr(i => cost[i] * Math.exp(.35 * noise[i] / sd)), n, goal, 260);
      for (let k = 0; k < 900; k++) { const u = rand() * tot; let lo = 0, hi = N - 1; while (lo < hi) { const m = (lo + hi) >> 1; if (cw[m] > u) hi = m; else lo = m + 1; } if (!isFinite(cum[lo])) continue; trips++; for (let j = lo; j >= 0; j = from[j]) dens[j]++; } }
    const move = gauss(dens.map(Math.log1p), n, px(16)), margin = req.polys && !req.approx ? 37 : 0;
    const ok = bit(i => inside[i] && dOut[i] >= margin && !water[i] && !is(i, "developed") && !bluff[i] && dRoad[i] >= 46 && dHouse[i] >= 137 && !(field[i] && dWoods[i] > 10));
    const acre = CELL * CELL / 4046.86, count = a => a.reduce((q, v) => q + v, 0), acres = count(inside) * acre, usable = count(ok) * acre, cov = norm(gauss(move, n, px(18)), ok, 5, 99.9), avg = gauss(dem, n, px(100));
    const sight = gauss(arr(i => thick[i] ? .2 : field[i] ? .95 : oak[i] ? .8 : H[i] >= 15 ? .65 : .4), n, px(20));
    const score = arr(i => !ok[i] ? 0 : (.04 + .96 * cov[i]) ** .45 * sight[i] ** .3 * (1 - Math.exp(-dPeople[i] / 120)) ** .15 * (dRoost[i] < 90 ? .03 + .97 * (dRoost[i] / 90) ** 3 : dRoost[i] <= 230 ? 1 : .85) * clip(1 + (dem[i] - avg[i]) / 30, .75, 1.1));
    const want = clip(Math.round(acres / 30) + 2, 3, 8), sp = px(acres < 60 ? 110 : 180), left = Float32Array.from(score), pins = []; let top = 0;
    while (pins.length < want) { let b = 0; for (let i = 1; i < N; i++) if (left[i] > left[b]) b = i; if (!pins.length) top = left[b]; if (!top || !(left[b] > .3 * top)) break; pins.push(b); around(b, sp * CELL, j => { left[j] = 0; }); }
    const m90 = pctl(move.filter((v, i) => ok[i]), 90), strutM = bit(i => strut[i] >= .9 && dWoods[i] >= 8);
    const feats = pins.map((i, k) => {
      const reasons = [], cautions = [], r = nearest(i, core, 800), dawn = !!r && r.d <= 260; let q, mx = 0; around(i, 40, j => { mx = Math.max(mx, move[j]); });
      if (r) reasons.push(`Likely roost ${yd(r.d)} ${b8(r.a)}: big timber${dCreek[r.j] < 120 ? " near water" : tBig[r.j] > 8 ? " on high ground" : ""}`);
      if (trips && mx >= m90 && mx > 0) reasons.push("On a likely morning route from the roost to open ground");
      if (q = nearest(i, strutM, 250)) reasons.push(q.d < 20 ? "Strut zone right here: open ground where gobblers show off" : `Strut zone ${yd(q.d)} ${b8(q.a)}: open ground where gobblers show off`); else if (oak[i]) reasons.push("Open hardwoods: room to strut and scratch for acorns");
      if (dem[i] - avg[i] > 2.5) reasons.push("Higher than the ground around it: gobblers come uphill to a call more readily");
      if (r) { const y = (i / n) | 0, x = i % n, Y = (r.j / n) | 0, X = r.j % n, m = Math.max(Math.abs(Y - y), Math.abs(X - x)); for (let t = 1; t < m; t++) if (creek[Math.round(y + (Y - y) * t / m) * n + Math.round(x + (X - x) * t / m)]) { cautions.push("Creek between you and the roost: gobblers often hang up there"); break; } }
      if (r && r.d < 130) cautions.push("Close to the roost: be in well before daylight, or you'll bump them off the limb");
      const sec = new Float64Array(16); around(i, 45, (j, d, a) => { if (d >= 8) sec[Math.floor(a / 22.5) % 16] += move[j] ** 2; }); const pk = sec.indexOf(Math.max(...sec)); let lo = pk, hi = pk; const S = z => sec[(z + 32) % 16]; while (hi - lo < 5 && S(lo - 1) >= .6 * sec[pk]) lo--; while (hi - lo < 5 && S(hi + 1) >= .6 * sec[pk]) hi++;
      let shot = null; if (sec[pk] > 0) { const start = (lo * 22.5 + 360) % 360, width = (hi - lo + 1) * 22.5, warn = [], hit = (mask, label) => { let b = null; around(i, 180, (j, d, a) => { if (mask[j] && ((a - start) % 360 + 360) % 360 <= width && (b == null || d < b)) b = d; }); if (b != null && !warn.some(w => w.startsWith(label.split(" ")[0]))) warn.push(`${label} ${yd(b)} out in the shot direction`); };
        if (req.polys && !req.approx) hit(bit(j => !inside[j]), "Property line"); hit(house, "House or building"); hit(paved, "Road"); hit(local, "Road");
        shot = { start: Math.round(start), end: Math.round(start + width) % 360, width, center: Math.round(start + width / 2) % 360, dir: width > 22.5 ? `${b16(start + 11.25)}\u2013${b16(start + width - 11.25)}` : b16(start + width / 2), dist_yd: 30, range_m: 37, warn }; cautions.push(...warn); }
      const [la, lon] = g.ll((i / n) | 0, i % n);
      return { type: "Feature", geometry: { type: "Point", coordinates: [+lon.toFixed(6), +la.toFixed(6)] }, properties: { rank: k + 1, animal: "turkey", when: dawn ? "dawn" : "late", score: +score[i].toFixed(3), walk_mi: null, private: true, approach: r ? b8(r.a + 180) : null, best_wind: [], bedding_dir: r ? b8(r.a) : null, bed_deg: null, bed_uphill: null,
        thermal: dawn ? "Fly-down setup: be sitting before daylight, back against a wide tree." : "Mid-morning setup: good once hens leave and gobblers go looking.", reasons, cautions, elev_ft: Math.round(dem[i] * 3.281), shot } };
    });
    const mix = { woods: 0, pine: 0, field: 0, other: 0 }; for (let i = 0; i < N; i++) if (inside[i]) mix[is(i, "oak", "mesic_hw", "riparian") ? "woods" : is(i, "pine", "plantation", "mixed") ? "pine" : field[i] ? "field" : "other"]++;
    const any = bit(() => 1);
    return { n, feats, acres: Math.round(acres), usable: Math.round(usable), weak: !trips, mix: Object.fromEntries(Object.entries(mix).map(([k, v]) => [k, Math.round(100 * v / Math.max(1, count(inside)))])),
      layers: { score: norm(score, ok, 30, 99.7), movement: norm(move, any, 60, 99.8), bedding: arr(i => core[i] ? .5 + .3 * clip((roost[i] - coreT) / (1 - coreT), 0, 1) : .2 * roost[i]) }, ok, debug: { roost, strut, move, cls } };
  }
}

// ------------------------------------------------------------------ worker entry
async function png(a, n, rgb, gamma, max) {
  const im = new ImageData(n, n); for (let i = 0; i < n * n; i++) { im.data.set(rgb, i * 4); im.data[i * 4 + 3] = Math.round(Math.round(clip(a[i], 0, 1) ** gamma * 24) / 24 * max); }
  const c = new OffscreenCanvas(n, n); c.getContext("2d").putImageData(im, 0, 0); const u = new Uint8Array(await (await c.convertToBlob({ type: "image/png" })).arrayBuffer());
  let s = ""; for (let i = 0; i < u.length; i += 8192) s += String.fromCharCode(...u.subarray(i, i + 8192)); return "data:image/png;base64," + btoa(s);
}
async function scout(req, say) {
  const g = makeGrid(req.lat, req.lon, req.radius), evtMap = await get("evt.json", 15000, "json"), inp = await gather(g, req.lat, req.lon, say);
  say("model"); const now = new Date(), season = now.getMonth() < 6 ? now.getFullYear() - 1 : now.getFullYear(), r = analyze(g, inp, req, evtMap, season);
  const [s, w] = toLL(g.bbox[0], g.bbox[1]), [nn, e] = toLL(g.bbox[2], g.bbox[3]), bounds = [[s, w], [nn, e]];
  const L = r.layers; return { pins: r.feats, acres: r.acres, usable: r.usable, weak: r.weak, mix: r.mix, missing: inp.missing, overlays: {
    score: { bounds, src: await png(L.score, r.n, [255, 80, 0], 1.6, 200) }, movement: { bounds, src: await png(L.movement, r.n, [0, 200, 255], 1.3, 200) }, bedding: { bounds, src: await png(L.bedding, r.n, [40, 200, 60], 2, 170) } } };
}
if (typeof WorkerGlobalScope !== "undefined" && self instanceof WorkerGlobalScope) {
  try { importScripts("https://cdn.jsdelivr.net/npm/geotiff@2.1.3/dist-browser/geotiff.js"); } catch { /* clearcut layer is optional */ }
  self.onmessage = async e => { try { self.postMessage({ done: await scout(e.data, step => self.postMessage({ step })) }); } catch (err) { self.postMessage({ error: err.message || String(err) }); } };
}
if (typeof module !== "undefined") module.exports = { makeGrid, gather, analyze, distTo, box, gauss, creeks };
