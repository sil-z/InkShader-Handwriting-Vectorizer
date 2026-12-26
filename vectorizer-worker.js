
'use strict';

// ============================================================================
// W1. Core Math, Image Processing, EDT, Skeletonization & Spatial Structures
// ============================================================================
const hypot = Math.hypot;
const clamp = (v, lo, hi) => (v < lo ? lo : v > hi ? hi : v);
const RAD2DEG = 180.0 / Math.PI;
const DEG2RAD = Math.PI / 180.0;

function fnv1aHash(str) {
    let h = 0x811c9dc5;
    for (let i = 0; i < str.length; i++) {
        h ^= str.charCodeAt(i);
        h = Math.imul(h, 0x01000193);
    }
    return (h >>> 0).toString(16);
}

const _hF64 = new Float64Array(1);
const _hU32 = new Uint32Array(_hF64.buffer);
function _hashMixF64(hp, x) {
    _hF64[0] = x === 0 ? 0 : x;
    const lo = _hU32[0], hi = _hU32[1];
    hp[0] = Math.imul(hp[0] ^ lo, 0x01000193) >>> 0;
    hp[0] = Math.imul(hp[0] ^ hi, 0x01000193) >>> 0;
    hp[1] = Math.imul(hp[1] ^ hi ^ 0x9e3779b9, 0x85ebca6b) >>> 0;
    hp[1] = Math.imul(hp[1] ^ lo, 0xc2b2ae35) >>> 0;
}
function _hashMixI32(hp, v) {
    const u = v >>> 0;
    hp[0] = Math.imul(hp[0] ^ u, 0x01000193) >>> 0;
    hp[1] = Math.imul(hp[1] ^ u ^ 0x9e3779b9, 0x85ebca6b) >>> 0;
}
function hashPtsExact(pts) {
    const n = pts ? pts.length : 0;
    const hp = [0x811c9dc5, 0x811c9dc5];
    _hashMixI32(hp, n);
    for (let i = 0; i < n; i++) {
        _hashMixF64(hp, pts[i][0]);
        _hashMixF64(hp, pts[i][1]);
    }
    return `${n}_${hp[0].toString(16)}_${hp[1].toString(16)}`;
}
function hashBeziersExact(segs) {
    const n = segs ? segs.length : 0;
    const hp = [0x811c9dc5, 0x811c9dc5];
    _hashMixI32(hp, n);
    for (let i = 0; i < n; i++) {
        const b = segs[i];
        for (let k = 0; k < 4; k++) { _hashMixF64(hp, b[k][0]); _hashMixF64(hp, b[k][1]); }
    }
    return `${n}_${hp[0].toString(16)}_${hp[1].toString(16)}`;
}
function hashStrokeGeomExact(st) {
    const pts = st.pts, n = pts ? pts.length : 0;
    const bm = st.bridgeMask, pr = st.priorMode;
    const hp = [0x811c9dc5, 0x811c9dc5];
    _hashMixI32(hp, n);
    _hashMixI32(hp, st.closed ? 1 : 0);
    for (let i = 0; i < n; i++) {
        _hashMixF64(hp, pts[i][0]);
        _hashMixF64(hp, pts[i][1]);
        _hashMixI32(hp, ((bm && bm[i] ? 1 : 0) << 2) | ((pr ? (pr[i] + 1) : 1) & 3));
    }
    return `${n}_${st.closed ? 1 : 0}_${hp[0].toString(16)}_${hp[1].toString(16)}`;
}
function strokeGeomEquals(cached, st) {
    if (cached.srcClosed !== !!st.closed) return false;
    const a = cached.srcPts, b = st.pts;
    if (a.length !== b.length) return false;
    const am = cached.srcMask, bm = st.bridgeMask, ap = cached.srcPrior, bp = st.priorMode;
    for (let i = 0; i < a.length; i++) {
        if (a[i][0] !== b[i][0] || a[i][1] !== b[i][1]) return false;
        if ((am[i] ? 1 : 0) !== (bm[i] ? 1 : 0)) return false;
        if (ap[i] !== bp[i]) return false;
    }
    return true;
}
function hashCornersAndWindows(fc, sw) {
    const n1 = fc ? fc.length : 0, n2 = sw ? sw.length : 0;
    if (n1 === 0 && n2 === 0) return '0';
    const hp = [0x811c9dc5, 0x811c9dc5];
    _hashMixI32(hp, n1); _hashMixI32(hp, n2);
    for (let i = 0; i < n1; i++) { _hashMixF64(hp, fc[i][0]); _hashMixF64(hp, fc[i][1]); }
    for (let i = 0; i < n2; i++) { _hashMixF64(hp, sw[i][0]); _hashMixF64(hp, sw[i][1]); _hashMixF64(hp, sw[i][2]); }
    return `${n1}_${n2}_${hp[0].toString(16)}_${hp[1].toString(16)}`;
}
function lruSet(map, key, val, maxSize) {
    if (map.has(key)) map.delete(key);
    map.set(key, val);
    if (map.size > maxSize) {
        const firstKey = map.keys().next().value;
        map.delete(firstKey);
    }
}
function computePolylineBBox(pts) {
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (let i = 0; i < pts.length; i++) {
        const x = pts[i][0], y = pts[i][1];
        if (x < minX) minX = x; if (x > maxX) maxX = x;
        if (y < minY) minY = y; if (y > maxY) maxY = y;
    }
    return [minX, minY, maxX, maxY];
}
function expandBBoxPt(box, x, y) {
    if (!box) return;
    if (x < box[0]) box[0] = x; if (y < box[1]) box[1] = y;
    if (x > box[2]) box[2] = x; if (y > box[3]) box[3] = y;
}
function expandBBoxRect(box, minX, minY, maxX, maxY) {
    if (!box) return;
    if (minX < box[0]) box[0] = minX; if (minY < box[1]) box[1] = minY;
    if (maxX > box[2]) box[2] = maxX; if (maxY > box[3]) box[3] = maxY;
}
function filterBreakZonesByBox(breakZones, minX, minY, maxX, maxY) {
    if (!breakZones || breakZones.length === 0 || minX > maxX || minY > maxY) return null;
    let out = null;
    for (let i = 0; i < breakZones.length; i++) {
        const b = breakZones[i], r = b[2];
        if (b[0] + r >= minX && b[0] - r <= maxX && b[1] + r >= minY && b[1] - r <= maxY) {
            if (!out) out = [];
            out.push(b);
        }
    }
    return out;
}
function breakZonesSig(bz) {
    if (!bz || bz.length === 0) return '0';
    const hp = [0x811c9dc5, 0x811c9dc5];
    _hashMixI32(hp, bz.length);
    for (let i = 0; i < bz.length; i++) {
        _hashMixF64(hp, bz[i][0]); _hashMixF64(hp, bz[i][1]); _hashMixF64(hp, bz[i][2]);
    }
    return `${bz.length}_${hp[0].toString(16)}_${hp[1].toString(16)}`;
}

function solveLinear(A_in, b_in) {
    const n = b_in.length;
    const A = new Array(n);
    for (let i = 0; i < n; i++) A[i] = Float64Array.from(A_in[i]);
    const b = Float64Array.from(b_in);
    for (let i = 0; i < n; i++) {
        let piv = i, maxV = Math.abs(A[i][i]);
        for (let r = i + 1; r < n; r++) {
            const av = Math.abs(A[r][i]);
            if (av > maxV) { maxV = av; piv = r; }
        }
        if (maxV < 1e-12) continue;
        if (piv !== i) {
            const tmp = A[i]; A[i] = A[piv]; A[piv] = tmp;
            const tb = b[i]; b[i] = b[piv]; b[piv] = tb;
        }
        const diag = A[i][i], Ai = A[i];
        for (let r = i + 1; r < n; r++) {
            const Ar = A[r], f = Ar[i] / diag;
            if (f === 0) continue;
            for (let c = i; c < n; c++) Ar[c] -= f * Ai[c];
            b[r] -= f * b[i];
        }
    }
    const x = new Float64Array(n);
    for (let i = n - 1; i >= 0; i--) {
        let s = b[i];
        const Ai = A[i];
        for (let c = i + 1; c < n; c++) s -= Ai[c] * x[c];
        x[i] = Math.abs(Ai[i]) > 1e-12 ? s / Ai[i] : 0;
    }
    return x;
}

function quickselectF32(arr, k) {
    let left = 0, right = arr.length - 1;
    while (left < right) {
        const mid = (left + right) >> 1;
        let tmp;
        if (arr[mid] < arr[left]) { tmp = arr[left]; arr[left] = arr[mid]; arr[mid] = tmp; }
        if (arr[right] < arr[left]) { tmp = arr[left]; arr[left] = arr[right]; arr[right] = tmp; }
        if (arr[right] < arr[mid]) { tmp = arr[mid]; arr[mid] = arr[right]; arr[right] = tmp; }
        const pivot = arr[mid];
        let i = left, j = right;
        while (true) {
            i++;
            while (arr[i] < pivot) i++;
            j--;
            while (arr[j] > pivot) j--;
            if (i >= j) break;
            tmp = arr[i]; arr[i] = arr[j]; arr[j] = tmp;
        }
        if (j < k) left = j + 1;
        else right = j;
    }
    return arr[k];
}

function samplePercentile(arr, p, stride = 1) {
    const n = arr.length;
    if (n === 0) return 0;
    const copy = Float32Array.from(arr);
    const pos = clamp((p / 100) * (n - 1), 0, n - 1);
    const k0 = Math.floor(pos), k1 = Math.ceil(pos);
    const v0 = quickselectF32(copy, k0);
    if (k0 === k1) return v0;
    let v1 = copy[k1];
    for (let i = k0 + 1; i < n; i++) if (copy[i] < v1) v1 = copy[i];
    return v0 + (pos - k0) * (v1 - v0);
}

function medianArray(vals) {
    if (!vals || vals.length === 0) return 0;
    const a = Float64Array.from(vals);
    a.sort();
    const mid = a.length >> 1;
    return (a.length & 1) ? a[mid] : 0.5 * (a[mid - 1] + a[mid]);
}

function medianAndMad(arr, stride = 1) {
    const n = arr.length;
    if (n === 0) return { med: 0, mad: 0 };
    const copy = Float32Array.from(arr);
    const mid = n >> 1;
    let med = quickselectF32(copy, mid);
    if ((n & 1) === 0) {
        let maxLow = -1e38;
        for (let i = 0; i < mid; i++) if (copy[i] > maxLow) maxLow = copy[i];
        med = 0.5 * (maxLow + med);
    }
    for (let i = 0; i < n; i++) copy[i] = Math.abs(arr[i] - med);
    let mad = quickselectF32(copy, mid);
    if ((n & 1) === 0) {
        let maxLow = -1e38;
        for (let i = 0; i < mid; i++) if (copy[i] > maxLow) maxLow = copy[i];
        mad = 0.5 * (maxLow + mad);
    }
    return { med, mad: mad * 1.4826 };
}

function boxBlur2D(src, W, H, sigma) {
    if (sigma <= 0.35) return Float32Array.from(src);
    const wIdeal = Math.sqrt((12.0 * sigma * sigma) / 3.0 + 1.0);
    let wl = Math.floor(wIdeal);
    if ((wl & 1) === 0) wl--;
    wl = Math.max(3, wl);
    const wu = wl + 2;
    const mIdeal = (12.0 * sigma * sigma - 3.0 * wl * wl - 12.0 * wl - 9.0) / (-4.0 * wl - 4.0);
    const mPass = clamp(Math.round(mIdeal), 0, 3);
    const radii = [0, 1, 2].map(p => ((p < mPass ? wl : wu) - 1) >> 1);

    const reflIdx = (idx, lim) => {
        if (lim <= 1) return 0;
        while (idx < 0 || idx >= lim) {
            if (idx < 0) idx = -idx;
            if (idx >= lim) idx = 2 * lim - 2 - idx;
        }
        return idx;
    };

    let cur = Float32Array.from(src), tmp = new Float32Array(W * H);
    for (let pass = 0; pass < 3; pass++) {
        const r = radii[pass], invD = 1.0 / (2 * r + 1);
        for (let y = 0; y < H; y++) {
            const ro = y * W;
            let acc = 0;
            for (let k = -r; k <= r; k++) acc += cur[ro + reflIdx(k, W)];
            tmp[ro] = acc * invD;
            for (let x = 1; x < W; x++) {
                acc += cur[ro + reflIdx(x + r, W)] - cur[ro + reflIdx(x - r - 1, W)];
                tmp[ro + x] = acc * invD;
            }
        }
        for (let x = 0; x < W; x++) {
            let acc = 0;
            for (let k = -r; k <= r; k++) acc += tmp[reflIdx(k, H) * W + x];
            cur[x] = acc * invD;
            for (let y = 1; y < H; y++) {
                acc += tmp[reflIdx(y + r, H) * W + x] - tmp[reflIdx(y - r - 1, H) * W + x];
                cur[y * W + x] = acc * invD;
            }
        }
    }
    return cur;
}

function gaussianBlur2D(src, W, H, sigma) {
    if (sigma <= 0.30) return Float32Array.from(src);
    if (sigma >= 16.0) return boxBlur2D(src, W, H, sigma);
    const rad = Math.max(1, Math.ceil(3.0 * sigma));
    const kLen = 2 * rad + 1;
    const kern = new Float32Array(kLen);
    let sum = 0;
    const inv2s2 = 0.5 / (sigma * sigma);
    for (let k = -rad; k <= rad; k++) { const v = Math.exp(-k * k * inv2s2); kern[k + rad] = v; sum += v; }
    for (let i = 0; i < kLen; i++) kern[i] /= sum;
    const tmp = new Float32Array(W * H), out = new Float32Array(W * H);
    for (let y = 0; y < H; y++) {
        const ro = y * W;
        for (let x = 0; x < W; x++) {
            let acc = 0;
            for (let k = -rad; k <= rad; k++) {
                let xx = x + k;
                if (xx < 0) xx = -xx; else if (xx >= W) xx = 2 * W - 2 - xx;
                acc += src[ro + clamp(xx, 0, W - 1)] * kern[k + rad];
            }
            tmp[ro + x] = acc;
        }
    }
    for (let y = 0; y < H; y++) {
        const ro = y * W;
        for (let x = 0; x < W; x++) {
            let acc = 0;
            for (let k = -rad; k <= rad; k++) {
                let yy = y + k;
                if (yy < 0) yy = -yy; else if (yy >= H) yy = 2 * H - 2 - yy;
                acc += tmp[clamp(yy, 0, H - 1) * W + x] * kern[k + rad];
            }
            out[ro + x] = acc;
        }
    }
    return out;
}

function gaussian1D(arr, sigma) {
    const n = arr.length;
    if (n < 3 || sigma <= 0.1) return Float64Array.from(arr);
    const rad = Math.max(1, Math.ceil(3.0 * sigma));
    const kern = new Float64Array(2 * rad + 1);
    let sum = 0;
    for (let k = -rad; k <= rad; k++) { const v = Math.exp(-0.5 * (k / sigma) * (k / sigma)); kern[k + rad] = v; sum += v; }
    for (let i = 0; i < kern.length; i++) kern[i] /= sum;
    const out = new Float64Array(n);
    for (let i = 0; i < n; i++) {
        let acc = 0;
        for (let k = -rad; k <= rad; k++) acc += arr[clamp(i + k, 0, n - 1)] * kern[k + rad];
        out[i] = acc;
    }
    return out;
}

function medianFilter1D(arr, win) {
    const n = arr.length;
    if (n < 2 || win <= 1) return Float64Array.from(arr);
    const w = (win % 2 === 0) ? win + 1 : win, r = w >> 1;
    const out = new Float64Array(n), buf = new Float64Array(w);
    for (let i = 0; i < n; i++) {
        for (let k = -r; k <= r; k++) buf[k + r] = arr[clamp(i + k, 0, n - 1)];
        buf.sort();
        out[i] = buf[r];
    }
    return out;
}

const _savgolCache = new Map();
function _getSavgolCoeffs(win, polyOrder) {
    const key = `${win}_${polyOrder}`;
    if (_savgolCache.has(key)) return _savgolCache.get(key);
    const half = win >> 1, deg = Math.min(polyOrder, win - 1), p = deg + 1;
    const ATA = Array.from({ length: p }, () => new Float64Array(p));
    for (let t = -half; t <= half; t++) {
        const pow = new Float64Array(p); pow[0] = 1;
        for (let d = 1; d < p; d++) pow[d] = pow[d - 1] * t;
        for (let r = 0; r < p; r++) for (let c = 0; c < p; c++) ATA[r][c] += pow[r] * pow[c];
    }
    const rhs = new Float64Array(p); rhs[0] = 1.0;
    const invRow0 = solveLinear(ATA, rhs);
    const coeffs = new Float64Array(win);
    for (let t = -half; t <= half; t++) {
        let s = 0, tp = 1;
        for (let d = 0; d < p; d++) { s += invRow0[d] * tp; tp *= t; }
        coeffs[t + half] = s;
    }
    _savgolCache.set(key, coeffs);
    return coeffs;
}

function _getSavgolBank(win, polyOrder) {
    const key = `bank_${win}_${polyOrder}`;
    if (_savgolCache.has(key)) return _savgolCache.get(key);
    const half = win >> 1, deg = Math.min(polyOrder, win - 1), p = deg + 1;
    const ATA = Array.from({ length: p }, () => new Float64Array(p));
    const V = new Array(win);
    for (let t = 0; t < win; t++) {
        const row = new Float64Array(p); row[0] = 1.0;
        for (let d = 1; d < p; d++) row[d] = row[d - 1] * (t - half);
        V[t] = row;
        for (let r = 0; r < p; r++) for (let c = 0; c < p; c++) ATA[r][c] += row[r] * row[c];
    }
    const rows = new Array(win);
    for (let e = 0; e < win; e++) {
        const u = solveLinear(ATA, V[e]);
        const w = new Float64Array(win);
        for (let t = 0; t < win; t++) {
            let s = 0;
            for (let d = 0; d < p; d++) s += u[d] * V[t][d];
            w[t] = s;
        }
        rows[e] = w;
    }
    const bank = { center: rows[half], rows, half };
    _savgolCache.set(key, bank);
    return bank;
}

function savgolFilter1D(arr, win, polyOrder = 2) {
    const n = arr.length;
    let w = Math.min(win, n % 2 === 1 ? n : n - 1);
    if (w < 5 || w <= polyOrder) return Float64Array.from(arr);
    if (w % 2 === 0) w--;
    const { center, rows, half } = _getSavgolBank(w, polyOrder);
    const out = new Float64Array(n);
    for (let i = 0; i < half; i++) {
        const wi = rows[i]; let acc = 0;
        for (let t = 0; t < w; t++) acc += arr[t] * wi[t];
        out[i] = acc;
    }
    for (let i = half; i < n - half; i++) {
        let acc = 0; const base = i - half;
        for (let t = 0; t < w; t++) acc += arr[base + t] * center[t];
        out[i] = acc;
    }
    const rBase = n - w;
    for (let k = 0; k < half; k++) {
        const e = w - half + k, wi = rows[e]; let acc = 0;
        for (let t = 0; t < w; t++) acc += arr[rBase + t] * wi[t];
        out[rBase + e] = acc;
    }
    return out;
}

function morphKernelOffsets(radius) {
    const offs = [], r2 = (radius + 0.35) * (radius + 0.35);
    for (let dy = -radius; dy <= radius; dy++)
        for (let dx = -radius; dx <= radius; dx++)
            if (dx * dx + dy * dy <= r2) offs.push([dx, dy]);
    return offs;
}

function dilateBinary(mask, W, H, radius = 1) {
    const out = new Uint8Array(W * H);
    if (radius === 1) {
        for (let y = 0; y < H; y++) {
            const y0 = y > 0 ? y - 1 : 0, y1 = y < H - 1 ? y + 1 : H - 1, ro = y * W;
            for (let x = 0; x < W; x++) {
                if (!mask[ro + x]) continue;
                const x0 = x > 0 ? x - 1 : 0, x1 = x < W - 1 ? x + 1 : W - 1;
                for (let yy = y0; yy <= y1; yy++) {
                    const r2 = yy * W;
                    for (let xx = x0; xx <= x1; xx++) out[r2 + xx] = 1;
                }
            }
        }
        return out;
    }
    const offs = morphKernelOffsets(radius);
    for (let y = 0; y < H; y++) {
        const ro = y * W;
        for (let x = 0; x < W; x++) {
            if (!mask[ro + x]) continue;
            for (let k = 0; k < offs.length; k++) {
                const xx = x + offs[k][0], yy = y + offs[k][1];
                if (xx >= 0 && xx < W && yy >= 0 && yy < H) out[yy * W + xx] = 1;
            }
        }
    }
    return out;
}

function erodeBinary(mask, W, H, radius = 1) {
    const out = new Uint8Array(W * H);
    const offs = radius === 1
        ? [[-1,-1],[0,-1],[1,-1],[-1,0],[0,0],[1,0],[-1,1],[0,1],[1,1]]
        : morphKernelOffsets(radius);
    for (let y = 0; y < H; y++) {
        const ro = y * W;
        for (let x = 0; x < W; x++) {
            if (!mask[ro + x]) continue;
            let ok = 1;
            for (let k = 0; k < offs.length; k++) {
                const xx = x + offs[k][0], yy = y + offs[k][1];
                if (xx < 0 || xx >= W || yy < 0 || yy >= H || !mask[yy * W + xx]) { ok = 0; break; }
            }
            out[ro + x] = ok;
        }
    }
    return out;
}

const ELLIPSE5_OFFS = [
    [0,-2],
    [-2,-1],[-1,-1],[0,-1],[1,-1],[2,-1],
    [-2,0],[-1,0],[0,0],[1,0],[2,0],
    [-2,1],[-1,1],[0,1],[1,1],[2,1],
    [0,2]
];
function dilateEllipse5(mask, W, H) {
    const out = new Uint8Array(W * H);
    for (let y = 0; y < H; y++) {
        const ro = y * W;
        for (let x = 0; x < W; x++) {
            if (!mask[ro + x]) continue;
            for (let k = 0; k < 17; k++) {
                const xx = x + ELLIPSE5_OFFS[k][0], yy = y + ELLIPSE5_OFFS[k][1];
                if (xx >= 0 && xx < W && yy >= 0 && yy < H) out[yy * W + xx] = 1;
            }
        }
    }
    return out;
}
function erodeEllipse5(mask, W, H) {
    const out = new Uint8Array(W * H);
    for (let y = 0; y < H; y++) {
        const ro = y * W;
        for (let x = 0; x < W; x++) {
            if (!mask[ro + x]) continue;
            let ok = 1;
            for (let k = 0; k < 17; k++) {
                const xx = x + ELLIPSE5_OFFS[k][0], yy = y + ELLIPSE5_OFFS[k][1];
                if (xx < 0 || xx >= W || yy < 0 || yy >= H || !mask[yy * W + xx]) { ok = 0; break; }
            }
            out[ro + x] = ok;
        }
    }
    return out;
}
function morphOpenEllipse5(mask, W, H) { return dilateEllipse5(erodeEllipse5(mask, W, H), W, H); }
function morphCloseEllipse5(mask, W, H) { return erodeEllipse5(dilateEllipse5(mask, W, H), W, H); }

function morphOpenBinary(mask, W, H, r = 1) { return dilateBinary(erodeBinary(mask, W, H, r), W, H, r); }
function morphCloseBinary(mask, W, H, r = 1) { return erodeBinary(dilateBinary(mask, W, H, r), W, H, r); }

function connectedComponentsWithStats(mask, W, H, connectivity = 8) {
    const N = W * H, labels = new Int32Array(N), q = new Int32Array(N);
    const areas = [0], lefts = [0], tops = [0], widths = [0], heights = [0];
    let cur = 0;
    const is8 = connectivity === 8;
    for (let i = 0; i < N; i++) {
        if (!mask[i] || labels[i] !== 0) continue;
        cur++;
        let head = 0, tail = 0;
        q[tail++] = i; labels[i] = cur;
        let minX = W, maxX = 0, minY = H, maxY = 0;
        while (head < tail) {
            const idx = q[head++], y = (idx / W) | 0, x = idx - y * W;
            if (x < minX) minX = x; if (x > maxX) maxX = x;
            if (y < minY) minY = y; if (y > maxY) maxY = y;
            if (is8) {
                const y0 = y > 0 ? y - 1 : 0, y1 = y < H - 1 ? y + 1 : H - 1;
                const x0 = x > 0 ? x - 1 : 0, x1 = x < W - 1 ? x + 1 : W - 1;
                for (let yy = y0; yy <= y1; yy++) {
                    const ro = yy * W;
                    for (let xx = x0; xx <= x1; xx++) {
                        const ni = ro + xx;
                        if (mask[ni] && labels[ni] === 0) { labels[ni] = cur; q[tail++] = ni; }
                    }
                }
            } else {
                if (x > 0 && mask[idx - 1] && labels[idx - 1] === 0) { labels[idx - 1] = cur; q[tail++] = idx - 1; }
                if (x + 1 < W && mask[idx + 1] && labels[idx + 1] === 0) { labels[idx + 1] = cur; q[tail++] = idx + 1; }
                if (y > 0 && mask[idx - W] && labels[idx - W] === 0) { labels[idx - W] = cur; q[tail++] = idx - W; }
                if (y + 1 < H && mask[idx + W] && labels[idx + W] === 0) { labels[idx + W] = cur; q[tail++] = idx + W; }
            }
        }
        areas.push(tail); lefts.push(minX); tops.push(minY);
        widths.push(maxX - minX + 1); heights.push(maxY - minY + 1);
    }
    return { numLabels: cur + 1, labels, areas, lefts, tops, widths, heights };
}

function distanceTransformL2(mask, W, H) {
    const N = W * H, INF = 1e12, d2 = new Float32Array(N);
    const maxDim = Math.max(W, H);
    const f = new Float64Array(maxDim), v = new Int32Array(maxDim), z = new Float64Array(maxDim + 1);
    function edt1D(n, outArr, outOff, outStride) {
        let k = 0; v[0] = 0; z[0] = -INF; z[1] = INF;
        for (let q = 1; q < n; q++) {
            const fq = f[q];
            if (fq >= INF) continue;
            let s;
            while (true) {
                const vk = v[k];
                s = ((fq + q * q) - (f[vk] + vk * vk)) / (2 * q - 2 * vk);
                if (s > z[k]) break;
                k--;
                if (k < 0) { k = 0; break; }
            }
            if (k === 0 && f[v[0]] >= INF) { v[0] = q; z[0] = -INF; z[1] = INF; }
            else { k++; v[k] = q; z[k] = s; z[k + 1] = INF; }
        }
        k = 0;
        for (let q = 0; q < n; q++) {
            while (z[k + 1] < q) k++;
            const vk = v[k], dq = q - vk;
            outArr[outOff + q * outStride] = dq * dq + f[vk];
        }
    }
    for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) f[y] = mask[y * W + x] ? INF : 0.0; edt1D(H, d2, x, W); }
    for (let y = 0; y < H; y++) { const ro = y * W; for (let x = 0; x < W; x++) f[x] = d2[ro + x]; edt1D(W, d2, ro, 1); }
    const edt = new Float32Array(N);
    for (let i = 0; i < N; i++) edt[i] = d2[i] < INF * 0.5 ? Math.sqrt(d2[i]) : 0.0;
    return edt;
}

function skeletonizeZhangSuen(mask, W, H) {
    const PW = W + 2, PH = H + 2;
    const img = new Uint8Array(PW * PH);
    let active = [];
    for (let y = 0; y < H; y++) {
        const sRo = y * W, dRo = (y + 1) * PW + 1;
        for (let x = 0; x < W; x++) {
            if (mask[sRo + x]) { const idx = dRo + x; img[idx] = 1; active.push(idx); }
        }
    }
    const toRemove = [];
    for (let iter = 0; iter < 400; iter++) {
        let changed = false;
        toRemove.length = 0;
        for (let a = 0; a < active.length; a++) {
            const idx = active[a]; if (!img[idx]) continue;
            const p2 = img[idx - PW], p3 = img[idx - PW + 1], p4 = img[idx + 1], p5 = img[idx + PW + 1];
            const p6 = img[idx + PW], p7 = img[idx + PW - 1], p8 = img[idx - 1], p9 = img[idx - PW - 1];
            const B = p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9;
            if (B < 2 || B > 6 || (p2 & p4 & p6) !== 0 || (p4 & p6 & p8) !== 0) continue;
            const A = ((!p2 && p3) ? 1 : 0) + ((!p3 && p4) ? 1 : 0) + ((!p4 && p5) ? 1 : 0) + ((!p5 && p6) ? 1 : 0) +
                      ((!p6 && p7) ? 1 : 0) + ((!p7 && p8) ? 1 : 0) + ((!p8 && p9) ? 1 : 0) + ((!p9 && p2) ? 1 : 0);
            if (A === 1) toRemove.push(idx);
        }
        if (toRemove.length > 0) { changed = true; for (let k = 0; k < toRemove.length; k++) img[toRemove[k]] = 0; }
        toRemove.length = 0;
        const nextActive = [];
        for (let a = 0; a < active.length; a++) {
            const idx = active[a]; if (!img[idx]) continue;
            const p2 = img[idx - PW], p3 = img[idx - PW + 1], p4 = img[idx + 1], p5 = img[idx + PW + 1];
            const p6 = img[idx + PW], p7 = img[idx + PW - 1], p8 = img[idx - 1], p9 = img[idx - PW - 1];
            const B = p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9;
            if (B < 2 || B > 6 || (p2 & p4 & p8) !== 0 || (p2 & p6 & p8) !== 0) { nextActive.push(idx); continue; }
            const A = ((!p2 && p3) ? 1 : 0) + ((!p3 && p4) ? 1 : 0) + ((!p4 && p5) ? 1 : 0) + ((!p5 && p6) ? 1 : 0) +
                      ((!p6 && p7) ? 1 : 0) + ((!p7 && p8) ? 1 : 0) + ((!p8 && p9) ? 1 : 0) + ((!p9 && p2) ? 1 : 0);
            if (A === 1) toRemove.push(idx); else nextActive.push(idx);
        }
        if (toRemove.length > 0) { changed = true; for (let k = 0; k < toRemove.length; k++) img[toRemove[k]] = 0; }
        active = nextActive;
        if (!changed) break;
    }
    const out = new Uint8Array(W * H);
    for (let y = 0; y < H; y++) {
        const sRo = (y + 1) * PW + 1, dRo = y * W;
        for (let x = 0; x < W; x++) out[dRo + x] = img[sRo + x];
    }
    return out;
}

function bilinearSample(arr, W, H, x, y) {
    if (x < 0 || y < 0 || x > W - 1 || y > H - 1) return 0.0;
    const x0 = Math.floor(x), y0 = Math.floor(y);
    const x1 = x0 + 1 < W ? x0 + 1 : x0, y1 = y0 + 1 < H ? y0 + 1 : y0;
    const fx = x - x0, fy = y - y0;
    const i00 = y0 * W + x0, i10 = y0 * W + x1, i01 = y1 * W + x0, i11 = y1 * W + x1;
    return (1 - fy) * ((1 - fx) * arr[i00] + fx * arr[i10]) + fy * ((1 - fx) * arr[i01] + fx * arr[i11]);
}

function bilinearSampleClamped(arr, W, H, x, y) {
    const xc = clamp(x, 0, W - 1.0001), yc = clamp(y, 0, H - 1.0001);
    const x0 = Math.floor(xc), y0 = Math.floor(yc);
    const fx = xc - x0, fy = yc - y0, i00 = y0 * W + x0;
    return (1 - fy) * ((1 - fx) * arr[i00] + fx * arr[i00 + 1]) + fy * ((1 - fx) * arr[i00 + W] + fx * arr[i00 + W + 1]);
}

function resizeBilinearF32(src, W, H, W2, H2) {
    if (W === W2 && H === H2) return Float32Array.from(src);
    const out = new Float32Array(W2 * H2), sx = W / W2, sy = H / H2;
    for (let y2 = 0; y2 < H2; y2++) {
        const y = clamp((y2 + 0.5) * sy - 0.5, 0, H - 1.0001);
        const y0 = Math.floor(y), y1 = Math.min(H - 1, y0 + 1), fy = y - y0;
        const ro = y2 * W2, r0 = y0 * W, r1 = y1 * W;
        for (let x2 = 0; x2 < W2; x2++) {
            const x = clamp((x2 + 0.5) * sx - 0.5, 0, W - 1.0001);
            const x0 = Math.floor(x), x1 = Math.min(W - 1, x0 + 1), fx = x - x0;
            out[ro + x2] = (1 - fy) * ((1 - fx) * src[r0 + x0] + fx * src[r0 + x1]) + fy * ((1 - fx) * src[r1 + x0] + fx * src[r1 + x1]);
        }
    }
    return out;
}

function resizeAreaRGB(rgba, W, H, W2, H2) {
    const N2 = W2 * H2;
    const R = new Float32Array(N2), G = new Float32Array(N2), B = new Float32Array(N2), gray = new Float32Array(N2);
    if (W === W2 && H === H2) {
        for (let i = 0, p = 0; i < N2; i++, p += 4) {
            const r = rgba[p] / 255, g = rgba[p + 1] / 255, b = rgba[p + 2] / 255;
            R[i] = r; G[i] = g; B[i] = b; gray[i] = 0.299 * r + 0.587 * g + 0.114 * b;
        }
        return { R, G, B, gray };
    }
    const sx = W / W2, sy = H / H2;
    const invSx = 1.0 / sx, invSy = 1.0 / sy;
    const tmpR = new Float32Array(H * W2), tmpG = new Float32Array(H * W2), tmpB = new Float32Array(H * W2);

    const xStart = new Int32Array(W2), xEnd = new Int32Array(W2);
    const xFirstW = new Float32Array(W2), xLastW = new Float32Array(W2);
    for (let x2 = 0; x2 < W2; x2++) {
        const fx0 = x2 * sx, fx1 = (x2 + 1) * sx;
        const i0 = Math.floor(fx0), i1 = Math.min(W - 1, Math.ceil(fx1) - 1);
        xStart[x2] = i0; xEnd[x2] = i1;
        if (i0 === i1) { xFirstW[x2] = (fx1 - fx0) * invSx; xLastW[x2] = 0; }
        else { xFirstW[x2] = (i0 + 1 - fx0) * invSx; xLastW[x2] = (fx1 - i1) * invSx; }
    }
    for (let y = 0; y < H; y++) {
        const sRo = y * W, dRo = y * W2;
        for (let x2 = 0; x2 < W2; x2++) {
            const i0 = xStart[x2], i1 = xEnd[x2];
            let p = (sRo + i0) * 4;
            const w0 = xFirstW[x2];
            let sr = rgba[p] * w0, sg = rgba[p + 1] * w0, sb = rgba[p + 2] * w0;
            for (let xx = i0 + 1; xx < i1; xx++) {
                p = (sRo + xx) * 4;
                sr += rgba[p] * invSx; sg += rgba[p + 1] * invSx; sb += rgba[p + 2] * invSx;
            }
            if (i1 > i0) {
                const w1 = xLastW[x2]; p = (sRo + i1) * 4;
                sr += rgba[p] * w1; sg += rgba[p + 1] * w1; sb += rgba[p + 2] * w1;
            }
            tmpR[dRo + x2] = sr; tmpG[dRo + x2] = sg; tmpB[dRo + x2] = sb;
        }
    }
    const inv255 = 1.0 / 255.0;
    for (let y2 = 0; y2 < H2; y2++) {
        const fy0 = y2 * sy, fy1 = (y2 + 1) * sy;
        const j0 = Math.floor(fy0), j1 = Math.min(H - 1, Math.ceil(fy1) - 1);
        const wy0 = (j0 === j1) ? (fy1 - fy0) * invSy : (j0 + 1 - fy0) * invSy;
        const wy1 = (j0 === j1) ? 0 : (fy1 - j1) * invSy;
        const dRo = y2 * W2, r0 = j0 * W2, r1 = j1 * W2;
        for (let x2 = 0; x2 < W2; x2++) {
            let sr = tmpR[r0 + x2] * wy0, sg = tmpG[r0 + x2] * wy0, sb = tmpB[r0 + x2] * wy0;
            for (let yy = j0 + 1; yy < j1; yy++) {
                const off = yy * W2 + x2;
                sr += tmpR[off] * invSy; sg += tmpG[off] * invSy; sb += tmpB[off] * invSy;
            }
            if (j1 > j0) {
                sr += tmpR[r1 + x2] * wy1; sg += tmpG[r1 + x2] * wy1; sb += tmpB[r1 + x2] * wy1;
            }
            const r = clamp(sr * inv255, 0, 1), g = clamp(sg * inv255, 0, 1), b = clamp(sb * inv255, 0, 1);
            R[dRo + x2] = r; G[dRo + x2] = g; B[dRo + x2] = b;
            gray[dRo + x2] = 0.299 * r + 0.587 * g + 0.114 * b;
        }
    }
    return { R, G, B, gray };
}

class SpatialHash2D {
    constructor(cellSize) {
        this.cs = Math.max(1.0, cellSize);
        this.invCs = 1.0 / this.cs;
        this.buckets = new Map();
        this.pts = [];
    }
    add(x, y, idx) {
        const cx = Math.floor(x * this.invCs), cy = Math.floor(y * this.invCs);
        const key = (cx + 32768) * 65536 + (cy + 32768);
        let b = this.buckets.get(key);
        if (!b) { b = []; this.buckets.set(key, b); }
        b.push(idx);
        this.pts[idx] = [x, y];
    }
    queryRadius(x, y, r) {
        const r2 = r * r;
        const c0x = Math.floor((x - r) * this.invCs), c1x = Math.floor((x + r) * this.invCs);
        const c0y = Math.floor((y - r) * this.invCs), c1y = Math.floor((y + r) * this.invCs);
        const out = [];
        for (let cy = c0y; cy <= c1y; cy++) {
            for (let cx = c0x; cx <= c1x; cx++) {
                const b = this.buckets.get((cx + 32768) * 65536 + (cy + 32768));
                if (!b) continue;
                for (let k = 0; k < b.length; k++) {
                    const idx = b[k], p = this.pts[idx];
                    const dx = p[0] - x, dy = p[1] - y;
                    if (dx * dx + dy * dy <= r2) out.push(idx);
                }
            }
        }
        return out;
    }
    queryPairs(r) {
        const r2 = r * r, pairs = [], n = this.pts.length;
        for (let i = 0; i < n; i++) {
            const p = this.pts[i]; if (!p) continue;
            const x = p[0], y = p[1];
            const c0x = Math.floor((x - r) * this.invCs), c1x = Math.floor((x + r) * this.invCs);
            const c0y = Math.floor((y - r) * this.invCs), c1y = Math.floor((y + r) * this.invCs);
            for (let cy = c0y; cy <= c1y; cy++) {
                for (let cx = c0x; cx <= c1x; cx++) {
                    const b = this.buckets.get((cx + 32768) * 65536 + (cy + 32768));
                    if (!b) continue;
                    for (let k = 0; k < b.length; k++) {
                        const j = b[k]; if (j <= i) continue;
                        const q = this.pts[j], dx = q[0] - x, dy = q[1] - y;
                        if (dx * dx + dy * dy <= r2) pairs.push([i, j]);
                    }
                }
            }
        }
        return pairs;
    }
}

class MinHeap {
    constructor() { this.a = []; }
    get size() { return this.a.length; }
    push(item) {
        const a = this.a; a.push(item);
        let i = a.length - 1;
        while (i > 0) {
            const p = (i - 1) >> 1;
            if (a[p][0] <= a[i][0]) break;
            const tmp = a[p]; a[p] = a[i]; a[i] = tmp; i = p;
        }
    }
    pop() {
        const a = this.a, top = a[0], last = a.pop();
        if (a.length > 0) {
            a[0] = last;
            let i = 0, n = a.length;
            while (true) {
                let s = i, l = (i << 1) + 1, r = l + 1;
                if (l < n && a[l][0] < a[s][0]) s = l;
                if (r < n && a[r][0] < a[s][0]) s = r;
                if (s === i) break;
                const tmp = a[i]; a[i] = a[s]; a[s] = tmp; i = s;
            }
        }
        return top;
    }
}

function polylineLength(pts) {
    let s = 0;
    for (let i = 1; i < pts.length; i++) s += hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]);
    return s;
}

function resamplePolyline(pts, step = 0.5) {
    if (pts.length < 2) return pts.map(p => [p[0], p[1]]);
    const n = pts.length, cum = new Float64Array(n);
    for (let i = 1; i < n; i++) cum[i] = cum[i - 1] + hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]);
    const total = cum[n - 1];
    if (total < 1e-6) return [[pts[0][0], pts[0][1]]];
    const m = Math.max(2, Math.round(total / step) + 1), out = new Array(m);
    let j = 0;
    for (let k = 0; k < m; k++) {
        const s = (k / (m - 1)) * total;
        while (j < n - 2 && cum[j + 1] < s) j++;
        const f = (s - cum[j]) / Math.max(cum[j + 1] - cum[j], 1e-9);
        out[k] = [pts[j][0] + f * (pts[j + 1][0] - pts[j][0]), pts[j][1] + f * (pts[j + 1][1] - pts[j][1])];
    }
    return out;
}

function resamplePolylineWithAux(pts, mask, priorArr, step = 0.5) {
    if (pts.length < 2) {
        return {
            pts: pts.map(p => [p[0], p[1]]),
            mask: Uint8Array.from(mask),
            prior: Int8Array.from(priorArr || new Int8Array(pts.length))
        };
    }
    const n = pts.length, cum = new Float64Array(n);
    for (let i = 1; i < n; i++) cum[i] = cum[i - 1] + hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]);
    const total = cum[n - 1];
    if (total < 1e-6) {
        return { pts: [[pts[0][0], pts[0][1]]], mask: Uint8Array.from([mask[0] ? 1 : 0]), prior: Int8Array.from([priorArr ? priorArr[0] : 0]) };
    }
    const m = Math.max(2, Math.round(total / step) + 1);
    const outP = new Array(m), outM = new Uint8Array(m), outPr = new Int8Array(m);
    let j = 0;
    for (let k = 0; k < m; k++) {
        const s = (k / (m - 1)) * total;
        while (j < n - 2 && cum[j + 1] < s) j++;
        const f = (s - cum[j]) / Math.max(cum[j + 1] - cum[j], 1e-9);
        outP[k] = [pts[j][0] + f * (pts[j + 1][0] - pts[j][0]), pts[j][1] + f * (pts[j + 1][1] - pts[j][1])];
        outM[k] = ((mask[j] + f * (mask[j + 1] - mask[j])) >= 0.4) ? 1 : 0;
        if (priorArr) {
            const pv = priorArr[j] + f * (priorArr[j + 1] - priorArr[j]);
            outPr[k] = pv > 0.35 ? 1 : (pv < -0.35 ? -1 : 0);
        }
    }
    return { pts: outP, mask: outM, prior: outPr };
}

function hermiteBridge(p0, t0, p1, t1, step = 0.5, handleFrac = 1.0 / 3.0) {
    const dist = hypot(p1[0] - p0[0], p1[1] - p0[1]);
    if (dist < 1e-4) return [[p0[0], p0[1]], [p1[0], p1[1]]];
    const h = dist * handleFrac;
    const c1x = p0[0] + h * t0[0], c1y = p0[1] + h * t0[1];
    const c2x = p1[0] - h * t1[0], c2y = p1[1] - h * t1[1];
    const n = Math.max(3, Math.round(dist / step) + 1), out = new Array(n);
    for (let k = 0; k < n; k++) {
        const t = k / (n - 1), om = 1 - t;
        const b0 = om * om * om, b1 = 3 * om * om * t, b2 = 3 * om * t * t, b3 = t * t * t;
        out[k] = [b0 * p0[0] + b1 * c1x + b2 * c2x + b3 * p1[0], b0 * p0[1] + b1 * c1y + b2 * c2y + b3 * p1[1]];
    }
    return out;
}

function smoothTangentsNormals(pts, closed, winPx = 5.0, ds = 0.5) {
    const n = pts.length, T = new Array(n), N = new Array(n);
    if (n < 3) {
        const dx = n > 1 ? pts[n - 1][0] - pts[0][0] : 1, dy = n > 1 ? pts[n - 1][1] - pts[0][1] : 0;
        const dn = Math.max(hypot(dx, dy), 1e-6);
        for (let i = 0; i < n; i++) { T[i] = [dx / dn, dy / dn]; N[i] = [-dy / dn, dx / dn]; }
        return { T, N };
    }
    let win = Math.round(winPx / ds);
    if (win % 2 === 0) win++;
    win = Math.min(win, n % 2 === 1 ? n : n - 1);
    let xs = new Float64Array(n), ys = new Float64Array(n);
    for (let i = 0; i < n; i++) { xs[i] = pts[i][0]; ys[i] = pts[i][1]; }
    if (win >= 5) {
        if (closed && n > win + 2) {
            const pad = win >> 1;
            const xp = new Float64Array(n + 2 * pad), yp = new Float64Array(n + 2 * pad);
            for (let k = 0; k < pad; k++) { const si = (n - 1 - pad + k + n) % (n - 1); xp[k] = xs[si]; yp[k] = ys[si]; }
            for (let i = 0; i < n; i++) { xp[pad + i] = xs[i]; yp[pad + i] = ys[i]; }
            for (let k = 0; k < pad; k++) { const si = (1 + k) % (n - 1); xp[pad + n + k] = xs[si]; yp[pad + n + k] = ys[si]; }
            xs = savgolFilter1D(xp, win, 2).subarray(pad, pad + n);
            ys = savgolFilter1D(yp, win, 2).subarray(pad, pad + n);
        } else {
            xs = savgolFilter1D(xs, win, 2);
            ys = savgolFilter1D(ys, win, 2);
        }
    }
    for (let i = 0; i < n; i++) {
        const i0 = i > 0 ? i - 1 : 0, i1 = i + 1 < n ? i + 1 : n - 1;
        const dx = xs[i1] - xs[i0], dy = ys[i1] - ys[i0], dn = Math.max(hypot(dx, dy), 1e-6);
        T[i] = [dx / dn, dy / dn]; N[i] = [-dy / dn, dx / dn];
    }
    return { T, N };
}

// ============================================================================

// Exact Catmull-Rom Bicubic upscaling (matches cv2.resize INTER_CUBIC)
function resizeBicubicF32(src, W, H, W2, H2) {
    if (W === W2 && H === H2) return Float32Array.from(src);
    const out = new Float32Array(W2 * H2);
    const sx = W / W2, sy = H / H2;
    const cubicW = (t) => {
        const a = -0.75;
        const at = Math.abs(t);
        if (at <= 1.0) return ((a + 2) * at - (a + 3)) * at * at + 1;
        if (at < 2.0) return (((a * at - 5 * a) * at + 8 * a) * at) - 4 * a;
        return 0.0;
    };
    const wx = new Float32Array(4), wy = new Float32Array(4);
    const xi = new Int32Array(4), yi = new Int32Array(4);
    for (let y2 = 0; y2 < H2; y2++) {
        const y = (y2 + 0.5) * sy - 0.5;
        const y0 = Math.floor(y), fy = y - y0;
        for (let m = 0; m < 4; m++) {
            yi[m] = clamp(y0 + m - 1, 0, H - 1);
            wy[m] = cubicW(fy - (m - 1));
        }
        const ro = y2 * W2;
        for (let x2 = 0; x2 < W2; x2++) {
            const x = (x2 + 0.5) * sx - 0.5;
            const x0 = Math.floor(x), fx = x - x0;
            for (let k = 0; k < 4; k++) {
                xi[k] = clamp(x0 + k - 1, 0, W - 1);
                wx[k] = cubicW(fx - (k - 1));
            }
            let sum = 0;
            for (let m = 0; m < 4; m++) {
                const rOff = yi[m] * W;
                const rowV = wx[0] * src[rOff + xi[0]] + wx[1] * src[rOff + xi[1]] +
                             wx[2] * src[rOff + xi[2]] + wx[3] * src[rOff + xi[3]];
                sum += wy[m] * rowV;
            }
            out[ro + x2] = sum;
        }
    }
    return out;
}

// Exact OpenCV MORPH_ELLIPSE(3,3) cross kernel (5-pixel plus sign)
function morphOpenCross3(mask, W, H) {
    const N = W * H, er = new Uint8Array(N), out = new Uint8Array(N);
    for (let y = 0; y < H; y++) {
        const ro = y * W, ym = y > 0 ? (y - 1) * W : ro, yp = y < H - 1 ? (y + 1) * W : ro;
        for (let x = 0; x < W; x++) {
            if (!mask[ro + x]) continue;
            const xm = x > 0 ? x - 1 : x, xp = x < W - 1 ? x + 1 : x;
            if (mask[ym + x] && mask[yp + x] && mask[ro + xm] && mask[ro + xp]) er[ro + x] = 1;
        }
    }
    for (let y = 0; y < H; y++) {
        const ro = y * W, ym = y > 0 ? (y - 1) * W : ro, yp = y < H - 1 ? (y + 1) * W : ro;
        for (let x = 0; x < W; x++) {
            if (!er[ro + x]) continue;
            const xm = x > 0 ? x - 1 : x, xp = x < W - 1 ? x + 1 : x;
            out[ro + x] = 1; out[ym + x] = 1; out[yp + x] = 1; out[ro + xm] = 1; out[ro + xp] = 1;
        }
    }
    return out;
}

// Radix-2 1D & 2D FFT for exact periodic canvas/linen weave notch filtering
function fft1DInPlace(re, im, invert) {
    const n = re.length;
    for (let i = 1, j = 0; i < n; i++) {
        let bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) {
            let t = re[i]; re[i] = re[j]; re[j] = t;
            t = im[i]; im[i] = im[j]; im[j] = t;
        }
    }
    const sign = invert ? 1 : -1;
    for (let len = 2; len <= n; len <<= 1) {
        const ang = (sign * 2 * Math.PI) / len;
        const wRe = Math.cos(ang), wIm = Math.sin(ang);
        const half = len >> 1;
        for (let i = 0; i < n; i += len) {
            let curRe = 1.0, curIm = 0.0;
            for (let j = 0; j < half; j++) {
                const uRe = re[i + j], uIm = im[i + j];
                const vRe = re[i + j + half] * curRe - im[i + j + half] * curIm;
                const vIm = re[i + j + half] * curIm + im[i + j + half] * curRe;
                re[i + j] = uRe + vRe; im[i + j] = uIm + vIm;
                re[i + j + half] = uRe - vRe; im[i + j + half] = uIm - vIm;
                const nRe = curRe * wRe - curIm * wIm;
                curIm = curRe * wIm + curIm * wRe;
                curRe = nRe;
            }
        }
    }
    if (invert) {
        const invN = 1.0 / n;
        for (let i = 0; i < n; i++) { re[i] *= invN; im[i] *= invN; }
    }
}

function nextPow2(v) { let p = 1; while (p < v) p <<= 1; return p; }

function autoFftWeaveNotch(resid, mad, W, H) {
    if (mad < 0.060) return { resid, didNotch: false };
    const N = W * H;
    let mean = 0; for (let i = 0; i < N; i++) mean += resid[i]; mean /= N;
    const PW = nextPow2(W), PH = nextPow2(H), PN = PW * PH;
    const re = new Float64Array(PN), im = new Float64Array(PN);
    // Reflect-pad into power-of-2 canvas to avoid step-edge spectral ringing
    for (let y = 0; y < PH; y++) {
        const sy = y < H ? y : Math.max(0, 2 * H - 2 - y);
        const sRo = sy * W, dRo = y * PW;
        for (let x = 0; x < PW; x++) {
            const sx = x < W ? x : Math.max(0, 2 * W - 2 - x);
            re[dRo + x] = resid[sRo + sx] - mean;
        }
    }
    const rowRe = new Float64Array(PW), rowIm = new Float64Array(PW);
    for (let y = 0; y < PH; y++) {
        const ro = y * PW;
        for (let x = 0; x < PW; x++) { rowRe[x] = re[ro + x]; rowIm[x] = 0; }
        fft1DInPlace(rowRe, rowIm, false);
        for (let x = 0; x < PW; x++) { re[ro + x] = rowRe[x]; im[ro + x] = rowIm[x]; }
    }
    const colRe = new Float64Array(PH), colIm = new Float64Array(PH);
    for (let x = 0; x < PW; x++) {
        for (let y = 0; y < PH; y++) { colRe[y] = re[y * PW + x]; colIm[y] = im[y * PW + x]; }
        fft1DInPlace(colRe, colIm, false);
        for (let y = 0; y < PH; y++) { re[y * PW + x] = colRe[y]; im[y * PW + x] = colIm[y]; }
    }

    // FFT-shift magnitude into centered grid
    const halfW = PW >> 1, halfH = PH >> 1;
    const mag = new Float32Array(PN), logM = new Float32Array(PN);
    const ringVals = [], outerVals = [];
    let ringMax = 0;
    for (let y = 0; y < PH; y++) {
        const sy = (y + halfH) & (PH - 1), dRo = y * PW, sRo = sy * PW;
        const dy = (y - halfH) / PH;
        for (let x = 0; x < PW; x++) {
            const sx = (x + halfW) & (PW - 1);
            const m = hypot(re[sRo + sx], im[sRo + sx]);
            mag[dRo + x] = m;
            logM[dRo + x] = Math.log1p(m);
            const rr = hypot((x - halfW) / PW, dy);
            if (rr >= 1.0 / 16.0 && rr <= 0.48) {
                if (m > ringMax) ringMax = m;
                if (((x + y) & 3) === 0) ringVals.push(m);
            }
            if (rr >= 0.14 && ((x + y) & 3) === 0) outerVals.push(m);
        }
    }
    if (ringVals.length < 20) return { resid, didNotch: false };
    const medCheck = medianArray(ringVals);
    if (ringMax / Math.max(medCheck, 1e-6) < 80.0) return { resid, didNotch: false };

    const medM = outerVals.length ? medianArray(outerVals) : medCheck;
    const locBg = gaussianBlur2D(logM, PW, PH, 9.0);
    const peakSpikes = new Uint8Array(PN);
    let anyPeak = 0;
    for (let y = 0; y < PH; y++) {
        const dy = (y - halfH) / PH, ro = y * PW;
        for (let x = 0; x < PW; x++) {
            const rr = hypot((x - halfW) / PW, dy);
            if (rr >= 0.14 && (logM[ro + x] - locBg[ro + x]) > 1.20 && mag[ro + x] > 8.0 * medM) {
                peakSpikes[ro + x] = 1; anyPeak = 1;
            }
        }
    }

    // 1D periodic warp/weft spectral stripes
    const colP = new Float64Array(PW), rowP = new Float64Array(PH);
    const tmpCol = new Float32Array(PH), tmpRow = new Float32Array(PW);
    for (let x = 0; x < PW; x++) { for (let y = 0; y < PH; y++) tmpCol[y] = logM[y * PW + x]; tmpCol.sort(); colP[x] = tmpCol[halfH]; }
    for (let y = 0; y < PH; y++) { const ro = y * PW; for (let x = 0; x < PW; x++) tmpRow[x] = logM[ro + x]; tmpRow.sort(); rowP[y] = tmpRow[halfW]; }
    const colBg = gaussian1D(colP, 11.0), rowBg = gaussian1D(rowP, 11.0);
    const colExc = new Float32Array(PW), rowExc = new Float32Array(PH);
    for (let x = 0; x < PW; x++) colExc[x] = colP[x] - colBg[x];
    for (let y = 0; y < PH; y++) rowExc[y] = rowP[y] - rowBg[y];
    const cMad = medianAndMad(colExc, 1).mad, rMad = medianAndMad(rowExc, 1).mad;
    const badCols = new Uint8Array(PW), badRows = new Uint8Array(PH);
    const minOffX = Math.max(14, Math.floor(PW * 0.05)), minOffY = Math.max(14, Math.floor(PH * 0.05));
    let anyStripe = 0;
    for (let x = 0; x < PW; x++) if (colExc[x] > Math.max(0.28, 4.5 * cMad) && Math.abs(x - halfW) >= minOffX) { badCols[x] = 1; anyStripe = 1; }
    for (let y = 0; y < PH; y++) if (rowExc[y] > Math.max(0.28, 4.5 * rMad) && Math.abs(y - halfH) >= minOffY) { badRows[y] = 1; anyStripe = 1; }
    if (!anyPeak && !anyStripe) return { resid, didNotch: false };

    const mPk = dilateBinary(peakSpikes, PW, PH, 6);
    const bcDil = new Uint8Array(PW), brDil = new Uint8Array(PH);
    for (let x = 0; x < PW; x++) if (badCols[x]) for (let d = -4; d <= 4; d++) bcDil[clamp(x + d, 0, PW - 1)] = 1;
    for (let y = 0; y < PH; y++) if (badRows[y]) for (let d = -4; d <= 4; d++) brDil[clamp(y + d, 0, PH - 1)] = 1;

    const notchBin = new Float32Array(PN);
    for (let y = 0; y < PH; y++) {
        const dy = (y - halfH) / PH, ro = y * PW;
        for (let x = 0; x < PW; x++) {
            const rr = hypot((x - halfW) / PW, dy);
            const st = (rr >= 0.065 && (bcDil[x] || brDil[y])) ? 1 : 0;
            notchBin[ro + x] = (mPk[ro + x] || st) ? 1.0 : 0.0;
        }
    }
    const notchBlur = gaussianBlur2D(notchBin, PW, PH, 2.2);
    for (let y = 0; y < PH; y++) {
        const sy = (y + halfH) & (PH - 1), dRo = y * PW, sRo = sy * PW;
        for (let x = 0; x < PW; x++) {
            const sx = (x + halfW) & (PW - 1);
            const wt = 1.0 - clamp(notchBlur[dRo + x], 0, 1);
            re[sRo + sx] *= wt; im[sRo + sx] *= wt;
        }
    }
    // Inverse 2D FFT
    for (let x = 0; x < PW; x++) {
        for (let y = 0; y < PH; y++) { colRe[y] = re[y * PW + x]; colIm[y] = im[y * PW + x]; }
        fft1DInPlace(colRe, colIm, true);
        for (let y = 0; y < PH; y++) { re[y * PW + x] = colRe[y]; im[y * PW + x] = colIm[y]; }
    }
    for (let y = 0; y < PH; y++) {
        const ro = y * PW;
        for (let x = 0; x < PW; x++) { rowRe[x] = re[ro + x]; rowIm[x] = im[ro + x]; }
        fft1DInPlace(rowRe, rowIm, true);
        for (let x = 0; x < PW; x++) re[ro + x] = rowRe[x];
    }
    const cleaned = new Float32Array(N);
    for (let y = 0; y < H; y++) { const sRo = y * PW, dRo = y * W; for (let x = 0; x < W; x++) cleaned[dRo + x] = re[sRo + x]; }
    const medC = samplePercentile(cleaned, 50, 4);
    for (let i = 0; i < N; i++) cleaned[i] -= medC;

    // Exact O(1)-per-patch Integral-Image (Summed-Area Table) NLM denoiser (~15x faster!)
    const outNlm = new Float32Array(N);
    const wSumArr = new Float64Array(N).fill(1.0);
    const vSumArr = new Float64Array(N);
    for (let i = 0; i < N; i++) vSumArr[i] = cleaned[i];
    const searchR = 5, patchR = 2, D = 2 * patchR + 1, invPatchH2 = 1.0 / (D * D * 0.062 * 0.062);
    const PW_n = W + 2 * patchR, PH_n = H + 2 * patchR;
    const pad = new Float32Array(PW_n * PH_n);
    for (let y = 0; y < PH_n; y++) {
        const sy = clamp(y - patchR, 0, H - 1) * W, dRo = y * PW_n;
        for (let x = 0; x < PW_n; x++) pad[dRo + x] = cleaned[sy + clamp(x - patchR, 0, W - 1)];
    }
    const sat = new Float64Array((PW_n + 1) * (PH_n + 1));
    for (let dy = -searchR; dy <= searchR; dy += 2) {
        const y0 = Math.max(0, patchR - dy), y1 = Math.min(H, H - patchR - dy);
        if (y1 <= y0) continue;
        const hSub = (y1 - y0) + 2 * patchR;
        for (let dx = -searchR; dx <= searchR; dx += 2) {
            if (dx === 0 && dy === 0) continue;
            const x0 = Math.max(0, patchR - dx), x1 = Math.min(W, W - patchR - dx);
            if (x1 <= x0) continue;
            const wSub = (x1 - x0) + 2 * patchR, sStride = wSub + 1;
            sat.fill(0, 0, sStride);
            for (let sy = 0; sy < hSub; sy++) {
                const r1 = (y0 + sy) * PW_n + x0, r2 = (y0 + dy + sy) * PW_n + (x0 + dx);
                const sCur = (sy + 1) * sStride, sPrev = sy * sStride;
                sat[sCur] = 0;
                let rowAcc = 0;
                for (let sx = 0; sx < wSub; sx++) {
                    const df = pad[r1 + sx] - pad[r2 + sx];
                    rowAcc += df * df;
                    sat[sCur + sx + 1] = sat[sPrev + sx + 1] + rowAcc;
                }
            }
            const nx = x1 - x0;
            for (let y = y0; y < y1; y++) {
                const iy = y - y0, ro = y * W, roS = (y + dy) * W + dx;
                const sTop = iy * sStride, sBot = (iy + D) * sStride;
                for (let ix = 0; ix < nx; ix++) {
                    const x = x0 + ix;
                    const pSum = sat[sBot + ix + D] - sat[sTop + ix + D] - sat[sBot + ix] + sat[sTop + ix];
                    const wt = Math.exp(-pSum * invPatchH2);
                    wSumArr[ro + x] += wt;
                    vSumArr[ro + x] += wt * cleaned[roS + x];
                }
            }
        }
    }
    for (let i = 0; i < N; i++) outNlm[i] = vSumArr[i] / wSumArr[i];
    const medN = samplePercentile(outNlm, 50, 4);
    for (let i = 0; i < N; i++) outNlm[i] -= medN;
    return { resid: outNlm, didNotch: true };
}


// Exact np.gradient(np.gradient(sm)) anisotropic Hessian ridge filter (matches v25.py bit-for-bit!)
function computeHessianRidgeContinuous(im, W, H, sigmas) {
    const N = W * H, best = new Float32Array(N);
    const gx = new Float32Array(N), gy = new Float32Array(N);
    for (let si = 0; si < sigmas.length; si++) {
        const s = sigmas[si], sm = gaussianBlur2D(im, W, H, s), s2 = s * s;
        // Pass 1: exact np.gradient (central diff 0.5*(f[i+1]-f[i-1]), 1-sided at edges)
        for (let y = 0; y < H; y++) {
            const ro = y * W;
            gx[ro] = sm[ro + 1] - sm[ro];
            for (let x = 1; x < W - 1; x++) gx[ro + x] = 0.5 * (sm[ro + x + 1] - sm[ro + x - 1]);
            gx[ro + W - 1] = sm[ro + W - 1] - sm[ro + W - 2];
        }
        for (let x = 0; x < W; x++) {
            gy[x] = sm[W + x] - sm[x];
            for (let y = 1; y < H - 1; y++) gy[y * W + x] = 0.5 * (sm[(y + 1) * W + x] - sm[(y - 1) * W + x]);
            gy[(H - 1) * W + x] = sm[(H - 1) * W + x] - sm[(H - 2) * W + x];
        }
        // Pass 2: second derivatives gxx, gxy, gyy via np.gradient
        for (let y = 1; y < H - 1; y++) {
            const ro = y * W, rm = (y - 1) * W, rp = (y + 1) * W;
            for (let x = 1; x < W - 1; x++) {
                const a = 0.5 * (gx[ro + x + 1] - gx[ro + x - 1]) * s2;
                const b = 0.5 * (gx[rp + x] - gx[rm + x]) * s2;
                const d = 0.5 * (gy[rp + x] - gy[rm + x]) * s2;
                const tr = a + d, disc = Math.sqrt(Math.max((a - d) * (a - d) + 4 * b * b, 0));
                const l1 = 0.5 * (tr - disc), l2 = 0.5 * (tr + disc);
                if (l1 < 0) {
                    const rb = Math.abs(l2) / (Math.abs(l1) + 1e-6);
                    const resp = (-l1) * Math.exp(-0.5 * (rb / 0.55) * (rb / 0.55));
                    if (resp > best[ro + x]) best[ro + x] = resp;
                }
            }
        }
    }
    return best;
}

// Helper: 1D rotated bilinear convolution along direction (dx, dy)
// WebGL2 OffscreenCanvas GPU Accelerator for 32-angle rotated stick banks (bit-exact 4-tap texelFetch bilinear)
let _stickGpuState = undefined;
function getStickGpu() {
    if (_stickGpuState !== undefined) return _stickGpuState;
    try {
        if (typeof OffscreenCanvas === 'undefined') { _stickGpuState = null; return null; }
        const canvas = new OffscreenCanvas(4, 4);
        const gl = canvas.getContext('webgl2', {
            antialias: false, depth: false, stencil: false, alpha: false,
            premultipliedAlpha: false, preserveDrawingBuffer: false,
            powerPreference: 'high-performance'
        });
        if (!gl || !gl.getExtension('EXT_color_buffer_float')) { _stickGpuState = null; return null; }

        const compile = (type, src) => {
            const sh = gl.createShader(type);
            gl.shaderSource(sh, src);
            gl.compileShader(sh);
            if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
                const log = gl.getShaderInfoLog(sh);
                gl.deleteShader(sh);
                throw new Error('GLSL compile error: ' + log);
            }
            return sh;
        };
        const link = (vsSrc, fsSrc) => {
            const vs = compile(gl.VERTEX_SHADER, vsSrc), fs = compile(gl.FRAGMENT_SHADER, fsSrc);
            const pr = gl.createProgram();
            gl.attachShader(pr, vs); gl.attachShader(pr, fs); gl.linkProgram(pr);
            gl.deleteShader(vs); gl.deleteShader(fs);
            if (!gl.getProgramParameter(pr, gl.LINK_STATUS)) {
                const log = gl.getProgramInfoLog(pr);
                gl.deleteProgram(pr);
                throw new Error('GLSL link error: ' + log);
            }
            return pr;
        };

        const VS = `#version 300 es
void main() {
    vec2 p = vec2((gl_VertexID == 1) ? 3.0 : -1.0, (gl_VertexID == 2) ? 3.0 : -1.0);
    gl_Position = vec4(p, 0.0, 1.0);
}`;
        const BILIN_GLSL = `
float sampleBilin(sampler2D tex, vec2 p, vec2 sz, ivec2 maxI) {
    vec2 pc = clamp(p, vec2(0.0), sz - vec2(1.0001));
    ivec2 i0 = ivec2(floor(pc));
    ivec2 i1 = min(i0 + ivec2(1), maxI);
    vec2 f = pc - vec2(i0);
    float v00 = texelFetch(tex, i0, 0).r;
    float v10 = texelFetch(tex, ivec2(i1.x, i0.y), 0).r;
    float v01 = texelFetch(tex, ivec2(i0.x, i1.y), 0).r;
    float v11 = texelFetch(tex, i1, 0).r;
    return mix(mix(v00, v10, f.x), mix(v01, v11, f.x), f.y);
}`;
        const FS_1D = `#version 300 es
precision highp float;
uniform sampler2D uTex;
uniform vec2 uSize;
uniform vec2 uDir;
uniform int uRad;
uniform float uWts[16];
out vec4 fragColor;
${BILIN_GLSL}
void main() {
    vec2 pos = gl_FragCoord.xy - vec2(0.5);
    ivec2 maxI = ivec2(uSize) - ivec2(1);
    float acc = uWts[0] * texelFetch(uTex, clamp(ivec2(pos), ivec2(0), maxI), 0).r;
    for (int t = 1; t <= 15; t++) {
        if (t > uRad) break;
        vec2 off = float(t) * uDir;
        acc += uWts[t] * (sampleBilin(uTex, pos + off, uSize, maxI) + sampleBilin(uTex, pos - off, uSize, maxI));
    }
    fragColor = vec4(acc, 0.0, 0.0, 1.0);
}`;
        const FS_DUAL = `#version 300 es
precision highp float;
uniform sampler2D uTex;
uniform vec2 uSize;
uniform vec2 uDir;
uniform float uWtsL[16];
uniform float uWtsS[10];
out vec4 fragColor;
${BILIN_GLSL}
void main() {
    vec2 pos = gl_FragCoord.xy - vec2(0.5);
    ivec2 maxI = ivec2(uSize) - ivec2(1);
    float c0 = texelFetch(uTex, clamp(ivec2(pos), ivec2(0), maxI), 0).r;
    float accL = uWtsL[0] * c0;
    float accS = uWtsS[0] * c0;
    for (int t = 1; t <= 9; t++) {
        vec2 off = float(t) * uDir;
        float sp = sampleBilin(uTex, pos + off, uSize, maxI) + sampleBilin(uTex, pos - off, uSize, maxI);
        accL += uWtsL[t] * sp;
        accS += uWtsS[t] * sp;
    }
    for (int t = 10; t <= 15; t++) {
        vec2 off = float(t) * uDir;
        float sp = sampleBilin(uTex, pos + off, uSize, maxI) + sampleBilin(uTex, pos - off, uSize, maxI);
        accL += uWtsL[t] * sp;
    }
    fragColor = vec4(accL, accS, 0.0, 1.0);
}`;
        const FS_COH = `#version 300 es
precision highp float;
uniform sampler2D uTex;
uniform sampler2D uBestTex;
uniform vec2 uSize;
uniform vec2 uDir;
uniform float uWts[11];
uniform float uTheta;
out vec4 fragColor;
${BILIN_GLSL}
void main() {
    vec2 pos = gl_FragCoord.xy - vec2(0.5);
    ivec2 ip = ivec2(pos);
    ivec2 maxI = ivec2(uSize) - ivec2(1);
    float acc = uWts[0] * texelFetch(uTex, clamp(ip, ivec2(0), maxI), 0).r;
    for (int t = 1; t <= 10; t++) {
        vec2 off = float(t) * uDir;
        acc += uWts[t] * (sampleBilin(uTex, pos + off, uSize, maxI) + sampleBilin(uTex, pos - off, uSize, maxI));
    }
    vec4 prev = texelFetch(uBestTex, clamp(ip, ivec2(0), maxI), 0);
    fragColor = (acc > prev.r) ? vec4(acc, uTheta, 0.0, 1.0) : prev;
}`;

        const p1 = link(VS, FS_1D), pDual = link(VS, FS_DUAL), pCoh = link(VS, FS_COH);
        const vao = gl.createVertexArray();
        _stickGpuState = {
            canvas, gl, vao,
            p1: { pr: p1, uTex: gl.getUniformLocation(p1, 'uTex'), uSize: gl.getUniformLocation(p1, 'uSize'), uDir: gl.getUniformLocation(p1, 'uDir'), uRad: gl.getUniformLocation(p1, 'uRad'), uWts: gl.getUniformLocation(p1, 'uWts') },
            pDual: { pr: pDual, uTex: gl.getUniformLocation(pDual, 'uTex'), uSize: gl.getUniformLocation(pDual, 'uSize'), uDir: gl.getUniformLocation(pDual, 'uDir'), uWtsL: gl.getUniformLocation(pDual, 'uWtsL'), uWtsS: gl.getUniformLocation(pDual, 'uWtsS') },
            pCoh: { pr: pCoh, uTex: gl.getUniformLocation(pCoh, 'uTex'), uBestTex: gl.getUniformLocation(pCoh, 'uBestTex'), uSize: gl.getUniformLocation(pCoh, 'uSize'), uDir: gl.getUniformLocation(pCoh, 'uDir'), uWts: gl.getUniformLocation(pCoh, 'uWts'), uTheta: gl.getUniformLocation(pCoh, 'uTheta') }
        };
        return _stickGpuState;
    } catch (_) {
        _stickGpuState = null;
        return null;
    }
}

function makeFloatTex(gl, W, H, internalFmt, fmt, data) {
    const tex = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, tex);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    gl.texImage2D(gl.TEXTURE_2D, 0, internalFmt, W, H, 0, fmt, gl.FLOAT, data);
    return tex;
}

// Fast even-symmetric CPU fallback: fuses +t/-t pairs and eliminates clamping for interior pixels!
function convolve1DRotatedSym(src, W, H, dx, dy, rad, halfWts, outBuf) {
    const Wm1 = W - 1.0001, Hm1 = H - 1.0001, w0 = halfWts[0];
    const ox = new Float32Array(rad + 1), oy = new Float32Array(rad + 1);
    for (let t = 1; t <= rad; t++) { ox[t] = t * dx; oy[t] = t * dy; }
    const mX = Math.ceil(rad * Math.abs(dx)) + 1, mY = Math.ceil(rad * Math.abs(dy)) + 1;
    for (let y = 0; y < H; y++) {
        const ro = y * W, ySafe = (y >= mY && y < H - mY);
        for (let x = 0; x < W; x++) {
            let acc = w0 * src[ro + x];
            if (ySafe && x >= mX && x < W - mX) {
                for (let t = 1; t <= rad; t++) {
                    const xp = x + ox[t], yp = y + oy[t], xm = x - ox[t], ym = y - oy[t];
                    const x0p = xp | 0, y0p = yp | 0, fxp = xp - x0p, fyp = yp - y0p, ip = y0p * W + x0p;
                    const vp = (1 - fyp) * ((1 - fxp) * src[ip] + fxp * src[ip + 1]) + fyp * ((1 - fxp) * src[ip + W] + fxp * src[ip + W + 1]);
                    const x0m = xm | 0, y0m = ym | 0, fxm = xm - x0m, fym = ym - y0m, im = y0m * W + x0m;
                    const vm = (1 - fym) * ((1 - fxm) * src[im] + fxm * src[im + 1]) + fym * ((1 - fxm) * src[im + W] + fxm * src[im + W + 1]);
                    acc += halfWts[t] * (vp + vm);
                }
            } else {
                for (let t = 1; t <= rad; t++) {
                    let xp = x + ox[t], yp = y + oy[t], xm = x - ox[t], ym = y - oy[t];
                    if (xp < 0) xp = 0; else if (xp > Wm1) xp = Wm1;
                    if (yp < 0) yp = 0; else if (yp > Hm1) yp = Hm1;
                    if (xm < 0) xm = 0; else if (xm > Wm1) xm = Wm1;
                    if (ym < 0) ym = 0; else if (ym > Hm1) ym = Hm1;
                    const x0p = xp | 0, y0p = yp | 0, fxp = xp - x0p, fyp = yp - y0p, ip = y0p * W + x0p;
                    const vp = (1 - fyp) * ((1 - fxp) * src[ip] + fxp * src[ip + 1]) + fyp * ((1 - fxp) * src[ip + W] + fxp * src[ip + W + 1]);
                    const x0m = xm | 0, y0m = ym | 0, fxm = xm - x0m, fym = ym - y0m, im = y0m * W + x0m;
                    const vm = (1 - fym) * ((1 - fxm) * src[im] + fxm * src[im + 1]) + fym * ((1 - fxm) * src[im + W] + fxm * src[im + W + 1]);
                    acc += halfWts[t] * (vp + vm);
                }
            }
            outBuf[ro + x] = acc;
        }
    }
}

function convolve1DRotatedDualSym(src, W, H, dx, dy, wL, wS, outL, outS) {
    const Wm1 = W - 1.0001, Hm1 = H - 1.0001, wL0 = wL[0], wS0 = wS[0];
    const ox = new Float32Array(16), oy = new Float32Array(16);
    for (let t = 1; t <= 15; t++) { ox[t] = t * dx; oy[t] = t * dy; }
    const mX = Math.ceil(15 * Math.abs(dx)) + 1, mY = Math.ceil(15 * Math.abs(dy)) + 1;
    for (let y = 0; y < H; y++) {
        const ro = y * W, ySafe = (y >= mY && y < H - mY);
        for (let x = 0; x < W; x++) {
            const c0 = src[ro + x];
            let aL = wL0 * c0, aS = wS0 * c0;
            if (ySafe && x >= mX && x < W - mX) {
                for (let t = 1; t <= 15; t++) {
                    const xp = x + ox[t], yp = y + oy[t], xm = x - ox[t], ym = y - oy[t];
                    const x0p = xp | 0, y0p = yp | 0, fxp = xp - x0p, fyp = yp - y0p, ip = y0p * W + x0p;
                    const vp = (1 - fyp) * ((1 - fxp) * src[ip] + fxp * src[ip + 1]) + fyp * ((1 - fxp) * src[ip + W] + fxp * src[ip + W + 1]);
                    const x0m = xm | 0, y0m = ym | 0, fxm = xm - x0m, fym = ym - y0m, im = y0m * W + x0m;
                    const vm = (1 - fym) * ((1 - fxm) * src[im] + fxm * src[im + 1]) + fym * ((1 - fxm) * src[im + W] + fxm * src[im + W + 1]);
                    const sp = vp + vm;
                    aL += wL[t] * sp;
                    if (t <= 9) aS += wS[t] * sp;
                }
            } else {
                for (let t = 1; t <= 15; t++) {
                    let xp = x + ox[t], yp = y + oy[t], xm = x - ox[t], ym = y - oy[t];
                    if (xp < 0) xp = 0; else if (xp > Wm1) xp = Wm1;
                    if (yp < 0) yp = 0; else if (yp > Hm1) yp = Hm1;
                    if (xm < 0) xm = 0; else if (xm > Wm1) xm = Wm1;
                    if (ym < 0) ym = 0; else if (ym > Hm1) ym = Hm1;
                    const x0p = xp | 0, y0p = yp | 0, fxp = xp - x0p, fyp = yp - y0p, ip = y0p * W + x0p;
                    const vp = (1 - fyp) * ((1 - fxp) * src[ip] + fxp * src[ip + 1]) + fyp * ((1 - fxp) * src[ip + W] + fxp * src[ip + W + 1]);
                    const x0m = xm | 0, y0m = ym | 0, fxm = xm - x0m, fym = ym - y0m, im = y0m * W + x0m;
                    const vm = (1 - fym) * ((1 - fxm) * src[im] + fxm * src[im + 1]) + fym * ((1 - fxm) * src[im + W] + fxm * src[im + W + 1]);
                    const sp = vp + vm;
                    aL += wL[t] * sp;
                    if (t <= 9) aS += wS[t] * sp;
                }
            }
            outL[ro + x] = aL; outS[ro + x] = aS;
        }
    }
}

function convolve1DRotated(src, W, H, dx, dy, taps, wts, outBuf) {
    const rad = (taps.length - 1) >> 1, halfW = new Float32Array(rad + 1);
    for (let t = 0; t <= rad; t++) halfW[t] = wts[rad + t];
    convolve1DRotatedSym(src, W, H, dx, dy, rad, halfW, outBuf);
}

// Exact Rank-1 Rotated Separable 32-Angle Mexican-Hat * Gaussian Stick Bank + Coherence
// Numerically matches v25.py's 32-angle 2D filter2D bank (r = 0.988) at ~24x higher speed!
function computeOrientedStickBank1x(residIn, mad0, W, H, nAng = 32) {
    const N = W * H, clampLo = -2.8 * mad0, clampHi = Math.min(Math.max(2.1 * mad0, 0.17), 0.25);
    const rIn = new Float32Array(N);
    for (let i = 0; i < N; i++) rIn[i] = clamp(residIn[i], clampLo, clampHi);

    const vTaps = [-4, -3, -2, -1, 0, 1, 2, 3, 4];
    const kv = vTaps.map(v => (1.0 - (v / 1.05) ** 2) * Math.exp(-0.5 * (v / 1.05) ** 2));
    const kvMean = kv.reduce((a, b) => a + b, 0) / kv.length;
    for (let i = 0; i < kv.length; i++) kv[i] -= kvMean;
    const kvPos = kv.reduce((a, b) => a + (b > 0 ? b : 0), 0);
    for (let i = 0; i < kv.length; i++) kv[i] /= Math.max(kvPos, 1e-6);
    const kvHalf = new Float32Array(16); for (let t = 0; t <= 4; t++) kvHalf[t] = kv[4 + t];

    const kuLHalf = new Float32Array(16);
    { let s = 0; for (let u = -15; u <= 15; u++) s += Math.exp(-0.5 * (u / 5.5) ** 2); for (let t = 0; t <= 15; t++) kuLHalf[t] = Math.exp(-0.5 * (t / 5.5) ** 2) / s; }
    const kuSHalf = new Float32Array(10);
    { let s = 0; for (let u = -9; u <= 9; u++) s += Math.exp(-0.5 * (u / 3.2) ** 2); for (let t = 0; t <= 9; t++) kuSHalf[t] = Math.exp(-0.5 * (t / 3.2) ** 2) / s; }
    const kvcHalf = new Float32Array(16);
    { let s = 0; for (let v = -2; v <= 2; v++) s += Math.exp(-0.5 * (v / 0.85) ** 2); for (let t = 0; t <= 2; t++) kvcHalf[t] = Math.exp(-0.5 * (t / 0.85) ** 2) / s; }
    const kucHalf = new Float32Array(11);
    { let s = 0; for (let u = -10; u <= 10; u++) s += Math.exp(-0.5 * (u / 4.8) ** 2); for (let t = 0; t <= 10; t++) kucHalf[t] = Math.exp(-0.5 * (t / 4.8) ** 2) / s; }

    const respLong = new Array(nAng), respShort = new Array(nAng);
    const rawBest = new Float32Array(N), line1x = new Float32Array(N), bestAng1x = new Float32Array(N);

    let usedGpu = false;
    const gpu = getStickGpu();
    if (gpu) {
        const { canvas, gl, vao, p1, pDual, pCoh } = gpu;
        let texIn = null, texTmp = null, texOut = null, texBestA = null, texBestB = null, fbo = null;
        try {
            canvas.width = W; canvas.height = H;
            gl.viewport(0, 0, W, H);
            gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
            gl.pixelStorei(gl.PACK_ALIGNMENT, 1);
            gl.bindVertexArray(vao);
            texIn = makeFloatTex(gl, W, H, gl.R32F, gl.RED, rIn);
            texTmp = makeFloatTex(gl, W, H, gl.RGBA32F, gl.RGBA, null);
            texOut = makeFloatTex(gl, W, H, gl.RGBA32F, gl.RGBA, null);
            texBestA = makeFloatTex(gl, W, H, gl.RGBA32F, gl.RGBA, null);
            texBestB = makeFloatTex(gl, W, H, gl.RGBA32F, gl.RGBA, null);
            fbo = gl.createFramebuffer();
            gl.bindFramebuffer(gl.FRAMEBUFFER, fbo);
            gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texTmp, 0);
            if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw new Error('FBO incomplete');

            const rb = new Float32Array(N * 4);
            // Pass A: 32 angles Mexican-hat -> fused (respLong, respShort)
            for (let k = 0; k < nAng; k++) {
                const th = (k * Math.PI) / nAng, cs = Math.cos(th), sn = Math.sin(th);
                gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texTmp, 0);
                gl.useProgram(p1.pr);
                gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, texIn);
                gl.uniform1i(p1.uTex, 0); gl.uniform2f(p1.uSize, W, H); gl.uniform2f(p1.uDir, -sn, cs);
                gl.uniform1i(p1.uRad, 4); gl.uniform1fv(p1.uWts, kvHalf);
                gl.drawArrays(gl.TRIANGLES, 0, 3);

                gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texOut, 0);
                gl.useProgram(pDual.pr);
                gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, texTmp);
                gl.uniform1i(pDual.uTex, 0); gl.uniform2f(pDual.uSize, W, H); gl.uniform2f(pDual.uDir, cs, sn);
                gl.uniform1fv(pDual.uWtsL, kuLHalf); gl.uniform1fv(pDual.uWtsS, kuSHalf);
                gl.drawArrays(gl.TRIANGLES, 0, 3);

                gl.readPixels(0, 0, W, H, gl.RGBA, gl.FLOAT, rb);
                const rl = new Float32Array(N), rs = new Float32Array(N);
                for (let i = 0, j = 0; i < N; i++, j += 4) {
                    const vL = rb[j]; rl[i] = vL; rs[i] = rb[j + 1];
                    if (vL > rawBest[i]) rawBest[i] = vL;
                }
                respLong[k] = rl; respShort[k] = rs;
            }

            // Pass B: 32 angles coherence + GPU argmax ping-pong -> 1 single readPixels!
            gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texBestA, 0);
            gl.clearColor(0.0, 0.0, 0.0, 1.0); gl.clear(gl.COLOR_BUFFER_BIT);
            const angMaxBuf = new Float32Array(N);
            let srcBest = texBestA, dstBest = texBestB;
            for (let k = 0; k < nAng; k++) {
                const r0 = respLong[(k - 1 + nAng) % nAng], r1 = respLong[k], r2 = respLong[(k + 1) % nAng];
                for (let i = 0; i < N; i++) { const m = Math.max(r0[i], r1[i], r2[i]); angMaxBuf[i] = m > 0 ? m : 0; }
                gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, texIn);
                gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, W, H, gl.RED, gl.FLOAT, angMaxBuf);

                const th = (k * Math.PI) / nAng, cs = Math.cos(th), sn = Math.sin(th);
                gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texTmp, 0);
                gl.useProgram(p1.pr);
                gl.uniform1i(p1.uTex, 0); gl.uniform2f(p1.uSize, W, H); gl.uniform2f(p1.uDir, -sn, cs);
                gl.uniform1i(p1.uRad, 2); gl.uniform1fv(p1.uWts, kvcHalf);
                gl.drawArrays(gl.TRIANGLES, 0, 3);

                gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, dstBest, 0);
                gl.useProgram(pCoh.pr);
                gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, texTmp);
                gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, srcBest);
                gl.uniform1i(pCoh.uTex, 0); gl.uniform1i(pCoh.uBestTex, 1);
                gl.uniform2f(pCoh.uSize, W, H); gl.uniform2f(pCoh.uDir, cs, sn);
                gl.uniform1fv(pCoh.uWts, kucHalf); gl.uniform1f(pCoh.uTheta, th);
                gl.drawArrays(gl.TRIANGLES, 0, 3);

                const swp = srcBest; srcBest = dstBest; dstBest = swp;
            }
            gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, srcBest, 0);
            gl.readPixels(0, 0, W, H, gl.RGBA, gl.FLOAT, rb);
            for (let i = 0, j = 0; i < N; i++, j += 4) { line1x[i] = rb[j]; bestAng1x[i] = rb[j + 1]; }
            usedGpu = true;
        } catch (_) {
            usedGpu = false;
            rawBest.fill(0); line1x.fill(0); bestAng1x.fill(0);
        } finally {
            gl.bindFramebuffer(gl.FRAMEBUFFER, null);
            if (fbo) gl.deleteFramebuffer(fbo);
            if (texIn) gl.deleteTexture(texIn);
            if (texTmp) gl.deleteTexture(texTmp);
            if (texOut) gl.deleteTexture(texOut);
            if (texBestA) gl.deleteTexture(texBestA);
            if (texBestB) gl.deleteTexture(texBestB);
        }
    }

    if (!usedGpu) {
        const tmpV = new Float32Array(N);
        for (let k = 0; k < nAng; k++) {
            const th = (k * Math.PI) / nAng, cs = Math.cos(th), sn = Math.sin(th);
            convolve1DRotatedSym(rIn, W, H, -sn, cs, 4, kvHalf, tmpV);
            const rl = new Float32Array(N), rs = new Float32Array(N);
            convolve1DRotatedDualSym(tmpV, W, H, cs, sn, kuLHalf, kuSHalf, rl, rs);
            for (let i = 0; i < N; i++) if (rl[i] > rawBest[i]) rawBest[i] = rl[i];
            respLong[k] = rl; respShort[k] = rs;
        }
        const angMaxBuf = new Float32Array(N), cohTmp = new Float32Array(N), cohOut = new Float32Array(N);
        for (let k = 0; k < nAng; k++) {
            const r0 = respLong[(k - 1 + nAng) % nAng], r1 = respLong[k], r2 = respLong[(k + 1) % nAng];
            for (let i = 0; i < N; i++) { const m = Math.max(r0[i], r1[i], r2[i]); angMaxBuf[i] = m > 0 ? m : 0; }
            const th = (k * Math.PI) / nAng, cs = Math.cos(th), sn = Math.sin(th);
            convolve1DRotatedSym(angMaxBuf, W, H, -sn, cs, 2, kvcHalf, cohTmp);
            convolve1DRotatedSym(cohTmp, W, H, cs, sn, 10, kucHalf, cohOut);
            for (let i = 0; i < N; i++) if (cohOut[i] > line1x[i]) { line1x[i] = cohOut[i]; bestAng1x[i] = th; }
        }
    }

    const sampleL = [], sampleS = [], stS = Math.max(1, Math.floor(N / 4000));
    for (let k = 0; k < nAng; k += 2) for (let i = 0; i < N; i += stS) { sampleL.push(respLong[k][i]); sampleS.push(respShort[k][i]); }
    const stL = medianAndMad(Float32Array.from(sampleL), 1), stSh = medianAndMad(Float32Array.from(sampleS), 1);
    const invML = 1.0 / Math.max(stL.mad, 1e-5), invMS = 1.0 / Math.max(stSh.mad, 1e-5);
    const zVolRaw = new Array(nAng);
    for (let k = 0; k < nAng; k++) {
        const z = new Float32Array(N), rl = respLong[k], rs = respShort[k];
        for (let i = 0; i < N; i++) { const zl = (rl[i] - stL.med) * invML, zs = (rs[i] - stSh.med) * invMS; z[i] = zl > zs ? zl : zs; }
        zVolRaw[k] = z;
    }
    const zDirVol = new Array(nAng);
    for (let k = 0; k < nAng; k++) {
        const zc = zVolRaw[k], zp = zVolRaw[(k - 1 + nAng) % nAng], zn = zVolRaw[(k + 1) % nAng], out = new Float32Array(N);
        for (let i = 0; i < N; i++) { const nb = zp[i] > zn[i] ? zp[i] : zn[i]; out[i] = zc[i] > 0.85 * nb ? zc[i] : 0.85 * nb; }
        zDirVol[k] = out;
    }
    const stRaw = medianAndMad(rawBest, 1), invRaw = 1.0 / Math.max(stRaw.mad, 1e-5), zRaw1 = new Float32Array(N);
    for (let i = 0; i < N; i++) zRaw1[i] = (rawBest[i] - stRaw.med) * invRaw;

    const stLine = medianAndMad(line1x, 1), invLine = 1.0 / Math.max(stLine.mad, 1e-5), zLine1 = new Float32Array(N);
    for (let i = 0; i < N; i++) zLine1[i] = (line1x[i] - stLine.med) * invLine;
    const isRidge1 = new Uint8Array(N);
    for (let y = 0; y < H; y++) {
        const ro = y * W;
        for (let x = 0; x < W; x++) {
            const idx = ro + x, ang = bestAng1x[idx], nx = -Math.sin(ang), ny = Math.cos(ang), zc = zLine1[idx];
            const zp1 = bilinearSampleClamped(zLine1, W, H, x + nx, y + ny), zm1 = bilinearSampleClamped(zLine1, W, H, x - nx, y - ny);
            const zp2 = bilinearSampleClamped(zLine1, W, H, x + 1.8 * nx, y + 1.8 * ny), zm2 = bilinearSampleClamped(zLine1, W, H, x - 1.8 * nx, y - 1.8 * ny);
            if (zc >= 0.86 * Math.max(zp1, zm1) && zc >= Math.min(zp2, zm2)) isRidge1[idx] = 1;
        }
    }
    return { zLine1, zRaw1, isRidge1, bestAng1x, zDirVol, nAng, usedGpu };
}

function buildCleanZDirVol(fg2Raw, W, H, W2, H2, nAng = 32) {
    const N = W * H, fg1 = resizeBilinearF32(fg2Raw, W2, H2, W, H), rIn = new Float32Array(N);
    const invLog = 1.0 / Math.log1p(1.0 / 0.07);
    for (let i = 0; i < N; i++) rIn[i] = Math.min(Math.log1p(Math.max(fg1[i], 0) / 0.07) * invLog, 0.65);

    const vTaps = [-4, -3, -2, -1, 0, 1, 2, 3, 4];
    const kv = vTaps.map(v => (1.0 - (v / 1.05) ** 2) * Math.exp(-0.5 * (v / 1.05) ** 2));
    const kvM = kv.reduce((a, b) => a + b, 0) / kv.length; for (let i = 0; i < kv.length; i++) kv[i] -= kvM;
    const kvP = kv.reduce((a, b) => a + (b > 0 ? b : 0), 0); for (let i = 0; i < kv.length; i++) kv[i] /= Math.max(kvP, 1e-6);
    const kvHalf = new Float32Array(16); for (let t = 0; t <= 4; t++) kvHalf[t] = kv[4 + t];

    const kuHalf = new Float32Array(16);
    { let s = 0; for (let u = -12; u <= 12; u++) s += Math.exp(-0.5 * (u / 4.5) ** 2); for (let t = 0; t <= 12; t++) kuHalf[t] = Math.exp(-0.5 * (t / 4.5) ** 2) / s; }

    const resp = new Array(nAng);
    let usedGpu = false;
    const gpu = getStickGpu();
    if (gpu) {
        const { canvas, gl, vao, p1 } = gpu;
        let texIn = null, texTmp = null, texOut = null, fbo = null;
        try {
            canvas.width = W; canvas.height = H;
            gl.viewport(0, 0, W, H);
            gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1); gl.pixelStorei(gl.PACK_ALIGNMENT, 1);
            gl.bindVertexArray(vao);
            texIn = makeFloatTex(gl, W, H, gl.R32F, gl.RED, rIn);
            texTmp = makeFloatTex(gl, W, H, gl.RGBA32F, gl.RGBA, null);
            texOut = makeFloatTex(gl, W, H, gl.RGBA32F, gl.RGBA, null);
            fbo = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, fbo);
            gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texTmp, 0);
            if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw new Error('FBO incomplete');
            const rb = new Float32Array(N * 4);
            gl.useProgram(p1.pr);
            for (let k = 0; k < nAng; k++) {
                const th = (k * Math.PI) / nAng, cs = Math.cos(th), sn = Math.sin(th);
                gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texTmp, 0);
                gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, texIn);
                gl.uniform1i(p1.uTex, 0); gl.uniform2f(p1.uSize, W, H); gl.uniform2f(p1.uDir, -sn, cs);
                gl.uniform1i(p1.uRad, 4); gl.uniform1fv(p1.uWts, kvHalf);
                gl.drawArrays(gl.TRIANGLES, 0, 3);

                gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, texOut, 0);
                gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, texTmp);
                gl.uniform1i(p1.uTex, 0); gl.uniform2f(p1.uSize, W, H); gl.uniform2f(p1.uDir, cs, sn);
                gl.uniform1i(p1.uRad, 12); gl.uniform1fv(p1.uWts, kuHalf);
                gl.drawArrays(gl.TRIANGLES, 0, 3);

                gl.readPixels(0, 0, W, H, gl.RGBA, gl.FLOAT, rb);
                const rk = new Float32Array(N);
                for (let i = 0, j = 0; i < N; i++, j += 4) rk[i] = rb[j];
                resp[k] = rk;
            }
            usedGpu = true;
        } catch (_) { usedGpu = false; }
        finally {
            gl.bindFramebuffer(gl.FRAMEBUFFER, null);
            if (fbo) gl.deleteFramebuffer(fbo);
            if (texIn) gl.deleteTexture(texIn);
            if (texTmp) gl.deleteTexture(texTmp);
            if (texOut) gl.deleteTexture(texOut);
        }
    }
    if (!usedGpu) {
        const tmpV = new Float32Array(N);
        for (let k = 0; k < nAng; k++) {
            const th = (k * Math.PI) / nAng, cs = Math.cos(th), sn = Math.sin(th);
            convolve1DRotatedSym(rIn, W, H, -sn, cs, 4, kvHalf, tmpV);
            const rk = new Float32Array(N);
            convolve1DRotatedSym(tmpV, W, H, cs, sn, 12, kuHalf, rk);
            resp[k] = rk;
        }
    }
    const samples = [], stS = Math.max(1, Math.floor(N / 4000));
    for (let k = 0; k < nAng; k += 2) for (let i = 0; i < N; i += stS) samples.push(resp[k][i]);
    const st = medianAndMad(Float32Array.from(samples), 1), invM = 1.0 / Math.max(st.mad, 1e-5);
    const zRaw = new Array(nAng);
    for (let k = 0; k < nAng; k++) { const z = new Float32Array(N), rk = resp[k]; for (let i = 0; i < N; i++) z[i] = (rk[i] - st.med) * invM; zRaw[k] = z; }
    const zDirVol = new Array(nAng);
    for (let k = 0; k < nAng; k++) {
        const zc = zRaw[k], zp = zRaw[(k - 1 + nAng) % nAng], zn = zRaw[(k + 1) % nAng], out = new Float32Array(N);
        for (let i = 0; i < N; i++) { const nb = zp[i] > zn[i] ? zp[i] : zn[i]; out[i] = zc[i] > 0.85 * nb ? zc[i] : 0.85 * nb; }
        zDirVol[k] = out;
    }
    return { zDirVol, nAng };
}

// Exact tilt-aware faint horizontal ruled-line suppression (-1.8 deg .. +1.8 deg, 15 angles, local 35% percentile)
function rotateImageBilinear(src, W, H, angDeg, constantZero = false) {
    if (Math.abs(angDeg) < 1e-6) return Float32Array.from(src);
    const out = new Float32Array(W * H);
    const rad = (-angDeg) * DEG2RAD, cs = Math.cos(rad), sn = Math.sin(rad);
    const cx = W * 0.5, cy = H * 0.5;
    for (let y = 0; y < H; y++) {
        const dy = y - cy, ro = y * W;
        for (let x = 0; x < W; x++) {
            const dx = x - cx;
            const sx = cx + dx * cs - dy * sn;
            const sy = cy + dx * sn + dy * cs;
            if (constantZero && (sx < 0 || sy < 0 || sx > W - 1 || sy > H - 1)) out[ro + x] = 0;
            else out[ro + x] = bilinearSampleClamped(src, W, H, sx, sy);
        }
    }
    return out;
}

function suppressRuledLinesTiltAware1x(resid, mad0, W, H) {
    const out = Float32Array.from(resid);
    if (W < 240) return out;
    const N = W * H, capped = new Float32Array(N);
    for (let i = 0; i < N; i++) capped[i] = clamp(resid[i], -0.05, 0.20);

    // Search 15 tilt angles in [-1.8, +1.8] deg using fast row-40th-percentile excess energy
    const stepX = Math.max(1, Math.floor(W / 80)), rowBuf = [];
    const rowP40 = new Float64Array(H);
    let bestAng = 0.0, bestSc = -1.0;
    for (let ai = 0; ai < 15; ai++) {
        const ang = -1.8 + (3.6 * ai) / 14.0;
        const rad = (-ang) * DEG2RAD, cs = Math.cos(rad), sn = Math.sin(rad), cx = W * 0.5, cy = H * 0.5;
        for (let y = 0; y < H; y++) {
            rowBuf.length = 0;
            const dy = y - cy;
            for (let x = 0; x < W; x += stepX) {
                const dx = x - cx;
                rowBuf.push(bilinearSampleClamped(capped, W, H, cx + dx * cs - dy * sn, cy + dx * sn + dy * cs));
            }
            rowBuf.sort((a, b) => a - b);
            rowP40[y] = rowBuf[Math.floor(0.40 * (rowBuf.length - 1))];
        }
        const med15 = medianFilter1D(rowP40, 15);
        let sc = 0;
        for (let y = 0; y < H; y++) { const h = Math.max(0, rowP40[y] - med15[y]); sc += h * h; }
        if (sc > bestSc) { bestSc = sc; bestAng = ang; }
    }

    const rRot = rotateImageBilinear(capped, W, H, bestAng, false);
    const Ws = Math.max(40, Math.floor(W / 4));
    const rSm = resizeBilinearF32(rRot, W, H, Ws, H);
    const wsWin = Math.max(31, Math.floor(Ws * 0.26) | 1), halfW = wsWin >> 1;
    const q35Sm = new Float32Array(Ws * H), winBuf = new Float32Array(wsWin);
    for (let y = 0; y < H; y++) {
        const ro = y * Ws;
        for (let x = 0; x < Ws; x++) {
            for (let k = -halfW; k <= halfW; k++) winBuf[k + halfW] = rSm[ro + clamp(x + k, 0, Ws - 1)];
            winBuf.sort();
            q35Sm[ro + x] = winBuf[Math.floor(0.35 * (wsWin - 1))];
        }
    }
    const q35 = resizeBilinearF32(q35Sm, Ws, H, W, H);
    const ruleRot = new Float32Array(N), colV = new Float64Array(H);
    const thr = Math.max(0.011, 1.05 * mad0);
    let maxR = 0;
    for (let x = 0; x < W; x++) {
        for (let y = 0; y < H; y++) colV[y] = q35[y * W + x];
        const vBg = medianFilter1D(colV, 11);
        for (let y = 0; y < H; y++) {
            const d = clamp(colV[y] - vBg[y], 0, 0.16);
            const rv = d > thr ? d : 0;
            ruleRot[y * W + x] = rv;
            if (rv > maxR) maxR = rv;
        }
    }
    if (maxR <= 0) return out;
    const ruleDil = new Float32Array(N);
    for (let y = 0; y < H; y++) {
        const ro = y * W, rm = (y > 0 ? y - 1 : 0) * W, rp = (y < H - 1 ? y + 1 : H - 1) * W;
        for (let x = 0; x < W; x++) ruleDil[ro + x] = Math.max(ruleRot[ro + x], 0.90 * Math.max(ruleRot[rm + x], ruleRot[rp + x]));
    }
    const ruleMap = rotateImageBilinear(ruleDil, W, H, -bestAng, true);
    for (let i = 0; i < N; i++) {
        const v = out[i], gate = clamp((0.26 - v) / 0.10, 0, 1);
        out[i] = v - Math.min(ruleMap[i] * 2.2, 0.16) * gate;
    }
    return out;
}

// ============================================================================
// W2. Stage 1: v25 Paper-and-Ink Adaptive Front-End
// ============================================================================
function createDefaultV25Config() {
    return {
        workSize: 1400, upscale: 2, plateMargin: 8, minCcArea: 22.0, minCcSpan: 10.0,
        spurMinLen: 7.5, junctionContractFactor: 2.0, splitXContractFactor: 2.55, splitXContractFloor: 5.8,
        bowtieMaxLen: 48.0, bowtieMaxRadius: 5.8, bowtieMaxPairAngleDeg: 30.0, bowtieMinMarginDeg: 18.0,
        maxCrossingAngleDeg: 46.0,
        acrossInkMaxDist: 42.0, acrossInkMaxAlignDeg: 40.0, acrossInkMaxTurnDeg: 54.0,
        acrossInkArchMaxTurnDeg: 76.0, acrossInkArchMaxSymDeg: 20.0, acrossInkArchMaxDist: 22.0,
        acrossInkMinCoverage: 0.85, acrossInkMinFg: 0.10,
        gapBridgeMaxDist: 24.0, gapBridgeMaxAngleDeg: 32.0, gapBridgeArchMaxTurnDeg: 56.0,
        gapBridgeArchMaxSymDeg: 22.0, gapBridgeMinFg: 0.032, gapBridgeMinRidge: 0.08,
        tangentDockMaxDist: 26.0, tangentDockMinDist: 7.0, tangentDockMinDot: 0.74,
        shadeWidthHigh: 3.05, shadeWidthLow: 2.08, shadeRatio: 1.70, shadeTaperFloor: 1.82,
        shadeMinTaperSlope: 0.014, shadeMaxTaperExtPx: 22.0, shadeSeedMinCoreFg: 0.70, shadeMinLen: 5.0,
        shadeMaxSlantDevDeg: 44.0, shadeOverrideMult: 1.65, shadeWidthMedianPx: 5.0, shadeWidthSigmaPx: 2.2,
        shadeMaxSlope: 0.48, shadeEdgeThrRatio: 0.40, shadeSplineSegPx: 24.0, shadeSplineRoughness: 0.14,
        shadeTipWeightFrac: 0.045, shadeEdgeFitError: 0.55,
        resampleStep: 0.5, cornerCuspAngle2px: 84.0, cornerBendAngle2px: 46.0, cornerBendAngle45px: 38.0,
        cornerSmoothFitErr: 0.72, savgolWindowPx: 5.5, savgolTightWindowPx: 2.5,
        bezierMaxError: 0.90, maxSingleCubicTurnDeg: 135.0
    };
}

function beerLambertUnmixGrid(R, G, B, resid, paperW, den, W, H, sigBg) {
    const N = W * H;
    const rW = new Float32Array(N), gW = new Float32Array(N), bW = new Float32Array(N);
    for (let i = 0; i < N; i++) { const w = paperW[i]; rW[i] = R[i] * w; gW[i] = G[i] * w; bW[i] = B[i] * w; }
    const rNum = gaussianBlur2D(rW, W, H, sigBg), gNum = gaussianBlur2D(gW, W, H, sigBg), bNum = gaussianBlur2D(bW, W, H, sigBg);
    const rFb = gaussianBlur2D(R, W, H, sigBg), gFb = gaussianBlur2D(G, W, H, sigBg), bFb = gaussianBlur2D(B, W, H, sigBg);
    const odR = new Float32Array(N), odG = new Float32Array(N), odB = new Float32Array(N);
    let blueCount = 0;
    const blueR = [], blueG = [], blueB = [];
    for (let i = 0; i < N; i++) {
        const d = den[i];
        const rBg = Math.max(d > 1e-3 ? rNum[i] / d : rFb[i], 0.05);
        const gBg = Math.max(d > 1e-3 ? gNum[i] / d : gFb[i], 0.05);
        const bBg = Math.max(d > 1e-3 ? bNum[i] / d : bFb[i], 0.05);
        const oR = -Math.log(clamp(R[i] / rBg, 0.01, 2.0));
        const oG = -Math.log(clamp(G[i] / gBg, 0.01, 2.0));
        const oB = -Math.log(clamp(B[i] / bBg, 0.01, 2.0));
        odR[i] = oR; odG[i] = oG; odB[i] = oB;
        const rv = resid[i];
        if (rv > 0.045 && rv < 0.42 && (oB - oR) < -0.030 && oR > 0.06 && oR > 1.40 * Math.max(oB, 0.01)) {
            blueCount++;
            if ((i & 3) === 0) { blueR.push(oR); blueG.push(oG); blueB.push(oB); }
        }
    }
    if (blueCount / N <= 0.006 || blueR.length < 15) return { odR, odG, odB, unmixed: null };
    const inkThr = Math.max(samplePercentile(resid, 99.0, 4), 0.14);
    const inkR = [], inkG = [], inkB = [];
    for (let i = 0; i < N; i += 2) if (resid[i] > inkThr && (odB[i] - odR[i]) > -0.015) { inkR.push(odR[i]); inkG.push(odG[i]); inkB.push(odB[i]); }
    if (inkR.length < 20) return { odR, odG, odB, unmixed: null };
    const vInk = [medianArray(inkR), medianArray(inkG), medianArray(inkB)];
    const vBlu = [medianArray(blueR), medianArray(blueG), medianArray(blueB)];
    const nI = Math.max(hypot(vInk[0], vInk[1], vInk[2]), 1e-6), nB = Math.max(hypot(vBlu[0], vBlu[1], vBlu[2]), 1e-6);
    for (let k = 0; k < 3; k++) { vInk[k] /= nI; vBlu[k] /= nB; }
    const dot = clamp(vInk[0] * vBlu[0] + vInk[1] * vBlu[1] + vInk[2] * vBlu[2], -1, 1);
    if (Math.acos(dot) * RAD2DEG < 28.0) return { odR, odG, odB, unmixed: null };
    const denom = Math.max(1 - dot * dot, 1e-6);
    const w0 = (vInk[0] - dot * vBlu[0]) / denom, w1 = (vInk[1] - dot * vBlu[1]) / denom, w2 = (vInk[2] - dot * vBlu[2]) / denom;
    const cInk = new Float32Array(N);
    for (let i = 0; i < N; i++) cInk[i] = w0 * odR[i] + w1 * odG[i] + w2 * odB[i];
    const mC = samplePercentile(cInk, 50, 4), aInk = new Float32Array(N);
    for (let i = 0; i < N; i++) { const c = cInk[i] - mC; aInk[i] = c >= 0 ? (1 - Math.exp(-c)) : c; }
    const mA = samplePercentile(aInk, 50, 4);
    for (let i = 0; i < N; i++) aInk[i] -= mA;
    return { odR, odG, odB, unmixed: aInk };
}

function computeOdWhitenedInk(R, G, B, odR, odG, odB, residLum, paperW, madL) {
    if (madL < 0.022) return null;
    const N = residLum.length, p995 = samplePercentile(residLum, 99.5, 4);
    const loI = Math.max(3.5 * madL, 0.25 * p995, 0.12), hiI = Math.max(loI + 0.08, 0.80 * p995);
    const iR = [], iG = [], iB = [];
    for (let i = 0; i < N; i += 2) {
        if (residLum[i] >= loI && residLum[i] <= hiI && Math.min(R[i], G[i], B[i]) > 0.06) { iR.push(odR[i]); iG.push(odG[i]); iB.push(odB[i]); }
    }
    if (iR.length < 30) return null;
    const vInk = [medianArray(iR), medianArray(iG), medianArray(iB)], vn = hypot(vInk[0], vInk[1], vInk[2]);
    if (vn < 0.08) return null;
    const uAch = 1 / Math.sqrt(3);
    if (Math.acos(clamp(Math.abs((vInk[0] + vInk[1] + vInk[2]) * uAch / vn), 0, 1)) * RAD2DEG < 4.5) return null;
    const pR = [], pG = [], pB = [];
    for (let i = 0; i < N; i += 5) if (paperW[i] > 0.5) { pR.push(odR[i]); pG.push(odG[i]); pB.push(odB[i]); }
    if (pR.length < 100) return null;
    const mR = medianArray(pR), mG = medianArray(pG), mB = medianArray(pB);
    const cov = [[0,0,0],[0,0,0],[0,0,0]], invN = 1.0 / pR.length;
    for (let k = 0; k < pR.length; k++) {
        const d0 = pR[k] - mR, d1 = pG[k] - mG, d2 = pB[k] - mB;
        cov[0][0] += d0 * d0; cov[0][1] += d0 * d1; cov[0][2] += d0 * d2;
        cov[1][1] += d1 * d1; cov[1][2] += d1 * d2; cov[2][2] += d2 * d2;
    }
    for (let r = 0; r < 3; r++) for (let c = r; c < 3; c++) { cov[r][c] *= invN; cov[c][r] = cov[r][c]; }
    const reg = Math.max(1e-5, 0.02 * (cov[0][0] + cov[1][1] + cov[2][2]));
    cov[0][0] += reg; cov[1][1] += reg; cov[2][2] += reg;
    const wSol = solveLinear(cov, vInk);
    let w0 = wSol[0], w1 = wSol[1], w2 = wSol[2];
    if (w0 * vInk[0] + w1 * vInk[1] + w2 * vInk[2] < 0) { w0 = -w0; w1 = -w1; w2 = -w2; }
    const projScale = Math.max((w0 * vInk[0] + w1 * vInk[1] + w2 * vInk[2]) / Math.max((vInk[0] + vInk[1] + vInk[2]) / 3, 1e-4), 1e-4);
    w0 /= projScale; w1 /= projScale; w2 /= projScale;
    const sc = new Float32Array(N);
    for (let i = 0; i < N; i++) sc[i] = w0 * odR[i] + w1 * odG[i] + w2 * odB[i];
    const mSc = samplePercentile(sc, 50, 4), aWh = new Float32Array(N);
    for (let i = 0; i < N; i++) { const s = sc[i] - mSc; aWh[i] = s >= 0 ? (1 - Math.exp(-s)) : s; }
    const { med: medW, mad: madW } = medianAndMad(aWh, 4);
    for (let i = 0; i < N; i++) aWh[i] -= medW;
    if ((samplePercentile(aWh, 98.5, 4) / Math.max(madW, 1e-5)) / Math.max(samplePercentile(residLum, 98.5, 4) / Math.max(madL, 1e-5), 1e-5) < 1.35) return null;
    const ratio = Math.max(samplePercentile(aWh, 99.5, 4), 0.15) / Math.max(p995, 0.15);
    const out = new Float32Array(N), denG = Math.max(1.4 * madL, 0.04);
    for (let i = 0; i < N; i++) {
        const gate = clamp((residLum[i] - 3.6 * madL) / denG, 0, 1);
        out[i] = gate > 0.01 ? Math.max(aWh[i], gate * residLum[i] * ratio) : aWh[i];
    }
    const mO = samplePercentile(out, 50, 4);
    for (let i = 0; i < N; i++) out[i] -= mO;
    return out;
}

function estimateMacroDownscale(R, G, B, gray, W, H, polarity) {
    const N = W * H, inv = new Float32Array(N);
    if (polarity === 'light_on_dark') for (let i = 0; i < N; i++) inv[i] = gray[i];
    else for (let i = 0; i < N; i++) inv[i] = 1.0 - gray[i];
    const sigBg = clamp(Math.max(W, H) * 0.032, 16.0, 42.0);
    const bg0 = gaussianBlur2D(inv, W, H, sigBg);
    const residS = new Float32Array(N);
    for (let i = 0; i < N; i++) residS[i] = inv[i] - bg0[i];
    const stS = medianAndMad(residS, 4);
    for (let i = 0; i < N; i++) residS[i] -= stS.med;
    let bgIt = Float32Array.from(bg0), paperW = new Float32Array(N).fill(1), den = new Float32Array(N).fill(1);
    const diff = new Float32Array(N), invW = new Float32Array(N);
    for (let it = 0; it < 2; it++) {
        for (let i = 0; i < N; i++) diff[i] = inv[i] - bgIt[i];
        const { med, mad } = medianAndMad(diff, 4), thr = med + Math.max(2.8 * mad, 0.06);
        for (let i = 0; i < N; i++) { const w = diff[i] < thr ? 1 : 0; paperW[i] = w; invW[i] = inv[i] * w; }
        const num = gaussianBlur2D(invW, W, H, sigBg);
        den = gaussianBlur2D(paperW, W, H, sigBg);
        for (let i = 0; i < N; i++) if (den[i] > 1e-3) bgIt[i] = num[i] / den[i];
    }
    const rIt = new Float32Array(N);
    for (let i = 0; i < N; i++) rIt[i] = inv[i] - bgIt[i];
    const stIt = medianAndMad(rIt, 4);
    for (let i = 0; i < N; i++) rIt[i] -= stIt.med;
    let resid = stS.mad >= 0.025 ? rIt : residS, mad = medianAndMad(resid, 4).mad, unmixed = false;
    if (polarity === 'dark_on_light') {
        const bl = beerLambertUnmixGrid(R, G, B, rIt, paperW, den, W, H, sigBg);
        if (bl.unmixed) { resid = bl.unmixed; mad = medianAndMad(resid, 4).mad; unmixed = true; }
        else if (mad >= 0.022) { const wh = computeOdWhitenedInk(R, G, B, bl.odR, bl.odG, bl.odB, resid, paperW, mad); if (wh) { resid = wh; mad = medianAndMad(resid, 4).mad; } }
    }
    const inkRef = Math.max(0.5 * samplePercentile(resid, 99.5, 4) + 0.5 * samplePercentile(resid, 98.5, 4), 4.0 * mad, 0.14);
    const sm = gaussianBlur2D(resid, W, H, 1.2), thr = Math.max(4.3 * mad, (unmixed ? 0.30 : 0.32) * inkRef);
    const boldRaw = new Uint8Array(N);
    for (let i = 0; i < N; i++) if (sm[i] > thr) boldRaw[i] = 1;
    const bold = morphOpenCross3(boldRaw, W, H);
    let cnt = 0; for (let i = 0; i < N; i++) if (bold[i]) cnt++;
    if (cnt < 200 || cnt / N > 0.25) return 1.0;
    const edt = distanceTransformL2(bold, W, H), vals = new Float32Array(cnt);
    for (let i = 0, j = 0; i < N; i++) if (bold[i]) vals[j++] = edt[i];
    vals.sort();
    const rP95 = vals[Math.min(cnt - 1, Math.floor(0.95 * (cnt - 1)))];
    return rP95 > 7.5 ? clamp(6.0 / rP95, unmixed ? 0.40 : 0.42, 0.85) : 1.0;
}

function detectPlateRoiSafe(gray, W, H, polarity, margin = 8) {
    const rowMed = new Float32Array(H), colMed = new Float32Array(W);
    const tmpR = new Float32Array(W), tmpC = new Float32Array(H);
    for (let y = 0; y < H; y++) { const ro = y * W; for (let x = 0; x < W; x++) tmpR[x] = gray[ro + x] * 255; tmpR.sort(); rowMed[y] = tmpR[W >> 1]; }
    for (let x = 0; x < W; x++) { for (let y = 0; y < H; y++) tmpC[y] = gray[y * W + x] * 255; tmpC.sort(); colMed[x] = tmpC[H >> 1]; }
    const inner = [];
    for (let y = Math.floor(H * 0.2); y < Math.floor(H * 0.8); y += 2) {
        const ro = y * W;
        for (let x = Math.floor(W * 0.2); x < Math.floor(W * 0.8); x += 2) inner.push(gray[ro + x] * 255);
    }
    const iMed = medianArray(inner), ys = [], xs = [];
    if (polarity === 'light_on_dark') {
        if (!(rowMed[0] > iMed + 42 || rowMed[H - 1] > iMed + 42 || colMed[0] > iMed + 42 || colMed[W - 1] > iMed + 42)) return [0, 0, W, H];
        const thr = Math.min(95.0, iMed + 45.0);
        for (let y = 0; y < H; y++) if (rowMed[y] < thr) ys.push(y);
        for (let x = 0; x < W; x++) if (colMed[x] < thr) xs.push(x);
    } else {
        if (!(rowMed[0] < iMed - 42 || rowMed[H - 1] < iMed - 42 || colMed[0] < iMed - 42 || colMed[W - 1] < iMed - 42)) return [0, 0, W, H];
        const thr = Math.max(135.0, iMed - 45.0);
        for (let y = 0; y < H; y++) if (rowMed[y] > thr) ys.push(y);
        for (let x = 0; x < W; x++) if (colMed[x] > thr) xs.push(x);
    }
    if (ys.length > H * 0.45 && xs.length > W * 0.45) {
        const y0 = Math.max(0, ys[0] + (ys[0] > 0 ? margin : 0));
        const y1 = Math.min(H, ys[ys.length - 1] + 1 - (ys[ys.length - 1] < H - 1 ? margin : 0));
        const x0 = Math.max(0, xs[0] + (xs[0] > 0 ? margin : 0));
        const x1 = Math.min(W, xs[xs.length - 1] + 1 - (xs[xs.length - 1] < W - 1 ? margin : 0));
        if ((x1 - x0) > 40 && (y1 - y0) > 40) return [x0, y0, x1, y1];
    }
    return [0, 0, W, H];
}







function scoreCandidateMaskConsensus(mask1, bold1, persMap, coreSkel, W, H) {
    const N = W * H;
    let anyM = 0; for (let i = 0; i < N; i++) if (mask1[i]) { anyM = 1; break; }
    if (!anyM) return -1e9;
    const skel = skeletonizeZhangSuen(mask1, W, H);
    let skCnt = 0; for (let i = 0; i < N; i++) if (skel[i]) skCnt++;
    if (skCnt < 6) return -1e9;
    const skDil = dilateBinary(skel, W, H, 2);
    let lostCore = 0; for (let i = 0; i < N; i++) if (coreSkel[i] && !skDil[i]) lostCore++;
    const chainMask = new Uint8Array(N), juncMask = new Uint8Array(N), endMask = new Uint8Array(N);
    for (let y = 1; y < H - 1; y++) {
        const ro = y * W;
        for (let x = 1; x < W - 1; x++) {
            const idx = ro + x; if (!skel[idx]) continue;
            const d = skel[idx - W - 1] + skel[idx - W] + skel[idx - W + 1] + skel[idx - 1] + skel[idx + 1] + skel[idx + W - 1] + skel[idx + W] + skel[idx + W + 1];
            if (d <= 2) chainMask[idx] = 1; if (d >= 3) juncMask[idx] = 1; if (d === 1) endMask[idx] = 1;
        }
    }
    const juncDil = dilateBinary(juncMask, W, H, 1), boldDil = dilateBinary(bold1, W, H, 2);
    const cc = connectedComponentsWithStats(chainMask, W, H, 8);
    const buckets = Array.from({ length: cc.numLabels }, () => []);
    for (let i = 0; i < N; i++) { const l = cc.labels[i]; if (l > 0) buckets[l].push(i); }
    let smoothReward = 0, nSpurs = 0, noisePen = 0, validOpenEnds = 0;
    for (let l = 1; l < cc.numLabels; l++) {
        const pix = buckets[l], m = pix.length; if (m === 0) continue;
        let pSum = 0, touchesJ = false, nFreeE = 0, hasFreeEnd = false, boldHits = 0;
        for (let k = 0; k < m; k++) {
            const idx = pix[k]; pSum += persMap[idx];
            if (juncDil[idx]) touchesJ = true;
            if (endMask[idx]) { hasFreeEnd = true; if (!boldDil[idx]) nFreeE++; }
            if (boldDil[idx]) boldHits++;
        }
        const pMean = pSum / m, isBold = (boldHits / m) > 0.55, L = m * 1.12;
        if (touchesJ && hasFreeEnd && !isBold && L < 15.0) { nSpurs++; continue; }
        if (!touchesJ && !isBold && L < 26.0 && pMean < 0.65) { noisePen += 12.0 + 1.8 * L * (1.1 - pMean); continue; }
        let meanK = 0.06;
        if (m >= 9 && m <= 600) {
            const pset = new Set(pix); let stP = pix[0];
            for (let k = 0; k < m; k++) {
                const idx = pix[k], y = (idx / W) | 0, x = idx - y * W; let nb = 0;
                for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) if ((dx || dy) && pset.has((y + dy) * W + (x + dx))) nb++;
                if (nb <= 1) { stP = idx; break; }
            }
            const ord = [stP], vis = new Set([stP]), dirs = [[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1]];
            let cur = stP;
            while (true) {
                const y0 = (cur / W) | 0, x0 = cur - y0 * W; let nxt = -1;
                for (let d = 0; d < 8; d++) { const q = (y0 + dirs[d][1]) * W + (x0 + dirs[d][0]); if (pset.has(q) && !vis.has(q)) { nxt = q; break; } }
                if (nxt < 0) break; vis.add(nxt); ord.push(nxt); cur = nxt;
            }
            if (ord.length >= 9) {
                const kSt = 3; let angSum = 0, angCnt = 0;
                for (let k = kSt; k < ord.length - kSt; k++) {
                    const i0 = ord[k - kSt], i1 = ord[k], i2 = ord[k + kSt];
                    const v1x = (i1 % W) - (i0 % W), v1y = ((i1 / W) | 0) - ((i0 / W) | 0);
                    const v2x = (i2 % W) - (i1 % W), v2y = ((i2 / W) | 0) - ((i1 / W) | 0);
                    angSum += Math.acos(clamp((v1x * v2x + v1y * v2y) / (Math.max(hypot(v1x, v1y), 1e-6) * Math.max(hypot(v2x, v2y), 1e-6)), -1, 1));
                    angCnt++;
                }
                if (angCnt > 0) meanK = (angSum / angCnt) / (kSt * 1.1);
            }
        }
        if (!isBold && pMean < 0.55 && meanK > 0.125) { noisePen += 1.6 * L; continue; }
        smoothReward += L * (1.0 + 0.25 * Math.min(L / 65.0, 1.0)) * Math.exp(-4.0 * meanK) * (0.55 + 0.45 * pMean);
        validOpenEnds += nFreeE;
    }
    return smoothReward - 3.5 * lostCore - 8.5 * validOpenEnds - 18.0 * nSpurs - noisePen;
}



function detectInkPolarityRobust(rgba, origW, origH) {
    const stP = Math.max(1, Math.floor(Math.max(origW, origH) / 220));
    const y0 = Math.floor(origH * 0.12), y1 = Math.max(y0 + 1, Math.floor(origH * 0.88));
    const x0 = Math.floor(origW * 0.12), x1 = Math.max(x0 + 1, Math.floor(origW * 0.88));
    const ny = Math.ceil((y1 - y0) / stP), nx = Math.ceil((x1 - x0) / stP);
    const gArr = new Float32Array(ny * nx), mArr = new Float32Array(ny * nx);
    let cnt = 0;
    for (let y = y0; y < y1; y += stP) {
        const ro = y * origW;
        for (let x = x0; x < x1; x += stP) {
            const p = (ro + x) * 4;
            const r = rgba[p], g = rgba[p + 1], b = rgba[p + 2];
            gArr[cnt] = 0.299 * r + 0.587 * g + 0.114 * b;
            mArr[cnt] = r >= g ? (r >= b ? r : b) : (g >= b ? g : b);
            cnt++;
        }
    }
    if (cnt === 0) return 'dark_on_light';
    const gs = gArr.subarray(0, cnt), ms = mArr.subarray(0, cnt);
    gs.sort(); ms.sort();
    const pctS = (arr, pct) => {
        const pos = clamp((pct / 100.0) * (cnt - 1), 0, cnt - 1);
        const k0 = Math.floor(pos), k1 = Math.ceil(pos);
        return arr[k0] + (pos - k0) * (arr[k1] - arr[k0]);
    };
    const p02 = pctS(gs, 0.2), p05 = pctS(gs, 0.5), p1 = pctS(gs, 1.0), p50 = pctS(gs, 50.0);
    const p99 = pctS(gs, 99.0), p995 = pctS(gs, 99.5), p998 = pctS(gs, 99.8);
    const m50 = pctS(ms, 50.0), m99 = pctS(ms, 99.0), m995 = pctS(ms, 99.5), m998 = pctS(ms, 99.8);
    const darkTail = 0.5 * ((p50 - p05) + (p50 - p1));
    const lightTail = Math.max(0.5 * ((p995 - p50) + (p99 - p50)), 0.5 * ((m995 - m50) + (m99 - m50)));
    const darkExt = p50 - p02;
    const lightExt = Math.max(p998 - p50, m998 - m50);
    if (p50 >= 165.0) return 'dark_on_light';
    if (Math.max(darkTail, lightTail) < 15.0) {
        if (Math.max(darkExt, lightExt) >= 22.0) {
            return (p50 < 140.0 && lightExt > 1.25 * darkExt) ? 'light_on_dark' : 'dark_on_light';
        }
        return p50 < 95.0 ? 'light_on_dark' : 'dark_on_light';
    }
    return (p50 < 145.0 && lightTail > 1.25 * darkTail) ? 'light_on_dark' : 'dark_on_light';
}

function suppressVerticalLaidRibs1x(resid, mad0, W, H) {
    if (H < 120 || W < 80 || mad0 < 0.008) return { resid: Float32Array.from(resid), didRibs: false, varRatio: 0.0 };
    const N = W * H;
    const hiCap = Math.max(2.2 * mad0, 0.045), loCap = -Math.max(3.0 * mad0, 0.06);
    const clamped = new Float32Array(N);
    for (let i = 0; i < N; i++) clamped[i] = clamp(resid[i], loCap, hiCap);
    const sigX = clamp(W * 0.045, 10.0, 26.0);
    const winY = clamp(Math.round(H * 0.44), 85, 210) | 1;
    const ribMap = new Float32Array(N);

    if (winY >= H - 8) {
        const colP = new Float64Array(W), colBuf = new Float32Array(H);
        const k45 = Math.floor(0.45 * (H - 1));
        for (let x = 0; x < W; x++) {
            for (let y = 0; y < H; y++) colBuf[y] = clamped[y * W + x];
            colBuf.sort();
            colP[x] = colBuf[k45];
        }
        const baseX = gaussian1D(colP, sigX);
        const rib1D = new Float32Array(W);
        for (let x = 0; x < W; x++) rib1D[x] = colP[x] - baseX[x];
        for (let y = 0; y < H; y++) ribMap.set(rib1D, y * W);
    } else {
        const nAnc = Math.max(3, Math.round(H / (winY * 0.48)) + 1);
        const ys = new Float64Array(nAnc);
        for (let ai = 0; ai < nAnc; ai++) ys[ai] = (ai * (H - 1)) / (nAnc - 1);
        const half = winY >> 1;
        const anchors = new Array(nAnc);
        const colBuf = new Float32Array(winY + 2);
        for (let ai = 0; ai < nAnc; ai++) {
            const yc = Math.round(ys[ai]), y0 = Math.max(0, yc - half), y1 = Math.min(H, yc + half + 1), lenY = y1 - y0;
            const k45 = Math.floor(0.45 * (lenY - 1)), colP = new Float64Array(W);
            const subBuf = colBuf.subarray(0, lenY);
            for (let x = 0; x < W; x++) {
                for (let y = y0, j = 0; y < y1; y++, j++) subBuf[j] = clamped[y * W + x];
                subBuf.sort();
                colP[x] = subBuf[k45];
            }
            const baseX = gaussian1D(colP, sigX), anc = new Float32Array(W);
            for (let x = 0; x < W; x++) anc[x] = colP[x] - baseX[x];
            anchors[ai] = anc;
        }
        let seg = 0;
        for (let y = 0; y < H; y++) {
            while (seg < nAnc - 2 && y > ys[seg + 1]) seg++;
            const f = (y - ys[seg]) / Math.max(ys[seg + 1] - ys[seg], 1e-6);
            const a0 = anchors[seg], a1 = anchors[seg + 1], ro = y * W;
            for (let x = 0; x < W; x++) ribMap[ro + x] = a0[x] + f * (a1[x] - a0[x]);
        }
    }

    let meanR = 0; for (let i = 0; i < N; i++) meanR += ribMap[i]; meanR /= N;
    let varR = 0; for (let i = 0; i < N; i++) { const d = ribMap[i] - meanR; varR += d * d; }
    const ribStd = Math.sqrt(varR / N);
    const varRatio = (ribStd / Math.max(mad0, 1e-5)) ** 2;
    if (varRatio < 0.09 || ribStd < 0.0045) return { resid: Float32Array.from(resid), didRibs: false, varRatio };

    const out = new Float32Array(N);
    for (let i = 0; i < N; i++) {
        const v = resid[i], gate = clamp((0.30 - v) / 0.12, 0, 1);
        out[i] = v - ribMap[i] * gate;
    }
    const medOut = samplePercentile(out, 50, 4);
    for (let i = 0; i < N; i++) out[i] -= medOut;
    return { resid: out, didRibs: true, varRatio };
}

function extractPaperInkAndMaskV25(rgba, origW, origH, cfg, reportProgress, hairSens = 0, opts = null) {
    const isLocalRoi = !!(opts && opts.isLocalRoi);
    const sensMult = Math.pow(2.0, -clamp(hairSens || 0, -50, 100) / 100.0);
    reportProgress(5, `Stage 1/5: Normalizing working resolution (cap=${cfg.workSize || 'Full'}, sens=${hairSens >= 0 ? '+' : ''}${hairSens}) & polarity...`);
    const polarity = (opts && opts.forcedPolarity) ? opts.forcedPolarity : detectInkPolarityRobust(rgba, origW, origH);
    const maxDim = Math.max(origW, origH);
    let Ww = origW, Hw = origH;
    if (cfg.workSize > 0 && maxDim > cfg.workSize) {
        const sc = cfg.workSize / maxDim;
        Ww = Math.max(64, Math.round(origW * sc)); Hw = Math.max(64, Math.round(origH * sc));
    }
    let imgW = resizeAreaRGB(rgba, origW, origH, Ww, Hw);
    if (cfg.workSize > 0 && !isLocalRoi) {
        const macroS = estimateMacroDownscale(imgW.R, imgW.G, imgW.B, imgW.gray, Ww, Hw, polarity);
        if (macroS < 0.96) {
            Ww = Math.max(64, Math.round(Ww * macroS)); Hw = Math.max(64, Math.round(Hw * macroS));
            imgW = resizeAreaRGB(rgba, origW, origH, Ww, Hw);
        }
    }
    const workToOrig = origW / Ww;
    const roi = isLocalRoi ? [0, 0, Ww, Hw] : detectPlateRoiSafe(imgW.gray, Ww, Hw, polarity, cfg.plateMargin);
    const [rx0, ry0, rx1, ry1] = roi, W = rx1 - rx0, H = ry1 - ry0, N = W * H;
    const R = new Float32Array(N), G = new Float32Array(N), B = new Float32Array(N), gray = new Float32Array(N);
    for (let y = 0; y < H; y++) {
        const sRo = (ry0 + y) * Ww + rx0, dRo = y * W;
        for (let x = 0; x < W; x++) { R[dRo + x] = imgW.R[sRo + x]; G[dRo + x] = imgW.G[sRo + x]; B[dRo + x] = imgW.B[sRo + x]; gray[dRo + x] = imgW.gray[sRo + x]; }
    }

    reportProgress(10, `Stage 1/5: Background estimation & optical unmixing (${W}x${H}, ${polarity})...`);
    const inv = new Float32Array(N);
    if (polarity === 'light_on_dark') for (let i = 0; i < N; i++) inv[i] = Math.max(R[i], G[i], B[i]);
    else for (let i = 0; i < N; i++) inv[i] = 1.0 - gray[i];

    const sigBg = clamp(Math.max(W, H) * 0.032, 16.0, 42.0);
    let bg = gaussianBlur2D(inv, W, H, sigBg), paperW = new Float32Array(N).fill(1), den = new Float32Array(N).fill(1);
    const diff = new Float32Array(N), invW = new Float32Array(N);
    for (let it = 0; it < 3; it++) {
        for (let i = 0; i < N; i++) diff[i] = inv[i] - bg[i];
        const { med, mad } = medianAndMad(diff, 4), thr = med + Math.max(2.8 * mad, 0.06);
        for (let i = 0; i < N; i++) { const w = diff[i] < thr ? 1 : 0; paperW[i] = w; invW[i] = inv[i] * w; }
        const num = gaussianBlur2D(invW, W, H, sigBg); den = gaussianBlur2D(paperW, W, H, sigBg);
        for (let i = 0; i < N; i++) if (den[i] > 1e-3) bg[i] = num[i] / den[i];
    }
    let resid = new Float32Array(N);
    for (let i = 0; i < N; i++) resid[i] = inv[i] - bg[i];
    let st0 = medianAndMad(resid, 4);
    for (let i = 0; i < N; i++) resid[i] -= st0.med;
    let mad0 = st0.mad;

    // 2. Exact 2D FFT periodic weave notch + fast patch-NLM denoiser (triggers only on canvas/linen weave)
    let didNotch = false;
    if (mad0 >= 0.060) {
        reportProgress(14, 'Stage 1/5: 2D FFT weave notch & patch denoising...');
        const notchRes = autoFftWeaveNotch(resid, mad0, W, H);
        if (notchRes.didNotch) {
            resid = notchRes.resid;
            mad0 = medianAndMad(resid, 4).mad;
            didNotch = true;
        }
    }

    // 3. Beer-Lambert blue grid unmixing OR 3D Optical Density covariance whitening
    let blueSuppressed = false, odWhitened = false;
    if (polarity === 'dark_on_light') {
        const bl = beerLambertUnmixGrid(R, G, B, resid, paperW, den, W, H, sigBg);
        if (bl.unmixed) { resid = bl.unmixed; mad0 = medianAndMad(resid, 4).mad; blueSuppressed = true; }
        else if (!didNotch && mad0 >= 0.022) {
            const wh = computeOdWhitenedInk(R, G, B, bl.odR, bl.odG, bl.odB, resid, paperW, mad0);
            if (wh) { resid = wh; mad0 = medianAndMad(resid, 4).mad; odWhitened = true; }
        }
    }

    // 4a. Adaptive vertical laid-paper rib suppression (catches kraft/laid vertical stripes without harming clean paper)
    let residForLine = resid, roughPaper = (mad0 > 0.042), laidRibSuppressed = false, madLine = mad0;
    if (!didNotch && !odWhitened) {
        const ribRes = suppressVerticalLaidRibs1x(resid, mad0, W, H);
        if (ribRes.didRibs) {
            residForLine = ribRes.resid;
            madLine = medianAndMad(residForLine, 4).mad;
            laidRibSuppressed = true;
            reportProgress(16, `Stage 1/5: Laid-paper vertical ribs suppressed (${Math.round(ribRes.varRatio * 100)}% paper var)...`);
        }
    }

    // 4b. Tilt-aware faint horizontal ruled-line suppression (-1.8..+1.8 deg)
    if (polarity === 'dark_on_light' && !roughPaper && !didNotch && !odWhitened && W >= 240) {
        reportProgress(18, 'Stage 1/5: Tilt-aware faint ruled-line suppression...');
        residForLine = suppressRuledLinesTiltAware1x(residForLine, madLine, W, H);
        madLine = medianAndMad(residForLine, 4).mad;
    }

    const inkRef = Math.max(0.5 * samplePercentile(resid, 99.5, 4) + 0.5 * samplePercentile(resid, 98.5, 4), 4.0 * madLine, 0.14);
    const invInkRef = 1.0 / Math.max(inkRef, 0.15), madNorm = madLine * invInkRef;
    const fg1Raw = new Float32Array(N), fg1Line = new Float32Array(N), fg1Log = new Float32Array(N);
    const invLog07 = 1.0 / Math.log1p(1.0 / 0.07);
    for (let i = 0; i < N; i++) {
        fg1Raw[i] = clamp(resid[i] * invInkRef, 0, 1);
        const fl = clamp(residForLine[i] * invInkRef, 0, 1);
        fg1Line[i] = fl; fg1Log[i] = Math.min(Math.log1p(fl / 0.07) * invLog07, 0.65);
    }
    const fg1Sm = gaussianBlur2D(fg1Raw, W, H, 1.0), bold1S = new Uint8Array(N), bold1W = new Uint8Array(N);
    const b1SThr = Math.max(0.32, 4.4 * madNorm), b1WThr = Math.max(0.21, 3.1 * madNorm);
    for (let i = 0; i < N; i++) { if (fg1Sm[i] > b1SThr) bold1S[i] = 1; if (fg1Sm[i] > b1WThr) bold1W[i] = 1; }

    reportProgress(21, 'Stage 1/5: Multi-scale anisotropic Hessian & percolation-cliff search...');
    const rHess1 = computeHessianRidgeContinuous(fg1Log, W, H, (blueSuppressed || didNotch) ? [0.85, 1.35, 1.95] : [0.65, 1.05, 1.55]);
    const bgCap = Math.max(0.05, 2.5 * madNorm), bgHess = [];
    for (let i = 0; i < N; i += 2) if (fg1Line[i] < bgCap && rHess1[i] > 1e-6) bgHess.push(rHess1[i]);
    let rNoise1 = 0.038;
    if (bgHess.length > 100) { bgHess.sort((a, b) => a - b); rNoise1 = bgHess[Math.floor(bgHess.length * 0.95)]; }

    const tmpS = new Uint8Array(N), tmpW = new Uint8Array(N);
    function buildHessMask1x(tau) {
        const rs = Math.max(0.068, 2.05 * rNoise1) * tau, rw = Math.max(0.032, 1.02 * rNoise1) * tau;
        const fs = Math.max(0.050, 2.55 * madNorm) * tau, fw = Math.max(0.022, 1.20 * madNorm) * tau;
        for (let i = 0; i < N; i++) {
            tmpS[i] = (bold1S[i] || (rHess1[i] > rs && fg1Line[i] > fs)) ? 1 : 0;
            tmpW[i] = (bold1W[i] || (rHess1[i] > rw && fg1Line[i] > fw)) ? 1 : 0;
        }
        const cc = connectedComponentsWithStats(tmpW, W, H, 8), hasS = new Uint8Array(cc.numLabels), keepL = new Uint8Array(cc.numLabels);
        for (let i = 0; i < N; i++) if (tmpS[i]) hasS[cc.labels[i]] = 1;
        let nSm = 0;
        for (let l = 1; l < cc.numLabels; l++) {
            if (!hasS[l]) continue;
            const area = cc.areas[l], sp = Math.max(cc.widths[l], cc.heights[l]);
            if (area < 45 && sp < 18) nSm++;
            if (area >= 11 && sp >= 7) keepL[l] = 1;
        }
        const mOut = new Uint8Array(N); let fgCnt = 0;
        for (let i = 0; i < N; i++) if (keepL[cc.labels[i]]) { mOut[i] = 1; fgCnt++; }
        return { mask: mOut, nSm, fgFrac: fgCnt / N };
    }
    const hiRef = buildHessMask1x(1.85);
    let loH = 0.45, hiH = 1.85;
    for (let st = 0; st < 6; st++) {
        const mt = 0.5 * (loH + hiH), r = buildHessMask1x(mt);
        if (r.nSm > Math.max(18, 3.0 * hiRef.nSm + 10) || r.fgFrac > Math.min(0.24, hiRef.fgFrac * 2.2 + 0.04)) loH = mt; else hiH = mt;
    }
    const candEntries = [];
    for (const mult of [0.90, 1.05, 1.24, 1.50]) { const tv = clamp(hiH * mult, 0.42, 2.20); candEntries.push({ fam: 'hess', pval: tv, mask: buildHessMask1x(tv).mask }); }

    // Unlock 32-angle directional stick coherence bank on rough paper, laid-ribbed paper, or boosted hairline sensitivity
    let zDirVol = null, nAngVol = 32, stickCache = null;
    const enableStickBank = (mad0 > 0.030 || laidRibSuppressed || hairSens > 0);
    if (enableStickBank) {
        reportProgress(27, `Stage 1/5: Exact 32-angle stick coherence bank (${getStickGpu() ? 'WebGL2 GPU' : 'CPU'})...`);
        const sb = computeOrientedStickBank1x(residForLine, madLine, W, H, 32);
        zDirVol = sb.zDirVol; nAngVol = sb.nAng; stickCache = sb;
        if (mad0 > 0.030) {
            const { zLine1, zRaw1, isRidge1 } = sb;
            const resid1Loc = gaussianBlur2D(residForLine, W, H, 0.9);
            const locInkMin = didNotch ? (0.35 * madLine) : -1.0;
            const zRawSMin = didNotch ? 1.65 : 1.48, zRawWMin = didNotch ? 1.35 : 1.02;
            function buildStickMask1x(zm) {
                const zs = (didNotch ? 4.8 : 5.4) * zm, zw = (didNotch ? 2.25 : 2.42) * zm;
                for (let i = 0; i < N; i++) {
                    const okLoc = resid1Loc[i] > locInkMin;
                    tmpS[i] = (bold1S[i] || (isRidge1[i] && zLine1[i] > zs && zRaw1[i] > zRawSMin && okLoc)) ? 1 : 0;
                    tmpW[i] = (bold1W[i] || (isRidge1[i] && zLine1[i] > zw && zRaw1[i] > zRawWMin && okLoc)) ? 1 : 0;
                }
                const cc = connectedComponentsWithStats(tmpW, W, H, 8), hasS = new Uint8Array(cc.numLabels), bCnt = new Int32Array(cc.numLabels), keepL = new Uint8Array(cc.numLabels);
                for (let i = 0; i < N; i++) { const l = cc.labels[i]; if (tmpS[i]) hasS[l] = 1; if (bold1S[i]) bCnt[l]++; }
                let nSm = 0;
                for (let l = 1; l < cc.numLabels; l++) {
                    if (!hasS[l]) continue;
                    const area = cc.areas[l], sp = Math.max(cc.widths[l], cc.heights[l]);
                    if (bCnt[l] >= 12) { if (area >= 10 && sp >= 7) keepL[l] = 1; }
                    else { if (area < 45 && sp < 26) nSm++; if (area >= 14 && sp >= 24) keepL[l] = 1; }
                }
                const mOut = new Uint8Array(N); let fgCnt = 0;
                for (let i = 0; i < N; i++) if (keepL[cc.labels[i]]) { mOut[i] = 1; fgCnt++; }
                return { mask: mOut, nSm, fgFrac: fgCnt / N };
            }
            const sHiRef = buildStickMask1x(1.50);
            let loS = 0.55, hiS = 1.50;
            for (let st = 0; st < 6; st++) {
                const ms = 0.5 * (loS + hiS), r = buildStickMask1x(ms);
                if (r.nSm > Math.max(12, 2.8 * sHiRef.nSm + 8) || r.fgFrac > Math.min(0.24, sHiRef.fgFrac * 2.2 + 0.04)) loS = ms; else hiS = ms;
            }
            for (const mult of [0.90, 1.02, 1.18]) { const zv = clamp(hiS * mult, 0.55, 1.65); candEntries.push({ fam: 'stick', pval: zv, mask: buildStickMask1x(zv).mask }); }
        }
    }

    reportProgress(35, 'Stage 1/5: Spatial persistence consensus & 2x bicubic subpixel mask...');
    const pers1 = new Float32Array(N), pers1Raw = new Float32Array(N), invC = 1.0 / candEntries.length;
    for (let c = 0; c < candEntries.length; c++) {
        const mk = candEntries[c].mask, md = dilateBinary(mk, W, H, 1);
        for (let i = 0; i < N; i++) { if (md[i]) pers1[i] += invC; if (mk[i]) pers1Raw[i] += invC; }
    }
    const coreMask1 = new Uint8Array(N);
    for (let i = 0; i < N; i++) if (pers1Raw[i] >= 0.65 || bold1S[i]) coreMask1[i] = 1;
    const coreSkel1 = skeletonizeZhangSuen(coreMask1, W, H);
    let bestScore = -1e18, winFam = 'hess', winParam = 1.0;
    for (let c = 0; c < candEntries.length; c++) {
        const sc = scoreCandidateMaskConsensus(candEntries[c].mask, bold1S, pers1, coreSkel1, W, H);
        if (sc > bestScore) { bestScore = sc; winFam = candEntries[c].fam; winParam = candEntries[c].pval; }
    }

    const S = cfg.upscale, W2 = W * S, H2 = H * S, N2 = W2 * H2;
    const resid2 = resizeBicubicF32(resid, W, H, W2, H2), residLine2 = resizeBicubicF32(residForLine, W, H, W2, H2);
    const fg2Raw = new Float32Array(N2), fg2Line = new Float32Array(N2);
    for (let i = 0; i < N2; i++) { fg2Raw[i] = clamp(resid2[i] * invInkRef, 0, 1); fg2Line[i] = clamp(residLine2[i] * invInkRef, 0, 1); }
    const pers2 = resizeBilinearF32(pers1, W, H, W2, H2);
    const core1F = new Float32Array(N); for (let i = 0; i < N; i++) core1F[i] = coreMask1[i];
    const core2F = resizeBilinearF32(core1F, W, H, W2, H2), core2 = new Uint8Array(N2);
    for (let i = 0; i < N2; i++) if (core2F[i] > 0.5) core2[i] = 1;

    const minArea2 = cfg.minCcArea * S * S, minSpan2 = cfg.minCcSpan * S;
    let mask2 = new Uint8Array(N2), ridge2 = new Float32Array(N2);

    if (winFam === 'stick' && stickCache) {
        const zLine2 = resizeBicubicF32(stickCache.zLine1, W, H, W2, H2), zRaw2 = resizeBicubicF32(stickCache.zRaw1, W, H, W2, H2);
        const sin2A = new Float32Array(N), cos2A = new Float32Array(N);
        for (let i = 0; i < N; i++) { sin2A[i] = Math.sin(2 * stickCache.bestAng1x[i]); cos2A[i] = Math.cos(2 * stickCache.bestAng1x[i]); }
        const sin2A2 = resizeBilinearF32(sin2A, W, H, W2, H2), cos2A2 = resizeBilinearF32(cos2A, W, H, W2, H2), isRidge2 = new Uint8Array(N2);
        for (let y = 0; y < H2; y++) {
            const ro = y * W2;
            for (let x = 0; x < W2; x++) {
                const idx = ro + x, ang = 0.5 * Math.atan2(sin2A2[idx], cos2A2[idx]), nx = -Math.sin(ang) * S, ny = Math.cos(ang) * S, zc = zLine2[idx];
                const zp1 = bilinearSampleClamped(zLine2, W2, H2, x + nx, y + ny), zm1 = bilinearSampleClamped(zLine2, W2, H2, x - nx, y - ny);
                const zp2 = bilinearSampleClamped(zLine2, W2, H2, x + 1.8 * nx, y + 1.8 * ny), zm2 = bilinearSampleClamped(zLine2, W2, H2, x - 1.8 * nx, y - 1.8 * ny);
                if (zc >= 0.86 * Math.max(zp1, zm1) && zc >= Math.min(zp2, zm2)) isRidge2[idx] = 1;
            }
        }
        const resid2Bold = resizeBicubicF32(gaussianBlur2D(resid, W, H, 1.15), W, H, W2, H2);
        const resid2Loc = resizeBicubicF32(gaussianBlur2D(residForLine, W, H, 0.9), W, H, W2, H2);
        let boldSThr = Math.max(4.1 * mad0, 0.30 * inkRef), boldWThr = Math.max(2.9 * mad0, 0.19 * inkRef);
        const zMult2x = clamp(winParam, 1.00, 1.55) * sensMult;
        let zSThr = (didNotch ? 4.8 : 5.4) * zMult2x, zWThr = (didNotch ? 2.25 : 2.42) * zMult2x;
        const zRawSMin = didNotch ? 1.65 : 1.48, zRawWMin = didNotch ? 1.35 : 1.02;
        const locInkMin = didNotch ? (0.35 * mad0) : -1.0;
        const isoHairSpan2 = Math.max(minSpan2, 34.0 * S), s2 = new Uint8Array(N2), w2 = new Uint8Array(N2);
        for (let g = 0; g < 5; g++) {
            for (let i = 0; i < N2; i++) {
                const okLoc = resid2Loc[i] > locInkMin;
                s2[i] = (resid2Bold[i] > boldSThr || (isRidge2[i] && zLine2[i] > zSThr && zRaw2[i] > zRawSMin && okLoc)) ? 1 : 0;
                w2[i] = (resid2Bold[i] > boldWThr || (isRidge2[i] && zLine2[i] > zWThr && zRaw2[i] > zRawWMin && okLoc)) ? 1 : 0;
            }
            const cc = connectedComponentsWithStats(w2, W2, H2, 8), hasS = new Uint8Array(cc.numLabels), bCnt = new Int32Array(cc.numLabels), keep = new Uint8Array(cc.numLabels);
            for (let i = 0; i < N2; i++) { const l = cc.labels[i]; if (s2[i]) hasS[l] = 1; if (resid2Bold[i] > boldSThr) bCnt[l]++; }
            for (let l = 1; l < cc.numLabels; l++) {
                if (!hasS[l]) continue;
                const area = cc.areas[l], sp = Math.max(cc.widths[l], cc.heights[l]);
                if (bCnt[l] >= 14 * S * S) { if (area >= minArea2 * 0.6 && sp >= minSpan2 * 0.7) keep[l] = 1; }
                else if (area >= minArea2 * 0.55 && sp >= isoHairSpan2) {
                    const y0 = cc.tops[l], x0 = cc.lefts[l], bh = cc.heights[l], bw = cc.widths[l]; let pkZ = -1e9;
                    for (let yy = y0; yy < y0 + bh; yy++) { const ro = yy * W2; for (let xx = x0; xx < x0 + bw; xx++) if (cc.labels[ro + xx] === l && zLine2[ro + xx] > pkZ) pkZ = zLine2[ro + xx]; }
                    if (pkZ >= 6.7 * zMult2x || (sp >= 65.0 * S && pkZ >= 5.5 * zMult2x)) keep[l] = 1;
                }
            }
            let fgCnt = 0; for (let i = 0; i < N2; i++) { mask2[i] = keep[cc.labels[i]]; fgCnt += mask2[i]; }
            if (fgCnt / N2 <= 0.26) break;
            zSThr += 1.3; zWThr += 0.9; boldSThr *= 1.18; boldWThr *= 1.18;
        }
        for (let i = 0; i < N2; i++) ridge2[i] = clamp(zLine2[i] / 8.0, 0, 1);
        roughPaper = true;
    } else {
        const fg2Sm = gaussianBlur2D(fg2Raw, W2, H2, 1.5), fg2ForHess = new Float32Array(N2);
        for (let i = 0; i < N2; i++) fg2ForHess[i] = Math.min(Math.log1p(Math.max(fg2Line[i], 0) / 0.07) * invLog07, 0.65);
        const rHess2 = computeHessianRidgeContinuous(fg2ForHess, W2, H2, (blueSuppressed || didNotch) ? [0.85 * S, 1.35 * S, 1.95 * S] : [0.65 * S, 1.05 * S, 1.55 * S]);
        const bgH2 = []; for (let i = 0; i < N2; i += 4) if (fg2Line[i] < bgCap && rHess2[i] > 1e-6) bgH2.push(rHess2[i]);
        let rNoise2 = 0.038; if (bgH2.length > 100) { bgH2.sort((a, b) => a - b); rNoise2 = bgH2[Math.floor(bgH2.length * 0.95)]; }
        let boldSThr = Math.max(0.32, 4.4 * madNorm), boldWThr = Math.max(0.21, 3.1 * madNorm);
        const tau2x = clamp(winParam, (madLine < 0.030 && !odWhitened) ? 0.96 : 0.85, 1.65) * sensMult;
        let rSThr = Math.max(0.068, 2.05 * rNoise2) * tau2x, rWThr = Math.max(0.032, 1.02 * rNoise2) * tau2x;
        let hfSThr = Math.max(0.050, 2.55 * madNorm) * tau2x, hfWThr = Math.max(0.022, 1.20 * madNorm) * tau2x;

        // Long-range 32-angle directional stick coherence rescue for faint hairlines on laid/textured paper or high sensitivity
        let zLine2H = null, zRaw2H = null, isRidge2H = null;
        if (stickCache && (laidRibSuppressed || hairSens > 0)) {
            zLine2H = resizeBicubicF32(stickCache.zLine1, W, H, W2, H2);
            zRaw2H = resizeBicubicF32(stickCache.zRaw1, W, H, W2, H2);
            const sin2A = new Float32Array(N), cos2A = new Float32Array(N);
            for (let i = 0; i < N; i++) { sin2A[i] = Math.sin(2 * stickCache.bestAng1x[i]); cos2A[i] = Math.cos(2 * stickCache.bestAng1x[i]); }
            const sin2A2 = resizeBilinearF32(sin2A, W, H, W2, H2), cos2A2 = resizeBilinearF32(cos2A, W, H, W2, H2);
            isRidge2H = new Uint8Array(N2);
            for (let y = 0; y < H2; y++) {
                const ro = y * W2;
                for (let x = 0; x < W2; x++) {
                    const idx = ro + x, ang = 0.5 * Math.atan2(sin2A2[idx], cos2A2[idx]), nx = -Math.sin(ang) * S, ny = Math.cos(ang) * S, zc = zLine2H[idx];
                    const zp1 = bilinearSampleClamped(zLine2H, W2, H2, x + nx, y + ny), zm1 = bilinearSampleClamped(zLine2H, W2, H2, x - nx, y - ny);
                    const zp2 = bilinearSampleClamped(zLine2H, W2, H2, x + 1.8 * nx, y + 1.8 * ny), zm2 = bilinearSampleClamped(zLine2H, W2, H2, x - 1.8 * nx, y - 1.8 * ny);
                    if (zc >= 0.86 * Math.max(zp1, zm1) && zc >= Math.min(zp2, zm2)) isRidge2H[idx] = 1;
                }
            }
        }
        let zStickS = 5.4 * sensMult, zStickW = 2.8 * sensMult;
        const zStickRawS = 1.45 * Math.max(0.70, sensMult), zStickRawW = 0.95 * Math.max(0.70, sensMult);
        const isoHairSpan2 = Math.max(minSpan2, (didNotch ? 24.0 : (hairSens > 20 ? 14.0 : 18.0)) * S);
        const s2 = new Uint8Array(N2), w2 = new Uint8Array(N2), bwRaw = new Uint8Array(N2);
        for (let g = 0; g < 5; g++) {
            for (let i = 0; i < N2; i++) bwRaw[i] = fg2Sm[i] > boldWThr ? 1 : 0;
            const boldWeak = morphOpenEllipse5(morphCloseEllipse5(bwRaw, W2, H2), W2, H2);
            for (let i = 0; i < N2; i++) {
                const bs = fg2Sm[i] > boldSThr ? 1 : 0;
                const fl = fg2Line[i];
                const hs = (rHess2[i] > rSThr && fl > hfSThr) ? 1 : 0;
                const hw = (rHess2[i] > rWThr && fl > hfWThr) ? 1 : 0;
                let stS = 0, stW = 0;
                if (isRidge2H && isRidge2H[i]) {
                    if (zLine2H[i] > zStickS && zRaw2H[i] > zStickRawS && fl > hfWThr * 0.72) stS = 1;
                    if (zLine2H[i] > zStickW && zRaw2H[i] > zStickRawW && fl > hfWThr * 0.45) stW = 1;
                }
                s2[i] = (bs || hs || stS || (core2[i] && hw)) ? 1 : 0;
                w2[i] = (boldWeak[i] || hw || stW) ? 1 : 0;
            }
            const cc = connectedComponentsWithStats(w2, W2, H2, 8), hasS = new Uint8Array(cc.numLabels), bCnt = new Int32Array(cc.numLabels), keep = new Uint8Array(cc.numLabels);
            for (let i = 0; i < N2; i++) { const l = cc.labels[i]; if (s2[i]) hasS[l] = 1; if (fg2Sm[i] > boldSThr) bCnt[l]++; }
            for (let l = 1; l < cc.numLabels; l++) {
                if (!hasS[l]) continue;
                const area = cc.areas[l], sp = Math.max(cc.widths[l], cc.heights[l]);
                if (bCnt[l] >= 2 * S * S) {
                    const minSpB = didNotch ? 20.0 * S : (blueSuppressed ? 15.0 * S : minSpan2 * 0.7);
                    if (area >= minArea2 * 0.55 && sp >= minSpB) keep[l] = 1;
                } else if (area >= minArea2 * 0.65 && sp >= isoHairSpan2) {
                    if (sp < 34.0 * S) {
                        const y0 = cc.tops[l], x0 = cc.lefts[l], bh = cc.heights[l], bw = cc.widths[l];
                        let pSum = 0, pCnt = 0, pkR = 0, pkFg = 0, pkZ = 0; const fgList = [];
                        for (let yy = y0; yy < y0 + bh; yy++) {
                            const ro = yy * W2;
                            for (let xx = x0; xx < x0 + bw; xx++) {
                                if (cc.labels[ro + xx] !== l) continue;
                                pSum += pers2[ro + xx]; pCnt++;
                                if (rHess2[ro + xx] > pkR) pkR = rHess2[ro + xx];
                                if (zLine2H && zLine2H[ro + xx] > pkZ) pkZ = zLine2H[ro + xx];
                                const fv = fg2Line[ro + xx]; if (fv > pkFg) pkFg = fv; fgList.push(fv);
                            }
                        }
                        const stickStrong = zLine2H && (pkZ >= 6.4 * sensMult);
                        const fgLo = 0.23 * clamp(sensMult, 0.55, 1.25), fgMedLo = 0.11 * clamp(sensMult, 0.55, 1.25);
                        if (!stickStrong && ((pkFg < fgLo && medianArray(fgList) < fgMedLo) || ((pCnt ? pSum / pCnt : 0) < 0.72 && pkR < 1.35 * rSThr))) continue;
                    }
                    keep[l] = 1;
                }
            }
            let fgCnt = 0; for (let i = 0; i < N2; i++) { mask2[i] = keep[cc.labels[i]]; fgCnt += mask2[i]; }
            if (fgCnt / N2 <= 0.26) break;
            rSThr *= 1.25; rWThr *= 1.25; hfSThr *= 1.2; hfWThr *= 1.2; boldSThr *= 1.15; boldWThr *= 1.15; zStickS += 1.0; zStickW += 0.65;
        }
        const rDen = Math.max(rSThr * 2.0, 0.18);
        for (let i = 0; i < N2; i++) {
            const rh = clamp(rHess2[i] / rDen, 0, 1);
            ridge2[i] = zLine2H ? Math.max(rh, clamp((zLine2H[i] - 1.4) / 7.0, 0, 1)) : rh;
        }
        roughPaper = false;
    }

    // Specular-glint & tiny-pinhole safe filling (strictly preserves thin lowercase e/a/o counters!)
    const invM = new Uint8Array(N2); for (let i = 0; i < N2; i++) invM[i] = mask2[i] ? 0 : 1;
    const ccH = connectedComponentsWithStats(invM, W2, H2, 4), smallHoles = new Uint8Array(ccH.numLabels), candSpec = [];
    const bgLbl = ccH.labels[0];
    for (let l = 1; l < ccH.numLabels; l++) {
        if (l === bgLbl) continue;
        const aH = ccH.areas[l];
        if (aH <= 75 * S * S) candSpec.push(l);
    }
    if (candSpec.length > 0) {
        const candSet = new Set(candSpec), filledTmp = Uint8Array.from(mask2);
        for (let i = 0; i < N2; i++) if (candSet.has(ccH.labels[i])) filledTmp[i] = 1;
        const edtExt = distanceTransformL2(filledTmp, W2, H2);
        for (let ci = 0; ci < candSpec.length; ci++) {
            const l = candSpec[ci], aH = ccH.areas[l], y0 = ccH.tops[l], x0 = ccH.lefts[l], bh = ccH.heights[l], bw = ccH.widths[l];
            let dMin = 1e9, dMax = 0;
            for (let yy = y0; yy < y0 + bh; yy++) {
                const ro = yy * W2;
                for (let xx = x0; xx < x0 + bw; xx++) if (ccH.labels[ro + xx] === l) { const dv = edtExt[ro + xx] / S; if (dv < dMin) dMin = dv; if (dv > dMax) dMax = dv; }
            }
            if (aH <= 2) {
                if (dMin >= 1.25) smallHoles[l] = 1;
            } else if (aH <= 6 * S * S) {
                // Only fill small holes embedded inside thick shade ink; never fill thin hairline letter counters!
                if (dMin >= 1.95 && dMax >= 2.75) smallHoles[l] = 1;
            } else {
                if (dMin >= 3.2 && dMax >= 5.0) smallHoles[l] = 1;
            }
        }
    }
    let anyHole = 0; const holeMask = new Uint8Array(N2);
    for (let i = 0; i < N2; i++) if (smallHoles[ccH.labels[i]]) { holeMask[i] = 1; mask2[i] = 1; anyHole = 1; }
    if (anyHole) {
        const hd = dilateBinary(holeMask, W2, H2, 2);
        for (let i = 0; i < N2; i++) if (hd[i] && mask2[i] && fg2Raw[i] < 0.88) fg2Raw[i] = 0.88;
    }
    let fg2 = fg2Raw;
    if (roughPaper) {
        const md = dilateBinary(mask2, W2, H2, S + 1), mdf = new Float32Array(N2);
        for (let i = 0; i < N2; i++) mdf[i] = md[i];
        const ms = gaussianBlur2D(mdf, W2, H2, 1.0 * S);
        fg2 = new Float32Array(N2);
        for (let i = 0; i < N2; i++) fg2[i] = clamp(fg2Raw[i] * ms[i], 0, 1);
    }

    reportProgress(42, 'Stage 1/5: Computing exact L2 Euclidean Distance Transform...');
    const edt2 = distanceTransformL2(mask2, W2, H2);
    const edtFg = []; for (let i = 0; i < N2; i += 2) if (mask2[i]) edtFg.push(edt2[i] / S);
    let p995R = 4.0;
    if (edtFg.length > 20) { edtFg.sort((a, b) => a - b); p995R = edtFg[Math.floor(0.995 * (edtFg.length - 1))]; }
    const maxU = clamp(Math.max(9.5, 2.1 * p995R + 3.0), 9.5, 28.0);

    return {
        origW, origH, W, H, W2, H2, S, workToOrig, roi, polarity,
        roughPaper, odWhitened, blueSuppressed, didNotch, laidRibSuppressed, mad0,
        consensusWinner: `${winFam}@${winParam.toFixed(2)}${laidRibSuppressed ? '+ribs' : ''}`,
        fg2Raw, fg2, fg2Line, ridge2, mask2, edt2, maxU, zDirVol, nAngVol
    };
}


// ============================================================================
// W3. Stage 2 (Skeleton Graph), Stage 3 (Crossing Disentanglement & SE(2)),
//     and Tier 2 Endpoint Snap Bridging
// ============================================================================
const NB8_DX = [-1, 0, 1, -1, 1, -1, 0, 1];
const NB8_DY = [-1, -1, -1, 0, 0, 1, 1, 1];

function turningAnglesAtScale(pts, k) {
    const n = pts.length, ang = new Float64Array(n);
    if (n <= 2 * k) return ang;
    for (let i = k; i < n - k; i++) {
        const bx = pts[i][0] - pts[i - k][0], by = pts[i][1] - pts[i - k][1];
        const fx = pts[i + k][0] - pts[i][0], fy = pts[i + k][1] - pts[i][1];
        ang[i] = Math.acos(clamp((bx * fx + by * fy) / (Math.max(hypot(bx, by), 1e-6) * Math.max(hypot(fx, fy), 1e-6)), -1, 1)) * RAD2DEG;
    }
    return ang;
}

function trimPtsAndAux(pts, mask, prior, trimPx, fromStart) {
    if (trimPx <= 0.2 || pts.length < 5) return { pts, mask, prior };
    const n = pts.length, lens = new Float64Array(n - 1);
    let total = 0;
    for (let i = 0; i < n - 1; i++) { lens[i] = hypot(pts[i + 1][0] - pts[i][0], pts[i + 1][1] - pts[i][1]); total += lens[i]; }
    if (total <= 2.6 * trimPx) return { pts, mask, prior };
    if (fromStart) {
        let acc = 0, idx = 0;
        while (idx < n - 3 && acc < trimPx) { acc += lens[idx]; idx++; }
        return { pts: pts.slice(idx), mask: mask.slice(idx), prior: prior ? prior.slice(idx) : null };
    } else {
        let acc = 0, cut = n;
        while (cut > 3 && acc < trimPx) { acc += lens[cut - 2]; cut--; }
        return { pts: pts.slice(0, cut), mask: mask.slice(0, cut), prior: prior ? prior.slice(0, cut) : null };
    }
}

function estimateTerminalDirCurv(pts, isEnd, winPx = 9.0) {
    const n = pts.length;
    if (n < 2) return { tOut: [1, 0], kappa: 0 };
    const getP = isEnd ? (k => pts[n - 1 - k]) : (k => pts[k]);
    const i0 = n >= 16 ? 3 : 0, iEnd = Math.min(n - 1, i0 + Math.max(3, Math.round(winPx / 0.5)));
    const p0 = getP(i0), m = iEnd - i0, denomW = Math.max(3.5, m * 0.5);
    let tx = 0, ty = 0, anyV = false;
    for (let k = 1; k <= m; k++) {
        const pk = getP(i0 + k), dx = pk[0] - p0[0], dy = pk[1] - p0[1], l = hypot(dx, dy);
        if (l > 1e-5) { const w = Math.exp(-(k - 1) / denomW); tx += (dx / l) * w; ty += (dy / l) * w; anyV = true; }
    }
    const tn = hypot(tx, ty), tOut = (anyV && tn > 1e-6) ? [-tx / tn, -ty / tn] : [1, 0];
    const iC = Math.min(n - 1, Math.max(4, Math.round(14.0 / 0.5)));
    let kappa = 0;
    if (iC >= 4) {
        const a = getP(0), b = getP(iC >> 1), c = getP(iC);
        const abx = b[0] - a[0], aby = b[1] - a[1], bcx = c[0] - b[0], bcy = c[1] - b[1], acx = c[0] - a[0], acy = c[1] - a[1];
        const den = hypot(abx, aby) * hypot(bcx, bcy) * hypot(acx, acy);
        if (den > 1e-5) kappa = 2.0 * (abx * acy - aby * acx) / den;
    }
    return { tOut, kappa };
}

function estimateOutwardGeometry(pts, skipPx, winPx, edt2, W2, H2, S) {
    const rpts = resamplePolyline(pts, 0.5), n = rpts.length;
    const iSkip = Math.min(Math.round(skipPx / 0.5), Math.max(0, n - 2));
    const iEnd = Math.min(n - 1, iSkip + Math.max(3, Math.round(winPx / 0.5)));
    const s0 = (iEnd - iSkip >= 1) ? iSkip : 0, s1 = (iEnd - iSkip >= 1) ? iEnd : Math.min(n - 1, 3);
    const pAnc = rpts[s0], m = s1 - s0, denomW = Math.max(4.0, m * 0.5);
    let tx = 0, ty = 0, anyV = false;
    for (let k = 1; k <= m; k++) {
        const pk = rpts[s0 + k], dx = pk[0] - pAnc[0], dy = pk[1] - pAnc[1], l = hypot(dx, dy);
        if (l > 1e-5) { const w = Math.exp(-(k - 1) / denomW); tx += (dx / l) * w; ty += (dy / l) * w; anyV = true; }
    }
    const tn = hypot(tx, ty), t = (anyV && tn > 1e-6) ? [tx / tn, ty / tn] : [1, 0];
    const iCurv = Math.min(n - 1, iSkip + Math.max(4, Math.round(14.0 / 0.5)));
    let kappa = 0;
    if (iCurv - iSkip >= 4) {
        const a = rpts[iSkip], b = rpts[(iSkip + iCurv) >> 1], c = rpts[iCurv];
        const abx = b[0] - a[0], aby = b[1] - a[1], bcx = c[0] - b[0], bcy = c[1] - b[1], acx = c[0] - a[0], acy = c[1] - a[1];
        const den = hypot(abx, aby) * hypot(bcx, bcy) * hypot(acx, acy);
        if (den > 1e-5) kappa = 2.0 * (abx * acy - aby * acx) / den;
    }
    const rads = [];
    for (let k = s0; k <= s1; k++) {
        rads.push(edt2[clamp(Math.round(rpts[k][1] * S), 0, H2 - 1) * W2 + clamp(Math.round(rpts[k][0] * S), 0, W2 - 1)] / S);
    }
    return { t, kappa, rad: medianArray(rads), pAnc };
}

function extractSkeletonGraph(mask2, edt2, W2, H2, S, cfg) {
    const skel = skeletonizeZhangSuen(mask2, W2, H2);
    const pixList = [], pixSet = new Set();
    for (let y = 0; y < H2; y++) { const ro = y * W2; for (let x = 0; x < W2; x++) if (skel[ro + x]) { pixList.push(ro + x); pixSet.add(ro + x); } }
    if (pixList.length === 0) return { nodes: new Map(), edges: new Map(), nodeRadii: new Map() };

    const adj = new Map();
    for (let i = 0; i < pixList.length; i++) {
        const p = pixList[i], py = (p / W2) | 0, px = p - py * W2, nbs = [];
        for (let d = 0; d < 8; d++) {
            const nx = px + NB8_DX[d], ny = py + NB8_DY[d];
            if (nx >= 0 && nx < W2 && ny >= 0 && ny < H2) { const q = ny * W2 + nx; if (pixSet.has(q)) nbs.push(q); }
        }
        adj.set(p, nbs);
    }
    const nodePix = []; for (const [p, nbs] of adj.entries()) if (nbs.length !== 2) nodePix.push(p);
    const visitedNodePix = new Set(), pixToNid = new Map(), nodes = new Map(), nodeRadii = new Map();
    let nextNid = 0;

    for (let i = 0; i < nodePix.length; i++) {
        const p = nodePix[i]; if (visitedNodePix.has(p)) continue;
        const nbs = adj.get(p);
        if (nbs.length === 1) {
            if (nbs.some(q => adj.get(q).length >= 3)) continue;
            visitedNodePix.add(p); pixToNid.set(p, nextNid);
            nodes.set(nextNid, [(p % W2) / S, ((p / W2) | 0) / S]);
            nodeRadii.set(nextNid, edt2[p] / S); nextNid++;
        } else {
            const stack = [p], comp = []; visitedNodePix.add(p);
            while (stack.length > 0) {
                const cur = stack.pop(); comp.push(cur);
                for (const q of adj.get(cur)) if (!visitedNodePix.has(q) && adj.get(q).length >= 3) { visitedNodePix.add(q); stack.push(q); }
            }
            let sx = 0, sy = 0, maxR = 0;
            for (const c of comp) {
                pixToNid.set(c, nextNid);
                sx += (c % W2) / S; sy += ((c / W2) | 0) / S;
                const r = edt2[c] / S; if (r > maxR) maxR = r;
            }
            nodes.set(nextNid, [sx / comp.length, sy / comp.length]);
            nodeRadii.set(nextNid, maxR); nextNid++;
        }
    }
    for (const p of nodePix) if (!pixToNid.has(p)) { for (const q of adj.get(p)) if (pixToNid.has(q)) { pixToNid.set(p, pixToNid.get(q)); break; } }

    const edges = new Map(); let nextEid = 0;
    const visitedDir = new Set(), strideDir = W2 * H2;
    const dirKey = (a, b) => a * strideDir + b;

    for (const [p, nidU] of pixToNid.entries()) {
        for (const q of adj.get(p)) {
            if (visitedDir.has(dirKey(p, q))) continue;
            if (pixToNid.has(q)) {
                const nidV = pixToNid.get(q); if (nidV === nidU) continue;
                visitedDir.add(dirKey(p, q)); visitedDir.add(dirKey(q, p));
                edges.set(nextEid++, { u: nidU, v: nidV, pts: [nodes.get(nidU).slice(), nodes.get(nidV).slice()] });
                continue;
            }
            const chain = [p, q]; visitedDir.add(dirKey(p, q));
            let prev = p, cur = q;
            while (!pixToNid.has(cur)) {
                const cnbs = adj.get(cur), nxt = cnbs[0] === prev ? cnbs[1] : cnbs[0];
                visitedDir.add(dirKey(cur, nxt)); chain.push(nxt); prev = cur; cur = nxt;
                if (cur === p || chain.length > pixList.length + 2) break;
            }
            visitedDir.add(dirKey(chain[chain.length - 1], chain[chain.length - 2]));
            const nidV = pixToNid.has(cur) ? pixToNid.get(cur) : nidU;
            const pts = chain.map(c => [(c % W2) / S, ((c / W2) | 0) / S]);
            pts[0] = nodes.get(nidU).slice(); pts[pts.length - 1] = nodes.get(nidV).slice();
            edges.set(nextEid++, { u: nidU, v: nidV, pts });
        }
    }
    for (const p of pixList) {
        if (pixToNid.has(p) || adj.get(p).length !== 2) continue;
        const nbs = adj.get(p);
        if (visitedDir.has(dirKey(p, nbs[0])) || visitedDir.has(dirKey(p, nbs[1]))) continue;
        const chain = [p]; let prev = p, cur = nbs[0]; visitedDir.add(dirKey(prev, cur));
        while (cur !== p) {
            chain.push(cur); const cnbs = adj.get(cur), nxt = cnbs[0] === prev ? cnbs[1] : cnbs[0];
            visitedDir.add(dirKey(cur, nxt)); prev = cur; cur = nxt;
            if (chain.length > pixList.length + 2) break;
        }
        chain.push(p);
        const nid = nextNid++; nodes.set(nid, [(p % W2) / S, ((p / W2) | 0) / S]); nodeRadii.set(nid, edt2[p] / S);
        edges.set(nextEid++, { u: nid, v: nid, pts: chain.map(c => [(c % W2) / S, ((c / W2) | 0) / S]) });
    }

    const inc = new Map(), elen = new Map();
    for (const nid of nodes.keys()) inc.set(nid, []);
    for (const [eid, e] of edges.entries()) { inc.get(e.u).push(eid); inc.get(e.v).push(eid); elen.set(eid, polylineLength(e.pts)); }

    function removeEdge(eid) {
        const e = edges.get(eid); if (!e) return;
        edges.delete(eid); elen.delete(eid);
        const iu = inc.get(e.u); if (iu) { const p = iu.indexOf(eid); if (p >= 0) iu.splice(p, 1); }
        const iv = inc.get(e.v); if (iv) { const p = iv.indexOf(eid); if (p >= 0) iv.splice(p, 1); }
    }

    function stubOutDir(eidS, nidS, maxPx = 8.0) {
        const e = edges.get(eidS), pS = e.pts, n = pS.length; if (n < 2) return [1, 0];
        const fwd = e.u === nidS, p0 = fwd ? pS[0] : pS[n - 1];
        let acc = 0, idx = 1;
        for (let k = 1; k < n; k++) {
            const pa = fwd ? pS[k - 1] : pS[n - k], pb = fwd ? pS[k] : pS[n - 1 - k];
            acc += hypot(pb[0] - pa[0], pb[1] - pa[1]); idx = k; if (acc >= maxPx) break;
        }
        const pk = fwd ? pS[idx] : pS[n - 1 - idx], dx = pk[0] - p0[0], dy = pk[1] - p0[1], dn = hypot(dx, dy);
        return dn > 1e-6 ? [dx / dn, dy / dn] : [1, 0];
    }

    // Exact 2x mask background-hole check inside a closed skeleton cycle so real lowercase counters (e/r/a/o) are NEVER deleted!
    function cycleEnclosesBackgroundHole(polyPts) {
        const m = polyPts ? polyPts.length : 0;
        if (m < 3) return false;
        let minX = 1e9, minY = 1e9, maxX = -1e9, maxY = -1e9;
        for (let i = 0; i < m; i++) {
            const x = polyPts[i][0], y = polyPts[i][1];
            if (x < minX) minX = x; if (x > maxX) maxX = x;
            if (y < minY) minY = y; if (y > maxY) maxY = y;
        }
        const ix0 = Math.max(0, Math.floor(minX * S)), ix1 = Math.min(W2 - 1, Math.ceil(maxX * S));
        const iy0 = Math.max(0, Math.floor(minY * S)), iy1 = Math.min(H2 - 1, Math.ceil(maxY * S));
        if (ix1 - ix0 < 1 || iy1 - iy0 < 1) return false;
        if ((ix1 - ix0 + 1) * (iy1 - iy0 + 1) > 4900) return true; // Large cycles always enclose background
        const invS2 = 1.0 / S;
        for (let py = iy0; py <= iy1; py++) {
            const ro = py * W2, wy = py * invS2;
            for (let px = ix0; px <= ix1; px++) {
                if (mask2[ro + px]) continue;
                const wx = px * invS2;
                let inside = false;
                for (let i = 0, j = m - 1; i < m; j = i++) {
                    const xi = polyPts[i][0], yi = polyPts[i][1], xj = polyPts[j][0], yj = polyPts[j][1];
                    if (((yi > wy) !== (yj > wy)) && (wx < ((xj - xi) * (wy - yi)) / (yj - yi + 1e-12) + xi)) inside = !inside;
                }
                if (inside) return true;
            }
        }
        return false;
    }

    function pruneSpursAndMergeDeg2(diskOnly) {
        let changedP = true;
        while (changedP) {
            changedP = false;
            const candSpurs = [];
            for (const [eid, e] of edges.entries()) {
                const u = e.u, v = e.v; if (u === v) continue;
                const du = inc.get(u).length, dv = inc.get(v).length;
                if ((du === 1 && dv >= 3) || (dv === 1 && du >= 3)) {
                    const jNode = dv >= 3 ? v : u, tipNode = du === 1 ? u : v;
                    const rJ = Math.max(nodeRadii.get(jNode), 1.0), pT = nodes.get(tipNode), pJ = nodes.get(jNode);
                    const len = elen.get(eid);
                    const effSpurMin = rJ <= 2.0 ? Math.min(cfg.spurMinLen, Math.max(3.6, 3.0 * rJ)) : cfg.spurMinLen;
                    const isSpur = diskOnly
                        ? (len < Math.max(effSpurMin, 1.85 * rJ + 1.8) && hypot(pT[0] - pJ[0], pT[1] - pJ[1]) <= rJ + 3.0)
                        : (len < Math.max(effSpurMin, 2.0 * rJ));
                    if (isSpur) {
                        const others = inc.get(jNode).filter(oe => oe !== eid && edges.has(oe));
                        let deflectDeg = 90.0;
                        if (others.length > 0) {
                            let mainOe = others[0];
                            for (let k = 1; k < others.length; k++) if (elen.get(others[k]) > elen.get(mainOe)) mainOe = others[k];
                            const tSp = stubOutDir(eid, jNode), tMn = stubOutDir(mainOe, jNode);
                            deflectDeg = Math.acos(clamp(-(tSp[0] * tMn[0] + tSp[1] * tMn[1]), -1, 1)) * RAD2DEG;
                        }
                        candSpurs.push({ prio: len - 0.14 * deflectDeg, eid, jNode, tipNode });
                    }
                }
            }
            if (candSpurs.length > 0) {
                candSpurs.sort((a, b) => a.prio - b.prio);
                for (const { eid, jNode, tipNode } of candSpurs) {
                    if (!edges.has(eid) || !inc.has(jNode) || !inc.has(tipNode)) continue;
                    if (inc.get(jNode).length < 3 || inc.get(tipNode).length !== 1) continue;
                    removeEdge(eid); inc.delete(tipNode); nodes.delete(tipNode); nodeRadii.delete(tipNode);
                    changedP = true;
                }
            }
            for (const nid of Array.from(nodes.keys())) {
                const eids = inc.get(nid);
                if (!eids || eids.length !== 2 || eids[0] === eids[1]) continue;
                const e1Id = eids[0], e2Id = eids[1];
                if (!edges.has(e1Id) || !edges.has(e2Id)) continue;
                const e1 = edges.get(e1Id), e2 = edges.get(e2Id);
                const p1 = e1.v === nid ? e1.pts : e1.pts.slice().reverse(), other1 = e1.v === nid ? e1.u : e1.v;
                const p2 = e2.u === nid ? e2.pts : e2.pts.slice().reverse(), other2 = e2.u === nid ? e2.v : e2.u;
                const mergedPts = p1.concat(p2.slice(1));
                removeEdge(e1Id); removeEdge(e2Id); inc.delete(nid); nodes.delete(nid); nodeRadii.delete(nid);
                const ne = nextEid++;
                edges.set(ne, { u: other1, v: other2, pts: mergedPts });
                elen.set(ne, polylineLength(mergedPts));
                inc.get(other1).push(ne); inc.get(other2).push(ne);
                changedP = true;
            }
        }
    }

    pruneSpursAndMergeDeg2(true);
    const clusterOrigin = new Map();
    for (const [nid, pos] of nodes.entries()) clusterOrigin.set(nid, pos.slice());

    function isRealLetterLoop(polyPts, loopLen) {
        if (loopLen < 4.5) return false;
        return cycleEnclosesBackgroundHole(polyPts);
    }

    let changed = true;
    while (changed) {
        changed = false;
        for (const eid of Array.from(edges.keys())) {
            const e = edges.get(eid); if (!e) continue;
            if (e.u === e.v) {
                const rLoc = Math.max(nodeRadii.get(e.u) || 1.0, 1.0);
                const lenE = elen.get(eid);
                const minL = isRealLetterLoop(e.pts, lenE) ? 4.5 : Math.max(12.0, Math.min(4.0 * rLoc, 24.0));
                if (lenE < minL) { removeEdge(eid); changed = true; }
            }
        }
        for (const eid of Array.from(edges.keys())) {
            const e = edges.get(eid); if (!e) continue;
            const u = e.u, v = e.v; if (u === v || !nodes.has(u) || !nodes.has(v)) continue;
            const du = inc.get(u).length, dv = inc.get(v).length;
            if (du >= 3 && dv >= 3 && (du + dv - 2) <= 8) {
                const rMax = Math.max(nodeRadii.get(u), nodeRadii.get(v), 1.0);
                const effSplitFloor = rMax <= 1.85 ? Math.max(2.6, Math.min(cfg.splitXContractFloor, 2.8 * rMax)) : cfg.splitXContractFloor;
                const cThr = (du === 3 && dv === 3)
                    ? Math.min(11.0, Math.max(effSplitFloor, cfg.splitXContractFactor * rMax))
                    : Math.min(9.5, Math.max(2.6, cfg.junctionContractFactor * rMax));
                if (elen.get(eid) <= cThr) {
                    // Never contract an edge that forms a real background-enclosing lowercase counter with a parallel edge!
                    let blocksRealLoop = false;
                    for (const peid of inc.get(u)) {
                        if (peid === eid) continue;
                        const pe = edges.get(peid);
                        if (pe && ((pe.u === u && pe.v === v) || (pe.u === v && pe.v === u))) {
                            const p2 = pe.u === v ? pe.pts : pe.pts.slice().reverse();
                            const cyc = e.pts.concat(p2.slice(1));
                            if (elen.get(eid) + elen.get(peid) >= 6.0 && cycleEnclosesBackgroundHole(cyc)) { blocksRealLoop = true; break; }
                        }
                    }
                    if (blocksRealLoop) continue;
                    const pu = nodes.get(u), pv = nodes.get(v), newPos = [0.5 * (pu[0] + pv[0]), 0.5 * (pu[1] + pv[1])];
                    const maxDrift = Math.min(10.0, Math.max(4.5, 1.35 * rMax)), ou = clusterOrigin.get(u), ov = clusterOrigin.get(v);
                    if (hypot(newPos[0] - ou[0], newPos[1] - ou[1]) > maxDrift || hypot(newPos[0] - ov[0], newPos[1] - ov[1]) > maxDrift) continue;
                    nodes.set(u, newPos); nodeRadii.set(u, Math.max(nodeRadii.get(u), nodeRadii.get(v))); removeEdge(eid);
                    for (const ueid of inc.get(u).slice()) {
                        const ue = edges.get(ueid); if (!ue) continue;
                        if (ue.u === u) ue.pts[0] = newPos.slice();
                        if (ue.v === u) ue.pts[ue.pts.length - 1] = newPos.slice();
                        elen.set(ueid, polylineLength(ue.pts));
                    }
                    for (const oeid of inc.get(v).slice()) {
                        const oe = edges.get(oeid); if (!oe) continue;
                        if (oe.u === v) { oe.u = u; oe.pts[0] = newPos.slice(); inc.get(u).push(oeid); }
                        if (oe.v === v) { oe.v = u; oe.pts[oe.pts.length - 1] = newPos.slice(); inc.get(u).push(oeid); }
                        elen.set(oeid, polylineLength(oe.pts));
                        if (oe.u === oe.v) {
                            const oLen = elen.get(oeid);
                            const oMin = isRealLetterLoop(oe.pts, oLen) ? 4.5 : Math.max(12.0, Math.min(4.0 * rMax, 24.0));
                            if (oLen < oMin) removeEdge(oeid);
                        }
                    }
                    inc.delete(v); nodes.delete(v); nodeRadii.delete(v); clusterOrigin.delete(v); changed = true;
                }
            }
        }
        const pairMap = new Map();
        for (const [eid, e] of edges.entries()) {
            if (e.u !== e.v) {
                const key = Math.min(e.u, e.v) * 1000000 + Math.max(e.u, e.v);
                let arr = pairMap.get(key); if (!arr) { arr = []; pairMap.set(key, arr); } arr.push(eid);
            }
        }
        for (const eids of pairMap.values()) {
            if (eids.length >= 2) {
                eids.sort((a, b) => elen.get(a) - elen.get(b));
                if (elen.get(eids[0]) < 18.0 && elen.get(eids[1]) < 22.0) {
                    const ea = edges.get(eids[0]), eb = edges.get(eids[1]);
                    const pB = (eb.u === ea.v) ? eb.pts : eb.pts.slice().reverse();
                    const cyc = ea.pts.concat(pB.slice(1));
                    if (elen.get(eids[0]) + elen.get(eids[1]) >= 6.0 && cycleEnclosesBackgroundHole(cyc)) continue;
                    removeEdge(eids[1]); changed = true;
                }
            }
        }
    }
    pruneSpursAndMergeDeg2(false);
    const minIsoLen = Math.max(3.5, cfg.minCcSpan * 0.55);
    for (const eid of Array.from(edges.keys())) {
        const e = edges.get(eid);
        if (e.u !== e.v && (inc.get(e.u)?.length || 0) === 1 && (inc.get(e.v)?.length || 0) === 1 && elen.get(eid) < minIsoLen) removeEdge(eid);
    }
    return { nodes, edges, nodeRadii };
}

function sampleRidgePeakAlong(rpts, fg2, W2, H2, S) {
    const n = rpts.length, out = new Float64Array(n); if (n < 2) return out;
    const { N } = smoothTangentsNormals(rpts, false, 3.0, 0.5), us = [-0.75, -0.375, 0.0, 0.375, 0.75];
    for (let i = 0; i < n; i++) {
        let best = 0; const px = rpts[i][0], py = rpts[i][1], nx = N[i][0], ny = N[i][1];
        for (let k = 0; k < 5; k++) { const v = bilinearSample(fg2, W2, H2, (px + us[k] * nx) * S, (py + us[k] * ny) * S); if (v > best) best = v; }
        out[i] = best;
    }
    return out;
}

function grayscaleYForkPenalty(stemRpts, brRpts, rJ, fg2, W2, H2, S) {
    if (stemRpts.length < 6 || brRpts.length < 6) return 0;
    const stI = sampleRidgePeakAlong(stemRpts.slice(0, Math.min(stemRpts.length, 30)), fg2, W2, H2, S);
    const brI = sampleRidgePeakAlong(brRpts.slice(0, Math.min(brRpts.length, 36)), fg2, W2, H2, S);
    const iN0 = Math.min(brI.length - 1, 3), iN1 = Math.min(brI.length, 14);
    let neckMin = 1e9;
    if (iN1 > iN0) for (let k = iN0; k < iN1; k++) if (brI[k] < neckMin) neckMin = brI[k];
    else for (let k = 0; k < brI.length; k++) if (brI[k] < neckMin) neckMin = brI[k];
    const iF0 = Math.min(brI.length - 1, 14), iF1 = Math.min(brI.length, 31);
    const refI = Math.max(Math.min(medianArray(iF1 > iF0 ? brI.subarray(iF0, iF1) : brI.subarray(Math.max(0, brI.length - 4))), medianArray(stI.subarray(Math.min(stI.length - 1, 4), Math.min(stI.length, 20)))), 0.10);
    const pinchPen = 48.0 * Math.max(0.0, 0.95 - neckMin / refI);
    const iSt = Math.min(stemRpts.length - 1, Math.max(4, Math.round(Math.max(4.0, 1.5 * rJ) / 0.5)));
    const iBr = Math.min(brRpts.length - 1, Math.max(6, Math.round(9.0 / 0.5)));
    const sa = stemRpts[Math.max(0, iSt - 4)], sb = stemRpts[Math.min(stemRpts.length - 1, iSt + 4)];
    let t0x = sa[0] - sb[0], t0y = sa[1] - sb[1]; const n0 = Math.max(hypot(t0x, t0y), 1e-6); t0x /= n0; t0y /= n0;
    const ba = brRpts[Math.min(brRpts.length - 1, iBr + 4)], bb = brRpts[Math.max(0, iBr - 4)];
    let t1x = ba[0] - bb[0], t1y = ba[1] - bb[1]; const n1 = Math.max(hypot(t1x, t1y), 1e-6); t1x /= n1; t1y /= n1;
    const hb = hermiteBridge(stemRpts[iSt], [t0x, t0y], brRpts[iBr], [t1x, t1y], 0.4);
    let minHb = 1e9;
    for (let k = 0; k < hb.length; k++) { const v = bilinearSample(fg2, W2, H2, hb[k][0] * S, hb[k][1] * S); if (v < minHb) minHb = v; }
    return pinchPen + 32.0 * Math.max(0.0, 0.65 - minHb / refI);
}

function optimalJunctionMatching(tangents, kappas, radii, maxAngleDeg, orientedRpts, rJ, fg2, W2, H2, S) {
    const d = tangents.length; if (d < 2) return [];
    const competing = new Set();
    for (let a = 0; a < d; a++) for (let b = a + 1; b < d; b++) if (tangents[a][0] * tangents[b][0] + tangents[a][1] * tangents[b][1] > 0.72) { competing.add(a); competing.add(b); }
    const cycPos = new Int32Array(d);
    if (d === 4) {
        const ord = [0, 1, 2, 3].sort((a, b) => Math.atan2(tangents[a][1], tangents[a][0]) - Math.atan2(tangents[b][1], tangents[b][0]));
        for (let p = 0; p < 4; p++) cycPos[ord[p]] = p;
    }
    const pairCost = new Map(), pKey = (i, j) => i * 100 + j;
    for (let i = 0; i < d; i++) {
        for (let j = i + 1; j < d; j++) {
            const angDeg = Math.acos(clamp(-(tangents[i][0] * tangents[j][0] + tangents[i][1] * tangents[j][1]), -1, 1)) * RAD2DEG;
            if (angDeg <= maxAngleDeg) {
                const curvPen = 160.0 * Math.abs(kappas[i] + kappas[j]);
                const radPen = 26.0 * Math.abs(Math.log(Math.max(radii[i], 0.65) / Math.max(radii[j], 0.65)));
                const adjPen = (d === 4 && (Math.abs(cycPos[i] - cycPos[j]) === 1 || Math.abs(cycPos[i] - cycPos[j]) === 3)) ? 38.0 : 0.0;
                let grayPen = 0;
                if (orientedRpts && fg2 && Math.max(radii[i], radii[j]) >= 2.50 && (competing.has(i) || competing.has(j))) {
                    grayPen = Math.min(28.0, radii[i] >= radii[j] ? grayscaleYForkPenalty(orientedRpts[i], orientedRpts[j], rJ, fg2, W2, H2, S) : grayscaleYForkPenalty(orientedRpts[j], orientedRpts[i], rJ, fg2, W2, H2, S));
                }
                pairCost.set(pKey(i, j), angDeg + curvPen + radPen + adjPen + grayPen);
            }
        }
    }
    let bestPairs = [], bestCount = 0, bestNegCost = -1e18;
    if (d <= 10) {
        const curPairs = [];
        function dfs(idx, usedMask, curCost) {
            let rem = 0; for (let k = idx; k < d; k++) if ((usedMask & (1 << k)) === 0) rem++;
            if (curPairs.length + (rem >> 1) < bestCount) return;
            if (idx >= d) { if (curPairs.length > bestCount || (curPairs.length === bestCount && -curCost > bestNegCost)) { bestCount = curPairs.length; bestNegCost = -curCost; bestPairs = curPairs.slice(); } return; }
            if (usedMask & (1 << idx)) { dfs(idx + 1, usedMask, curCost); return; }
            dfs(idx + 1, usedMask, curCost);
            for (let j = idx + 1; j < d; j++) if ((usedMask & (1 << j)) === 0 && pairCost.has(pKey(idx, j))) {
                curPairs.push([idx, j]); dfs(idx + 1, usedMask | (1 << idx) | (1 << j), curCost + pairCost.get(pKey(idx, j))); curPairs.pop();
            }
        }
        dfs(0, 0, 0);
    } else {
        const used = new Set();
        for (const [k] of Array.from(pairCost.entries()).sort((a, b) => a[1] - b[1])) {
            const i = (k / 100) | 0, j = k % 100;
            if (!used.has(i) && !used.has(j)) { used.add(i); used.add(j); bestPairs.push([i, j]); }
        }
    }
    return bestPairs;
}

// Check whether a stroke sample has clean background on BOTH sides (no adjacent crossing-ink peak within normal scan)
function isCleanTwoSidedHairlineAt(px, py, nx, ny, rFar, fg2Raw, W2, H2, S) {
    const scanMax = clamp(Math.max(2.8, rFar + 2.2), 2.8, 5.0), du = 0.4;
    let ipk = 0;
    for (let u = -0.8; u <= 0.81; u += 0.4) {
        const v = bilinearSample(fg2Raw, W2, H2, (px + u * nx) * S, (py + u * ny) * S);
        if (v > ipk) ipk = v;
    }
    if (ipk < 0.05) return true;
    const thr = Math.max(0.34 * ipk, 0.13);
    for (const dir of [-1, 1]) {
        let prev = ipk, dropped = false, hitAdj = false;
        for (let u = du; u <= scanMax + 1e-6; u += du) {
            const v = bilinearSample(fg2Raw, W2, H2, (px + dir * u * nx) * S, (py + dir * u * ny) * S);
            if (!dropped) {
                if (v < thr) { dropped = true; prev = v; continue; }
                if (u >= 0.8 && v > prev + 0.045 && prev < 0.62 * ipk) { hitAdj = true; break; }
            } else {
                // Once dropped below threshold, check a short margin (0.8px) stays background (not immediately climbing into crossing line!)
                if (v > prev + 0.08 && v > 0.22) { hitAdj = true; break; }
                if (u >= 2.2) break;
            }
            prev = v;
        }
        if (!dropped || hitAdj) return false;
    }
    return true;
}

// Scan outward from a crossing junction until BOTH local EDT settles and BOTH normal sides see clean paper background
function firstCleanHairlineExitTrimPx(orientedRpts, rJ, fg2Raw, edt2, W2, H2, S, baseTrim, maxTrimCap = 12.5) {
    const n = orientedRpts.length, totalLen = (n - 1) * 0.5;
    if (n < 12 || totalLen <= 2.5 * baseTrim) return baseTrim;
    const iF0 = Math.min(n - 1, 12), iF1 = Math.min(n, 42);
    if (iF1 <= iF0 + 2) return baseTrim;
    const farR = [];
    for (let k = iF0; k < iF1; k++) {
        farR.push(edt2[clamp(Math.round(orientedRpts[k][1] * S), 0, H2 - 1) * W2 + clamp(Math.round(orientedRpts[k][0] * S), 0, W2 - 1)] / S);
    }
    const rFar = medianArray(farR);
    if (rFar > 2.15) return baseTrim; // Thick shade branch: leave to firstShadeExitTrimPx
    const maxScan = Math.min(n - 4, Math.round(Math.min(maxTrimCap, 0.40 * totalLen) / 0.5));
    const startK = Math.min(maxScan, Math.max(2, Math.round(baseTrim / 0.5)));
    const thrR = Math.max(1.42, rFar + 0.35);
    let exitI = -1, run = 0;
    for (let k = startK; k <= maxScan; k++) {
        const px = orientedRpts[k][0], py = orientedRpts[k][1];
        const rCur = edt2[clamp(Math.round(py * S), 0, H2 - 1) * W2 + clamp(Math.round(px * S), 0, W2 - 1)] / S;
        if (rCur > thrR) { run = 0; continue; }
        const k0 = Math.max(0, k - 2), k1 = Math.min(n - 1, k + 2);
        const dx = orientedRpts[k1][0] - orientedRpts[k0][0], dy = orientedRpts[k1][1] - orientedRpts[k0][1];
        const dn = Math.max(hypot(dx, dy), 1e-6), nx = -dy / dn, ny = dx / dn;
        if (isCleanTwoSidedHairlineAt(px, py, nx, ny, rFar, fg2Raw, W2, H2, S)) {
            run++;
            if (run >= 3) { exitI = k - 2; break; }
        } else {
            run = 0;
        }
    }
    if (exitI < 0) return baseTrim;
    return clamp(Math.max(baseTrim, exitI * 0.5 + 1.0), baseTrim, Math.min(maxTrimCap, 0.40 * totalLen));
}

function firstShadeExitTrimPx(orientedRpts, rJ, edt2, W2, H2, S, baseTrim) {
    const n = orientedRpts.length, totalLen = (n - 1) * 0.5;
    if (rJ < 2.2 || n < 10) return baseTrim;
    const iF0 = Math.min(n - 1, 12), iF1 = Math.min(n, 40); if (iF1 <= iF0 + 2) return baseTrim;
    const farR = [];
    for (let k = iF0; k < iF1; k++) farR.push(edt2[clamp(Math.round(orientedRpts[k][1] * S), 0, H2 - 1) * W2 + clamp(Math.round(orientedRpts[k][0] * S), 0, W2 - 1)] / S);
    const rFar = medianArray(farR); if (rFar > 1.65) return baseTrim;
    const maxScan = Math.min(n - 3, Math.round(Math.min(Math.max(13.0, 2.8 * rJ), 0.42 * totalLen) / 0.5));
    const thrR = Math.max(1.38, rFar + 0.30);
    let exitI = -1, run = 0;
    for (let k = 0; k <= maxScan; k++) {
        if (edt2[clamp(Math.round(orientedRpts[k][1] * S), 0, H2 - 1) * W2 + clamp(Math.round(orientedRpts[k][0] * S), 0, W2 - 1)] / S <= thrR) { run++; if (run >= 3) { exitI = k - 2; break; } }
        else run = 0;
    }
    if (exitI < 0) exitI = Math.max(0, Math.round(baseTrim / 0.5));
    return clamp(Math.max(baseTrim, exitI * 0.5 + 2.0), baseTrim, Math.min(Math.max(11.0, 2.6 * rJ), 0.40 * totalLen));
}

function concatTwoStrokes(stA, ei, stB, ej, bridge, markBridgeMask) {
    const pa = ei ? stA.pts : stA.pts.slice().reverse(), ma = ei ? stA.bridgeMask : stA.bridgeMask.slice().reverse(), pra = ei ? stA.priorMode : stA.priorMode.slice().reverse();
    const pb = !ej ? stB.pts : stB.pts.slice().reverse(), mb = !ej ? stB.bridgeMask : stB.bridgeMask.slice().reverse(), prb = !ej ? stB.priorMode : stB.priorMode.slice().reverse();
    const brMid = bridge.slice(1), pbTail = pb.slice(1), outP = pa.concat(brMid, pbTail);
    const outM = new Uint8Array(outP.length); outM.set(ma, 0); if (markBridgeMask) outM.fill(1, ma.length, ma.length + brMid.length); outM.set(mb.subarray(1), ma.length + brMid.length);
    const outPr = new Int8Array(outP.length); outPr.set(pra, 0);
    const bPrior = (pra[pra.length - 1] !== 0 && pra[pra.length - 1] === prb[0]) ? pra[pra.length - 1] : 0;
    if (bPrior !== 0) outPr.fill(bPrior, ma.length, ma.length + brMid.length);
    outPr.set(prb.subarray(1), ma.length + brMid.length);
    const fc = [];
    if (stA.forcedCorners) for (const c of stA.forcedCorners) fc.push([c[0], c[1]]);
    if (stB.forcedCorners) for (const c of stB.forcedCorners) fc.push([c[0], c[1]]);
    const sw = [];
    if (stA.suppressWindows) for (const w of stA.suppressWindows) sw.push([w[0], w[1], w[2]]);
    if (stB.suppressWindows) for (const w of stB.suppressWindows) sw.push([w[0], w[1], w[2]]);
    return {
        pts: outP, bridgeMask: outM, priorMode: outPr, forcedCorners: fc, suppressWindows: sw,
        isGuided: !!(stA.isGuided || stB.isGuided), closed: false,
        startJunc: ei ? stA.startJunc : stA.endJunc, startR: ei ? stA.startR : stA.endR,
        endJunc: !ej ? stB.endJunc : stB.startJunc, endR: !ej ? stB.endR : stB.startR
    };
}

function cloneStrokeObj(st) {
    return {
        pts: st.pts.map(p => [p[0], p[1]]), bridgeMask: Uint8Array.from(st.bridgeMask), priorMode: Int8Array.from(st.priorMode),
        forcedCorners: st.forcedCorners ? st.forcedCorners.map(c => [c[0], c[1]]) : [],
        suppressWindows: st.suppressWindows ? st.suppressWindows.map(w => [w[0], w[1], w[2]]) : [],
        isGuided: !!st.isGuided, closed: !!st.closed,
        startJunc: !!st.startJunc, startR: st.startR || 1.0, endJunc: !!st.endJunc, endR: st.endR || 1.0
    };
}

function disentangleCrossingsPreSnap(nodes, edges, nodeRadii, edt2, fg2Raw, ridge2, mask2, W2, H2, S, cfg) {
    const inc = new Map(); for (const nid of nodes.keys()) inc.set(nid, []);
    for (const [eid, e] of edges.entries()) { inc.get(e.u).push([eid, 0]); inc.get(e.v).push([eid, 1]); }
    const stubKey = (eid, endI) => eid * 2 + endI;
    const pairedWith = new Map(), junctionInfo = [], halfTrim = new Map(), usedEdges = new Set(), bowtieNodes = new Set();

    // Stage 3A-0: Bowtie
    for (const [eid, e] of edges.entries()) {
        const u = e.u, v = e.v;
        if (u === v || bowtieNodes.has(u) || bowtieNodes.has(v)) continue;
        if (inc.get(u).length !== 3 || inc.get(v).length !== 3) continue;
        const ru = nodeRadii.get(u) || 1.0, rv = nodeRadii.get(v) || 1.0;
        if (Math.max(ru, rv) > cfg.bowtieMaxRadius) continue;
        const bLen = polylineLength(e.pts); if (bLen < 2.5 || bLen > cfg.bowtieMaxLen) continue;
        const su = inc.get(u).filter(st => st[0] !== eid), sv = inc.get(v).filter(st => st[0] !== eid);
        if (su.length !== 2 || sv.length !== 2) continue;
        const pu = nodes.get(u), pv = nodes.get(v), bvx = pv[0] - pu[0], bvy = pv[1] - pu[1], bn = hypot(bvx, bvy);
        if (bn < 1.0) continue;
        const bhx = bvx / bn, bhy = bvy / bn;
        const outerG = (nidS, stS) => {
            const oe = edges.get(stS[0]), ori = stS[1] === 0 ? oe.pts : oe.pts.slice().reverse();
            const g = estimateOutwardGeometry(ori, Math.min(3.5, Math.max(1.5, 0.85 * Math.max(nodeRadii.get(nidS) || 1.0, 1.0))), 6.5, edt2, W2, H2, S);
            return { t: g.t, side: bhx * g.t[1] - bhy * g.t[0] };
        };
        let gu0 = outerG(u, su[0]), gu1 = outerG(u, su[1]), gv0 = outerG(v, sv[0]), gv1 = outerG(v, sv[1]);
        if (gu0.side > gu1.side) { [su[0], su[1]] = [su[1], su[0]]; [gu0, gu1] = [gu1, gu0]; }
        if (gv0.side > gv1.side) { [sv[0], sv[1]] = [sv[1], sv[0]]; [gv0, gv1] = [gv1, gv0]; }
        const du0 = -(gu0.t[0] * bhx + gu0.t[1] * bhy), du1 = -(gu1.t[0] * bhx + gu1.t[1] * bhy);
        const dv0 =  (gv0.t[0] * bhx + gv0.t[1] * bhy), dv1 =  (gv1.t[0] * bhx + gv1.t[1] * bhy);
        const minDot = Math.min(du0, du1, dv0, dv1);
        const angD = (t1, t2) => Math.acos(clamp(-(t1[0] * t2[0] + t1[1] * t2[1]), -1, 1)) * RAD2DEG;
        const x1 = angD(gu0.t, gv1.t), x2 = angD(gu1.t, gv0.t), a1 = angD(gu0.t, gv0.t), a2 = angD(gu1.t, gv1.t), margin = (a1 + a2) - (x1 + x2);
        const isSymX = minDot > (bLen > 26 ? 0.50 : 0.35) && Math.max(x1, x2) <= (bLen > 26 ? Math.min(26, cfg.bowtieMaxPairAngleDeg) : cfg.bowtieMaxPairAngleDeg) && margin >= (bLen > 26 ? Math.max(25, cfg.bowtieMinMarginDeg) : cfg.bowtieMinMarginDeg);
        const nStrong = (du0 > 0.65 ? 1 : 0) + (du1 > 0.65 ? 1 : 0) + (dv0 > 0.65 ? 1 : 0) + (dv1 > 0.65 ? 1 : 0);
        const isAsymX = bLen <= 16 && Math.max(ru, rv) <= 4.5 && nStrong >= 3 && minDot > -0.25 && Math.min(x1, x2) <= 20 && Math.max(x1, x2) <= 85 && margin >= 35;
        if (isSymX || isAsymX) {
            usedEdges.add(eid); bowtieNodes.add(u); bowtieNodes.add(v);
            const dax = gu0.t[0] - gv1.t[0], day = gu0.t[1] - gv1.t[1], dbx = gu1.t[0] - gv0.t[0], dby = gu1.t[1] - gv0.t[1];
            const na = hypot(dax, day), nb = hypot(dbx, dby);
            const btAcuteRad = (na > 1e-6 && nb > 1e-6) ? Math.acos(Math.min(1.0, Math.abs((dax * dbx + day * dby) / (na * nb)))) : (Math.PI * 0.25);
            const webCap = clamp((2.4 * Math.max(ru, rv, 1.25)) / Math.max(Math.sin(btAcuteRad), 0.30), 5.5, 14.0);
            const jMaskR = Math.max(5.5, 2.3 * Math.max(ru, rv), 0.62 * webCap);
            junctionInfo.push([pu[0], pu[1], jMaskR], [pv[0], pv[1], jMaskR], [0.5 * (pu[0] + pv[0]), 0.5 * (pu[1] + pv[1]), Math.max(jMaskR, 0.55 * bLen)]);
            const btU = Math.min(8.5, Math.max(2.5, 1.25 * ru, 0.26 * bLen)), btV = Math.min(8.5, Math.max(2.5, 1.25 * rv, 0.26 * bLen));
            for (const [sa, sb] of [[su[0], sv[1]], [su[1], sv[0]]]) {
                pairedWith.set(stubKey(sa[0], sa[1]), sb); pairedWith.set(stubKey(sb[0], sb[1]), sa);
                const oriA = resamplePolyline(sa[1] === 0 ? edges.get(sa[0]).pts : edges.get(sa[0]).pts.slice().reverse(), 0.5);
                const oriB = resamplePolyline(sb[1] === 0 ? edges.get(sb[0]).pts : edges.get(sb[0]).pts.slice().reverse(), 0.5);
                const trA = Math.max(firstShadeExitTrimPx(oriA, ru, edt2, W2, H2, S, btU), firstCleanHairlineExitTrimPx(oriA, ru, fg2Raw, edt2, W2, H2, S, btU, webCap));
                const trB = Math.max(firstShadeExitTrimPx(oriB, rv, edt2, W2, H2, S, btV), firstCleanHairlineExitTrimPx(oriB, rv, fg2Raw, edt2, W2, H2, S, btV, webCap));
                halfTrim.set(stubKey(sa[0], sa[1]), trA);
                halfTrim.set(stubKey(sb[0], sb[1]), trB);
            }
        }
    }

    // Stage 3A: Local Junction Matching
    for (const [nid, stubs] of inc.entries()) {
        if (stubs.length < 3 || bowtieNodes.has(nid)) continue;
        const rJ = Math.max(nodeRadii.get(nid) || 1.0, 1.0), pN = nodes.get(nid);
        junctionInfo.push([pN[0], pN[1], rJ <= 2.2 ? Math.max(3.2, 1.9 * rJ) : Math.max(5.5, 2.35 * rJ)]);
        const skipPx = Math.min(9.5, Math.max(2.2, 1.15 * rJ));
        const tangents = [], kappas = [], radii = [], orientedRpts = [];
        for (const [eid, endI] of stubs) {
            const ori = endI === 0 ? edges.get(eid).pts : edges.get(eid).pts.slice().reverse();
            orientedRpts.push(resamplePolyline(ori, 0.5));
            const g = estimateOutwardGeometry(ori, skipPx, 10.0, edt2, W2, H2, S);
            tangents.push(g.t); kappas.push(g.kappa); radii.push(g.rad);
        }
        let hasTanMerge = false;
        for (let a = 0; a < stubs.length && !hasTanMerge; a++) for (let b = a + 1; b < stubs.length; b++) if (tangents[a][0] * tangents[b][0] + tangents[a][1] * tangents[b][1] > 0.72) { hasTanMerge = true; break; }
        const pairs = optimalJunctionMatching(tangents, kappas, radii, cfg.maxCrossingAngleDeg, orientedRpts, rJ, fg2Raw, W2, H2, S);
        let xAcuteRad = Math.PI * 0.5;
        if (pairs.length === 2) {
            const dax = tangents[pairs[0][0]][0] - tangents[pairs[0][1]][0], day = tangents[pairs[0][0]][1] - tangents[pairs[0][1]][1];
            const dbx = tangents[pairs[1][0]][0] - tangents[pairs[1][1]][0], dby = tangents[pairs[1][0]][1] - tangents[pairs[1][1]][1];
            const na = hypot(dax, day), nb = hypot(dbx, dby);
            if (na > 1e-6 && nb > 1e-6) xAcuteRad = Math.acos(Math.min(1.0, Math.abs((dax * dbx + day * dby) / (na * nb))));
        }
        const isAcuteX = (pairs.length === 2 && xAcuteRad < 75 * DEG2RAD);
        const acuteCap = isAcuteX ? clamp((2.4 * rJ) / Math.max(Math.sin(xAcuteRad), 0.30), 5.5, 13.5) : 7.5;
        if (isAcuteX) {
            junctionInfo[junctionInfo.length - 1][2] = Math.max(junctionInfo[junctionInfo.length - 1][2], Math.min(11.0, 0.72 * acuteCap));
        }
        for (const [i, j] of pairs) {
            const si = stubs[i], sj = stubs[j];
            pairedWith.set(stubKey(si[0], si[1]), sj); pairedWith.set(stubKey(sj[0], sj[1]), si);
            if (hasTanMerge && Math.max(radii[i], radii[j]) >= 1.65) {
                const bt = Math.min(Math.max(skipPx * 1.45, 4.5), 6.5);
                halfTrim.set(stubKey(si[0], si[1]), bt); halfTrim.set(stubKey(sj[0], sj[1]), bt);
            } else {
                let bt = Math.min(skipPx * 0.85, 4.5);
                if (isAcuteX) bt = Math.max(bt, Math.min(8.0, 1.35 * rJ / Math.max(Math.sin(0.5 * xAcuteRad), 0.35)));
                let trI = firstShadeExitTrimPx(orientedRpts[i], rJ, edt2, W2, H2, S, bt);
                let trJ = firstShadeExitTrimPx(orientedRpts[j], rJ, edt2, W2, H2, S, bt);
                if (isAcuteX) {
                    trI = Math.max(trI, firstCleanHairlineExitTrimPx(orientedRpts[i], rJ, fg2Raw, edt2, W2, H2, S, bt, acuteCap));
                    trJ = Math.max(trJ, firstCleanHairlineExitTrimPx(orientedRpts[j], rJ, fg2Raw, edt2, W2, H2, S, bt, acuteCap));
                }
                halfTrim.set(stubKey(si[0], si[1]), trI);
                halfTrim.set(stubKey(sj[0], sj[1]), trJ);
            }
        }
    }

    // Stage 3A-2: 2-Pass Shared-Trunk Crossing
    const sharedTrunkBridge = new Map(), pairStKey = (a, b) => `${a[0]}_${a[1]}_${b[0]}_${b[1]}`;
    const nearStubDir = (eidS, endI) => {
        const rp = resamplePolyline(endI === 0 ? edges.get(eidS).pts : edges.get(eidS).pts.slice().reverse(), 0.5);
        const i0 = Math.min(2, Math.max(0, rp.length - 2)), i1 = Math.min(rp.length - 1, i0 + 9);
        const dx = rp[i1][0] - rp[i0][0], dy = rp[i1][1] - rp[i0][1], dn = hypot(dx, dy);
        return dn > 1e-6 ? [dx / dn, dy / dn] : [1, 0];
    };
    for (const [eid, e] of edges.entries()) {
        if (usedEdges.has(eid)) continue;
        const u = e.u, v = e.v; if (u === v || inc.get(u).length !== 3 || inc.get(v).length !== 3) continue;
        const bLen = polylineLength(e.pts); if (bLen < 2.0 || bLen > 15.0) continue;
        if (!pairedWith.has(stubKey(eid, 0)) || !pairedWith.has(stubKey(eid, 1))) continue;
        const suFree = inc.get(u).filter(st => !(st[0] === eid && st[1] === 0) && !pairedWith.has(stubKey(st[0], st[1])));
        const svFree = inc.get(v).filter(st => !(st[0] === eid && st[1] === 1) && !pairedWith.has(stubKey(st[0], st[1])));
        if (suFree.length !== 1 || svFree.length !== 1) continue;
        const suF = suFree[0], svF = svFree[0]; if (suF[0] === svF[0] && suF[1] === svF[1]) continue;
        const pu = nodes.get(u), pv = nodes.get(v), bvx = pv[0] - pu[0], bvy = pv[1] - pu[1], bn = hypot(bvx, bvy); if (bn < 1.0) continue;
        const bux = bvx / bn, buy = bvy / bn, tu = nearStubDir(suF[0], suF[1]), tv = nearStubDir(svF[0], svF[1]);
        const duOut = -(tu[0] * bux + tu[1] * buy), dvOut = (tv[0] * bux + tv[1] * buy);
        if (duOut > 0.02 && dvOut > 0.02 && Math.max(duOut, dvOut) >= 0.60) {
            pairedWith.set(stubKey(suF[0], suF[1]), svF); pairedWith.set(stubKey(svF[0], svF[1]), suF);
            const rSh = Math.max(nodeRadii.get(u) || 1.0, nodeRadii.get(v) || 1.0, 1.2);
            if (duOut >= 0.72 && dvOut >= 0.72) {
                const rpTr = resamplePolyline(e.pts, 0.5);
                sharedTrunkBridge.set(pairStKey(suF, svF), rpTr); sharedTrunkBridge.set(pairStKey(svF, suF), rpTr.slice().reverse());
                halfTrim.set(stubKey(suF[0], suF[1]), Math.min(2.5, 0.25 * bLen));
                halfTrim.set(stubKey(svF[0], svF[1]), Math.min(2.5, 0.25 * bLen));
            } else {
                // Oblique shared-trunk crossing: back out to clean outer hairline anchors & Hermite-bridge smoothly across!
                const oriU = resamplePolyline(suF[1] === 0 ? edges.get(suF[0]).pts : edges.get(suF[0]).pts.slice().reverse(), 0.5);
                const oriV = resamplePolyline(svF[1] === 0 ? edges.get(svF[0]).pts : edges.get(svF[0]).pts.slice().reverse(), 0.5);
                const baseSh = Math.min(5.0, Math.max(2.2, 0.35 * bLen));
                const capSh = clamp(bLen * 0.85 + 3.0 * rSh, 6.0, 13.0);
                halfTrim.set(stubKey(suF[0], suF[1]), firstCleanHairlineExitTrimPx(oriU, rSh, fg2Raw, edt2, W2, H2, S, baseSh, capSh));
                halfTrim.set(stubKey(svF[0], svF[1]), firstCleanHairlineExitTrimPx(oriV, rSh, fg2Raw, edt2, W2, H2, S, baseSh, capSh));
                junctionInfo.push([0.5 * (pu[0] + pv[0]), 0.5 * (pu[1] + pv[1]), Math.max(5.0, 0.55 * bLen + 1.5 * rSh)]);
            }
        }
    }

    function canAbsorbMicroBridge(pPrev, pMid, pNext, rawLen) {
        if ((rawLen > 22.0 && polylineLength(pMid) > 12.0) || pPrev.length < 6 || pNext.length < 6) return false;
        const t0 = estimateTerminalDirCurv(pPrev, true, 10.0).tOut, t1 = estimateTerminalDirCurv(pNext, false, 10.0).tOut;
        const pA = pPrev[pPrev.length - 1], pB = pNext[0], dist = hypot(pB[0] - pA[0], pB[1] - pA[1]);
        if (dist < 2.0 || dist > 68.0) return false;
        const ux = (pB[0] - pA[0]) / dist, uy = (pB[1] - pA[1]) / dist;
        const c1 = t0[0] * ux + t0[1] * uy, c2 = -(t1[0] * ux + t1[1] * uy);
        const angTurn = Math.acos(clamp(-(t0[0] * t1[0] + t0[1] * t1[1]), -1, 1)) * RAD2DEG;
        if (c1 < 0.58 || c2 < 0.58 || angTurn > 68.0) return false;
        const hb = hermiteBridge(pA, t0, pB, [-t1[0], -t1[1]], 0.5), midPt = pMid[pMid.length >> 1];
        let minD = 1e9; for (let k = 0; k < hb.length; k++) { const d = hypot(hb[k][0] - midPt[0], hb[k][1] - midPt[1]); if (d < minD) minD = d; }
        if (minD > 5.5) return false;
        let hitCnt = 0, minFg = 1e9;
        for (let k = 0; k < hb.length; k++) {
            const k0 = k > 0 ? k - 1 : 0, k1 = k + 1 < hb.length ? k + 1 : hb.length - 1;
            const dx = hb[k1][0] - hb[k0][0], dy = hb[k1][1] - hb[k0][1], dn = Math.max(hypot(dx, dy), 1e-6), nx = -dy / dn, ny = dx / dn;
            let bMk = 0, bFg = 0;
            for (const off of [-0.75, 0, 0.75]) {
                const sx = clamp((hb[k][0] + off * nx) * S, 0, W2 - 1), sy = clamp((hb[k][1] + off * ny) * S, 0, H2 - 1);
                const mk = bilinearSampleClamped(mask2, W2, H2, sx, sy), fv = bilinearSampleClamped(fg2Raw, W2, H2, sx, sy);
                if (mk > bMk) bMk = mk; if (fv > bFg) bFg = fv;
            }
            if (bMk > 0.35 || bFg > 0.12) hitCnt++; if (bFg < minFg) minFg = bFg;
        }
        return (hitCnt / hb.length) >= (angTurn <= 25 ? 0.85 : 0.90) && minFg >= (angTurn <= 25 ? 0.05 : 0.08);
    }

    function stitchEdgeSequence(seq, closed) {
        const piecesP = [], piecesM = [], rawLens = [];
        for (let idx = 0; idx < seq.length; idx++) {
            const [eid, fwd] = seq[idx];
            let pts = resamplePolyline(fwd ? edges.get(eid).pts : edges.get(eid).pts.slice().reverse(), 0.5);
            rawLens.push((pts.length - 1) * 0.5);
            let bmask = new Uint8Array(pts.length);
            const stStart = stubKey(eid, fwd ? 0 : 1), stEnd = stubKey(eid, fwd ? 1 : 0);
            if ((idx > 0 || closed) && halfTrim.has(stStart)) { const tr = trimPtsAndAux(pts, bmask, null, halfTrim.get(stStart), true); pts = tr.pts; bmask = tr.mask; }
            if ((idx < seq.length - 1 || closed) && halfTrim.has(stEnd)) { const tr = trimPtsAndAux(pts, bmask, null, halfTrim.get(stEnd), false); pts = tr.pts; bmask = tr.mask; }
            piecesP.push(pts); piecesM.push(bmask);
        }
        let keepIdx = piecesP.map((_, i) => i);
        if (piecesP.length >= 3) {
            const cleaned = [0]; let kScan = 1;
            while (kScan < piecesP.length - 1) {
                const prevI = cleaned[cleaned.length - 1], [ep, fp] = seq[prevI], [ec, fc] = seq[kScan], [en, fn] = seq[kScan + 1];
                const isSh = sharedTrunkBridge.has(pairStKey([ep, fp ? 1 : 0], [ec, fc ? 0 : 1])) || sharedTrunkBridge.has(pairStKey([ec, fc ? 1 : 0], [en, fn ? 0 : 1]));
                if (!isSh && canAbsorbMicroBridge(piecesP[prevI], piecesP[kScan], piecesP[kScan + 1], rawLens[kScan])) { kScan++; continue; }
                cleaned.push(kScan); kScan++;
            }
            cleaned.push(piecesP.length - 1); keepIdx = cleaned;
        }
        const seqU = keepIdx.map(i => seq[i]), pU = keepIdx.map(i => piecesP[i]), mU = keepIdx.map(i => piecesM[i]);
        const outP = pU[0].slice(), outM = Array.from(mU[0]);
        for (let k = 0; k < pU.length - 1; k++) {
            const pNext = pU[k + 1], [ea, fa] = seqU[k], [eb, fb] = seqU[k + 1], tk = pairStKey([ea, fa ? 1 : 0], [eb, fb ? 0 : 1]);
            let bridge;
            if (sharedTrunkBridge.has(tk)) {
                const tr = sharedTrunkBridge.get(tk).map(p => p.slice()); tr[0] = outP[outP.length - 1].slice(); tr[tr.length - 1] = pNext[0].slice(); bridge = resamplePolyline(tr, 0.5);
            } else {
                const t0 = estimateTerminalDirCurv(outP, true, 10.0).tOut, t1 = estimateTerminalDirCurv(pNext, false, 10.0).tOut;
                bridge = hermiteBridge(outP[outP.length - 1], t0, pNext[0], [-t1[0], -t1[1]], 0.5);
            }
            for (let b = 1; b < bridge.length; b++) { outP.push(bridge[b]); outM.push(1); }
            for (let b = 1; b < pNext.length; b++) { outP.push(pNext[b]); outM.push(mU[k + 1][b]); }
        }
        if (closed && pU.length >= 1) {
            const t0 = estimateTerminalDirCurv(outP, true, 8.0).tOut, t1 = estimateTerminalDirCurv(pU[0], false, 8.0).tOut;
            const bridge = hermiteBridge(outP[outP.length - 1], t0, pU[0][0], [-t1[0], -t1[1]], 0.5);
            for (let b = 1; b < bridge.length; b++) { outP.push(bridge[b]); outM.push(1); }
        }
        const [fe, ff] = seq[0], [le, lf] = seq[seq.length - 1];
        const startNid = ff ? edges.get(fe).u : edges.get(fe).v, endNid = lf ? edges.get(le).v : edges.get(le).u;
        return {
            pts: outP, bridgeMask: Uint8Array.from(outM), priorMode: new Int8Array(outP.length),
            forcedCorners: [], suppressWindows: [], isGuided: false, closed,
            startJunc: !closed && (inc.get(startNid)?.length || 0) >= 3, startR: nodeRadii.get(startNid) || 1.0,
            endJunc: !closed && (inc.get(endNid)?.length || 0) >= 3, endR: nodeRadii.get(endNid) || 1.0
        };
    }

    let strokeObjs = [];
    for (const eid of edges.keys()) {
        for (let stEnd = 0; stEnd < 2; stEnd++) {
            if (usedEdges.has(eid)) break;
            if (pairedWith.has(stubKey(eid, stEnd))) continue;
            const seq = []; let curEid = eid, curEntry = stEnd;
            while (!usedEdges.has(curEid)) {
                usedEdges.add(curEid); seq.push([curEid, curEntry === 0]);
                const exK = stubKey(curEid, 1 - curEntry); if (!pairedWith.has(exK)) break;
                const nxt = pairedWith.get(exK); curEid = nxt[0]; curEntry = nxt[1];
            }
            strokeObjs.push(stitchEdgeSequence(seq, false));
        }
    }
    for (const eid of edges.keys()) {
        if (usedEdges.has(eid)) continue;
        const seq = []; let curEid = eid, curEntry = 0;
        while (!usedEdges.has(curEid)) {
            usedEdges.add(curEid); seq.push([curEid, curEntry === 0]);
            const exK = stubKey(curEid, 1 - curEntry); if (!pairedWith.has(exK)) break;
            const nxt = pairedWith.get(exK); curEid = nxt[0]; curEntry = nxt[1];
        }
        strokeObjs.push(stitchEdgeSequence(seq, true));
    }
    strokeObjs = strokeObjs.filter(st => !(!st.closed && (st.startJunc !== st.endJunc) && polylineLength(st.pts) <= Math.max(10.5, 3.0 * (st.startJunc ? st.startR : st.endR))));

    // Stage 3B: Across-Shade T-Stub Reconnection
    const cosAlignMin = Math.cos(cfg.acrossInkMaxAlignDeg * DEG2RAD);
    for (let pass = 0; pass < 8; pass++) {
        const jEnds = [];
        for (let si = 0; si < strokeObjs.length; si++) {
            const st = strokeObjs[si]; if (st.closed || st.pts.length < 6) continue;
            for (const isEnd of [false, true]) {
                let isJ = isEnd ? st.endJunc : st.startJunc, rJ = Math.max(isEnd ? st.endR : st.startR, 1.0);
                if (!isJ) {
                    const pTip = isEnd ? st.pts[st.pts.length - 1] : st.pts[0], tChk = estimateTerminalDirCurv(st.pts, isEnd, 6.0).tOut;
                    const rAh = edt2[clamp(Math.round((pTip[1] + 4.0 * tChk[1]) * S), 0, H2 - 1) * W2 + clamp(Math.round((pTip[0] + 4.0 * tChk[0]) * S), 0, W2 - 1)] / S;
                    if (rAh < 2.8) continue; rJ = rAh;
                }
                const ori = isEnd ? st.pts.slice().reverse() : st.pts;
                const trimD = firstShadeExitTrimPx(ori, rJ, edt2, W2, H2, S, Math.max(2.6, 1.45 * rJ));
                const tr = trimPtsAndAux(st.pts, st.bridgeMask, st.priorMode, trimD, !isEnd);
                const { tOut, kappa } = estimateTerminalDirCurv(tr.pts, isEnd, 10.0);
                jEnds.push({ si, isEnd, pAnc: isEnd ? tr.pts[tr.pts.length - 1] : tr.pts[0], tOut, kappa, trimD, rJ });
            }
        }
        if (jEnds.length < 2) break;
        const sh = new SpatialHash2D(cfg.acrossInkMaxDist);
        for (let i = 0; i < jEnds.length; i++) sh.add(jEnds[i].pAnc[0], jEnds[i].pAnc[1], i);
        const scored = [];
        for (const [i, j] of sh.queryPairs(cfg.acrossInkMaxDist)) {
            const ei = jEnds[i], ej = jEnds[j];
            if (ei.si === ej.si && strokeObjs[ei.si].pts.length < 24) continue;
            const vx = ej.pAnc[0] - ei.pAnc[0], vy = ej.pAnc[1] - ei.pAnc[1], dist = hypot(vx, vy); if (dist < 0.8) continue;
            const ux = vx / dist, uy = vy / dist, c1 = ei.tOut[0] * ux + ei.tOut[1] * uy, c2 = -(ej.tOut[0] * ux + ej.tOut[1] * uy);
            if (c1 < cosAlignMin || c2 < cosAlignMin) continue;
            const t2fx = -ej.tOut[0], t2fy = -ej.tOut[1];
            const ang1 = Math.acos(clamp(c1, -1, 1)) * RAD2DEG, ang2 = Math.acos(clamp(c2, -1, 1)) * RAD2DEG;
            const angTurn = Math.acos(clamp(ei.tOut[0] * t2fx + ei.tOut[1] * t2fy, -1, 1)) * RAD2DEG;
            const sa1 = Math.atan2(ux * ei.tOut[1] - uy * ei.tOut[0], c1) * RAD2DEG, sa2 = Math.atan2(ux * t2fy - uy * t2fx, c2) * RAD2DEG;
            const symErr = Math.abs(sa1 + sa2), isCArch = (sa1 * sa2 <= 10.0) || Math.min(Math.abs(sa1), Math.abs(sa2)) <= 6.5;
            if (sa1 * sa2 > 180.0 && Math.max(Math.abs(sa1), Math.abs(sa2)) > 17.0) continue;
            if (angTurn > cfg.acrossInkMaxTurnDeg && !(Math.max(ei.rJ, ej.rJ) >= 2.5 && dist <= cfg.acrossInkArchMaxDist && isCArch && symErr <= cfg.acrossInkArchMaxSymDeg && angTurn <= cfg.acrossInkArchMaxTurnDeg)) continue;
            const bridge = hermiteBridge(ei.pAnc, ei.tOut, ej.pAnc, [t2fx, t2fy], 0.5); if (bridge.length < 3) continue;
            let covHit = 0, minFg = 1e9;
            for (let k = 1; k < bridge.length - 1; k++) {
                const sx = clamp(bridge[k][0] * S, 0, W2 - 1), sy = clamp(bridge[k][1] * S, 0, H2 - 1);
                const fv = bilinearSampleClamped(fg2Raw, W2, H2, sx, sy), mv = bilinearSampleClamped(mask2, W2, H2, sx, sy);
                if (mv > 0.35 || fv > 0.17) covHit++; if (fv < minFg) minFg = fv;
            }
            if (covHit / (bridge.length - 2) < cfg.acrossInkMinCoverage || minFg < (angTurn > cfg.acrossInkMaxTurnDeg ? 0.24 : cfg.acrossInkMinFg)) continue;
            scored.push({ cost: 0.55 * dist + 1.1 * (ang1 + ang2) + 0.5 * angTurn + (isCArch ? 0.6 * symErr : 1.5 * symErr + 12.0) + 90.0 * Math.abs(ei.kappa + ej.kappa), ei, ej, bridge });
        }
        if (scored.length === 0) break;
        scored.sort((a, b) => a.cost - b.cost);
        const usedS = new Set(), toDel = new Set(); let applied = 0;
        for (const { ei, ej, bridge } of scored) {
            if (usedS.has(ei.si) || usedS.has(ej.si)) continue;
            usedS.add(ei.si); usedS.add(ej.si); applied++;
            for (let k = 0; k < bridge.length; k += Math.max(1, bridge.length >> 2)) junctionInfo.push([bridge[k][0], bridge[k][1], 4.5]);
            if (ei.si === ej.si) {
                const st = strokeObjs[ei.si];
                let t1 = trimPtsAndAux(st.pts, st.bridgeMask, st.priorMode, ei.trimD, !ei.isEnd);
                t1 = trimPtsAndAux(t1.pts, t1.mask, t1.prior, ej.trimD, !ej.isEnd);
                const brU = ei.isEnd ? bridge : bridge.slice().reverse(), mc = Uint8Array.from(t1.mask);
                for (let k = 0; k < Math.min(4, mc.length); k++) { mc[k] = 1; mc[mc.length - 1 - k] = 1; }
                const outP = t1.pts.concat(brU.slice(1)), outM = new Uint8Array(outP.length); outM.set(mc); outM.fill(1, mc.length);
                const outPr = new Int8Array(outP.length); if (t1.prior) outPr.set(t1.prior);
                st.pts = outP; st.bridgeMask = outM; st.priorMode = outPr; st.closed = true; st.startJunc = false; st.endJunc = false;
            } else {
                const stA = strokeObjs[ei.si], stB = strokeObjs[ej.si];
                const trA = trimPtsAndAux(ei.isEnd ? stA.pts : stA.pts.slice().reverse(), ei.isEnd ? stA.bridgeMask : stA.bridgeMask.slice().reverse(), ei.isEnd ? stA.priorMode : stA.priorMode.slice().reverse(), ei.trimD, false);
                const trB = trimPtsAndAux(!ej.isEnd ? stB.pts : stB.pts.slice().reverse(), !ej.isEnd ? stB.bridgeMask : stB.bridgeMask.slice().reverse(), !ej.isEnd ? stB.priorMode : stB.priorMode.slice().reverse(), ej.trimD, true);
                const ma = Uint8Array.from(trA.mask), mb = Uint8Array.from(trB.mask);
                for (let k = 0; k < Math.min(4, ma.length); k++) ma[ma.length - 1 - k] = 1;
                for (let k = 0; k < Math.min(4, mb.length); k++) mb[k] = 1;
                const brMid = bridge.slice(1), pbTail = trB.pts.slice(1), outP = trA.pts.concat(brMid, pbTail);
                const outM = new Uint8Array(outP.length); outM.set(ma, 0); outM.fill(1, ma.length, ma.length + brMid.length); outM.set(mb.subarray(1), ma.length + brMid.length);
                const outPr = new Int8Array(outP.length); outPr.set(trA.prior, 0); outPr.set(trB.prior.subarray(1), ma.length + brMid.length);
                strokeObjs[ei.si] = {
                    pts: outP, bridgeMask: outM, priorMode: outPr, forcedCorners: [], suppressWindows: [], isGuided: false, closed: false,
                    startJunc: ei.isEnd ? stA.startJunc : stA.endJunc, startR: ei.isEnd ? stA.startR : stA.endR,
                    endJunc: !ej.isEnd ? stB.endJunc : stB.startJunc, endR: !ej.isEnd ? stB.endR : stB.startR
                };
                toDel.add(ej.si);
            }
        }
        if (toDel.size > 0) strokeObjs = strokeObjs.filter((_, idx) => !toDel.has(idx));
        if (applied === 0) break;
    }

    // Stage 3B-2: Colinear Across-Shade Continuity
    for (let pass = 0; pass < 6; pass++) {
        const oEnds = [];
        for (let si = 0; si < strokeObjs.length; si++) {
            const st = strokeObjs[si], pts = st.pts;
            if (st.closed || pts.length < 6 || hypot(pts[0][0] - pts[pts.length - 1][0], pts[0][1] - pts[pts.length - 1][1]) < 1.5) continue;
            oEnds.push({ si, isEnd: false, p: pts[0], t: estimateTerminalDirCurv(pts, false, 8.0).tOut });
            oEnds.push({ si, isEnd: true, p: pts[pts.length - 1], t: estimateTerminalDirCurv(pts, true, 8.0).tOut });
        }
        if (oEnds.length < 2) break;
        const sh = new SpatialHash2D(65.0); for (let i = 0; i < oEnds.length; i++) sh.add(oEnds[i].p[0], oEnds[i].p[1], i);
        const scored = [];
        for (const [i, j] of sh.queryPairs(65.0)) {
            const ei = oEnds[i], ej = oEnds[j]; if (ei.si === ej.si) continue;
            const vx = ej.p[0] - ei.p[0], vy = ej.p[1] - ei.p[1], dist = hypot(vx, vy); if (dist < 6.0) continue;
            const ux = vx / dist, uy = vy / dist, c1 = ei.t[0] * ux + ei.t[1] * uy, c2 = -(ej.t[0] * ux + ej.t[1] * uy);
            const angTurn = Math.acos(clamp(-(ei.t[0] * ej.t[0] + ei.t[1] * ej.t[1]), -1, 1)) * RAD2DEG;
            if (c1 < 0.88 || c2 < 0.88 || angTurn > 28.0) continue;
            const bridge = hermiteBridge(ei.p, ei.t, ej.p, [-ej.t[0], -ej.t[1]], 0.5);
            const m0 = bridge.length > 2 ? 1 : 0, m1 = bridge.length > 2 ? bridge.length - 1 : bridge.length;
            let maxFg = 0, sumFg = 0, covCnt = 0, lowRun = 0, maxLow = 0;
            for (let k = m0; k < m1; k++) {
                const sx = clamp(bridge[k][0] * S, 0, W2 - 1), sy = clamp(bridge[k][1] * S, 0, H2 - 1);
                const fv = bilinearSampleClamped(fg2Raw, W2, H2, sx, sy), rv = bilinearSampleClamped(ridge2, W2, H2, sx, sy), mv = bilinearSampleClamped(mask2, W2, H2, sx, sy);
                if (fv > maxFg) maxFg = fv; sumFg += fv;
                if (mv > 0.35 || fv >= 0.032 || rv >= 0.14) covCnt++;
                if (mv <= 0.35 && fv < 0.025 && rv < 0.11) { lowRun++; if (lowRun > maxLow) maxLow = lowRun; } else lowRun = 0;
            }
            const lenM = m1 - m0, meanFg = sumFg / lenM;
            if (maxFg < 0.45 || meanFg < 0.22 || covCnt / lenM < 0.68 || maxLow * 0.5 > 10.0) continue;
            scored.push({ cost: 0.4 * dist + 18.0 * (2 - c1 - c2) + 0.5 * angTurn - 12.0 * meanFg, ei, ej, bridge });
        }
        if (scored.length === 0) break;
        scored.sort((a, b) => a.cost - b.cost);
        const usedS = new Set(), toDel = new Set(); let applied = 0;
        for (const { ei, ej, bridge } of scored) {
            if (usedS.has(ei.si) || usedS.has(ej.si)) continue;
            usedS.add(ei.si); usedS.add(ej.si); applied++;
            for (let k = 0; k < bridge.length; k += Math.max(1, Math.floor(bridge.length / 5))) junctionInfo.push([bridge[k][0], bridge[k][1], 4.5]);
            strokeObjs[ei.si] = concatTwoStrokes(strokeObjs[ei.si], ei.isEnd, strokeObjs[ej.si], ej.isEnd, bridge, true);
            toDel.add(ej.si);
        }
        if (toDel.size > 0) strokeObjs = strokeObjs.filter((_, idx) => !toDel.has(idx));
        if (applied === 0) break;
    }

    // Stage 3C-0: Tip-Hook Cleaning
    for (let si = 0; si < strokeObjs.length; si++) {
        const st = strokeObjs[si]; if (st.closed || st.pts.length < 52) continue;
        for (const isEnd of [false, true]) {
            if (st.pts.length < 52) break;
            const ori = isEnd ? st.pts.slice().reverse() : st.pts;
            const sub = ori.slice(0, Math.min(ori.length, 56)), ang = turningAnglesAtScale(sub, 4);
            let pkI = 4, pkAng = -1;
            for (let k = 4; k < Math.min(sub.length - 8, 25); k++) if (ang[k] > pkAng) { pkAng = ang[k]; pkI = k; }
            const p2k = sub[Math.min(sub.length - 1, 8)], p3k = sub[Math.min(sub.length - 1, pkI + 12)];
            const t1x = sub[0][0] - p2k[0], t1y = sub[0][1] - p2k[1], t2x = sub[pkI][0] - p3k[0], t2y = sub[pkI][1] - p3k[1];
            const n1 = hypot(t1x, t1y), n2 = hypot(t2x, t2y);
            const devDeg = (n1 > 1e-5 && n2 > 1e-5) ? Math.acos(clamp((t1x * t2x + t1y * t2y) / (n1 * n2), -1, 1)) * RAD2DEG : 0;
            let cutI = pkI; while (cutI < Math.min(ang.length - 1, pkI + 6) && ang[cutI] >= 18.0) cutI++;
            if (cutI <= 0 || pkAng < 44.0 || devDeg < 34.0) continue;
            const hFg = []; for (let k = 0; k <= cutI; k++) hFg.push(bilinearSampleClamped(fg2Raw, W2, H2, ori[k][0] * S, ori[k][1] * S));
            const isFaintBlotch = (pkAng >= 56.0 && devDeg >= 52.0 && medianArray(hFg) < 0.32);
            let unlocksBridge = false;
            if (!isFaintBlotch) {
                const trOri = ori.slice(cutI);
                const pCand = trOri[0], tCand = estimateTerminalDirCurv(trOri, false, 7.0).tOut;
                for (let sj = 0; sj < strokeObjs.length && !unlocksBridge; sj++) {
                    if (sj === si || strokeObjs[sj].closed || strokeObjs[sj].pts.length < 10) continue;
                    for (const ej of [false, true]) {
                        const pj = ej ? strokeObjs[sj].pts[strokeObjs[sj].pts.length - 1] : strokeObjs[sj].pts[0];
                        const vx = pj[0] - pCand[0], vy = pj[1] - pCand[1], db = hypot(vx, vy);
                        if (db < 1.0 || db > 28.0) continue;
                        const tj = estimateTerminalDirCurv(strokeObjs[sj].pts, ej, 7.0).tOut;
                        const ux = vx / db, uy = vy / db;
                        if (tCand[0] * ux + tCand[1] * uy >= 0.78 && -(tj[0] * ux + tj[1] * uy) >= 0.78) {
                            const br = hermiteBridge(pCand, tCand, pj, [-tj[0], -tj[1]], 0.5);
                            let sF = 0, sR = 0;
                            for (let k = 0; k < br.length; k++) {
                                sF += bilinearSampleClamped(fg2Raw, W2, H2, br[k][0] * S, br[k][1] * S);
                                sR += bilinearSampleClamped(ridge2, W2, H2, br[k][0] * S, br[k][1] * S);
                            }
                            if (sF / br.length >= 0.030 || sR / br.length >= 0.12) { unlocksBridge = true; break; }
                        }
                    }
                }
            }
            if (isFaintBlotch || unlocksBridge) {
                const mO = isEnd ? st.bridgeMask.slice().reverse() : st.bridgeMask, prO = isEnd ? st.priorMode.slice().reverse() : st.priorMode;
                st.pts = isEnd ? ori.slice(cutI).reverse() : ori.slice(cutI);
                st.bridgeMask = isEnd ? mO.slice(cutI).reverse() : mO.slice(cutI);
                st.priorMode = isEnd ? prO.slice(cutI).reverse() : prO.slice(cutI);
            }
        }
    }
    return { strokeObjs, junctionInfo };
}

function traceSe2ElasticaGeodesic(pStart, tStart, pGoal, tGoalIn, zDirVol, nZ, W, H, maxLen = 110, stepPx = 1.6, maxExp = 8000, breakZones = null, se2GeoCache = null) {
    const chord = hypot(pGoal[0] - pStart[0], pGoal[1] - pStart[1]), pad = Math.max(30.0, 0.55 * chord);
    const xmin = Math.max(2, Math.min(pStart[0], pGoal[0]) - pad), xmax = Math.min(W - 3, Math.max(pStart[0], pGoal[0]) + pad);
    const ymin = Math.max(2, Math.min(pStart[1], pGoal[1]) - pad), ymax = Math.min(H - 3, Math.max(pStart[1], pGoal[1]) + pad);
    const localBreaks = filterBreakZonesByBox(breakZones, xmin, ymin, xmax, ymax);
    let geoKey = null;
    if (se2GeoCache) {
        const hp = [0x811c9dc5, 0x811c9dc5];
        _hashMixF64(hp, pStart[0]); _hashMixF64(hp, pStart[1]);
        _hashMixF64(hp, tStart[0]); _hashMixF64(hp, tStart[1]);
        _hashMixF64(hp, pGoal[0]);  _hashMixF64(hp, pGoal[1]);
        _hashMixF64(hp, tGoalIn[0]); _hashMixF64(hp, tGoalIn[1]);
        _hashMixF64(hp, maxLen); _hashMixF64(hp, stepPx); _hashMixI32(hp, maxExp);
        geoKey = `${hp[0].toString(16)}_${hp[1].toString(16)}|${breakZonesSig(localBreaks)}`;
        if (se2GeoCache.has(geoKey)) {
            const hit = se2GeoCache.get(geoKey);
            if (!hit) return null;
            return { ...hit, pts: hit.pts.map(p => [p[0], p[1]]) };
        }
    }
    const nH = 32, dth = (2 * Math.PI) / nH, cosL = new Float64Array(nH), sinL = new Float64Array(nH), zBinLut = new Int32Array(nH);
    for (let h = 0; h < nH; h++) { cosL[h] = Math.cos(h * dth); sinL[h] = Math.sin(h * dth); zBinLut[h] = Math.round(((h % (nH >> 1)) * nZ) / (nH >> 1)) % nZ; }
    const angToH = (vx, vy) => { let a = Math.atan2(vy, vx); if (a < 0) a += 2 * Math.PI; return Math.round(a / dth) % nH; };
    const h0 = angToH(tStart[0], tStart[1]), hg = angToH(tGoalIn[0], tGoalIn[1]);
    const invCell = 1.0 / stepPx, keyOf = (x, y, h) => ((Math.round(x * invCell) * 4096 + Math.round(y * invCell)) * 64) + h;
    const minCPerPx = 0.15, startK = keyOf(pStart[0], pStart[1], h0);
    const gCost = new Map([[startK, 0]]), posMap = new Map([[startK, [pStart[0], pStart[1], 0]]]), parent = new Map(), pq = new MinHeap();
    pq.push([chord * minCPerPx, 0, startK]);
    let bestGoalK = -1, bestGoalCost = 1e9, expansions = 0;
    const steers = [[-2, 0.65], [-1, 0.12], [0, 0.0], [1, 0.12], [2, 0.65]];
    while (pq.size > 0 && expansions < maxExp) {
        const [fCur, gCur, ck] = pq.pop();
        if (gCur > (gCost.get(ck) ?? 1e9) + 1e-6) continue;
        if (fCur >= bestGoalCost) break;
        expansions++;
        const [x, y, alen] = posMap.get(ck), h = ck & 63, dg = hypot(pGoal[0] - x, pGoal[1] - y);
        if (dg <= 4.5 && alen >= 6.0) {
            let dh = Math.abs(h - hg); dh = Math.min(dh, nH - dh);
            if (dh <= 3) { const totC = gCur + dg * 0.5 + dh * 0.8; if (totC < bestGoalCost) { bestGoalCost = totC; bestGoalK = ck; } continue; }
        }
        if (alen >= maxLen) continue;
        for (let s = 0; s < 5; s++) {
            const nh = (h + steers[s][0] + nH) % nH, nx = x + stepPx * cosL[nh], ny = y + stepPx * sinL[nh];
            if (nx < xmin || nx > xmax || ny < ymin || ny > ymax) continue;
            if (localBreaks && segIntersectsBreakZones(x, y, nx, ny, localBreaks)) continue;
            const zv = zDirVol[zBinLut[nh]][clamp(Math.round(0.5 * (y + ny)), 0, H - 1) * W + clamp(Math.round(0.5 * (x + nx)), 0, W - 1)];
            const ng = gCur + stepPx * (1.15 - 1.00 * clamp(zv / 4.0, 0, 1)) + steers[s][1], nk = keyOf(nx, ny, nh);
            if (ng < (gCost.get(nk) ?? 1e9)) {
                gCost.set(nk, ng); posMap.set(nk, [nx, ny, alen + stepPx]); parent.set(nk, ck);
                pq.push([ng + hypot(pGoal[0] - nx, pGoal[1] - ny) * minCPerPx, ng, nk]);
            }
        }
    }
    if (bestGoalK < 0) {
        if (se2GeoCache) lruSet(se2GeoCache, geoKey, null, 4096);
        return null;
    }
    const rawChain = []; let cur = bestGoalK;
    while (parent.has(cur)) { const [cx, cy] = posMap.get(cur); rawChain.push([cx, cy]); cur = parent.get(cur); }
    rawChain.push([pStart[0], pStart[1]]); rawChain.reverse();
    while (rawChain.length > 4 && hypot(rawChain[rawChain.length - 1][0] - pGoal[0], rawChain[rawChain.length - 1][1] - pGoal[1]) < 5.0) rawChain.pop();
    let arr = rawChain;
    if (arr.length >= 5) arr = arr.concat(hermiteBridge(arr[arr.length - 1], estimateTerminalDirCurv(arr, true, 6.0).tOut, pGoal, tGoalIn, 0.5).slice(1));
    else arr.push([pGoal[0], pGoal[1]]);
    let rpts = resamplePolyline(arr, 0.5);
    if (rpts.length < 8) {
        if (se2GeoCache) lruSet(se2GeoCache, geoKey, null, 4096);
        return null;
    }
    const win = Math.min(15, rpts.length % 2 === 1 ? rpts.length : rpts.length - 1);
    if (win >= 7) {
        const xs = new Float64Array(rpts.length), ys = new Float64Array(rpts.length);
        for (let i = 0; i < rpts.length; i++) { xs[i] = rpts[i][0]; ys[i] = rpts[i][1]; }
        const xsm = savgolFilter1D(xs, win, 2), ysm = savgolFilter1D(ys, win, 2), sm = rpts.map((_, i) => [xsm[i], ysm[i]]);
        const kB = Math.min(5, rpts.length >> 2);
        for (let b = 0; b < kB; b++) { const w = b / kB; sm[b] = [(1 - w) * rpts[b][0] + w * sm[b][0], (1 - w) * rpts[b][1] + w * sm[b][1]]; const e = rpts.length - 1 - b; sm[e] = [(1 - w) * rpts[e][0] + w * sm[e][0], (1 - w) * rpts[e][1] + w * sm[e][1]]; }
        rpts = sm;
    }
    const zProf = [], m0 = rpts.length > 12 ? 4 : 0, m1 = rpts.length > 12 ? rpts.length - 4 : rpts.length;
    let sumZ = 0, cnt15 = 0;
    for (let i = m0; i < m1; i++) {
        const i0 = i > 0 ? i - 1 : 0, i1 = i + 1 < rpts.length ? i + 1 : rpts.length - 1;
        let a = Math.atan2(rpts[i1][1] - rpts[i0][1], rpts[i1][0] - rpts[i0][0]); if (a < 0) a += Math.PI; if (a >= Math.PI) a -= Math.PI;
        const zv = zDirVol[Math.round(a / (Math.PI / nZ)) % nZ][clamp(Math.round(rpts[i][1]), 0, H - 1) * W + clamp(Math.round(rpts[i][0]), 0, W - 1)];
        zProf.push(zv); sumZ += zv; if (zv >= 1.5) cnt15++;
    }
    zProf.sort((a, b) => a - b);
    const arcLen = polylineLength(rpts);
    const outRes = { pts: rpts, len: arcLen, meanZ: sumZ / Math.max(zProf.length, 1), p25Z: zProf[Math.floor(0.25 * (zProf.length - 1))] || 0, fracZ15: cnt15 / Math.max(zProf.length, 1), costPerPx: bestGoalCost / Math.max(arcLen, 1.0) };
    if (se2GeoCache) lruSet(se2GeoCache, geoKey, { ...outRes, pts: rpts.map(p => [p[0], p[1]]) }, 4096);
    return outRes;
}

function applyEndpointSnapBridging(baseStrokes, tier0, cfg, breakZones = null, se2GeoCache = null) {
    let strokeObjs = baseStrokes.map(st => ({ ...st, _t0: null, _t1: null }));
    const getTerm7 = (st, isEnd) => {
        if (isEnd) { if (!st._t1) st._t1 = estimateTerminalDirCurv(st.pts, true, 7.0).tOut; return st._t1; }
        if (!st._t0) st._t0 = estimateTerminalDirCurv(st.pts, false, 7.0).tOut;
        return st._t0;
    };
    const { fg2Raw, ridge2, mask2, edt2, W, H, W2, H2, S, roughPaper } = tier0;

    // Stage 3C: Exact v25.py Faint / Dashed Hairline & Guided-to-Auto Seamless Splicing
    const maxD = cfg.gapBridgeMaxDist;
    const cosMin = Math.cos(cfg.gapBridgeMaxAngleDeg * DEG2RAD);
    for (let pass = 0; pass < 8; pass++) {
        const ends = [];
        for (let si = 0; si < strokeObjs.length; si++) {
            const st = strokeObjs[si], pts = st.pts;
            if (st.closed || pts.length < 4 || hypot(pts[0][0] - pts[pts.length - 1][0], pts[0][1] - pts[pts.length - 1][1]) < 1.5) continue;
            ends.push({ si, isEnd: false, p: pts[0], t: getTerm7(st, false), isGuided: st.isGuided });
            ends.push({ si, isEnd: true, p: pts[pts.length - 1], t: getTerm7(st, true), isGuided: st.isGuided });
        }
        if (ends.length < 2) break;
        const sh = new SpatialHash2D(maxD); for (let i = 0; i < ends.length; i++) sh.add(ends[i].p[0], ends[i].p[1], i);
        const scored = [];
        for (const [i, j] of sh.queryPairs(maxD)) {
            const ei = ends[i], ej = ends[j]; if (ei.si === ej.si) continue;
            const vx = ej.p[0] - ei.p[0], vy = ej.p[1] - ei.p[1], dist = hypot(vx, vy); if (dist < 0.2) continue;
            const ux = vx / dist, uy = vy / dist, c1 = ei.t[0] * ux + ei.t[1] * uy, c2 = -(ej.t[0] * ux + ej.t[1] * uy);
            const t2fx = -ej.t[0], t2fy = -ej.t[1];
            const ang1 = Math.acos(clamp(c1, -1, 1)) * RAD2DEG, ang2 = Math.acos(clamp(c2, -1, 1)) * RAD2DEG;
            const angTurn = Math.acos(clamp(ei.t[0] * t2fx + ei.t[1] * t2fy, -1, 1)) * RAD2DEG;
            const sa1 = Math.atan2(ux * ei.t[1] - uy * ei.t[0], c1) * RAD2DEG, sa2 = Math.atan2(ux * t2fy - uy * t2fx, c2) * RAD2DEG;
            const symErr = Math.abs(sa1 + sa2), isCArch = (sa1 * sa2 <= 12.0) || Math.min(Math.abs(sa1), Math.abs(sa2)) <= 6.5;
            const modeStd = c1 >= cosMin && c2 >= cosMin;
            const modeShort = dist <= 8.5 && Math.min(c1, c2) >= 0.42 && Math.max(c1, c2) >= 0.72 && angTurn <= 52.0;
            const modeTurn = dist <= 16.0 && ((isCArch && Math.min(c1, c2) >= 0.42 && Math.max(c1, c2) >= 0.58 && angTurn <= 118.0 && symErr <= 42.0) || (dist <= 9.0 && Math.min(c1, c2) >= -0.05 && Math.max(c1, c2) >= 0.65 && angTurn <= 95.0));
            // Guided endpoints act as clean open interfaces (allowing close aligned endpoints like 1<->4 to connect, without forcing wild jumps!)
            const bothGuided = !!(ei.isGuided && ej.isGuided);
            const anyGuided = !!(ei.isGuided || ej.isGuided);
            const modeSplice = anyGuided && dist <= (bothGuided ? 14.0 : 12.0) && Math.min(c1, c2) >= (bothGuided ? 0.62 : 0.70) && angTurn <= 52.0;
            if (anyGuided) {
                // For guided endpoints, only allow strict aligned endpoint splicing (never wide turnaround hooks!)
                if (!modeSplice && !(modeShort && dist <= 6.0 && Math.min(c1, c2) >= 0.62 && angTurn <= 48.0)) continue;
            } else {
                if (!modeStd && !modeShort && !modeTurn) continue;
            }
            if (modeStd && !anyGuided && dist > 11.0 && !(angTurn <= 22 && ang1 <= 24 && ang2 <= 24)) {
                if (!isCArch || symErr > cfg.gapBridgeArchMaxSymDeg || angTurn > cfg.gapBridgeArchMaxTurnDeg) continue;
            }
            const bridge = hermiteBridge(ei.p, ei.t, ej.p, [t2fx, t2fy], 0.5, (modeTurn && !modeStd && !anyGuided && angTurn >= 65.0) ? 0.52 : 1 / 3);
            if (breakZones && breakZones.length > 0 && polylineHitsBreakZones(bridge, breakZones)) continue;
            const m0 = bridge.length > 2 ? 1 : 0, m1 = bridge.length > 2 ? bridge.length - 1 : bridge.length;
            let sFg = 0, maxFg = 0, sRd = 0;
            for (let k = m0; k < m1; k++) {
                const sx = clamp(bridge[k][0] * S, 0, W2 - 1), sy = clamp(bridge[k][1] * S, 0, H2 - 1);
                const fv = bilinearSampleClamped(fg2Raw, W2, H2, sx, sy), rv = bilinearSampleClamped(ridge2, W2, H2, sx, sy);
                sFg += fv; sRd += rv; if (fv > maxFg) maxFg = fv;
            }
            const meanFg = sFg / Math.max(1, m1 - m0), meanRd = sRd / Math.max(1, m1 - m0);
            if (dist > (bothGuided ? 5.0 : 3.5)) {
                if (modeTurn && !modeStd && !modeShort && !anyGuided) { if (!((meanFg >= 0.028 || meanRd >= 0.11) && maxFg >= 0.12)) continue; }
                else if (meanFg < cfg.gapBridgeMinFg && meanRd < cfg.gapBridgeMinRidge) continue;
            }
            scored.push({ cost: dist + 9.0 * (2 - c1 - c2) + 0.35 * symErr + ((modeTurn && !modeStd && !anyGuided) ? 5.0 : 0) - 6.0 * meanFg - 15.0 * meanRd, ei, ej, bridge });
        }
        if (scored.length === 0) break;
        scored.sort((a, b) => a.cost - b.cost);
        const usedS = new Set(), toDel = new Set(); let applied = 0;
        for (const { ei, ej, bridge: br0 } of scored) {
            if (usedS.has(ei.si) || usedS.has(ej.si)) continue;
            usedS.add(ei.si); usedS.add(ej.si); applied++;
            let aC = strokeObjs[ei.si], bC = strokeObjs[ej.si], bridge = br0;
            if (!aC.isGuided && !bC.isGuided && aC.pts.length >= 16 && bC.pts.length >= 16) {
                const tA = trimPtsAndAux(ei.isEnd ? aC.pts : aC.pts.slice().reverse(), ei.isEnd ? aC.bridgeMask : aC.bridgeMask.slice().reverse(), ei.isEnd ? aC.priorMode : aC.priorMode.slice().reverse(), 2.0, false);
                const tB = trimPtsAndAux(!ej.isEnd ? bC.pts : bC.pts.slice().reverse(), !ej.isEnd ? bC.bridgeMask : bC.bridgeMask.slice().reverse(), !ej.isEnd ? bC.priorMode : bC.priorMode.slice().reverse(), 2.0, true);
                const taT = estimateTerminalDirCurv(tA.pts, true, 7.0).tOut, tbT = estimateTerminalDirCurv(tB.pts, false, 7.0).tOut;
                const angT = Math.acos(clamp(-(taT[0] * tbT[0] + taT[1] * tbT[1]), -1, 1)) * RAD2DEG;
                const brRetrim = hermiteBridge(tA.pts[tA.pts.length - 1], taT, tB.pts[0], [-tbT[0], -tbT[1]], 0.5, angT >= 65.0 ? 0.52 : 1 / 3);
                if (breakZones && breakZones.length > 0 && polylineHitsBreakZones(brRetrim, breakZones)) continue;
                bridge = brRetrim;
                aC = { ...aC, pts: ei.isEnd ? tA.pts : tA.pts.slice().reverse(), bridgeMask: ei.isEnd ? tA.mask : tA.mask.slice().reverse(), priorMode: ei.isEnd ? tA.prior : tA.prior.slice().reverse() };
                bC = { ...bC, pts: !ej.isEnd ? tB.pts : tB.pts.slice().reverse(), bridgeMask: !ej.isEnd ? tB.mask : tB.mask.slice().reverse(), priorMode: !ej.isEnd ? tB.prior : tB.prior.slice().reverse() };
            }
            strokeObjs[ei.si] = concatTwoStrokes(aC, ei.isEnd, bC, ej.isEnd, bridge, false);
            toDel.add(ej.si);
        }
        if (toDel.size > 0) strokeObjs = strokeObjs.filter((_, idx) => !toDel.has(idx));
        if (applied === 0) break;
    }

    // Stage 3D: Tangent Docking
    const hostPtsAll = [], hostMeta = [];
    for (let sj = 0; sj < strokeObjs.length; sj++) if (strokeObjs[sj].pts.length >= 14) for (let k = 0; k < strokeObjs[sj].pts.length; k += 2) { hostPtsAll.push(strokeObjs[sj].pts[k]); hostMeta.push([sj, k]); }
    if (hostPtsAll.length > 0) {
        const hHash = new SpatialHash2D(8.0); for (let i = 0; i < hostPtsAll.length; i++) hHash.add(hostPtsAll[i][0], hostPtsAll[i][1], i);
        const dockUpdates = [];
        for (let si = 0; si < strokeObjs.length; si++) {
            const st = strokeObjs[si]; if (st.closed || st.isGuided || st.pts.length < 24) continue;
            for (const isEnd of [false, true]) {
                if (!(isEnd ? st.endJunc : st.startJunc)) continue;
                const pTip = isEnd ? st.pts[st.pts.length - 1] : st.pts[0], hits = hHash.queryRadius(pTip[0], pTip[1], 6.5);
                const candHosts = new Map();
                for (const hi of hits) { const [sj, ptIdx] = hostMeta[hi]; if (sj === si) continue; const q = strokeObjs[sj].pts[ptIdx], d = hypot(q[0] - pTip[0], q[1] - pTip[1]); if (!candHosts.has(sj) || d < candHosts.get(sj)[0]) candHosts.set(sj, [d, ptIdx]); }
                if (candHosts.size === 0) continue;
                const rJ = Math.max(isEnd ? st.endR : st.startR, 1.0), trimD = Math.max(3.2, 1.75 * rJ);
                const tr = trimPtsAndAux(st.pts, st.bridgeMask, st.priorMode, trimD, !isEnd); if (tr.pts.length < 6) continue;
                const tOut = estimateTerminalDirCurv(tr.pts, isEnd, 10.0).tOut, pAnc = isEnd ? tr.pts[tr.pts.length - 1] : tr.pts[0];
                let bestDock = null, bestSc = 1e9;
                for (const [sj, [, idxNear]] of candHosts.entries()) {
                    const hPts = strokeObjs[sj].pts, loH = Math.max(0, idxNear - 70), hiH = Math.min(hPts.length, idxNear + 71), subH = hPts.slice(loH, hiH);
                    if (subH.length < 5) continue;
                    const tSub = smoothTangentsNormals(subH, false, 6.0, 0.5).T, locI = idxNear - loH;
                    for (const dir of [1, -1]) for (let off = 10; off < 48; off += 4) {
                        const ci = locI + dir * off; if (ci < 2 || ci >= subH.length - 2) break;
                        const pC = subH[ci], tC = [tSub[ci][0] * dir, tSub[ci][1] * dir], vx = pC[0] - pAnc[0], vy = pC[1] - pAnc[1], dist = hypot(vx, vy);
                        if (dist < cfg.tangentDockMinDist || dist > cfg.tangentDockMaxDist) continue;
                        const ux = vx / dist, uy = vy / dist, cOut = tOut[0] * ux + tOut[1] * uy, cIn = tC[0] * ux + tC[1] * uy, cTan = tOut[0] * tC[0] + tOut[1] * tC[1];
                        if (cOut < 0.80 || cIn < 0.74 || cTan < cfg.tangentDockMinDot) continue;
                        const sa1 = Math.atan2(ux * tOut[1] - uy * tOut[0], cOut) * RAD2DEG, sa2 = Math.atan2(ux * tC[1] - uy * tC[0], cIn) * RAD2DEG;
                        if (sa1 * sa2 > 55.0 && Math.max(Math.abs(sa1), Math.abs(sa2)) > 8.5) continue;
                        const br = hermiteBridge(pAnc, tOut, pC, tC, 0.5); if (br.length < 4) continue;
                        if (breakZones && breakZones.length > 0 && polylineHitsBreakZones(br, breakZones)) continue;
                        let covHit = 0, minFg = 1e9;
                        for (let k = 1; k < br.length - 1; k++) {
                            const sx = clamp(br[k][0] * S, 0, W2 - 1), sy = clamp(br[k][1] * S, 0, H2 - 1);
                            const fv = bilinearSampleClamped(fg2Raw, W2, H2, sx, sy), mv = bilinearSampleClamped(mask2, W2, H2, sx, sy);
                            if (mv > 0.35 || fv > 0.16) covHit++; if (fv < minFg) minFg = fv;
                        }
                        if (covHit / (br.length - 2) < 0.88 || minFg < 0.13) continue;
                        const sc = (Math.acos(clamp(cOut, -1, 1)) + Math.acos(clamp(cIn, -1, 1)) + 0.8 * Math.acos(clamp(cTan, -1, 1))) * RAD2DEG + 0.35 * Math.abs(dist - 14.0);
                        if (sc < bestSc) { bestSc = sc; bestDock = [trimD, br]; }
                    }
                }
                if (bestDock) dockUpdates.push([si, isEnd, bestDock[0], bestDock[1]]);
                else if (rJ >= 4.0) {
                    const exTr = firstShadeExitTrimPx(isEnd ? st.pts.slice().reverse() : st.pts, rJ, edt2, W2, H2, S, Math.max(4.0, 1.5 * rJ));
                    const trS = trimPtsAndAux(st.pts, st.bridgeMask, st.priorMode, exTr, !isEnd);
                    if (trS.pts.length >= 8) {
                        const tRay = estimateTerminalDirCurv(trS.pts, isEnd, 12.0).tOut, pAs = isEnd ? trS.pts[trS.pts.length - 1] : trS.pts[0], rayPts = [pAs];
                        for (let kr = 1; kr <= Math.round(Math.min(1.35 * rJ, 14.0) / 0.5); kr++) {
                            const px = pAs[0] + kr * 0.5 * tRay[0], py = pAs[1] + kr * 0.5 * tRay[1];
                            if (bilinearSample(fg2Raw, W2, H2, px * S, py * S) < 0.28) break;
                            rayPts.push([px, py]);
                            if (kr >= 4 && bilinearSample(edt2, W2, H2, px * S, py * S) / S >= 0.45 * rJ) break;
                        }
                        if (rayPts.length >= 2 && !(breakZones && breakZones.length > 0 && polylineHitsBreakZones(rayPts, breakZones))) dockUpdates.push([si, isEnd, exTr, rayPts]);
                    }
                }
            }
        }
        for (const [si, isEnd, trimD, br] of dockUpdates) {
            const st = strokeObjs[si], tr = trimPtsAndAux(st.pts, st.bridgeMask, st.priorMode, trimD, !isEnd);
            if (isEnd) {
                const brM = br.slice(1), outP = tr.pts.concat(brM), outM = new Uint8Array(outP.length); outM.set(tr.mask); outM.fill(1, tr.mask.length);
                const outPr = new Int8Array(outP.length); outPr.set(tr.prior);
                st.pts = outP; st.bridgeMask = outM; st.priorMode = outPr; st.endJunc = false; st._t0 = null; st._t1 = null;
            } else {
                const brR = br.slice().reverse().slice(0, -1), outP = brR.concat(tr.pts), outM = new Uint8Array(outP.length); outM.fill(1, 0, brR.length); outM.set(tr.mask, brR.length);
                const outPr = new Int8Array(outP.length); outPr.set(tr.prior, brR.length);
                st.pts = outP; st.bridgeMask = outM; st.priorMode = outPr; st.startJunc = false; st._t0 = null; st._t1 = null;
            }
        }
    }

    // Stage 3E: Exact v25.py SE(2) Geodesic Continuation
    {
        const maxChord = roughPaper ? 85.0 : 72.0;
        for (let pass = 0; pass < 3; pass++) {
            const ends = [];
            for (let si = 0; si < strokeObjs.length; si++) {
                const st = strokeObjs[si], pts = st.pts;
                // Do not let long-range 72-85px automatic SE(2) bridges hijack user-guided open endpoints!
                if (st.closed || st.isGuided || pts.length < 16 || hypot(pts[0][0] - pts[pts.length - 1][0], pts[0][1] - pts[pts.length - 1][1]) < 2.0) continue;
                ends.push({ si, isEnd: false, p: pts[0], t: getTerm7(st, false) });
                ends.push({ si, isEnd: true, p: pts[pts.length - 1], t: getTerm7(st, true) });
            }
            if (ends.length < 2) break;
            const sh = new SpatialHash2D(maxChord); for (let i = 0; i < ends.length; i++) sh.add(ends[i].p[0], ends[i].p[1], i);
            const geoCands = [];
            for (const [i, j] of sh.queryPairs(maxChord)) {
                const ei = ends[i], ej = ends[j]; if (ei.si === ej.si) continue;
                const vx = ej.p[0] - ei.p[0], vy = ej.p[1] - ei.p[1], chord = hypot(vx, vy); if (chord < 4.5) continue;
                const ux = vx / chord, uy = vy / chord, c1 = ei.t[0] * ux + ei.t[1] * uy, c2 = -(ej.t[0] * ux + ej.t[1] * uy);
                const t2fx = -ej.t[0], t2fy = -ej.t[1], angTurn = Math.acos(clamp(ei.t[0] * t2fx + ei.t[1] * t2fy, -1, 1)) * RAD2DEG;
                if (roughPaper) { if (c1 < -0.50 || c2 < -0.50 || (c1 + c2) < 0.15) continue; }
                else {
                    const sa1 = Math.atan2(ux * ei.t[1] - uy * ei.t[0], c1) * RAD2DEG, sa2 = Math.atan2(ux * t2fy - uy * t2fx, c2) * RAD2DEG;
                    if (c1 < 0.35 || c2 < 0.35 || angTurn > 105.0 || !((sa1 * sa2 <= 18.0) || Math.min(Math.abs(sa1), Math.abs(sa2)) <= 8.0)) continue;
                    const hbPre = hermiteBridge(ei.p, ei.t, ej.p, [t2fx, t2fy], 1.5); let sumP = 0, maxP = 0;
                    for (let k = 1; k < hbPre.length - 1; k++) { const fv = bilinearSampleClamped(fg2Raw, W2, H2, hbPre[k][0] * S, hbPre[k][1] * S); sumP += fv; if (fv > maxP) maxP = fv; }
                    if (sumP / Math.max(1, hbPre.length - 2) < 0.020 || maxP < 0.045) continue;
                }
                geoCands.push({ gSc: chord + 22.0 * (2 - c1 - c2), ei, ej, chord });
            }
            if (geoCands.length === 0) break;
            if (!tier0.zDirVol) { const built = buildCleanZDirVol(tier0.fg2Line || fg2Raw, W, H, W2, H2, 32); tier0.zDirVol = built.zDirVol; tier0.nAngVol = built.nAng; }
            geoCands.sort((a, b) => a.gSc - b.gSc);
            const scored = [];
            for (let c = 0; c < Math.min(geoCands.length, 24); c++) {
                const { ei, ej, chord } = geoCands[c];
                const maxL = roughPaper ? Math.max(chord * 1.85, chord + 28.0) : Math.max(chord * 1.48, chord + 18.0);
                let res = traceSe2ElasticaGeodesic(ei.p, ei.t, ej.p, [-ej.t[0], -ej.t[1]], tier0.zDirVol, tier0.nAngVol, W, H, maxL, 1.6, roughPaper ? 12000 : 5000, breakZones, se2GeoCache);
                if (!res) { const rev = traceSe2ElasticaGeodesic(ej.p, ej.t, ei.p, [-ei.t[0], -ei.t[1]], tier0.zDirVol, tier0.nAngVol, W, H, maxL, 1.6, roughPaper ? 12000 : 5000, breakZones, se2GeoCache); if (rev) { rev.pts.reverse(); res = rev; } }
                if (!res || (breakZones && breakZones.length > 0 && polylineHitsBreakZones(res.pts, breakZones))) continue;
                let okSnr = roughPaper ? (res.meanZ >= 2.25 && res.p25Z >= 1.25 && res.fracZ15 >= 0.68 && res.len <= Math.max(chord * 1.80, chord + 24.0)) : (res.meanZ >= 3.20 && res.p25Z >= 2.20 && res.fracZ15 >= 0.88 && res.len <= Math.max(chord * 1.42, chord + 16.0));
                if (okSnr && !roughPaper) {
                    const rp = res.pts, m0 = rp.length > 12 ? 4 : 0, m1 = rp.length > 12 ? rp.length - 4 : rp.length, fvs = []; let sF = 0;
                    for (let k = m0; k < m1; k++) { const fv = bilinearSampleClamped(fg2Raw, W2, H2, rp[k][0] * S, rp[k][1] * S); fvs.push(fv); sF += fv; }
                    fvs.sort((a, b) => a - b);
                    if (sF / Math.max(1, fvs.length) < 0.035 || (fvs[Math.floor(0.25 * (fvs.length - 1))] || 0) < 0.015) okSnr = false;
                }
                if (okSnr) scored.push({ sc: res.costPerPx - 0.15 * res.meanZ, ei, ej, pts: res.pts });
            }
            if (scored.length === 0) break;
            scored.sort((a, b) => a.sc - b.sc);
            const usedS = new Set(), toDel = new Set(); let applied = 0;
            for (const { ei, ej, pts: pPath } of scored) {
                if (usedS.has(ei.si) || usedS.has(ej.si)) continue;
                usedS.add(ei.si); usedS.add(ej.si); applied++;
                {
                    let aS = strokeObjs[ei.si], bS = strokeObjs[ej.si], brUse = pPath;
                    if (!aS.isGuided && !bS.isGuided && aS.pts.length >= 20 && bS.pts.length >= 24 && pPath.length >= 32) {
                        const pa0 = ei.isEnd ? aS.pts : aS.pts.slice().reverse();
                        const ma0 = ei.isEnd ? aS.bridgeMask : aS.bridgeMask.slice().reverse();
                        const pra0 = ei.isEnd ? aS.priorMode : aS.priorMode.slice().reverse();
                        const pb0 = !ej.isEnd ? bS.pts : bS.pts.slice().reverse();
                        const mb0 = !ej.isEnd ? bS.bridgeMask : bS.bridgeMask.slice().reverse();
                        const prb0 = !ej.isEnd ? bS.priorMode : bS.priorMode.slice().reverse();
                        const tA = trimPtsAndAux(pa0, ma0, pra0, 3.5, false);
                        const tB = trimPtsAndAux(pb0, mb0, prb0, 7.5, true);
                        const pIn = pPath.slice(6, -14);
                        if (pIn.length >= 8 && tA.pts.length >= 8 && tB.pts.length >= 8) {
                            const taE = estimateTerminalDirCurv(tA.pts, true, 7.0).tOut;
                            const tbS = estimateTerminalDirCurv(tB.pts, false, 7.0).tOut;
                            const tiS = estimateTerminalDirCurv(pIn, false, 6.0).tOut;
                            const tiE = estimateTerminalDirCurv(pIn, true, 6.0).tOut;
                            const ang1 = Math.acos(clamp(-(taE[0] * tiS[0] + taE[1] * tiS[1]), -1, 1)) * RAD2DEG;
                            const ang2 = Math.acos(clamp(-(tiE[0] * tbS[0] + tiE[1] * tbS[1]), -1, 1)) * RAD2DEG;
                            const b1 = hermiteBridge(tA.pts[tA.pts.length - 1], taE, pIn[0], [-tiS[0], -tiS[1]], 0.5, ang1 >= 55.0 ? 0.50 : 1 / 3);
                            const b2 = hermiteBridge(pIn[pIn.length - 1], tiE, tB.pts[0], [-tbS[0], -tbS[1]], 0.5, ang2 >= 55.0 ? 0.50 : 1 / 3);
                            brUse = b1.concat(pIn.slice(1), b2.slice(1));
                            aS = { ...aS, pts: ei.isEnd ? tA.pts : tA.pts.slice().reverse(), bridgeMask: ei.isEnd ? tA.mask : tA.mask.slice().reverse(), priorMode: ei.isEnd ? tA.prior : tA.prior.slice().reverse() };
                            bS = { ...bS, pts: !ej.isEnd ? tB.pts : tB.pts.slice().reverse(), bridgeMask: !ej.isEnd ? tB.mask : tB.mask.slice().reverse(), priorMode: !ej.isEnd ? tB.prior : tB.prior.slice().reverse() };
                        }
                    }
                    strokeObjs[ei.si] = concatTwoStrokes(aS, ei.isEnd, bS, ej.isEnd, brUse, false);
                }
                toDel.add(ej.si);
            }
            if (toDel.size > 0) strokeObjs = strokeObjs.filter((_, idx) => !toDel.has(idx));
            if (applied === 0) break;
        }
    }
    return strokeObjs;
}

// ============================================================================
// W4. Topological Guide Prior Engine:
//     Progress-Gated Flat-Bottom Deadzone SE(2) Tracer + Tangent-Gated Carving
// ============================================================================
function pointToSegDistT(px, py, ax, ay, bx, by) {
    const vx = bx - ax, vy = by - ay, l2 = vx * vx + vy * vy;
    if (l2 < 1e-8) return { dist: hypot(px - ax, py - ay), t: 0 };
    const t = clamp(((px - ax) * vx + (py - ay) * vy) / l2, 0, 1);
    return { dist: hypot(px - (ax + t * vx), py - (ay + t * vy)), t };
}

function pointInBreakZones(x, y, breakZones) {
    if (!breakZones || breakZones.length === 0) return false;
    for (let i = 0; i < breakZones.length; i++) {
        const b = breakZones[i], dx = x - b[0], dy = y - b[1];
        if (dx * dx + dy * dy <= b[2] * b[2]) return true;
    }
    return false;
}

function segIntersectsBreakZones(ax, ay, bx, by, breakZones) {
    if (!breakZones || breakZones.length === 0) return false;
    for (let i = 0; i < breakZones.length; i++) {
        const b = breakZones[i];
        if (pointToSegDistT(b[0], b[1], ax, ay, bx, by).dist <= b[2]) return true;
    }
    return false;
}

function polylineHitsBreakZones(pts, breakZones) {
    if (!breakZones || breakZones.length === 0 || !pts || pts.length === 0) return false;
    if (pts.length === 1) return pointInBreakZones(pts[0][0], pts[0][1], breakZones);
    for (let k = 0; k < pts.length - 1; k++) {
        if (segIntersectsBreakZones(pts[k][0], pts[k][1], pts[k + 1][0], pts[k + 1][1], breakZones)) return true;
    }
    return false;
}

function carveStrokesWithBreakZones(strokes, breakZones) {
    if (!breakZones || breakZones.length === 0) return strokes.slice();
    let bMinX = Infinity, bMinY = Infinity, bMaxX = -Infinity, bMaxY = -Infinity;
    for (let i = 0; i < breakZones.length; i++) {
        const b = breakZones[i], r = b[2];
        if (b[0] - r < bMinX) bMinX = b[0] - r; if (b[1] - r < bMinY) bMinY = b[1] - r;
        if (b[0] + r > bMaxX) bMaxX = b[0] + r; if (b[1] + r > bMaxY) bMaxY = b[1] + r;
    }
    const out = [];
    for (const st of strokes) {
        const pts = st.pts;
        if (!pts || pts.length < 3) continue;
        const [sMinX, sMinY, sMaxX, sMaxY] = computePolylineBBox(pts);
        if (sMaxX < bMinX || sMinX > bMaxX || sMaxY < bMinY || sMinY > bMaxY) { out.push(st); continue; }
        const localB = filterBreakZonesByBox(breakZones, sMinX, sMinY, sMaxX, sMaxY);
        if (!localB) { out.push(st); continue; }
        const cut = new Uint8Array(pts.length);
        let anyCut = false;
        for (let k = 0; k < pts.length; k++) {
            if (pointInBreakZones(pts[k][0], pts[k][1], localB)) { cut[k] = 1; anyCut = true; }
        }
        if (!anyCut) {
            for (let k = 0; k < pts.length - 1; k++) {
                if (segIntersectsBreakZones(pts[k][0], pts[k][1], pts[k + 1][0], pts[k + 1][1], localB)) {
                    cut[k] = 1; cut[k + 1] = 1; anyCut = true;
                }
            }
        }
        if (!anyCut) { out.push(st); continue; }
        let i = 0;
        while (i < pts.length) {
            if (cut[i]) { i++; continue; }
            let j = i;
            while (j < pts.length && !cut[j]) j++;
            if (j - i >= 10) {
                const subP = pts.slice(i, j).map(p => [p[0], p[1]]);
                if (polylineLength(subP) >= 6.0) {
                    out.push({
                        pts: subP,
                        bridgeMask: st.bridgeMask.slice(i, j),
                        priorMode: st.priorMode.slice(i, j),
                        forcedCorners: st.forcedCorners ? st.forcedCorners.map(c => [c[0], c[1]]) : [],
                        suppressWindows: st.suppressWindows ? st.suppressWindows.map(w => [w[0], w[1], w[2]]) : [],
                        isGuided: !!st.isGuided,
                        closed: false,
                        startJunc: i === 0 ? st.startJunc : false,
                        startR: i === 0 ? (st.startR || 1.0) : 1.0,
                        endJunc: j === pts.length ? st.endJunc : false,
                        endR: j === pts.length ? (st.endR || 1.0) : 1.0
                    });
                }
            }
            i = j;
        }
    }
    return out;
}

function buildSkelRoutingGraph(nodes, edges, nodeRadii, baseAutoStrokes, tier0, stepPx = 1.2) {
    const { fg2Raw, ridge2, W2, H2, S } = tier0;
    const verts = [], vRad = [], vIsJunc = [], adj = [];
    const nodeToVid = new Map(), origDeg = new Map();
    for (const nid of nodes.keys()) origDeg.set(nid, 0);
    for (const e of edges.values()) {
        origDeg.set(e.u, (origDeg.get(e.u) || 0) + 1);
        origDeg.set(e.v, (origDeg.get(e.v) || 0) + 1);
    }
    for (const [nid, pos] of nodes.entries()) {
        const vid = verts.length;
        nodeToVid.set(nid, vid);
        verts.push([pos[0], pos[1]]);
        vRad.push(Math.max(nodeRadii.get(nid) || 1.0, 1.0));
        vIsJunc.push((origDeg.get(nid) || 0) >= 3);
        adj.push([]);
    }
    const pushBiEdge = (u, v, cost, isGap, sub) => {
        const p0 = verts[u], p1 = verts[v];
        const dx = p1[0] - p0[0], dy = p1[1] - p0[1], dn = Math.max(hypot(dx, dy), 1e-6);
        const dirF = [dx / dn, dy / dn], dirR = [-dirF[0], -dirF[1]];
        const midPt = sub.length >= 3 ? sub[sub.length >> 1] : [0.5 * (p0[0] + p1[0]), 0.5 * (p0[1] + p1[1])];
        adj[u].push({ to: v, cost, isGap, sub, dir: dirF, mid: midPt });
        adj[v].push({ to: u, cost, isGap, sub: sub.slice().reverse(), dir: dirR, mid: midPt });
    };
    for (const e of edges.values()) {
        const pts = e.pts;
        if (!pts || pts.length < 2) continue;
        const n = pts.length, cum = new Float64Array(n);
        for (let i = 1; i < n; i++) cum[i] = cum[i - 1] + hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]);
        const tot = cum[n - 1];
        if (tot < 1e-4) continue;
        const nSeg = Math.max(1, Math.round(tot / stepPx));
        let prevVid = nodeToVid.get(e.u), prevIdx = 0;
        for (let k = 1; k < nSeg; k++) {
            const s = (k / nSeg) * tot;
            let idx = prevIdx;
            while (idx < n - 2 && cum[idx + 1] < s) idx++;
            const f = (s - cum[idx]) / Math.max(cum[idx + 1] - cum[idx], 1e-9);
            const px = pts[idx][0] + f * (pts[idx + 1][0] - pts[idx][0]);
            const py = pts[idx][1] + f * (pts[idx + 1][1] - pts[idx][1]);
            const vid = verts.length;
            verts.push([px, py]); vRad.push(1.0); vIsJunc.push(false); adj.push([]);
            const sub = [verts[prevVid]];
            for (let ii = prevIdx + 1; ii <= idx; ii++) sub.push([pts[ii][0], pts[ii][1]]);
            sub.push([px, py]);
            pushBiEdge(prevVid, vid, polylineLength(sub), false, sub);
            prevVid = vid; prevIdx = idx;
        }
        const endVid = nodeToVid.get(e.v);
        const sub = [verts[prevVid]];
        for (let ii = prevIdx + 1; ii < n - 1; ii++) sub.push([pts[ii][0], pts[ii][1]]);
        sub.push(verts[endVid]);
        pushBiEdge(prevVid, endVid, polylineLength(sub), false, sub);
    }

    const vHash = new SpatialHash2D(8.0);
    for (let i = 0; i < verts.length; i++) vHash.add(verts[i][0], verts[i][1], i);

    const addedPairs = new Set();
    const pairTag = (a, b) => a < b ? `${a}_${b}` : `${b}_${a}`;

    // Inject Stage 3 resolved bridge polylines (across-shade / bowtie / tangent-dock) so guided strokes share exact v25 crossing continuity
    if (baseAutoStrokes && baseAutoStrokes.length > 0 && verts.length > 0) {
        for (const st of baseAutoStrokes) {
            const pts = st.pts, bm = st.bridgeMask;
            if (!pts || !bm || pts.length < 4) continue;
            let i = 0;
            while (i < pts.length) {
                if (!bm[i]) { i++; continue; }
                let j = i;
                while (j < pts.length && bm[j]) j++;
                const i0 = Math.max(0, i - 1), i1 = Math.min(pts.length - 1, j);
                if (i1 - i0 >= 2) {
                    const pA = pts[i0], pB = pts[i1];
                    const findClosest = (p) => {
                        const cands = vHash.queryRadius(p[0], p[1], 6.0);
                        let best = -1, bestD = 1e9;
                        for (const vi of cands) { const d = hypot(verts[vi][0] - p[0], verts[vi][1] - p[1]); if (d < bestD) { bestD = d; best = vi; } }
                        return best;
                    };
                    const u = findClosest(pA), v = findClosest(pB);
                    if (u >= 0 && v >= 0 && u !== v && !addedPairs.has(pairTag(u, v))) {
                        const sub = [verts[u]];
                        for (let k = i0 + 1; k < i1; k++) sub.push([pts[k][0], pts[k][1]]);
                        sub.push(verts[v]);
                        const d = polylineLength(sub);
                        if (d >= 1.5 && d <= 48.0) {
                            addedPairs.add(pairTag(u, v));
                            pushBiEdge(u, v, d * 0.96, true, sub);
                        }
                    }
                }
                i = j;
            }
        }
    }

    // Add ink-weighted virtual gap bridges between nearby degree-1 skeleton endpoints (handles small faint hairline breaks!)
    const deg1 = [];
    for (let i = 0; i < adj.length; i++) if (adj[i].length === 1) deg1.push(i);
    for (let a = 0; a < deg1.length; a++) {
        const u = deg1[a], ux = verts[u][0], uy = verts[u][1];
        for (let b = a + 1; b < deg1.length; b++) {
            const v = deg1[b];
            if (addedPairs.has(pairTag(u, v))) continue;
            const vx = verts[v][0], vy = verts[v][1], dist = hypot(vx - ux, vy - uy);
            if (dist < 1.0 || dist > 28.0) continue;
            const nS = Math.max(4, Math.round(dist / 1.5));
            let inkSum = 0;
            for (let k = 1; k < nS; k++) {
                const t = k / nS, sx = clamp((ux + t * (vx - ux)) * S, 0, W2 - 1), sy = clamp((uy + t * (vy - uy)) * S, 0, H2 - 1);
                inkSum += Math.max(bilinearSampleClamped(fg2Raw, W2, H2, sx, sy), 0.85 * bilinearSampleClamped(ridge2, W2, H2, sx, sy));
            }
            const meanInk = inkSum / Math.max(1, nS - 1);
            if (dist > 10.0 && meanInk < 0.035) continue;
            const mult = 1.35 + 5.0 * Math.max(0.0, 1.0 - meanInk / 0.16);
            const cost = dist * mult + 3.5;
            const sub = [verts[u], verts[v]];
            addedPairs.add(pairTag(u, v));
            pushBiEdge(u, v, cost, true, sub);
        }
    }

    return { verts, vRad, vIsJunc, adj, vHash };
}

// Build interior-segment list for all OTHER guided chains (trims open endpoints so 1<->4 stay open while 2/5 stay strongly separated!)
function buildOtherChainsInteriorSegs(canonEntries, selfIdx, invS, rx0, ry0) {
    if (!canonEntries || canonEntries.length <= 1) return null;
    const segs = [];
    for (let ci = 0; ci < canonEntries.length; ci++) {
        if (ci === selfIdx) continue;
        const ptsU = canonEntries[ci].stroke.pts;
        if (!ptsU || ptsU.length < 2) continue;
        const m = ptsU.length;
        const wPts = ptsU.map(p => [p.x * invS - rx0, p.y * invS - ry0]);
        for (let k = 0; k < m - 1; k++) {
            let ax = wPts[k][0], ay = wPts[k][1], bx = wPts[k + 1][0], by = wPts[k + 1][1];
            const vx = bx - ax, vy = by - ay, len = hypot(vx, vy);
            if (len < 1e-4) continue;
            const dx = vx / len, dy = vy / len;
            // Trim open chain start/end tips so open endpoints remain connectable interfaces
            if (k === 0) {
                const tS = Math.min(5.0, 0.28 * len);
                ax += tS * dx; ay += tS * dy;
            }
            if (k === m - 2) {
                const tE = Math.min(5.0, 0.28 * len);
                bx -= tE * dx; by -= tE * dy;
            }
            const nLen = hypot(bx - ax, by - ay);
            if (nLen < 0.8) continue;
            segs.push({
                ax, ay, bx, by, dx, dy,
                minX: Math.min(ax, bx), minY: Math.min(ay, by),
                maxX: Math.max(ax, bx), maxY: Math.max(ay, by)
            });
        }
    }
    return segs.length > 0 ? segs : null;
}

function evalCrossChainRepulsion(mx, my, edx, edy, dSelf, otherSegs, repR) {
    if (!otherSegs || otherSegs.length === 0) return 0.0;
    let bestPen = 0.0;
    for (let i = 0; i < otherSegs.length; i++) {
        const s = otherSegs[i];
        if (mx < s.minX - repR || mx > s.maxX + repR || my < s.minY - repR || my > s.maxY + repR) continue;
        const d = pointToSegDistT(mx, my, s.ax, s.ay, s.bx, s.by).dist;
        if (d >= repR) continue;
        const par = Math.abs(edx * s.dx + edy * s.dy);
        // Parallel riding along another chain's interior -> strong repulsion; transverse X-crossing (par <= 0.55) -> zero repulsion!
        if (par > 0.62) {
            const prox = 1.0 - d / repR;
            const closerBoost = (d < dSelf + 1.0) ? 1.45 : 0.75;
            const pen = (18.0 + 30.0 * ((par - 0.62) / 0.38)) * prox * closerBoost;
            if (pen > bestPen) bestPen = pen;
        }
    }
    return bestPen;
}

function segCrossesOtherTransversely(ax, ay, bx, by, otherSegs) {
    if (!otherSegs || otherSegs.length === 0) return null;
    const vx = bx - ax, vy = by - ay, vn = hypot(vx, vy);
    if (vn < 1e-6) return null;
    const edx = vx / vn, edy = vy / vn;
    for (let i = 0; i < otherSegs.length; i++) {
        const s = otherSegs[i];
        if (Math.max(ax, bx) < s.minX - 2.0 || Math.min(ax, bx) > s.maxX + 2.0 ||
            Math.max(ay, by) < s.minY - 2.0 || Math.min(ay, by) > s.maxY + 2.0) continue;
        const par = Math.abs(edx * s.dx + edy * s.dy);
        if (par > 0.78) continue; // not transverse
        // Segment intersection test
        const rx = bx - ax, ry = by - ay, sx = s.bx - s.ax, sy = s.by - s.ay;
        const denom = rx * sy - ry * sx;
        if (Math.abs(denom) < 1e-8) continue;
        const qpx = s.ax - ax, qpy = s.ay - ay;
        const t = (qpx * sy - qpy * sx) / denom;
        const u = (qpx * ry - qpy * rx) / denom;
        if (t >= -0.1 && t <= 1.1 && u >= -0.05 && u <= 1.05) {
            return { pt: [ax + clamp(t, 0, 1) * rx, ay + clamp(t, 0, 1) * ry], acuteRad: Math.acos(clamp(par, 0, 1)) };
        }
    }
    return null;
}

function precomputeWaypointTangents(branchPts) {
    const m = branchPts.length, nSeg = m - 1;
    const segDirs = new Array(nSeg), segLens = new Float64Array(nSeg), remLenAfter = new Float64Array(nSeg);
    for (let k = 0; k < nSeg; k++) {
        const dx = branchPts[k + 1][0] - branchPts[k][0], dy = branchPts[k + 1][1] - branchPts[k][1];
        const l = Math.max(hypot(dx, dy), 1e-4);
        segLens[k] = l; segDirs[k] = [dx / l, dy / l];
    }
    for (let k = nSeg - 2; k >= 0; k--) remLenAfter[k] = remLenAfter[k + 1] + segLens[k + 1];
    const wpTangents = new Array(m), wpHairpin = new Uint8Array(m);
    for (let k = 1; k < m - 1; k++) {
        const tIn = segDirs[k - 1], tOut = segDirs[k];
        const dot = tIn[0] * tOut[0] + tIn[1] * tOut[1];
        if (dot < -0.35) {
            wpHairpin[k] = 1;
            wpTangents[k] = tIn;
        } else {
            const sx = tIn[0] + tOut[0], sy = tIn[1] + tOut[1], sn = Math.max(hypot(sx, sy), 1e-6);
            wpTangents[k] = [sx / sn, sy / sn];
        }
    }
    return { segDirs, segLens, remLenAfter, wpTangents, wpHairpin };
}

// Centripetal Catmull-Rom (alpha=0.5) smooth reference spline through sparse smooth guide keypoints!
// Produces natural ellipses/flourishes from 3-6 sparse points instead of straight polygonal chords,
// while capping sub-segments per span to 4..24 so corridor projection inside A* is strictly O(1).
function buildCentripetalCatmullRomRef(branchPts, stepPx = 3.5) {
    const m = branchPts.length, nSeg = m - 1;
    const pts = [], wpRefIdx = new Int32Array(m);
    if (m < 2) {
        return { pts: branchPts.map(p => [p[0], p[1]]), tangents: [[1, 0]], cumS: new Float64Array(m), wpRefIdx, segArcLens: new Float64Array(0), remArcAfter: new Float64Array(0), totalLen: 0 };
    }
    if (m === 2) {
        const a = branchPts[0], b = branchPts[1], d = Math.max(hypot(b[0] - a[0], b[1] - a[1]), 1e-4);
        const steps = clamp(Math.round(d / stepPx), 2, 24);
        wpRefIdx[0] = 0;
        for (let k = 0; k <= steps; k++) {
            const f = k / steps;
            pts.push([a[0] + f * (b[0] - a[0]), a[1] + f * (b[1] - a[1])]);
        }
        wpRefIdx[1] = pts.length - 1;
    } else {
        // Natural parabolic-like phantom endpoints (preserves oval curvature at both ends without overshoot)
        const P = new Array(m + 2);
        for (let i = 0; i < m; i++) P[i + 1] = branchPts[i];
        {
            const p1 = branchPts[0], p2 = branchPts[1], p3 = branchPts[2];
            const d12 = hypot(p2[0] - p1[0], p2[1] - p1[1]), d23 = hypot(p3[0] - p2[0], p3[1] - p2[1]);
            const curvW = (d12 > 1e-4 && d23 > 1e-4 && d12 < 3.0 * d23 && d23 < 3.0 * d12) ? 0.55 : 0.0;
            P[0] = [2 * p1[0] - p2[0] + curvW * (p3[0] - 2 * p2[0] + p1[0]),
                    2 * p1[1] - p2[1] + curvW * (p3[1] - 2 * p2[1] + p1[1])];
        }
        {
            const p1 = branchPts[m - 1], p2 = branchPts[m - 2], p3 = branchPts[m - 3];
            const d12 = hypot(p2[0] - p1[0], p2[1] - p1[1]), d23 = hypot(p3[0] - p2[0], p3[1] - p2[1]);
            const curvW = (d12 > 1e-4 && d23 > 1e-4 && d12 < 3.0 * d23 && d23 < 3.0 * d12) ? 0.55 : 0.0;
            P[m + 1] = [2 * p1[0] - p2[0] + curvW * (p3[0] - 2 * p2[0] + p1[0]),
                        2 * p1[1] - p2[1] + curvW * (p3[1] - 2 * p2[1] + p1[1])];
        }
        pts.push([branchPts[0][0], branchPts[0][1]]);
        wpRefIdx[0] = 0;
        const alpha = 0.5;
        for (let i = 0; i < nSeg; i++) {
            const p0 = P[i], p1 = P[i + 1], p2 = P[i + 2], p3 = P[i + 3];
            const d01 = Math.pow(Math.max(hypot(p1[0] - p0[0], p1[1] - p0[1]), 1e-3), alpha);
            const d12 = Math.pow(Math.max(hypot(p2[0] - p1[0], p2[1] - p1[1]), 1e-3), alpha);
            const d23 = Math.pow(Math.max(hypot(p3[0] - p2[0], p3[1] - p2[1]), 1e-3), alpha);
            const t0 = 0.0, t1 = t0 + d01, t2 = t1 + d12, t3 = t2 + d23;
            const chord = hypot(p2[0] - p1[0], p2[1] - p1[1]);
            const steps = clamp(Math.round(chord / stepPx), 4, 24);
            for (let k = 1; k <= steps; k++) {
                const t = t1 + (k / steps) * (t2 - t1);
                const w01a = (t1 - t) / (t1 - t0), w01b = (t - t0) / (t1 - t0);
                const w12a = (t2 - t) / (t2 - t1), w12b = (t - t1) / (t2 - t1);
                const w23a = (t3 - t) / (t3 - t2), w23b = (t - t2) / (t3 - t2);
                const a1x = w01a * p0[0] + w01b * p1[0], a1y = w01a * p0[1] + w01b * p1[1];
                const a2x = w12a * p1[0] + w12b * p2[0], a2y = w12a * p1[1] + w12b * p2[1];
                const a3x = w23a * p2[0] + w23b * p3[0], a3y = w23a * p2[1] + w23b * p3[1];
                const wb1a = (t2 - t) / (t2 - t0), wb1b = (t - t0) / (t2 - t0);
                const wb2a = (t3 - t) / (t3 - t1), wb2b = (t - t1) / (t3 - t1);
                const b1x = wb1a * a1x + wb1b * a2x, b1y = wb1a * a1y + wb1b * a2y;
                const b2x = wb2a * a2x + wb2b * a3x, b2y = wb2a * a2y + wb2b * a3y;
                pts.push([w12a * b1x + w12b * b2x, w12a * b1y + w12b * b2y]);
            }
            wpRefIdx[i + 1] = pts.length - 1;
        }
    }
    const N = pts.length, tangents = new Array(N), cumS = new Float64Array(N);
    for (let i = 1; i < N; i++) cumS[i] = cumS[i - 1] + hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]);
    for (let i = 0; i < N; i++) {
        const i0 = Math.max(0, i - 1), i1 = Math.min(N - 1, i + 1);
        const dx = pts[i1][0] - pts[i0][0], dy = pts[i1][1] - pts[i0][1], dn = Math.max(hypot(dx, dy), 1e-6);
        tangents[i] = [dx / dn, dy / dn];
    }
    const segArcLens = new Float64Array(nSeg), remArcAfter = new Float64Array(nSeg);
    for (let k = 0; k < nSeg; k++) segArcLens[k] = Math.max(cumS[wpRefIdx[k + 1]] - cumS[wpRefIdx[k]], 1e-4);
    for (let k = nSeg - 2; k >= 0; k--) remArcAfter[k] = remArcAfter[k + 1] + segArcLens[k + 1];
    return { pts, tangents, cumS, wpRefIdx, segArcLens, remArcAfter, totalLen: cumS[N - 1] };
}

function sliceCentripetalRef(fullRef, kStart, kEnd) {
    const i0 = fullRef.wpRefIdx[kStart], i1 = fullRef.wpRefIdx[kEnd];
    const pts = fullRef.pts.slice(i0, i1 + 1);
    const tangents = fullRef.tangents.slice(i0, i1 + 1);
    const nW = kEnd - kStart + 1, nSeg = nW - 1;
    const wpRefIdx = new Int32Array(nW);
    for (let k = 0; k < nW; k++) wpRefIdx[k] = fullRef.wpRefIdx[kStart + k] - i0;
    const N = pts.length, cumS = new Float64Array(N);
    const baseS = fullRef.cumS[i0];
    for (let i = 0; i < N; i++) cumS[i] = fullRef.cumS[i0 + i] - baseS;
    const segArcLens = new Float64Array(nSeg), remArcAfter = new Float64Array(nSeg);
    for (let k = 0; k < nSeg; k++) segArcLens[k] = fullRef.segArcLens[kStart + k];
    for (let k = nSeg - 2; k >= 0; k--) remArcAfter[k] = remArcAfter[k + 1] + segArcLens[k + 1];
    return { pts, tangents, cumS, wpRefIdx, segArcLens, remArcAfter, totalLen: cumS[N - 1] };
}

function projectToRefCurveSeg(x, y, refCurve, sIdx) {
    const i0 = refCurve.wpRefIdx[sIdx], i1 = refCurve.wpRefIdx[sIdx + 1];
    const pts = refCurve.pts, tans = refCurve.tangents;
    let bestD2 = 1e18, bestIdx = i0, bestT = 0.0;
    for (let i = i0; i < i1; i++) {
        const ax = pts[i][0], ay = pts[i][1], vx = pts[i + 1][0] - ax, vy = pts[i + 1][1] - ay;
        const l2 = vx * vx + vy * vy;
        const t = l2 > 1e-8 ? clamp(((x - ax) * vx + (y - ay) * vy) / l2, 0, 1) : 0;
        const dx = x - (ax + t * vx), dy = y - (ay + t * vy), d2 = dx * dx + dy * dy;
        if (d2 < bestD2) { bestD2 = d2; bestIdx = i; bestT = t; }
    }
    const t0 = tans[bestIdx], t1 = tans[Math.min(i1, bestIdx + 1)];
    let tx = t0[0] + bestT * (t1[0] - t0[0]), ty = t0[1] + bestT * (t1[1] - t0[1]);
    const tn = hypot(tx, ty);
    const dir = tn > 1e-6 ? [tx / tn, ty / tn] : t0;
    const remS = Math.max(0.0, refCurve.cumS[i1] - refCurve.cumS[bestIdx]);
    return { dist: Math.sqrt(bestD2), dir, remS, refIdx: bestIdx };
}

// Active-contour directional-channel ridge snapper: locks smooth faint hairlines onto their exact subpixel ridge
// while remaining completely blind to rough paper grain & transverse crossing strokes!
function snapSmoothCurveToDirectionalRidge(ptsIn, priorIn, tier0, maxSnapW = 2.4, nPasses = 2) {
    if (!ptsIn || ptsIn.length < 7) return ptsIn;
    const { W, H, W2, H2, S, fg2Raw, ridge2, zDirVol, nAngVol } = tier0;
    const fg2Guide = tier0.fg2Line || fg2Raw;
    const nZ = nAngVol || 32;
    let pts = ptsIn.map(p => [p[0], p[1]]);
    const n = pts.length;
    for (let pass = 0; pass < nPasses; pass++) {
        const { T, N } = smoothTangentsNormals(pts, false, 5.5, 0.5);
        const shifts = new Float64Array(n);
        const stepU = maxSnapW > 2.2 ? 0.5 : 0.4;
        const nHalf = Math.max(2, Math.round(maxSnapW / stepU));
        for (let i = 2; i < n - 2; i++) {
            const px = pts[i][0], py = pts[i][1], nx = N[i][0], ny = N[i][1];
            if (priorIn && priorIn[i] > 0) {
                let wSum = 0, uSum = 0;
                for (let u = -3.0; u <= 3.01; u += 0.5) {
                    const v = bilinearSample(fg2Raw, W2, H2, (px + u * nx) * S, (py + u * ny) * S);
                    if (v > 0.25) { wSum += v; uSum += v * u; }
                }
                if (wSum > 0.5) shifts[i] = clamp(uSum / wSum, -2.0, 2.0);
                continue;
            }
            let zSlice = null;
            if (zDirVol) {
                let ang = Math.atan2(T[i][1], T[i][0]);
                if (ang < 0) ang += Math.PI;
                if (ang >= Math.PI) ang -= Math.PI;
                zSlice = zDirVol[Math.round(ang / (Math.PI / nZ)) % nZ];
            }
            const cleanAtCenter = isCleanTwoSidedHairlineAt(px, py, nx, ny, 1.2, fg2Raw, W2, H2, S);
            let bestV = -1e9, bestU = 0.0, cVal = 0.0;
            for (let k = -nHalf; k <= nHalf; k++) {
                const u = k * stepU;
                const qx = px + u * nx, qy = py + u * ny;
                if (qx < 1 || qx > W - 2 || qy < 1 || qy > H - 2) continue;
                let v = 0.0;
                if (zSlice) {
                    const zv = clamp((bilinearSampleClamped(zSlice, W, H, qx, qy) - 0.85) / 3.8, 0, 1.25);
                    const fg = cleanAtCenter ? bilinearSample(fg2Guide, W2, H2, qx * S, qy * S) : 0.0;
                    const rv = cleanAtCenter ? bilinearSample(ridge2, W2, H2, qx * S, qy * S) : 0.0;
                    v = 0.72 * zv + 0.16 * rv + 0.12 * fg;
                } else if (cleanAtCenter) {
                    v = 0.45 * bilinearSample(fg2Guide, W2, H2, qx * S, qy * S) + 0.55 * bilinearSample(ridge2, W2, H2, qx * S, qy * S);
                }
                const pen = 0.015 * u * u;
                if (k === 0) cVal = v;
                if (v - pen > bestV) { bestV = v - pen; bestU = u; }
            }
            if (bestV > 0.16 && (bestV - cVal) > 0.015) {
                shifts[i] = clamp(bestU, -maxSnapW, maxSnapW);
            }
        }
        const sigSh = maxSnapW > 2.2 ? 4.5 : 3.0;
        const shSm = gaussian1D(shifts, sigSh);
        for (let i = 1; i < n - 1; i++) {
            pts[i] = [pts[i][0] + shSm[i] * N[i][0], pts[i][1] + shSm[i] * N[i][1]];
        }
    }
    return pts;
}

function findCleanExitIndexOnPolyline(pts, startIdx, stepDir, rJ, fg2Raw, edt2, W2, H2, S, minTrimPx, maxTrimPx) {
    const n = pts.length;
    const minSteps = Math.max(3, Math.round(minTrimPx / 0.5));
    const maxSteps = Math.min(Math.round(maxTrimPx / 0.5), stepDir < 0 ? (startIdx - 3) : (n - 4 - startIdx));
    if (maxSteps < minSteps) return startIdx + stepDir * Math.max(0, maxSteps);
    const f0 = clamp(startIdx + stepDir * Math.min(maxSteps, 10), 0, n - 1);
    const f1 = clamp(startIdx + stepDir * Math.min(n - 1, 34), 0, n - 1);
    const loF = Math.min(f0, f1), hiF = Math.max(f0, f1), farR = [];
    for (let k = loF; k <= hiF; k += 2) {
        farR.push(edt2[clamp(Math.round(pts[k][1] * S), 0, H2 - 1) * W2 + clamp(Math.round(pts[k][0] * S), 0, W2 - 1)] / S);
    }
    const rFar = farR.length ? medianArray(farR) : 1.2;
    const thrR = Math.max(1.42, rFar + 0.35);
    let run = 0;
    for (let st = minSteps; st <= maxSteps; st++) {
        const k = startIdx + stepDir * st;
        const px = pts[k][0], py = pts[k][1];
        const rCur = edt2[clamp(Math.round(py * S), 0, H2 - 1) * W2 + clamp(Math.round(px * S), 0, W2 - 1)] / S;
        if (rCur > thrR) { run = 0; continue; }
        const k0 = Math.max(0, k - 2), k1 = Math.min(n - 1, k + 2);
        const dx = pts[k1][0] - pts[k0][0], dy = pts[k1][1] - pts[k0][1];
        const dn = Math.max(hypot(dx, dy), 1e-6), nx = -dy / dn, ny = dx / dn;
        if (isCleanTwoSidedHairlineAt(px, py, nx, ny, rFar, fg2Raw, W2, H2, S)) {
            run++;
            if (run >= 3) return startIdx + stepDir * Math.max(minSteps, st - 1);
        } else {
            run = 0;
        }
    }
    return startIdx + stepDir * Math.min(maxSteps, Math.max(minSteps, Math.round(Math.min(maxTrimPx * 0.72, 2.2 * rJ) / 0.5)));
}

function routeBranchOnSkeletonGraph(branchPts, segIsShade, skelGraph, guideTolW, startTight = false, endTight = false, breakZones = null, exploredBox = null, otherSegs = null, tier0 = null, refCurveIn = null) {
    if (!skelGraph || skelGraph.verts.length === 0 || branchPts.length < 2) return null;
    const { verts, vRad, vIsJunc, adj, vHash } = skelGraph;
    const m = branchPts.length, nSeg = m - 1;
    const snapR = Math.max(guideTolW, 3.0);
    const { segDirs, segLens, remLenAfter, wpTangents, wpHairpin } = precomputeWaypointTangents(branchPts);
    const refCurve = refCurveIn || buildCentripetalCatmullRomRef(branchPts, 3.5);

    function nearVerts(pt, rad, limit = 28) {
        expandBBoxRect(exploredBox, pt[0] - rad, pt[1] - rad, pt[0] + rad, pt[1] + rad);
        const hits = vHash.queryRadius(pt[0], pt[1], rad), arr = [];
        for (let i = 0; i < hits.length; i++) {
            const vi = hits[i];
            if (breakZones && breakZones.length > 0 && pointInBreakZones(verts[vi][0], verts[vi][1], breakZones)) continue;
            const d = hypot(verts[vi][0] - pt[0], verts[vi][1] - pt[1]);
            arr.push({ d, vi });
        }
        arr.sort((a, b) => a.d - b.d);
        return arr.slice(0, limit);
    }

    const rStart = startTight ? Math.min(snapR, 5.5) : snapR;
    const rEnd = endTight ? Math.min(snapR, 5.5) : snapR;
    let starts = nearVerts(branchPts[0], rStart);
    if (starts.length === 0 && startTight) starts = nearVerts(branchPts[0], snapR);
    let ends = nearVerts(branchPts[m - 1], rEnd);
    if (ends.length === 0 && endTight) ends = nearVerts(branchPts[m - 1], snapR);
    if (starts.length === 0 || ends.length === 0) return null;

    // Tight per-waypoint gate radius (no 3.0px hard floor -> never jumps across narrow lowercase loops like 'e'!)
    const gateRadii = new Float64Array(m);
    for (let k = 1; k < m - 1; k++) {
        const nv = nearVerts(branchPts[k], snapR, 1);
        if (nv.length === 0) return null;
        const minAdjSeg = Math.min(segLens[k - 1], segLens[k]);
        const tightCap = Math.max(nv[0].d + 1.15, minAdjSeg * 0.48);
        gateRadii[k] = Math.min(Math.max(nv[0].d + 1.4, Math.min(snapR * 0.62, 14.0)), tightCap);
    }

    const endMap = new Map();
    for (const e of ends) endMap.set(e.vi, e.d);
    const clickPolyLen = Math.max(polylineLength(branchPts), refCurve.totalLen);
    const minLoopLen = (m >= 3 && hypot(branchPts[0][0] - branchPts[m - 1][0], branchPts[0][1] - branchPts[m - 1][1]) < snapR) ? 0.35 * clickPolyLen : 0.0;

    // Flat-bottom deadzone corridor around the SMOOTH Catmull-Rom reference curve (never clips sparse ovals!)
    const deadzone = Math.max(guideTolW, 3.0);
    const repR = Math.min(deadzone * 0.85, 6.0);
    const heurW = 0.45;

    const gCost = new Map(), parent = new Map(), pEdge = new Map(), stateInfo = new Map(), pq = new MinHeap();
    const vStride = verts.length + 2;
    const useNumKey = (nSeg * vStride * vStride) < 4e15;
    const keyOf = useNumKey
        ? ((sIdx, u, prev) => (sIdx * vStride + (u + 1)) * vStride + (prev + 1))
        : ((sIdx, u, prev) => `${sIdx}_${u}_${prev}`);
    for (const st of starts) {
        const k = keyOf(0, st.vi, -1);
        const g0 = (startTight ? 0.85 : 0.20) * st.d;
        const h0 = (hypot(branchPts[1][0] - verts[st.vi][0], branchPts[1][1] - verts[st.vi][1]) + remLenAfter[0]) * heurW;
        gCost.set(k, g0); stateInfo.set(k, [0, st.vi, -1, 0]);
        pq.push([g0 + h0, g0, k]);
    }

    let bestGoalK = null, bestScore = 1e18, exp = 0;
    const maxExp = Math.min(75000, Math.max(18000, nSeg * 14000));
    while (pq.size > 0 && exp < maxExp) {
        const [fCur, gCur, ck] = pq.pop();
        if (gCur > (gCost.get(ck) ?? 1e18) + 1e-6) continue;
        if (fCur >= bestScore) break;
        exp++;
        const [sIdx, u, prev, travLen] = stateInfo.get(ck);
        const ux = verts[u][0], uy = verts[u][1];

        if (sIdx === nSeg - 1 && endMap.has(u) && travLen >= minLoopLen) {
            const tot = gCur + (endTight ? 0.85 : 0.20) * endMap.get(u);
            if (tot < bestScore) { bestScore = tot; bestGoalK = ck; }
            continue;
        }
        const pA = branchPts[sIdx], pB = branchPts[sIdx + 1], gR = gateRadii[sIdx + 1];
        const segArcL = refCurve.segArcLens[sIdx] || segLens[sIdx];
        const hardCorridor = Math.max(2.0 * deadzone, deadzone + 12.0, Math.min(0.24 * segArcL, 38.0));
        const isHairSeg = !segIsShade[Math.min(sIdx, nSeg - 1)];
        const edgesU = adj[u];
        for (let ei = 0; ei < edgesU.length; ei++) {
            const ed = edgesU[ei], v = ed.to;
            if (v === prev) continue;
            const vx = verts[v][0], vy = verts[v][1];
            const mx = ed.mid[0], my = ed.mid[1];
            const edx = ed.dir[0], edy = ed.dir[1];

            // Curved Catmull-Rom flat-bottom deadzone corridor check
            const prCur = projectToRefCurveSeg(mx, my, refCurve, sIdx);
            let dSeg = prCur.dist, sDir = prCur.dir;
            if (sIdx < nSeg - 1 && hypot(mx - pB[0], my - pB[1]) <= Math.max(gR * 1.6, deadzone)) {
                const prNxt = projectToRefCurveSeg(mx, my, refCurve, sIdx + 1);
                if (prNxt.dist < dSeg) { dSeg = prNxt.dist; sDir = prNxt.dir; }
            }
            if (dSeg > hardCorridor) continue;

            if (exploredBox) {
                expandBBoxPt(exploredBox, vx, vy);
                for (let sk = 0; sk < ed.sub.length; sk++) expandBBoxPt(exploredBox, ed.sub[sk][0], ed.sub[sk][1]);
            }
            if (breakZones && breakZones.length > 0 && (pointInBreakZones(vx, vy, breakZones) || polylineHitsBreakZones(ed.sub, breakZones))) continue;

            const dExc = Math.max(0.0, dSeg - deadzone);
            const corridorPen = dExc > 0.0 ? (0.35 * dExc * dExc + 1.0 * dExc) * ed.cost : 0.0;

            let turnPen = 0.0;
            const alignGuide = edx * sDir[0] + edy * sDir[1];
            if (prev >= 0) {
                const px = verts[prev][0], py = verts[prev][1];
                const ax = ux - px, ay = uy - py, na = hypot(ax, ay);
                if (na > 1e-6) {
                    const c = clamp((ax * edx + ay * edy) / na, -1, 1);
                    if (c < -0.96) continue;
                    const atJ = vIsJunc[u];
                    const wTurn = isHairSeg ? (atJ ? 26.0 : 10.0) : (atJ ? 18.0 : 7.0);
                    turnPen = wTurn * Math.pow(1.0 - c, atJ ? 1.35 : 1.45);
                    if (atJ && alignGuide > 0.35) turnPen *= 0.35;
                    if (isHairSeg && parent.has(ck)) {
                        const pState = stateInfo.get(parent.get(ck));
                        const prev2 = pState ? pState[2] : -1;
                        if (prev2 >= 0) {
                            const p2x = verts[prev2][0], p2y = verts[prev2][1];
                            const v0x = px - p2x, v0y = py - p2y, n0 = hypot(v0x, v0y);
                            if (n0 > 1e-6) {
                                const a1 = Math.atan2(v0x * ay - v0y * ax, v0x * ax + v0y * ay);
                                const a2 = Math.atan2(ax * edy - ay * edx, ax * edx + ay * edy);
                                if (a1 * a2 < 0) {
                                    const minA = Math.min(Math.abs(a1), Math.abs(a2));
                                    if (minA > 0.16 && !(atJ && alignGuide > 0.45)) turnPen += (atJ ? 18.0 : 9.0) * minA;
                                }
                            }
                        }
                    }
                }
            }
            let dirPen = 0.0;
            const nearHairpin = (sIdx > 0 && wpHairpin[sIdx] && hypot(mx - pA[0], my - pA[1]) <= 4.5) ||
                                (sIdx < nSeg - 1 && wpHairpin[sIdx + 1] && hypot(mx - pB[0], my - pB[1]) <= 4.5);
            if (!nearHairpin && alignGuide < -0.35) {
                dirPen = 10.0 * (-alignGuide - 0.35) * ed.cost;
            }

            const crossPen = otherSegs ? evalCrossChainRepulsion(mx, my, edx, edy, dSeg, otherSegs, repR) * ed.cost : 0.0;

            let ns = sIdx;
            if (sIdx < nSeg - 1) {
                const dWp = Math.min(hypot(vx - pB[0], vy - pB[1]), pointToSegDistT(pB[0], pB[1], ux, uy, vx, vy).dist);
                if (dWp <= gR) {
                    const refWpT = refCurve.tangents[refCurve.wpRefIdx[sIdx + 1]] || wpTangents[sIdx + 1];
                    const dirOk = wpHairpin[sIdx + 1]
                        ? ((edx * segDirs[sIdx][0] + edy * segDirs[sIdx][1]) > 0.10 || (edx * segDirs[sIdx + 1][0] + edy * segDirs[sIdx + 1][1]) > 0.10)
                        : ((edx * refWpT[0] + edy * refWpT[1]) > 0.12);
                    if (dirOk) ns = sIdx + 1;
                }
            }

            const ng = gCur + ed.cost + turnPen + corridorPen + dirPen + crossPen;
            const nk = keyOf(ns, v, u);
            if (ng < (gCost.get(nk) ?? 1e18)) {
                gCost.set(nk, ng);
                parent.set(nk, ck);
                pEdge.set(nk, { ed, segIdx: sIdx, atJunc: vIsJunc[u], juncRad: vRad[u], juncPt: verts[u] });
                stateInfo.set(nk, [ns, v, u, travLen + ed.cost]);
                const pGoalNext = branchPts[ns + 1];
                const hEst = (hypot(pGoalNext[0] - vx, pGoalNext[1] - vy) + remLenAfter[ns]) * heurW;
                pq.push([ng + hEst, ng, nk]);
            }
        }
    }
    if (bestGoalK === null) return null;

    const revSteps = [];
    let cur = bestGoalK;
    while (parent.has(cur)) { revSteps.push(pEdge.get(cur)); cur = parent.get(cur); }
    revSteps.reverse();
    if (revSteps.length === 0) return null;

    const rawPts = [], rawMask = [], rawPrior = [], passedJuncs = [];
    for (let si = 0; si < revSteps.length; si++) {
        const { ed, segIdx, atJunc, juncRad, juncPt } = revSteps[si];
        if (si > 0 && atJunc) passedJuncs.push({ pt: juncPt, rad: juncRad, acuteRad: Math.PI * 0.35 });
        if (otherSegs) {
            const xHit = segCrossesOtherTransversely(ed.sub[0][0], ed.sub[0][1], ed.sub[ed.sub.length - 1][0], ed.sub[ed.sub.length - 1][1], otherSegs);
            if (xHit) passedJuncs.push({ pt: xHit.pt, rad: 1.8, acuteRad: xHit.acuteRad });
        }
        const sub = ed.sub, sUse = Math.min(segIdx, nSeg - 1);
        let prV = -1;
        if (segIsShade[sUse]) {
            const dSh = projectToRefCurveSeg(ed.mid[0], ed.mid[1], refCurve, sUse).dist;
            if (dSh <= Math.max(deadzone * 1.4, 8.0)) prV = 1;
        }
        const bmV = ed.isGap ? 1 : 0;
        const k0 = rawPts.length === 0 ? 0 : 1;
        for (let k = k0; k < sub.length; k++) {
            rawPts.push([sub[k][0], sub[k][1]]);
            rawMask.push(bmV);
            rawPrior.push(prV);
        }
    }
    const routedLen = polylineLength(rawPts);
    if (routedLen > Math.max(3.2 * clickPolyLen, clickPolyLen + 90.0)) return null;

    const resamp = resamplePolylineWithAux(rawPts, Uint8Array.from(rawMask), Int8Array.from(rawPrior), 0.5);
    const pts = resamp.pts, bMask = resamp.mask, prior = resamp.prior;

    // Clustered acute-crossing clean-exit Hermite fairing
    if (passedJuncs.length > 0 && pts.length >= 16) {
        const jHits = [];
        for (const jc of passedJuncs) {
            let bestK = -1, bestD = 1e9;
            for (let k = 4; k < pts.length - 4; k++) {
                const d = hypot(pts[k][0] - jc.pt[0], pts[k][1] - jc.pt[1]);
                if (d < bestD) { bestD = d; bestK = k; }
            }
            if (bestK >= 4 && bestD <= 4.5) jHits.push({ k: bestK, rad: jc.rad || 1.5, acuteRad: jc.acuteRad || (Math.PI * 0.35) });
        }
        jHits.sort((a, b) => a.k - b.k);
        const clusters = [];
        for (const h of jHits) {
            if (clusters.length > 0 && (h.k - clusters[clusters.length - 1].k1) <= 32) {
                const last = clusters[clusters.length - 1];
                last.k1 = h.k;
                if (h.rad > last.rad) last.rad = h.rad;
                if (h.acuteRad < last.acuteRad) last.acuteRad = h.acuteRad;
            } else {
                clusters.push({ k0: h.k, k1: h.k, rad: h.rad, acuteRad: h.acuteRad });
            }
        }
        for (const cl of clusters) {
            const minTr = Math.max(3.5, 1.65 * cl.rad);
            const maxTr = clamp((2.4 * Math.max(cl.rad, 1.35)) / Math.max(Math.sin(cl.acuteRad), 0.30), 6.0, 14.0);
            let iA, iB;
            if (tier0 && tier0.fg2Raw && tier0.edt2) {
                iA = findCleanExitIndexOnPolyline(pts, cl.k0, -1, cl.rad, tier0.fg2Raw, tier0.edt2, tier0.W2, tier0.H2, tier0.S, minTr, maxTr);
                iB = findCleanExitIndexOnPolyline(pts, cl.k1,  1, cl.rad, tier0.fg2Raw, tier0.edt2, tier0.W2, tier0.H2, tier0.S, minTr, maxTr);
            } else {
                const half = Math.round(Math.min(10.0, Math.max(4.0, 1.85 * cl.rad)) / 0.5);
                iA = Math.max(3, cl.k0 - half);
                iB = Math.min(pts.length - 4, cl.k1 + half);
            }
            for (let k = Math.max(0, iA); k <= Math.min(pts.length - 1, iB); k++) bMask[k] = 1;
            if (iA >= 3 && iB <= pts.length - 4 && iB - iA >= 6) {
                let hasSharpWp = false;
                for (let wk = 1; wk < m - 1; wk++) {
                    if (!wpHairpin[wk]) continue;
                    const wp = branchPts[wk];
                    for (let k = iA + 2; k <= iB - 2; k += 2) {
                        if (hypot(pts[k][0] - wp[0], pts[k][1] - wp[1]) <= 4.5) { hasSharpWp = true; break; }
                    }
                    if (hasSharpWp) break;
                }
                if (hasSharpWp) continue;
                const tA = estimateTerminalDirCurv(pts.slice(0, iA + 1), true, 9.0).tOut;
                const tB = estimateTerminalDirCurv(pts.slice(iB), false, 9.0).tOut;
                const ang = Math.acos(clamp(-(tA[0] * tB[0] + tA[1] * tB[1]), -1, 1)) * RAD2DEG;
                if (ang <= 68.0) {
                    const br = hermiteBridge(pts[iA], tA, pts[iB], [-tB[0], -tB[1]], 0.5);
                    if (br.length >= 3) {
                        const span = iB - iA;
                        for (let k = 1; k < span; k++) {
                            const f = (k / span) * (br.length - 1), b0 = Math.floor(f), b1 = Math.min(br.length - 1, b0 + 1), w = f - b0;
                            pts[iA + k] = [br[b0][0] + w * (br[b1][0] - br[b0][0]), br[b0][1] + w * (br[b1][1] - br[b0][1])];
                            bMask[iA + k] = 1;
                        }
                    }
                }
            }
        }
    }
    return { pts, bridgeMask: bMask, prior, fromSkeleton: true };
}

function traceGuidedBranchSE2(branchPts, segIsShade, tier0, guideTolW, startTight = false, endTight = false, breakZones = null, exploredBox = null, otherSegs = null) {
    const m = branchPts.length; if (m < 2) return null;
    // Build ONE global smooth Centripetal Catmull-Rom reference curve for the entire smooth branch so sparse large flourishes NEVER lose oval curvature!
    const fullRef = buildCentripetalCatmullRomRef(branchPts, 3.5);
    // 1. Unified Skeleton-Graph-First Routing (100% identical 2x Zhang-Suen centerline quality as v25 Auto!)
    if (tier0.skelGraph) {
        const skRes = routeBranchOnSkeletonGraph(branchPts, segIsShade, tier0.skelGraph, guideTolW, startTight, endTight, breakZones, exploredBox, otherSegs, tier0, fullRef);
        if (skRes) return skRes;
        // 2. Contiguous-run Hybrid Fallback: keep skeleton on solid ink spans, group consecutive faint/missing segments into ONE multi-waypoint smooth SE(2) run!
        if (m >= 3) {
            const nSeg = m - 1;
            const skelSegs = new Array(nSeg).fill(null);
            let anySkel = false;
            for (let k = 0; k < nSeg; k++) {
                const subRef = sliceCentripetalRef(fullRef, k, k + 1);
                const rSk = routeBranchOnSkeletonGraph([branchPts[k], branchPts[k + 1]], [segIsShade[k]], tier0.skelGraph, guideTolW, k === 0 ? startTight : true, k === nSeg - 1 ? endTight : true, breakZones, exploredBox, otherSegs, tier0, subRef);
                if (rSk && rSk.pts && rSk.pts.length >= 2) { skelSegs[k] = rSk; anySkel = true; }
            }
            if (anySkel) {
                const pieces = [];
                let k = 0;
                while (k < nSeg) {
                    if (skelSegs[k]) {
                        pieces.push(skelSegs[k]);
                        k++;
                    } else {
                        let kEnd = k;
                        while (kEnd + 1 < nSeg && !skelSegs[kEnd + 1]) kEnd++;
                        // Trace the entire contiguous faint span [k .. kEnd+1] TOGETHER as one smooth Catmull-Rom SE(2) branch!
                        const runPts = branchPts.slice(k, kEnd + 2);
                        const runSh = segIsShade.slice(k, kEnd + 1);
                        const runRef = sliceCentripetalRef(fullRef, k, kEnd + 1);
                        const runRes = traceGuidedBranchSE2Pixels(
                            runPts, runSh, tier0, guideTolW,
                            k === 0 ? startTight : true,
                            kEnd === nSeg - 1 ? endTight : true,
                            breakZones, exploredBox, otherSegs, runRef
                        );
                        if (runRes && runRes.pts && runRes.pts.length >= 2) pieces.push(runRes);
                        k = kEnd + 1;
                    }
                }
                if (pieces.length > 0) {
                    const segOutP = [], segOutM = [], segOutPr = [];
                    for (let pi = 0; pi < pieces.length; pi++) {
                        const pc = pieces[pi];
                        if (segOutP.length >= 6 && pc.pts.length >= 6) {
                            const pA = segOutP[segOutP.length - 1], pB = pc.pts[0];
                            const gap = hypot(pB[0] - pA[0], pB[1] - pA[1]);
                            if (gap > 0.75) {
                                const tA = estimateTerminalDirCurv(segOutP, true, 7.0).tOut;
                                const tB = estimateTerminalDirCurv(pc.pts, false, 7.0).tOut;
                                const br = hermiteBridge(pA, tA, pB, [-tB[0], -tB[1]], 0.5);
                                const prMid = segOutPr[segOutPr.length - 1];
                                for (let bi = 1; bi < br.length - 1; bi++) { segOutP.push(br[bi]); segOutM.push(1); segOutPr.push(prMid); }
                            }
                        }
                        const k0 = segOutP.length === 0 ? 0 : 1;
                        for (let j = k0; j < pc.pts.length; j++) {
                            segOutP.push(pc.pts[j]);
                            segOutM.push(pc.bridgeMask ? pc.bridgeMask[j] : 0);
                            segOutPr.push(pc.prior[j]);
                        }
                    }
                    if (segOutP.length >= 2) {
                        const rs = resamplePolylineWithAux(segOutP, Uint8Array.from(segOutM), Int8Array.from(segOutPr), 0.5);
                        return { pts: rs.pts, bridgeMask: rs.mask, prior: rs.prior, fromSkeleton: true };
                    }
                }
            }
        }
    }
    return traceGuidedBranchSE2Pixels(branchPts, segIsShade, tier0, guideTolW, startTight, endTight, breakZones, exploredBox, otherSegs, fullRef);
}

// Upgraded Curved-Corridor High-Contrast Pixel SE(2) Tracer:
// Follows Centripetal Catmull-Rom reference curves across sparse large faint ovals with directional zDirVol ridge snapping & NEVER falls back to straight polygons!
function traceGuidedBranchSE2Pixels(branchPts, segIsShade, tier0, guideTolW, startTight = false, endTight = false, breakZones = null, exploredBox = null, otherSegs = null, refCurveIn = null) {
    const m = branchPts.length; if (m < 2) return null;
    const { W, H, W2, H2, S, fg2Raw, ridge2, mask2, edt2 } = tier0;
    const fg2Guide = tier0.fg2Line || fg2Raw;
    if (!tier0.zDirVol) { const built = buildCleanZDirVol(fg2Guide, W, H, W2, H2, 32); tier0.zDirVol = built.zDirVol; tier0.nAngVol = built.nAng; }
    const zDirVol = tier0.zDirVol, nZ = tier0.nAngVol, nSeg = m - 1;
    const { segDirs, segLens, remLenAfter, wpTangents, wpHairpin } = precomputeWaypointTangents(branchPts);
    const refCurve = refCurveIn || buildCentripetalCatmullRomRef(branchPts, 3.5);
    let minSegL = 1e9;
    for (let k = 0; k < nSeg; k++) if (segLens[k] < minSegL) minSegL = segLens[k];

    const deadzone = clamp(guideTolW, 3.0, 28.0);
    const repR = Math.min(deadzone * 0.85, 6.0);
    // Adaptive step size: fine (1.1-1.35px) on short tight letters, coarser (up to 2.8px) on 600-1500px sparse flourish loops so A* ALWAYS finishes smoothly!
    const stepPx = minSegL < 14.0 ? 1.1 : clamp(refCurve.totalLen / 220.0, 1.35, 2.8);
    const nH = 32, dth = (2 * Math.PI) / nH, cosL = new Float64Array(nH), sinL = new Float64Array(nH), zBinLut = new Int32Array(nH);
    for (let h = 0; h < nH; h++) { cosL[h] = Math.cos(h * dth); sinL[h] = Math.sin(h * dth); zBinLut[h] = Math.round(((h % (nH >> 1)) * nZ) / (nH >> 1)) % nZ; }

    function evalEmission(x, y, h, isShade) {
        const ix = clamp(Math.round(x), 0, W - 1), iy = clamp(Math.round(y), 0, H - 1);
        const sx = clamp(x * S, 0, W2 - 1), sy = clamp(y * S, 0, H2 - 1);
        const mk = bilinearSampleClamped(mask2, W2, H2, sx, sy);
        if (isShade) {
            const fg = bilinearSampleClamped(fg2Raw, W2, H2, sx, sy);
            const ed = clamp((bilinearSampleClamped(edt2, W2, H2, sx, sy) / S) / 6.0, 0, 1);
            const zv = clamp(zDirVol[zBinLut[h]][iy * W + ix] / 4.5, 0, 1);
            return clamp(0.45 * fg + 0.25 * ed + 0.15 * zv + 0.15 * mk, 0, 1);
        }
        const fgL = bilinearSampleClamped(fg2Guide, W2, H2, sx, sy);
        const zRawH = zDirVol[zBinLut[h]][iy * W + ix];
        const zv = clamp((zRawH - 0.85) / 3.8, 0, 1);
        const rv = bilinearSampleClamped(ridge2, W2, H2, sx, sy);
        const logFg = Math.min(Math.log1p(fgL * 16.0) / Math.log1p(16.0), 1.0);
        return clamp(0.68 * zv + 0.14 * rv + 0.13 * logFg + 0.05 * mk, 0, 1);
    }

    const pStart = branchPts[0], pEnd = branchPts[m - 1];
    const tStartRef = refCurve.tangents[0] || segDirs[0];
    const seedRad = startTight ? Math.min(5.0, deadzone) : Math.min(deadzone * 0.85, Math.max(3.5, segLens[0] * 0.42));
    expandBBoxRect(exploredBox, pStart[0] - seedRad, pStart[1] - seedRad, pStart[0] + seedRad, pStart[1] + seedRad);
    const seeds = [], stStep = Math.max(1.0, seedRad / 4.0);
    for (let dy = -seedRad; dy <= seedRad + 0.01; dy += stStep) {
        for (let dx = -seedRad; dx <= seedRad + 0.01; dx += stStep) {
            const d = hypot(dx, dy); if (d > seedRad) continue;
            const x = clamp(pStart[0] + dx, 1, W - 2), y = clamp(pStart[1] + dy, 1, H - 2);
            if (breakZones && breakZones.length > 0 && pointInBreakZones(x, y, breakZones)) continue;
            const ix = clamp(Math.round(x), 0, W - 1), iy = clamp(Math.round(y), 0, H - 1), idx1 = iy * W + ix;
            const sx = clamp(x * S, 0, W2 - 1), sy = clamp(y * S, 0, H2 - 1);
            let maxZ = 0; for (let kb = 0; kb < nZ; kb += 2) { const vz = zDirVol[kb][idx1]; if (vz > maxZ) maxZ = vz; }
            const zvS = clamp((maxZ - 0.85) / 3.8, 0, 1);
            const fg = bilinearSampleClamped(segIsShade[0] ? fg2Raw : fg2Guide, W2, H2, sx, sy), rv = bilinearSampleClamped(ridge2, W2, H2, sx, sy);
            seeds.push({ x, y, sc: (segIsShade[0] ? fg : Math.max(zvS, rv, fg)) - (startTight ? 0.08 : 0.035) * d });
        }
    }
    seeds.sort((a, b) => b.sc - a.sc);
    const topSeeds = seeds.slice(0, Math.min(8, seeds.length));
    if (topSeeds.length === 0) topSeeds.push({ x: clamp(pStart[0], 1, W - 2), y: clamp(pStart[1], 1, H - 2), sc: 0 });

    const steersHair = [[-2, 0.90], [-1, 0.16], [0, 0.0], [1, 0.16], [2, 0.90]];
    const steersShade = [[-3, 1.25], [-2, 0.34], [-1, 0.08], [0, 0.0], [1, 0.08], [2, 0.34], [3, 1.25]];
    const invCell = 1.0 / stepPx;
    const useNumPixKey = (W * invCell < 8000 && H * invCell < 8000 && nSeg < 2048);
    const keyOf = useNumPixKey
        ? ((x, y, h, sIdx) => (((sIdx * 8192 + Math.round(x * invCell)) * 8192 + Math.round(y * invCell)) * 32) + h)
        : ((x, y, h, sIdx) => `${sIdx}_${Math.round(x * invCell)}_${Math.round(y * invCell)}_${h}`);
    // Exact admissible A* lower bound matching stepCost base (0.55 per px) -> fast, focused sweep around 1000+px ovals!
    const minCPerPx = 0.55;
    const gCost = new Map(), stateMap = new Map(), parent = new Map(), pq = new MinHeap();
    for (const sd of topSeeds) {
        for (let h = 0; h < nH; h++) {
            const al0 = cosL[h] * tStartRef[0] + sinL[h] * tStartRef[1];
            if (al0 < 0.20) continue;
            const k = keyOf(sd.x, sd.y, h, 0), g0 = Math.max(0, 0.4 - 0.4 * evalEmission(sd.x, sd.y, h, segIsShade[0]));
            if (g0 < (gCost.get(k) ?? 1e9)) {
                gCost.set(k, g0); stateMap.set(k, [sd.x, sd.y, h, 0, 0, 0, 0]);
                pq.push([g0 + (hypot(branchPts[1][0] - sd.x, branchPts[1][1] - sd.y) + Math.min(remLenAfter[0], refCurve.remArcAfter[0])) * minCPerPx, g0, k]);
            }
        }
    }
    const goalRad = endTight ? Math.min(5.5, deadzone) : Math.min(deadzone * 0.85, Math.max(3.5, segLens[nSeg - 1] * 0.45));
    const maxExp = Math.min(72000, Math.max(18000, Math.round(nSeg * 12000)));
    let bestGoalK = null, bestGoalScore = 1e9, expansions = 0;
    while (pq.size > 0 && expansions < maxExp) {
        const [fCur, gCur, ck] = pq.pop();
        if (gCur > (gCost.get(ck) ?? 1e9) + 1e-6) continue;
        if (fCur >= bestGoalScore) break;
        expansions++;
        const [x, y, h, sIdx, prevDh, lastSign, straightRun] = stateMap.get(ck);
        if (sIdx === nSeg - 1) {
            const dGoal = hypot(pEnd[0] - x, pEnd[1] - y);
            if (dGoal <= goalRad) {
                const tot = gCur + (endTight ? 0.50 : 0.14) * dGoal + 0.5 * (1.0 - evalEmission(x, y, h, segIsShade[nSeg - 1]));
                if (tot < bestGoalScore) { bestGoalScore = tot; bestGoalK = ck; }
                if (dGoal <= stepPx * 1.1) continue;
            }
        }
        const pB = branchPts[sIdx + 1];
        const steers = segIsShade[sIdx] ? steersShade : steersHair;
        for (let st = 0; st < steers.length; st++) {
            const dh = steers[st][0];
            const nh = (h + dh + nH) % nH, edx = cosL[nh], edy = sinL[nh];
            const nx = x + stepPx * edx, ny = y + stepPx * edy;
            if (nx < 1 || nx > W - 2 || ny < 1 || ny > H - 2) continue;
            if (exploredBox) { expandBBoxPt(exploredBox, x, y); expandBBoxPt(exploredBox, nx, ny); }
            if (breakZones && breakZones.length > 0 && segIntersectsBreakZones(x, y, nx, ny, breakZones)) continue;
            let nSegIdx = sIdx;
            if (sIdx < nSeg - 1) {
                const dNextWp = hypot(nx - pB[0], ny - pB[1]);
                const gateR = Math.max(stepPx * 1.45, Math.min(deadzone * 0.85, Math.max(2.5, Math.min(segLens[sIdx], segLens[sIdx + 1]) * 0.48)));
                if (dNextWp <= gateR) {
                    const refWpT = refCurve.tangents[refCurve.wpRefIdx[sIdx + 1]] || wpTangents[sIdx + 1];
                    const dirOk = wpHairpin[sIdx + 1]
                        ? ((edx * segDirs[sIdx][0] + edy * segDirs[sIdx][1]) > 0.10 || (edx * segDirs[sIdx + 1][0] + edy * segDirs[sIdx + 1][1]) > 0.10)
                        : ((edx * refWpT[0] + edy * refWpT[1]) > 0.12);
                    if (dirOk) nSegIdx = sIdx + 1;
                }
            }
            const segArcL = refCurve.segArcLens[nSegIdx] || segLens[nSegIdx];
            const hardCorridor = Math.max(2.2 * deadzone, deadzone + 14.0, Math.min(0.28 * segArcL, 44.0));
            const prUse = projectToRefCurveSeg(nx, ny, refCurve, nSegIdx);
            if (prUse.dist > hardCorridor) continue;
            const dExc = Math.max(0, prUse.dist - deadzone);
            const latPen = dExc > 0 ? (0.28 * dExc * dExc + 0.65 * dExc) * stepPx : 0.0;
            const rDir = prUse.dir, alRef = edx * rDir[0] + edy * rDir[1];
            const mx = 0.5 * (x + nx), my = 0.5 * (y + ny);
            const isSh = segIsShade[nSegIdx];
            const em = evalEmission(mx, my, nh, isSh);
            const dirPen = (alRef < -0.15 ? 5.5 * (-alRef - 0.15) : 0.0) * stepPx
                         + (1.0 - em) * 0.55 * (1.0 - Math.max(0.0, alRef)) * stepPx;
            const crossPen = otherSegs ? evalCrossChainRepulsion(mx, my, edx, edy, prUse.dist, otherSegs, repR) * stepPx : 0.0;
            const stepCost = stepPx * (minCPerPx + 2.65 * Math.pow(1.0 - em, 1.75));
            const d2h = dh - prevDh;
            const dkPen = (isSh ? 0.12 : 0.34) * d2h * d2h;
            let revPen = 0.0, newSign = lastSign, newRun = straightRun;
            if (dh !== 0) {
                const curS = dh > 0 ? 1 : -1;
                if (lastSign !== 0 && curS !== lastSign) {
                    revPen = (isSh ? 0.45 : 1.55) * Math.exp((isSh ? -0.30 : -0.20) * straightRun);
                }
                newSign = curS;
                newRun = 0;
            } else {
                newRun = straightRun + 1;
                if (newRun > 6) newSign = 0;
            }
            const ng = gCur + stepCost + steers[st][1] + dkPen + revPen + latPen + dirPen + crossPen;
            const nk = keyOf(nx, ny, nh, nSegIdx);
            if (ng < (gCost.get(nk) ?? 1e9)) {
                gCost.set(nk, ng); stateMap.set(nk, [nx, ny, nh, nSegIdx, dh, newSign, newRun]); parent.set(nk, ck);
                const pB2 = branchPts[nSegIdx + 1];
                pq.push([ng + (hypot(pB2[0] - nx, pB2[1] - ny) + Math.min(remLenAfter[nSegIdx], refCurve.remArcAfter[nSegIdx])) * minCPerPx, ng, nk]);
            }
        }
    }
    let rawPts = [], rawPrior = [], usedFallbackCurve = false;
    if (bestGoalK !== null) {
        let cur = bestGoalK;
        while (cur !== undefined) { const [cx, cy, , sIdx] = stateMap.get(cur); rawPts.push([cx, cy]); rawPrior.push(segIsShade[sIdx] ? 1 : -1); cur = parent.get(cur); }
        rawPts.reverse(); rawPrior.reverse();
    } else {
        // NEVER fall back to a hard straight polygon! Use the smooth Centripetal Catmull-Rom reference spline!
        usedFallbackCurve = true;
        rawPts = refCurve.pts.map(p => [p[0], p[1]]);
        rawPrior = new Array(rawPts.length);
        let curSeg = 0;
        for (let i = 0; i < rawPts.length; i++) {
            while (curSeg < nSeg - 1 && i >= refCurve.wpRefIdx[curSeg + 1]) curSeg++;
            rawPrior[i] = segIsShade[curSeg] ? 1 : -1;
        }
    }
    if (rawPts.length < 2) return null;
    const resamp = resamplePolylineWithAux(rawPts, new Uint8Array(rawPts.length), Int8Array.from(rawPrior), 0.5);
    let pts = resamp.pts, prior = resamp.prior;
    if (pts.length >= 9) {
        const winPx = stepPx > 1.8 ? 9.0 : 5.5;
        let win = Math.round(winPx / 0.5);
        if (win % 2 === 0) win++;
        win = Math.min(win, pts.length % 2 === 1 ? pts.length : pts.length - 1);
        if (win >= 5) {
            const xs = new Float64Array(pts.length), ys = new Float64Array(pts.length);
            for (let i = 0; i < pts.length; i++) { xs[i] = pts[i][0]; ys[i] = pts[i][1]; }
            const xsm = savgolFilter1D(xs, win, 3), ysm = savgolFilter1D(ys, win, 3);
            for (let i = 1; i < pts.length - 1; i++) pts[i] = [xsm[i], ysm[i]];
        }
    }
    // Lock onto exact directional hairline ridge (subpixel refinement; larger pull if fallback spline was used)
    if (pts.length >= 7) {
        const snapW = usedFallbackCurve ? Math.min(deadzone * 0.75, 10.0) : Math.max(1.6, stepPx * 0.90);
        pts = snapSmoothCurveToDirectionalRidge(pts, prior, tier0, snapW, usedFallbackCurve ? 3 : 2);
    }
    return { pts, bridgeMask: new Uint8Array(pts.length), prior, fromSkeleton: false };
}

function refineGuidedFreeTip(ptsIn, priorIn, isEnd, tier0, maxAdjustW = 9.0) {
    const { fg2Raw, ridge2, W2, H2, S } = tier0;
    const isShade = isEnd ? priorIn[priorIn.length - 1] > 0 : priorIn[0] > 0, thr = isShade ? 0.14 : 0.07;
    const sigAt = (x, y) => { const fg = bilinearSample(fg2Raw, W2, H2, x * S, y * S); return isShade ? fg : Math.max(fg, 0.75 * bilinearSample(ridge2, W2, H2, x * S, y * S)); };
    if (ptsIn.length < 8) return { pts: ptsIn, prior: priorIn };
    let ori = isEnd ? ptsIn.slice().reverse() : ptsIn.slice(), prO = isEnd ? Array.from(priorIn).reverse() : Array.from(priorIn);
    if (sigAt(ori[0][0], ori[0][1]) < thr) {
        const kLim = Math.min(ori.length - 4, Math.round(maxAdjustW / 0.5));
        for (let k = 1; k < kLim; k++) if (sigAt(ori[k][0], ori[k][1]) >= thr) { ori = ori.slice(k); prO = prO.slice(k); break; }
    }
    if (sigAt(ori[0][0], ori[0][1]) >= thr) {
        const refI = Math.min(8, ori.length - 1);
        let tx = ori[0][0] - ori[refI][0], ty = ori[0][1] - ori[refI][1]; const tn = hypot(tx, ty);
        if (tn > 1e-6) {
            tx /= tn; ty /= tn; const nx = -ty, ny = tx, ext = []; let cur = ori[0];
            const nMax = Math.round(maxAdjustW / 0.75);
            for (let s = 0; s < nMax; s++) {
                const cx = cur[0] + 0.75 * tx, cy = cur[1] + 0.75 * ty; let bestV = -1, bestU = 0;
                for (let u = -1.5; u <= 1.51; u += 0.5) { const v = sigAt(cx + u * nx, cy + u * ny); if (v > bestV) { bestV = v; bestU = u; } }
                if (bestV < thr) break; cur = [cx + bestU * nx, cy + bestU * ny]; ext.push(cur);
            }
            if (ext.length > 0 && ext.length < nMax) { const pv = prO[0]; ori = ext.reverse().concat(ori); prO = new Array(ext.length).fill(pv).concat(prO); }
        }
    }
    return { pts: isEnd ? ori.reverse() : ori, prior: Int8Array.from(isEnd ? prO.reverse() : prO) };
}

function fairGuidedSmoothHairlineBranch(ptsIn, bridgeMaskIn, priorIn, interiorWaypoints = null, ds = 0.5) {
    if (!ptsIn || ptsIn.length < 24) return { pts: ptsIn, bridgeMask: bridgeMaskIn, prior: priorIn };
    let pts = ptsIn.map(p => [p[0], p[1]]);
    let bmask = Uint8Array.from(bridgeMaskIn);
    let prior = Int8Array.from(priorIn);

    const estDir = (arr, idx, forward, winPx = 9.0) => {
        const n = arr.length, steps = Math.max(3, Math.round(winPx / ds)), p0 = arr[idx];
        let tx = 0, ty = 0;
        for (let k = 1; k <= steps; k++) {
            const j = forward ? (idx + k) : (idx - k);
            if (j < 0 || j >= n) break;
            const dx = arr[j][0] - p0[0], dy = arr[j][1] - p0[1], l = hypot(dx, dy);
            if (l > 1e-6) {
                const w = Math.exp(-(k - 1) / Math.max(3.5, steps * 0.5));
                tx += (dx / l) * w; ty += (dy / l) * w;
            }
        }
        const tn = hypot(tx, ty);
        if (tn < 1e-6) return [1, 0];
        return forward ? [tx / tn, ty / tn] : [-tx / tn, -ty / tn];
    };

    const computeLobes = (arr) => {
        const n = arr.length;
        const xs0 = new Float64Array(n), ys0 = new Float64Array(n);
        for (let i = 0; i < n; i++) { xs0[i] = arr[i][0]; ys0[i] = arr[i][1]; }
        const sig = Math.max(1.5, 2.0 / ds);
        const xs = gaussian1D(xs0, sig), ys = gaussian1D(ys0, sig);
        const dx = new Float64Array(n), dy = new Float64Array(n);
        const ddx = new Float64Array(n), ddy = new Float64Array(n);
        for (let i = 0; i < n; i++) { const a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1), d = Math.max(b - a, 1); dx[i] = (xs[b] - xs[a]) / d; dy[i] = (ys[b] - ys[a]) / d; }
        for (let i = 0; i < n; i++) { const a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1), d = Math.max(b - a, 1); ddx[i] = (dx[b] - dx[a]) / d; ddy[i] = (dy[b] - dy[a]) / d; }
        const rawSgn = new Int8Array(n), dth = new Float64Array(n), sp = new Float64Array(n);
        for (let i = 0; i < n; i++) {
            const s = Math.max(hypot(dx[i], dy[i]), 1e-6); sp[i] = s;
            const kap = (dx[i] * ddy[i] - dy[i] * ddx[i]) / (s * s * s);
            dth[i] = kap * s; rawSgn[i] = kap >= 0 ? 1 : -1;
        }
        const lobes = [];
        for (let i = 0; i < n; ) {
            let j = i + 1, tS = 0, aS = 0;
            while (j < n && rawSgn[j] === rawSgn[i]) j++;
            for (let k = i; k < j; k++) { tS += dth[k]; aS += sp[k]; }
            lobes.push([i, j, rawSgn[i], Math.abs(tS * RAD2DEG), aS]);
            i = j;
        }
        return lobes;
    };

    const tryBridge = (aIdx, bIdx, padPx, maxDev = 14.0) => {
        const n = pts.length, pad = Math.round(padPx / ds);
        const i0 = Math.max(3, aIdx - pad), i1 = Math.min(n - 4, bIdx + pad);
        if (i1 <= i0 + 4) return false;
        // Only excise strictly inside user-marked hairline spans (prior < 0)
        for (let k = i0; k <= i1; k++) if (prior[k] >= 0) return false;
        const p0 = pts[i0], p1 = pts[i1], dist = hypot(p1[0] - p0[0], p1[1] - p0[1]);
        if (dist < 2.5 || dist > 68.0) return false;
        const t0 = estDir(pts, i0, false, 9.0), t1 = estDir(pts, i1, true, 9.0);
        const ux = (p1[0] - p0[0]) / dist, uy = (p1[1] - p0[1]) / dist;
        const c0 = t0[0] * ux + t0[1] * uy, c1 = t1[0] * ux + t1[1] * uy;
        const turnDeg = Math.acos(clamp(t0[0] * t1[0] + t0[1] * t1[1], -1, 1)) * RAD2DEG;
        if (c0 < 0.45 || c1 < 0.45 || turnDeg > 92.0) return false;
        const br = hermiteBridge(p0, t0, p1, t1, ds);
        if (br.length < 3) return false;
        let maxD = 0, peakIdx = i0;
        for (let k = i0; k <= i1; k++) {
            const pk = pts[k];
            let minD = 1e9;
            for (let b = 0; b < br.length; b++) {
                const d = hypot(pk[0] - br[b][0], pk[1] - br[b][1]);
                if (d < minD) minD = d;
            }
            if (minD > maxD) { maxD = minD; peakIdx = k; }
        }
        if (maxD < 0.35 || maxD > maxDev) return false;
        // If user explicitly placed an interior smooth waypoint directly on the bulge crest, respect it
        if (interiorWaypoints && interiorWaypoints.length > 0) {
            const pk = pts[peakIdx];
            for (let w = 0; w < interiorWaypoints.length; w++) {
                if (hypot(pk[0] - interiorWaypoints[w][0], pk[1] - interiorWaypoints[w][1]) <= 5.0) return false;
            }
        }
        const newPts = pts.slice(0, i0).concat(br, pts.slice(i1 + 1));
        const newBm = new Uint8Array(newPts.length);
        newBm.set(bmask.subarray(0, i0), 0);
        newBm.fill(1, i0, i0 + br.length);
        newBm.set(bmask.subarray(i1 + 1), i0 + br.length);
        const newPr = new Int8Array(newPts.length);
        newPr.set(prior.subarray(0, i0), 0);
        newPr.fill(-1, i0, i0 + br.length);
        newPr.set(prior.subarray(i1 + 1), i0 + br.length);
        pts = newPts; bmask = newBm; prior = newPr;
        return true;
    };

    // Pass A: Excise localized speedbumps (3-lobe shoulder-crest-shoulder) & sandwiched opposite-sign bulges
    for (let pass = 0; pass < 4; pass++) {
        if (pts.length < 24) break;
        const lobes = computeLobes(pts);
        if (lobes.length < 3) break;
        let applied = false;
        for (let k = 1; k + 2 < lobes.length; k++) {
            const L1 = lobes[k], Lc = lobes[k + 1], L2 = lobes[k + 2];
            if (L1[2] === L2[2] && Lc[2] === -L1[2]) {
                const totSpan = L1[4] + Lc[4] + L2[4];
                if (totSpan <= 28.0 && L1[4] <= 14.0 && L2[4] <= 14.0 && Lc[4] <= 16.0) {
                    if (tryBridge(L1[0], L2[1] - 1, 3.0, 4.0)) { applied = true; break; }
                }
            }
        }
        if (applied) continue;
        for (let k = 1; k < lobes.length - 1; k++) {
            const Lp = lobes[k - 1], Lm = lobes[k], Ln = lobes[k + 1];
            if (Lp[2] === Ln[2] && Lm[2] === -Lp[2] && Lm[4] <= 18.0 && Lm[3] <= 55.0) {
                if (tryBridge(Lm[0], Lm[1] - 1, 4.5, 4.0)) { applied = true; break; }
            }
        }
        if (!applied) break;
    }

    // Pass B: Zero-shrinkage 4th-order biharmonic fairing (D4(cubic) == 0 -> preserves ellipses/ovals identically!)
    const n = pts.length;
    if (n >= 12) {
        const origX = new Float64Array(n), origY = new Float64Array(n);
        let curX = new Float64Array(n), curY = new Float64Array(n);
        let nxtX = new Float64Array(n), nxtY = new Float64Array(n);
        for (let i = 0; i < n; i++) { origX[i] = curX[i] = pts[i][0]; origY[i] = curY[i] = pts[i][1]; }
        const scales = [[2, 10, 0.042], [1, 10, 0.042]];
        for (let si = 0; si < scales.length; si++) {
            const [s, iters, alpha] = scales[si];
            if (n <= 4 * s + 2) continue;
            for (let it = 0; it < iters; it++) {
                nxtX.set(curX); nxtY.set(curY);
                const lo = 2 * s, hi = n - 2 * s;
                for (let i = lo; i < hi; i++) {
                    if (prior[i] >= 0) continue; // Keep shade spines untouched
                    const d4x = curX[i - 2 * s] - 4 * curX[i - s] + 6 * curX[i] - 4 * curX[i + s] + curX[i + 2 * s];
                    const d4y = curY[i - 2 * s] - 4 * curY[i - s] + 6 * curY[i] - 4 * curY[i + s] + curY[i + 2 * s];
                    let nx = curX[i] - alpha * d4x, ny = curY[i] - alpha * d4y;
                    const dx = nx - origX[i], dy = ny - origY[i], dn = hypot(dx, dy);
                    const cap = bmask[i] ? 3.5 : 1.4;
                    if (dn > cap) { const f = cap / dn; nx = origX[i] + dx * f; ny = origY[i] + dy * f; }
                    nxtX[i] = nx; nxtY[i] = ny;
                }
                const tx = curX; curX = nxtX; nxtX = tx;
                const ty = curY; curY = nxtY; nxtY = ty;
            }
        }
        for (let i = 2; i < n - 2; i++) if (prior[i] < 0) pts[i] = [curX[i], curY[i]];
    }
    return { pts, bridgeMask: bmask, prior };
}

function traceSingleGuidedStroke(userStroke, tier0, searchR_orig, breakZones = null, exploredBox = null, otherSegs = null) {
    const ptsU = userStroke.pts; if (!ptsU || ptsU.length < 2) return null;
    const { workToOrig, roi, fg2Raw, ridge2, W2, H2, S } = tier0;
    const invS = 1.0 / workToOrig, rx0 = roi[0], ry0 = roi[1];
    const workPts = ptsU.map(p => ({ x: p.x * invS - rx0, y: p.y * invS - ry0, kind: p.kind === 'corner' ? 'corner' : 'smooth', shadeAfter: !!p.shadeAfter }));
    const guideTolW = searchR_orig * invS;
    const branches = []; let curStart = 0;
    for (let i = 1; i < workPts.length - 1; i++) {
        if (workPts[i].kind === 'corner') { branches.push({ pts: workPts.slice(curStart, i + 1), startCorner: workPts[curStart].kind === 'corner', endCorner: true }); curStart = i; }
    }
    branches.push({ pts: workPts.slice(curStart), startCorner: workPts[curStart].kind === 'corner', endCorner: workPts[workPts.length - 1].kind === 'corner' });

    const traced = [];
    for (const br of branches) {
        const xy = br.pts.map(p => [p.x, p.y]), segSh = [];
        for (let k = 0; k < br.pts.length - 1; k++) segSh.push(br.pts[k].shadeAfter);
        let tr;
        if (searchR_orig <= 0.01) {
            const rp = resamplePolyline(xy, 0.5), pr = new Int8Array(rp.length), cum = [0];
            for (let k = 1; k < xy.length; k++) cum.push(cum[k - 1] + hypot(xy[k][0] - xy[k - 1][0], xy[k][1] - xy[k - 1][1]));
            const tot = Math.max(cum[cum.length - 1], 1e-6); let j = 0;
            for (let k = 0; k < rp.length; k++) { const s = (k / Math.max(1, rp.length - 1)) * tot; while (j < cum.length - 2 && cum[j + 1] < s) j++; pr[k] = segSh[j] ? 1 : -1; }
            tr = { pts: rp, bridgeMask: new Uint8Array(rp.length), prior: pr, fromSkeleton: false };
        } else {
            tr = traceGuidedBranchSE2(xy, segSh, tier0, guideTolW, br.startCorner, br.endCorner, breakZones, exploredBox, otherSegs);
            if (!tr) continue;
            if (!tr.fromSkeleton) {
                if (!br.startCorner) { const r1 = refineGuidedFreeTip(tr.pts, tr.prior, false, tier0, Math.min(8.0, guideTolW * 0.5)); tr.pts = r1.pts; tr.prior = r1.prior; tr.bridgeMask = new Uint8Array(tr.pts.length); }
                if (!br.endCorner) { const r2 = refineGuidedFreeTip(tr.pts, tr.prior, true, tier0, Math.min(8.0, guideTolW * 0.5)); tr.pts = r2.pts; tr.prior = r2.prior; tr.bridgeMask = new Uint8Array(tr.pts.length); }
            }
            const innerWps = xy.length > 2 ? xy.slice(1, -1) : null;
            const faired = fairGuidedSmoothHairlineBranch(tr.pts, tr.bridgeMask || new Uint8Array(tr.pts.length), tr.prior, innerWps, 0.5);
            tr.pts = faired.pts; tr.bridgeMask = faired.bridgeMask; tr.prior = faired.prior;
        }
        traced.push({ br, pts: tr.pts, bridgeMask: tr.bridgeMask || new Uint8Array(tr.pts.length), prior: tr.prior });
    }
    if (traced.length === 0) return null;

    const cornerCoords = [];
    for (let bi = 0; bi < traced.length - 1; bi++) {
        const sA = traced[bi].pts, sB = traced[bi + 1].pts;
        const pMid = [0.5 * (sA[sA.length - 1][0] + sB[0][0]), 0.5 * (sA[sA.length - 1][1] + sB[0][1])];
        const cornerGuidePt = traced[bi].br.pts[traced[bi].br.pts.length - 1];
        let bestCusp = pMid;
        if (searchR_orig > 0.01 && sA.length >= 6 && sB.length >= 6) {
            const minBrLen = Math.min(polylineLength(sA), polylineLength(sB));
            const maxExt = Math.min(2.5, 0.25 * minBrLen);
            const maxDriftFromMid = Math.min(2.8, Math.max(1.5, 0.35 * guideTolW));
            const kA = Math.max(0, sA.length - 10), kB = Math.min(sB.length - 1, 9);
            let tAx = sA[sA.length - 1][0] - sA[kA][0], tAy = sA[sA.length - 1][1] - sA[kA][1]; const nA = Math.max(hypot(tAx, tAy), 1e-6); tAx /= nA; tAy /= nA;
            let tBx = sB[kB][0] - sB[0][0], tBy = sB[kB][1] - sB[0][1]; const nB = Math.max(hypot(tBx, tBy), 1e-6); tBx /= nB; tBy /= nB;
            let bx = tAx - tBx, by = tAy - tBy; const bn = hypot(bx, by);
            if (bn > 0.20 && maxExt >= 0.5) {
                bx /= bn; by /= bn; const nbx = -by, nby = bx;
                // Strictly monotonic ink-connected tip extension (stops immediately on first background gap -> no shooting spikes!)
                for (let step = 0.5; step <= maxExt + 1e-6; step += 0.5) {
                    const cx = pMid[0] + step * bx, cy = pMid[1] + step * by;
                    let bestV = -1, bestU = 0;
                    for (let u = -1.0; u <= 1.01; u += 0.5) {
                        const sx = (cx + u * nbx) * S, sy = (cy + u * nby) * S;
                        const v = Math.max(bilinearSample(fg2Raw, W2, H2, sx, sy), 0.75 * bilinearSample(ridge2, W2, H2, sx, sy));
                        if (v > bestV) { bestV = v; bestU = u; }
                    }
                    if (bestV < 0.14) break;
                    const candX = cx + bestU * nbx, candY = cy + bestU * nby;
                    if (hypot(candX - pMid[0], candY - pMid[1]) > maxDriftFromMid) break;
                    if (cornerGuidePt && hypot(candX - cornerGuidePt.x, candY - cornerGuidePt.y) > Math.max(guideTolW, 3.5)) break;
                    bestCusp = [candX, candY];
                }
            }
        }
        const dxA = bestCusp[0] - sA[sA.length - 1][0], dyA = bestCusp[1] - sA[sA.length - 1][1];
        const tapA = Math.min(6, sA.length - 1);
        for (let k = 0; k < tapA; k++) { const w = (k + 1) / tapA, idx = sA.length - tapA + k; sA[idx] = [sA[idx][0] + w * dxA, sA[idx][1] + w * dyA]; }
        const dxB = bestCusp[0] - sB[0][0], dyB = bestCusp[1] - sB[0][1];
        const tapB = Math.min(6, sB.length - 1);
        for (let k = 0; k < tapB; k++) { const w = (tapB - k) / tapB; sB[k] = [sB[k][0] + w * dxB, sB[k][1] + w * dyB]; }
        sA[sA.length - 1] = bestCusp.slice(); sB[0] = bestCusp.slice();
        cornerCoords.push(bestCusp.slice());
    }

    const nearAnyCorner = (x, y, rad = 5.5) => {
        for (let ci = 0; ci < cornerCoords.length; ci++) {
            if (hypot(x - cornerCoords[ci][0], y - cornerCoords[ci][1]) <= rad) return true;
        }
        return false;
    };

    const outPts = [], outMask = [], outPr = [], suppressWindows = [];
    const supRad = clamp(0.60 * guideTolW, 7.0, 26.0);
    const branchSupRad = clamp(0.45 * guideTolW, 8.0, 18.0);
    for (let bi = 0; bi < traced.length; bi++) {
        const tb = traced[bi], startK = bi > 0 ? 1 : 0;
        for (let k = startK; k < tb.pts.length; k++) { outPts.push(tb.pts[k]); outMask.push(tb.bridgeMask[k]); outPr.push(tb.prior[k]); }
        // Strong G1/G2 suppression across the ENTIRE traced smooth branch (between smooth keypoints as well as around them!)
        for (let k = 0; k < tb.pts.length; k += 6) {
            const px = tb.pts[k][0], py = tb.pts[k][1];
            if (!nearAnyCorner(px, py, 5.5)) suppressWindows.push([px, py, branchSupRad]);
        }
        if (tb.pts.length > 0) {
            const lastP = tb.pts[tb.pts.length - 1];
            if (!nearAnyCorner(lastP[0], lastP[1], 5.5)) suppressWindows.push([lastP[0], lastP[1], branchSupRad]);
        }
        for (let wi = 0; wi < tb.br.pts.length; wi++) {
            if (tb.br.pts[wi].kind !== 'smooth') continue;
            const gx = tb.br.pts[wi].x, gy = tb.br.pts[wi].y;
            if (!nearAnyCorner(gx, gy, 5.5)) suppressWindows.push([gx, gy, supRad]);
        }
    }
    return {
        pts: outPts, bridgeMask: Uint8Array.from(outMask), priorMode: Int8Array.from(outPr),
        forcedCorners: cornerCoords, suppressWindows, isGuided: true, closed: false, startJunc: false, startR: 1.0, endJunc: false, endR: 1.0
    };
}

function mergeGuidedWithAutoBaseline(autoStrokes, guidedStrokes, guideTolW) {
    if (!guidedStrokes || guidedStrokes.length === 0) return autoStrokes.slice();
    const coverR = clamp(0.42 * guideTolW, 3.0, 22.0), stubR = coverR * 1.45;
    const gSamples = [], gHash = new SpatialHash2D(Math.max(coverR, 6.0));
    const gBoxes = [];
    let gMinX = Infinity, gMinY = Infinity, gMaxX = -Infinity, gMaxY = -Infinity;
    for (const gs of guidedStrokes) {
        if (gs.pts.length < 2) continue;
        const [bx0, by0, bx1, by1] = computePolylineBBox(gs.pts);
        const eb = [bx0 - stubR, by0 - stubR, bx1 + stubR, by1 + stubR];
        gBoxes.push(eb);
        if (eb[0] < gMinX) gMinX = eb[0]; if (eb[1] < gMinY) gMinY = eb[1];
        if (eb[2] > gMaxX) gMaxX = eb[2]; if (eb[3] > gMaxY) gMaxY = eb[3];
        const { T } = smoothTangentsNormals(gs.pts, false, 4.0, 0.5);
        for (let k = 0; k < gs.pts.length; k += 2) { gHash.add(gs.pts[k][0], gs.pts[k][1], gSamples.length); gSamples.push({ x: gs.pts[k][0], y: gs.pts[k][1], tx: T[k][0], ty: T[k][1] }); }
    }
    const out = [];
    for (const st of autoStrokes) {
        const pts = st.pts; if (pts.length < 3) continue;
        const [s0, s1, s2, s3] = computePolylineBBox(pts);
        let hitsAnyG = !(s2 < gMinX || s0 > gMaxX || s3 < gMinY || s1 > gMaxY);
        if (hitsAnyG && gBoxes.length > 1) {
            hitsAnyG = false;
            for (let bi = 0; bi < gBoxes.length; bi++) {
                const eb = gBoxes[bi];
                if (!(s2 < eb[0] || s0 > eb[2] || s3 < eb[1] || s1 > eb[3])) { hitsAnyG = true; break; }
            }
        }
        if (!hitsAnyG) { out.push(st); continue; }
        const stLen = polylineLength(pts), { T } = smoothTangentsNormals(pts, st.closed, 4.0, 0.5);
        const covered = new Uint8Array(pts.length); let nearAnyCnt = 0;
        for (let k = 0; k < pts.length; k++) {
            const px = pts[k][0], py = pts[k][1], tx = T[k][0], ty = T[k][1];
            const hits = gHash.queryRadius(px, py, stubR); if (hits.length === 0) continue;
            let nearAny = false;
            for (const hi of hits) {
                const g = gSamples[hi], d = hypot(g.x - px, g.y - py);
                if (d <= stubR) nearAny = true;
                if (d <= coverR && Math.abs(tx * g.tx + ty * g.ty) >= 0.58) { covered[k] = 1; break; }
            }
            if (nearAny) nearAnyCnt++;
        }
        if (stLen <= 24.0 && (nearAnyCnt / pts.length) >= 0.65) continue;
        const covDil = Uint8Array.from(covered);
        for (let k = 0; k < pts.length; k++) if (covered[k]) for (let d = -2; d <= 2; d++) { const kk = k + d; if (kk >= 0 && kk < pts.length) covDil[kk] = 1; }
        let anyCov = false; for (let k = 0; k < pts.length; k++) if (covDil[k]) { anyCov = true; break; }
        if (!anyCov) { out.push(st); continue; }
        let i = 0;
        while (i < pts.length) {
            if (covDil[i]) { i++; continue; }
            let j = i; while (j < pts.length && !covDil[j]) j++;
            if (j - i >= 12) {
                const subP = pts.slice(i, j).map(p => [p[0], p[1]]);
                if (polylineLength(subP) >= 6.5) out.push({
                    pts: subP, bridgeMask: st.bridgeMask.slice(i, j), priorMode: st.priorMode.slice(i, j),
                    forcedCorners: [], suppressWindows: [], isGuided: false, closed: false,
                    startJunc: i === 0 ? st.startJunc : false, startR: i === 0 ? st.startR : 1.0,
                    endJunc: j === pts.length ? st.endJunc : false, endR: j === pts.length ? st.endR : 1.0
                });
            }
            i = j;
        }
    }
    for (const gs of guidedStrokes) out.push(gs);
    return out;
}


// ============================================================================
// W5. Stage 4: Width Profiling, C1-Feathered B-Spline & Stage 4B Coupling
// ============================================================================
function lipschitzClamp1D(arr, maxDelta) {
    const out = Float64Array.from(arr), n = out.length;
    for (let i = 1; i < n; i++) if (out[i] > out[i - 1] + maxDelta) out[i] = out[i - 1] + maxDelta;
    for (let i = n - 2; i >= 0; i--) if (out[i] > out[i + 1] + maxDelta) out[i] = out[i + 1] + maxDelta;
    return out;
}

function measureSignedEdgesFromSpine(pts, normals, fg2, W2, H2, S, thrRatio = 0.40, maxU = 10.0) {
    const n = pts.length, du = 0.25, uGrid = [];
    for (let u = -maxU; u <= maxU + 1e-6; u += du) uGrid.push(u);
    const M = uGrid.length, midIdx = M >> 1, searchRad = Math.round(Math.min(2.5, maxU * 0.25) / du);
    const dLeft = new Float64Array(n), dRight = new Float64Array(n), uPeak = new Float64Array(n);
    const cleanL = new Uint8Array(n), cleanR = new Uint8Array(n), prof = new Float64Array(M);

    for (let i = 0; i < n; i++) {
        const px = pts[i][0], py = pts[i][1], nx = normals[i][0], ny = normals[i][1];
        for (let k = 0; k < M; k++) prof[k] = bilinearSample(fg2, W2, H2, (px + uGrid[k] * nx) * S, (py + uGrid[k] * ny) * S);
        const lo = Math.max(0, midIdx - searchRad), hi = Math.min(M - 1, midIdx + searchRad);
        let ipk = 0; for (let k = lo; k <= hi; k++) if (prof[k] > ipk) ipk = prof[k];
        if (ipk < 0.06) continue;
        let cSum = 0, cCnt = 0;
        for (let k = lo; k <= hi; k++) if (prof[k] >= 0.85 * ipk) { cSum += k; cCnt++; }
        let cIdx = midIdx;
        if (cCnt > 0) { const cf = cSum / cCnt; cIdx = Math.round(cf); uPeak[i] = uGrid[0] + cf * du; }
        const thr = Math.max(thrRatio * ipk, 0.14);

        let uL = uGrid[cIdx], hitKL = 0, prevV = prof[cIdx], hitValL = false;
        for (let k = cIdx - 1; k >= 0; k--) {
            const val = prof[k];
            if (val < thr) { uL = uGrid[k] + ((thr - val) / Math.max(prevV - val, 1e-6)) * du; hitKL = k; break; }
            if (k < cIdx - 2 && val > prevV + 0.05 && prevV < 0.55 * ipk) { uL = uGrid[k + 1]; hitKL = k + 1; hitValL = true; break; }
            prevV = val;
        }
        if (!hitValL && hitKL >= 2) {
            let mn = 1e9; for (let k = Math.max(0, hitKL - 6); k <= hitKL; k++) if (prof[k] < mn) mn = prof[k];
            if (mn < 0.16) cleanL[i] = 1;
        }
        let uR = uGrid[cIdx], hitKR = M - 1; prevV = prof[cIdx]; let hitValR = false;
        for (let k = cIdx + 1; k < M; k++) {
            const val = prof[k];
            if (val < thr) { uR = uGrid[k] - ((thr - val) / Math.max(prevV - val, 1e-6)) * du; hitKR = k; break; }
            if (k > cIdx + 2 && val > prevV + 0.05 && prevV < 0.55 * ipk) { uR = uGrid[k - 1]; hitKR = k - 1; hitValR = true; break; }
            prevV = val;
        }
        if (!hitValR && hitKR <= M - 3) {
            let mn = 1e9; for (let k = hitKR; k <= Math.min(M - 1, hitKR + 6); k++) if (prof[k] < mn) mn = prof[k];
            if (mn < 0.16) cleanR[i] = 1;
        }
        dLeft[i] = Math.max(0, -uL); dRight[i] = Math.max(0, uR);
    }
    return { dLeft, dRight, uPeak, cleanL, cleanR };
}

function profileStrokeWidths(pts, bridgeMask, normals, fg2, W2, H2, juncInfo, cfg, maxU, juncHash = null, juncMaxR = 0) {
    const n = pts.length;
    let { dLeft: wL, dRight: wR, uPeak, cleanL, cleanR } = measureSignedEdgesFromSpine(pts, normals, fg2, W2, H2, cfg.upscale, 0.46, maxU);
    const masked = Uint8Array.from(bridgeMask);
    if (juncInfo && juncInfo.length > 0) {
        if (juncHash && juncMaxR > 0) {
            for (let i = 0; i < n; i++) {
                if (masked[i]) continue;
                const px = pts[i][0], py = pts[i][1];
                const hits = juncHash.queryRadius(px, py, juncMaxR);
                for (let k = 0; k < hits.length; k++) {
                    const ji = juncInfo[hits[k]], dx = px - ji[0], dy = py - ji[1], r = ji[2];
                    if (dx * dx + dy * dy < r * r) { masked[i] = 1; break; }
                }
            }
        } else {
            for (let i = 0; i < n; i++) {
                if (masked[i]) continue;
                const px = pts[i][0], py = pts[i][1];
                for (let j = 0; j < juncInfo.length; j++) {
                    const dx = px - juncInfo[j][0], dy = py - juncInfo[j][1], r = juncInfo[j][2];
                    if (dx * dx + dy * dy < r * r) { masked[i] = 1; break; }
                }
            }
        }
    }
    const validIdx = [];
    for (let i = 0; i < n; i++) { if (!masked[i]) validIdx.push(i); else uPeak[i] = 0; }
    if (validIdx.length > 0 && validIdx.length < n) {
        let p = 0;
        for (let i = 0; i < n; i++) {
            if (!masked[i]) continue;
            while (p < validIdx.length - 1 && validIdx[p + 1] < i) p++;
            const i0 = validIdx[p], i1 = validIdx[Math.min(validIdx.length - 1, p + 1)];
            if (i <= i0) { wL[i] = wL[i0]; wR[i] = wR[i0]; }
            else if (i >= i1) { wL[i] = wL[i1]; wR[i] = wR[i1]; }
            else { const f = (i - i0) / (i1 - i0); wL[i] = wL[i0] + f * (wL[i1] - wL[i0]); wR[i] = wR[i0] + f * (wR[i1] - wR[i0]); }
        }
    }
    let medK = Math.max(3, Math.round(cfg.shadeWidthMedianPx / cfg.resampleStep));
    if (medK % 2 === 0) medK++;
    if (n >= medK) { wL = medianFilter1D(wL, medK); wR = medianFilter1D(wR, medK); }
    const maxDw = cfg.shadeMaxSlope * cfg.resampleStep;
    wL = lipschitzClamp1D(wL, maxDw); wR = lipschitzClamp1D(wR, maxDw);
    return { wL, wR, uPeak, masked, cleanL, cleanR };
}

function estimateHairlineBaselineWidth(records) {
    const samples = [];
    for (const rec of records) {
        const n = rec.pts.length;
        for (let i = 0; i < n; i++) {
            if (rec.masked[i]) continue;
            const W = rec.wL[i] + rec.wR[i];
            if (W <= 0.5 || W >= 4.5) continue;
            let ang = Math.atan2(rec.T[i][1], rec.T[i][0]) * RAD2DEG;
            ang = ((ang % 180) + 180) % 180;
            if (ang < 35 || ang > 145) samples.push(W);
        }
    }
    return samples.length > 0 ? medianArray(samples) : 1.80;
}

function estimateDominantSlant(records, wHairBase, cfg) {
    const wSeedEst = Math.max(cfg.shadeWidthHigh, wHairBase * cfg.shadeRatio);
    const angles = [], weights = [];
    for (const rec of records) {
        const n = rec.pts.length;
        for (let i = 0; i < n; i++) {
            if (rec.masked[i]) continue;
            const W = rec.wL[i] + rec.wR[i];
            if (W < wSeedEst) continue;
            let ang = Math.atan2(rec.T[i][1], rec.T[i][0]) * RAD2DEG;
            ang = ((ang % 180) + 180) % 180;
            angles.push(ang); weights.push(W - wHairBase);
        }
    }
    if (angles.length === 0) return 135.0;
    const hist = new Float64Array(36);
    for (let i = 0; i < angles.length; i++) hist[clamp(Math.floor(angles[i] / 5.0), 0, 35)] += weights[i];
    const kern = [0.15, 0.2, 0.3, 0.2, 0.15];
    let bestBin = 0, bestVal = -1;
    for (let b = 0; b < 36; b++) {
        let s = 0; for (let k = -2; k <= 2; k++) s += hist[(b + k + 36) % 36] * kern[k + 2];
        if (s > bestVal) { bestVal = s; bestBin = b; }
    }
    const peakDeg = bestBin * 5.0 + 2.5;
    let sSin = 0, sCos = 0, anyN = false;
    for (let i = 0; i < angles.length; i++) {
        let df = Math.abs(angles[i] - peakDeg); df = Math.min(df, 180 - df);
        if (df <= 25.0) { const r2 = 2.0 * angles[i] * DEG2RAD; sSin += weights[i] * Math.sin(r2); sCos += weights[i] * Math.cos(r2); anyN = true; }
    }
    return anyN ? ((((0.5 * Math.atan2(sSin, sCos) * RAD2DEG) % 180) + 180) % 180) : peakDeg;
}

function bsplineBasisRow(u, knots, deg = 3) {
    const m = knots.length - 1;
    let B = new Float64Array(m);
    for (let i = 0; i < m; i++) {
        B[i] = (i === m - deg - 1) ? ((u >= knots[i] && u <= knots[i + 1]) ? 1 : 0) : ((u >= knots[i] && u < knots[i + 1]) ? 1 : 0);
    }
    for (let p = 1; p <= deg; p++) {
        const Bn = new Float64Array(m - p);
        for (let i = 0; i < m - p; i++) {
            const d1 = knots[i + p] - knots[i], d2 = knots[i + p + 1] - knots[i + 1];
            Bn[i] = (d1 > 1e-12 ? ((u - knots[i]) / d1) * B[i] : 0) + (d2 > 1e-12 ? ((knots[i + p + 1] - u) / d2) * B[i + 1] : 0);
        }
        B = Bn;
    }
    return B;
}

function bsplineBasisDerivRow(u, knots, deg, derivOrder) {
    // Exact Cox-de Boor analytical k-th derivative of all B-spline basis functions of degree `deg`
    const nBase = knots.length - 1 - deg;
    if (derivOrder === 0) return bsplineBasisRow(u, knots, deg);
    const pLow = deg - derivOrder;
    if (pLow < 0) return new Float64Array(nBase);
    // Start with basis of degree pLow over the same knot vector
    let B = bsplineBasisRow(u, knots, pLow);
    for (let r = 1; r <= derivOrder; r++) {
        const curDeg = pLow + r;
        const nCur = knots.length - 1 - curDeg;
        const Bn = new Float64Array(nCur);
        for (let i = 0; i < nCur; i++) {
            const d1 = knots[i + curDeg] - knots[i];
            const d2 = knots[i + curDeg + 1] - knots[i + 1];
            const t1 = d1 > 1e-12 ? (curDeg / d1) * B[i] : 0.0;
            const t2 = d2 > 1e-12 ? (curDeg / d2) * B[i + 1] : 0.0;
            Bn[i] = t1 - t2;
        }
        B = Bn;
    }
    return B;
}

function fitUnbiasedTineOffsetSpline(u, y, valid, arcLenPx, cfg, featherStart = true, featherEnd = true) {
    const m = u.length;
    let vCnt = 0; for (let i = 0; i < m; i++) if (valid[i]) vCnt++;
    if (m < 5 || vCnt < 4) return new Float64Array(m);
    const K = clamp(Math.round(arcLenPx / cfg.shadeSplineSegPx), 3, 6);
    const knots = [0, 0, 0, 0];
    for (let k = 1; k < K; k++) knots.push(k / K);
    knots.push(1, 1, 1, 1);
    const nBasis = K + 3, iStart = featherStart ? 2 : 1, iEnd = featherEnd ? (nBasis - 2) : (nBasis - 1);
    const nf = iEnd - iStart;
    if (nf < 1) return new Float64Array(m);

    const B = new Array(m);
    for (let i = 0; i < m; i++) {
        const row = bsplineBasisRow(u[i], knots, 3), sub = new Float64Array(nf);
        for (let c = 0; c < nf; c++) sub[c] = row[iStart + c];
        B[i] = sub;
    }

    // Exact 80-point Gauss-uniform quadrature of analytical 2nd & 3rd B-spline derivatives (matches v25.py exactly!)
    const nQ = 80, duQ = 1.0 / (nQ - 1);
    const P2 = Array.from({ length: nf }, () => new Float64Array(nf));
    const P3 = Array.from({ length: nf }, () => new Float64Array(nf));
    for (let q = 0; q < nQ; q++) {
        const uq = q === nQ - 1 ? 1.0 - 1e-9 : (q === 0 ? 1e-9 : q * duQ);
        const d2Full = bsplineBasisDerivRow(uq, knots, 3, 2);
        const d3Full = bsplineBasisDerivRow(uq, knots, 3, 3);
        for (let r = 0; r < nf; r++) {
            const b2r = d2Full[iStart + r], b3r = d3Full[iStart + r];
            for (let c = r; c < nf; c++) {
                P2[r][c] += b2r * d2Full[iStart + c] * duQ;
                P3[r][c] += b3r * d3Full[iStart + c] * duQ;
            }
        }
    }
    for (let r = 0; r < nf; r++) for (let c = 0; c < r; c++) { P2[r][c] = P2[c][r]; P3[r][c] = P3[c][r]; }

    const tf = Math.max(cfg.shadeTipWeightFrac, 0.02), baseW = new Float64Array(m).fill(1.0);
    for (let i = 0; i < m; i++) {
        if (featherStart && u[i] < tf) baseW[i] *= Math.sin(0.5 * Math.PI * (u[i] / tf)) ** 2;
        if (featherEnd && u[i] > 1.0 - tf) baseW[i] *= Math.sin(0.5 * Math.PI * ((1.0 - u[i]) / tf)) ** 2;
    }
    let trB = 0, trP2 = 0, trP3 = 0;
    for (let i = 0; i < m; i++) if (valid[i]) { const bw = baseW[i], bi = B[i]; for (let c = 0; c < nf; c++) trB += bw * bi[c] * bi[c]; }
    for (let c = 0; c < nf; c++) { trP2 += P2[c][c]; trP3 += P3[c][c]; }
    const gScale = trB / nf, rough = cfg.shadeSplineRoughness;
    const s3 = (rough * gScale) / Math.max(trP3 / nf, 1e-8);
    const s2 = (0.014 * rough * gScale) / Math.max(trP2 / nf, 1e-8);

    const huberW = new Float64Array(m).fill(1.0);
    let cSol = new Float64Array(nf);
    for (let it = 0; it < 7; it++) {
        const A = Array.from({ length: nf }, (_, r) => {
            const row = new Float64Array(nf);
            for (let c = 0; c < nf; c++) row[c] = P3[r][c] * s3 + P2[r][c] * s2 + (r === c ? 1e-6 : 0);
            return row;
        });
        const rhs = new Float64Array(nf);
        for (let i = 0; i < m; i++) {
            if (!valid[i]) continue;
            const wt = baseW[i] * huberW[i], yi = y[i], bi = B[i];
            for (let r = 0; r < nf; r++) { const wbr = wt * bi[r]; rhs[r] += wbr * yi; for (let c = r; c < nf; c++) A[r][c] += wbr * bi[c]; }
        }
        for (let r = 0; r < nf; r++) for (let c = 0; c < r; c++) A[r][c] = A[c][r];
        cSol = solveLinear(A, rhs);
        for (let c = 0; c < nf; c++) if (cSol[c] < 0) cSol[c] = 0;
        for (let i = 0; i < m; i++) {
            if (!valid[i]) continue;
            let pred = 0; for (let c = 0; c < nf; c++) pred += B[i][c] * cSol[c];
            const res = Math.abs(pred - y[i]);
            huberW[i] = res <= 0.45 ? 1.0 : 0.45 / Math.max(res, 1e-6);
        }
    }
    const wEval = new Float64Array(m);
    for (let i = 0; i < m; i++) { let s = 0; for (let c = 0; c < nf; c++) s += B[i][c] * cSol[c]; wEval[i] = Math.max(0, s); }
    wEval[0] = 0; wEval[m - 1] = 0;
    return wEval;
}

function extendOpenShadeTip(spinePts, isEnd, fg2, W2, H2, S, ds = 0.5, maxExtPx = 18.0) {
    if (spinePts.length < 5) return spinePts;
    let pts = spinePts;
    let ori = isEnd ? pts.slice().reverse() : pts.slice();
    if (ori.length >= 28) {
        const scanLim = Math.min(ori.length - 10, Math.round(16.0 / ds));
        const angK = turningAnglesAtScale(ori.slice(0, scanLim + 10), Math.max(3, Math.round(3.0 / ds)));
        let pkI = 0, pkA = -1; for (let k = 0; k < scanLim; k++) if (angK[k] > pkA) { pkA = angK[k]; pkI = k; }
        if (pkA >= 42.0 && pkI >= 4) {
            if (bilinearSample(fg2, W2, H2, ori[pkI][0] * S, ori[pkI][1] * S) >= 0.55) {
                ori = ori.slice(pkI); pts = isEnd ? ori.reverse() : ori;
            }
        }
    }
    const tOut = estimateTerminalDirCurv(pts, isEnd, 8.0).tOut;
    const p0 = isEnd ? pts[pts.length - 1] : pts[0], ext = [];
    for (let k = 1; k <= Math.round(maxExtPx / ds); k++) {
        const px = p0[0] + k * ds * tOut[0], py = p0[1] + k * ds * tOut[1];
        if (px < 0 || py < 0 || px >= (W2 - 1) / S || py >= (H2 - 1) / S) break;
        const val = bilinearSample(fg2, W2, H2, px * S, py * S);
        if (val < 0.34) { if (ext.length > 0) ext.push([px, py]); break; }
        ext.push([px, py]);
    }
    if (ext.length === 0) return pts;
    return isEnd ? pts.concat(ext) : ext.reverse().concat(pts);
}

// ============================================================================
// W6. Stage 5: C0 Corner Detection, Minimal-Node DP, LM G1/soft-G2 Polish,
//     and Exact Bernstein Convexity Projection
// ============================================================================
function evalCubic(b, t) {
    const om = 1 - t, c0 = om * om * om, c1 = 3 * om * om * t, c2 = 3 * om * t * t, c3 = t * t * t;
    return [c0 * b[0][0] + c1 * b[1][0] + c2 * b[2][0] + c3 * b[3][0], c0 * b[0][1] + c1 * b[1][1] + c2 * b[2][1] + c3 * b[3][1]];
}
function evalCubicD1(b, t) {
    const om = 1 - t, c0 = 3 * om * om, c1 = 6 * om * t, c2 = 3 * t * t;
    return [c0 * (b[1][0] - b[0][0]) + c1 * (b[2][0] - b[1][0]) + c2 * (b[3][0] - b[2][0]), c0 * (b[1][1] - b[0][1]) + c1 * (b[2][1] - b[1][1]) + c2 * (b[3][1] - b[2][1])];
}
function evalCubicD2(b, t) {
    const om = 1 - t;
    return [6 * om * (b[2][0] - 2 * b[1][0] + b[0][0]) + 6 * t * (b[3][0] - 2 * b[2][0] + b[1][0]), 6 * om * (b[2][1] - 2 * b[1][1] + b[0][1]) + 6 * t * (b[3][1] - 2 * b[2][1] + b[1][1])];
}
function chordParam(pts) {
    const n = pts.length, u = new Float64Array(n); let tot = 0;
    for (let i = 1; i < n; i++) { tot += hypot(pts[i][0] - pts[i - 1][0], pts[i][1] - pts[i - 1][1]); u[i] = tot; }
    if (tot > 1e-8) { const inv = 1.0 / tot; for (let i = 0; i < n; i++) u[i] *= inv; }
    else for (let i = 0; i < n; i++) u[i] = i / Math.max(n - 1, 1);
    return { u, arcLen: tot };
}
function reparamCubic(pts, u, bez) {
    const n = pts.length, un = new Float64Array(n);
    for (let i = 0; i < n; i++) {
        const q = evalCubic(bez, u[i]), q1 = evalCubicD1(bez, u[i]), q2 = evalCubicD2(bez, u[i]);
        const dx = q[0] - pts[i][0], dy = q[1] - pts[i][1], den = q1[0] * q1[0] + q1[1] * q1[1] + dx * q2[0] + dy * q2[1];
        un[i] = clamp(u[i] - (Math.abs(den) > 1e-8 ? (dx * q1[0] + dy * q1[1]) / den : 0), 0, 1);
    }
    un[0] = 0; un[n - 1] = 1; return un;
}
function splitCubicBezier(b, t) {
    t = clamp(t, 0, 1);
    const L = (a, c) => [a[0] + t * (c[0] - a[0]), a[1] + t * (c[1] - a[1])];
    const q0 = L(b[0], b[1]), q1 = L(b[1], b[2]), q2 = L(b[2], b[3]), r0 = L(q0, q1), r1 = L(q1, q2), m = L(r0, r1);
    return [[b[0].slice(), q0, r0, m], [m.slice(), r1, q2, b[3].slice()]];
}
function sampleBezierChainWithFrame(beziers, step = 0.5) {
    const C = [], T = [], N = [];
    for (let bi = 0; bi < beziers.length; bi++) {
        const b = beziers[bi]; let approxLen = 0, prev = b[0];
        for (let k = 1; k <= 10; k++) { const p = evalCubic(b, k / 10); approxLen += hypot(p[0] - prev[0], p[1] - prev[1]); prev = p; }
        const ns = Math.max(4, Math.round(approxLen / step) + 1);
        for (let k = bi > 0 ? 1 : 0; k < ns; k++) {
            const t = k / (ns - 1), p = evalCubic(b, t), d1 = evalCubicD1(b, t), dn = Math.max(hypot(d1[0], d1[1]), 1e-6);
            C.push(p); T.push([d1[0] / dn, d1[1] / dn]); N.push([-d1[1] / dn, d1[0] / dn]);
        }
    }
    return { C, T, N };
}
function projectMonotonicOntoChain(beziers, targets) {
    const samples = [], meta = [];
    for (let si = 0; si < beziers.length; si++) {
        for (let ti = si > 0 ? 1 : 0; ti <= 36; ti++) {
            const t = ti / 36; samples.push(evalCubic(beziers[si], t)); meta.push([si, t]);
        }
    }
    const results = []; let minI = 0;
    for (const q of targets) {
        let bestI = minI, bestD2 = 1e18;
        for (let k = minI; k < samples.length; k++) { const d2 = (samples[k][0] - q[0]) ** 2 + (samples[k][1] - q[1]) ** 2; if (d2 < bestD2) { bestD2 = d2; bestI = k; } }
        minI = bestI;
        const si = meta[bestI][0]; let t = meta[bestI][1]; const b = beziers[si];
        for (let it = 0; it < 4; it++) {
            const p = evalCubic(b, t), d1 = evalCubicD1(b, t), d2 = evalCubicD2(b, t);
            const dx = p[0] - q[0], dy = p[1] - q[1], den = d1[0] * d1[0] + d1[1] * d1[1] + dx * d2[0] + dy * d2[1];
            if (Math.abs(den) > 1e-8) t = clamp(t - (dx * d1[0] + dy * d1[1]) / den, 0, 1);
        }
        results.push([si, t]);
    }
    return results;
}
function sliceBezierChain(beziers, loc0, loc1) {
    const [s0, t0] = loc0, [s1, t1] = loc1;
    if (s0 > s1 || (s0 === s1 && t0 >= t1 - 1e-5)) return [];
    if (s0 === s1) return [splitCubicBezier(splitCubicBezier(beziers[s0], t0)[1], (t1 - t0) / Math.max(1 - t0, 1e-8))[0]];
    const out = [];
    if (t0 < 1 - 1e-5) out.push(t0 <= 1e-5 ? beziers[s0].map(p => p.slice()) : splitCubicBezier(beziers[s0], t0)[1]);
    for (let s = s0 + 1; s < s1; s++) out.push(beziers[s].map(p => p.slice()));
    if (t1 > 1e-5) out.push(t1 >= 1 - 1e-5 ? beziers[s1].map(p => p.slice()) : splitCubicBezier(beziers[s1], t1)[0]);
    return out;
}

function clampBezierHandles(bez, maxH) {
    const out = bez.map(p => p.slice());
    let dx = out[1][0] - out[0][0], dy = out[1][1] - out[0][1], l = hypot(dx, dy);
    if (l > maxH && l > 1e-8) out[1] = [out[0][0] + dx * (maxH / l), out[0][1] + dy * (maxH / l)];
    dx = out[2][0] - out[3][0]; dy = out[2][1] - out[3][1]; l = hypot(dx, dy);
    if (l > maxH && l > 1e-8) out[2] = [out[3][0] + dx * (maxH / l), out[3][1] + dy * (maxH / l)];
    return out;
}

function enforceChainC0(beziers, closedSeam = false) {
    const K = beziers ? beziers.length : 0;
    if (K === 0) return beziers;
    for (let k = 1; k < K; k++) {
        const prev = beziers[k - 1], cur = beziers[k];
        const dx = cur[0][0] - prev[3][0], dy = cur[0][1] - prev[3][1];
        if (dx * dx + dy * dy > 1e-10) {
            const mx = 0.5 * (prev[3][0] + cur[0][0]), my = 0.5 * (prev[3][1] + cur[0][1]);
            const dpx = mx - prev[3][0], dpy = my - prev[3][1];
            const dcx = mx - cur[0][0], dcy = my - cur[0][1];
            prev[2] = [prev[2][0] + dpx, prev[2][1] + dpy];
            prev[3] = [mx, my];
            cur[1] = [cur[1][0] + dcx, cur[1][1] + dcy];
            cur[0] = [mx, my];
        } else {
            cur[0] = prev[3].slice();
        }
    }
    if (closedSeam && K >= 1) {
        const first = beziers[0], last = beziers[K - 1];
        const dx = first[0][0] - last[3][0], dy = first[0][1] - last[3][1];
        if (dx * dx + dy * dy > 1e-10) {
            const mx = 0.5 * (last[3][0] + first[0][0]), my = 0.5 * (last[3][1] + first[0][1]);
            last[2] = [last[2][0] + mx - last[3][0], last[2][1] + my - last[3][1]];
            last[3] = [mx, my];
            first[1] = [first[1][0] + mx - first[0][0], first[1][1] + my - first[0][1]];
            first[0] = [mx, my];
        } else {
            last[3] = first[0].slice();
        }
    }
    return beziers;
}

function fitSingleCubicFree(pts, nReparam = 3, maxSamples = 36, tStart = null, tEnd = null, guidedSmooth = false) {
    const nOrig = pts.length, p0 = pts[0], p3 = pts[nOrig - 1];
    const arcOrig = polylineLength(pts);
    if (nOrig <= 3 || arcOrig < 1.2) {
        const dx = (p3[0] - p0[0]) / 3, dy = (p3[1] - p0[1]) / 3, dl = hypot(dx, dy);
        const hs = tStart ? [dl * tStart[0], dl * tStart[1]] : [dx, dy];
        const he = tEnd ? [-dl * tEnd[0], -dl * tEnd[1]] : [-dx, -dy];
        const bez = [p0.slice(), [p0[0] + hs[0], p0[1] + hs[1]], [p3[0] + he[0], p3[1] + he[1]], p3.slice()];
        return { bez, maxE: 0, rms: 0, ok: true };
    }
    let sub = pts;
    if (nOrig > maxSamples) {
        sub = new Array(maxSamples);
        for (let k = 0; k < maxSamples; k++) sub[k] = pts[Math.round((k * (nOrig - 1)) / (maxSamples - 1))];
    }
    const cp = chordParam(sub); let u = cp.u;
    const arcLen = cp.arcLen;
    if (arcLen < 1e-6) return { bez: [p0.slice(), p0.slice(), p3.slice(), p3.slice()], maxE: 0, rms: 0, ok: true };
    const minH = Math.max(0.05 * arcLen, 0.25), maxH = 0.70 * arcLen + 1.0, m = sub.length;

    function solve(uc) {
        if (!tStart && !tEnd) {
            let c11 = 0, c12 = 0, c22 = 0, r1x = 0, r1y = 0, r2x = 0, r2y = 0;
            for (let i = 0; i < m; i++) {
                const t = uc[i], om = 1 - t, b0 = om * om * om, b1 = 3 * om * om * t, b2 = 3 * om * t * t, b3 = t * t * t;
                const rx = sub[i][0] - b0 * p0[0] - b3 * p3[0], ry = sub[i][1] - b0 * p0[1] - b3 * p3[1];
                c11 += b1 * b1; c12 += b1 * b2; c22 += b2 * b2; r1x += b1 * rx; r1y += b1 * ry; r2x += b2 * rx; r2y += b2 * ry;
            }
            const det = c11 * c22 - c12 * c12;
            if (det < 1e-8) return [p0.slice(), [p0[0] + (p3[0] - p0[0]) / 3, p0[1] + (p3[1] - p0[1]) / 3], [p3[0] - (p3[0] - p0[0]) / 3, p3[1] - (p3[1] - p0[1]) / 3], p3.slice()];
            return clampBezierHandles([p0.slice(), [(c22 * r1x - c12 * r2x) / det, (c22 * r1y - c12 * r2y) / det], [(c11 * r2x - c12 * r1x) / det, (c11 * r2y - c12 * r1y) / det], p3.slice()], maxH * 1.15);
        }
        if (tStart && tEnd) {
            let c11 = 0, c12 = 0, c22 = 0, r1 = 0, r2 = 0;
            for (let i = 0; i < m; i++) {
                const t = uc[i], om = 1 - t, b0 = om * om * om, b1 = 3 * om * om * t, b2 = 3 * om * t * t, b3 = t * t * t;
                const a1x = b1 * tStart[0], a1y = b1 * tStart[1], a2x = -b2 * tEnd[0], a2y = -b2 * tEnd[1];
                const rx = sub[i][0] - (b0 + b1) * p0[0] - (b2 + b3) * p3[0], ry = sub[i][1] - (b0 + b1) * p0[1] - (b2 + b3) * p3[1];
                c11 += a1x * a1x + a1y * a1y; c12 += a1x * a2x + a1y * a2y; c22 += a2x * a2x + a2y * a2y; r1 += a1x * rx + a1y * ry; r2 += a2x * rx + a2y * ry;
            }
            const det = c11 * c22 - c12 * c12;
            const a1 = clamp(Math.abs(det) > 1e-8 ? (c22 * r1 - c12 * r2) / det : arcLen / 3, minH, maxH);
            const a2 = clamp(Math.abs(det) > 1e-8 ? (c11 * r2 - c12 * r1) / det : arcLen / 3, minH, maxH);
            return [p0.slice(), [p0[0] + a1 * tStart[0], p0[1] + a1 * tStart[1]], [p3[0] - a2 * tEnd[0], p3[1] - a2 * tEnd[1]], p3.slice()];
        }
        if (tStart) {
            let s11 = 0, s12 = 0, s22 = 0, b1rx = 0, b1ry = 0, b2rx = 0, b2ry = 0;
            for (let i = 0; i < m; i++) {
                const t = uc[i], om = 1 - t, b0 = om * om * om, b1 = 3 * om * om * t, b2 = 3 * om * t * t, b3 = t * t * t;
                const rx = sub[i][0] - (b0 + b1) * p0[0] - b3 * p3[0], ry = sub[i][1] - (b0 + b1) * p0[1] - b3 * p3[1];
                s11 += b1 * b1; s12 += b1 * b2; s22 += b2 * b2; b1rx += b1 * rx; b1ry += b1 * ry; b2rx += b2 * rx; b2ry += b2 * ry;
            }
            const tx = tStart[0], ty = tStart[1];
            const sol = solveLinear([[s11 * (tx * tx + ty * ty) + 1e-6, s12 * tx, s12 * ty], [s12 * tx, s22 + 1e-6, 0], [s12 * ty, 0, s22 + 1e-6]], [b1rx * tx + b1ry * ty, b2rx, b2ry]);
            const a1 = clamp(sol[0], minH, maxH);
            return clampBezierHandles([p0.slice(), [p0[0] + a1 * tx, p0[1] + a1 * ty], [sol[1], sol[2]], p3.slice()], maxH * 1.15);
        }
        let s11 = 0, s12 = 0, s22 = 0, b1rx = 0, b1ry = 0, b2rx = 0, b2ry = 0;
        for (let i = 0; i < m; i++) {
            const t = uc[i], om = 1 - t, b0 = om * om * om, b1 = 3 * om * om * t, b2 = 3 * om * t * t, b3 = t * t * t;
            const rx = sub[i][0] - b0 * p0[0] - (b2 + b3) * p3[0], ry = sub[i][1] - b0 * p0[1] - (b2 + b3) * p3[1];
            s11 += b1 * b1; s12 += b1 * b2; s22 += b2 * b2; b1rx += b1 * rx; b1ry += b1 * ry; b2rx += b2 * rx; b2ry += b2 * ry;
        }
        const tx = -tEnd[0], ty = -tEnd[1];
        const sol = solveLinear([[s11 + 1e-6, 0, s12 * tx], [0, s11 + 1e-6, s12 * ty], [s12 * tx, s12 * ty, s22 * (tx * tx + ty * ty) + 1e-6]], [b1rx, b1ry, b2rx * tx + b2ry * ty]);
        const a2 = clamp(sol[2], minH, maxH);
        return clampBezierHandles([p0.slice(), [sol[0], sol[1]], [p3[0] - a2 * tEnd[0], p3[1] - a2 * tEnd[1]], p3.slice()], maxH * 1.15);
    }

    function evalErrs(bz, uc) {
        let maxE = 0, sum2 = 0;
        for (let i = 0; i < m; i++) { const q = evalCubic(bz, uc[i]), e = hypot(q[0] - sub[i][0], q[1] - sub[i][1]); if (e > maxE) maxE = e; sum2 += e * e; }
        return { maxE, rms: Math.sqrt(sum2 / m) };
    }
    let bez = solve(u), st = evalErrs(bez, u);
    for (let it = 0; it < nReparam; it++) {
        const un = reparamCubic(sub, u, bez), bn = solve(un), sn = evalErrs(bn, un);
        if (sn.maxE < st.maxE - 1e-4) { u = un; bez = bn; st = sn; } else break;
    }
    const h1x = bez[1][0] - bez[0][0], h1y = bez[1][1] - bez[0][1], h2x = bez[2][0] - bez[3][0], h2y = bez[2][1] - bez[3][1];
    const l1 = hypot(h1x, h1y), l2 = hypot(h2x, h2y);
    let ok = (l1 <= 0.72 * arcLen + 1.0) && (l2 <= 0.72 * arcLen + 1.0);
    if (ok && nOrig >= 5) {
        const kt = Math.min(nOrig - 1, 4);
        const minTanDot = guidedSmooth ? 0.36 : 0.60;
        if (!tStart && l1 > 1e-4) { const dx = pts[kt][0] - pts[0][0], dy = pts[kt][1] - pts[0][1], ns = hypot(dx, dy); if (ns > 1e-6 && (h1x * dx + h1y * dy) / (l1 * ns) < minTanDot) ok = false; }
        if (!tEnd && l2 > 1e-4) { const dx = pts[nOrig - 1 - kt][0] - pts[nOrig - 1][0], dy = pts[nOrig - 1 - kt][1] - pts[nOrig - 1][1], ne = hypot(dx, dy); if (ne > 1e-6 && (h2x * dx + h2y * dy) / (l2 * ne) < minTanDot) ok = false; }
    }
    return { bez, maxE: st.maxE, rms: st.rms, ok };
}

function cumulativeTurningDeg(pts) {
    if (pts.length < 5) return 0;
    const step = Math.max(1, Math.floor(pts.length / 24)), sub = [];
    for (let i = 0; i < pts.length; i += step) sub.push(pts[i]);
    if (sub.length < 3) return 0;
    let tot = 0;
    for (let i = 1; i < sub.length - 1; i++) {
        const ax = sub[i][0] - sub[i - 1][0], ay = sub[i][1] - sub[i - 1][1];
        const bx = sub[i + 1][0] - sub[i][0], by = sub[i + 1][1] - sub[i][1];
        const na = hypot(ax, ay), nb = hypot(bx, by);
        if (na > 1e-8 && nb > 1e-8) tot += Math.acos(clamp((ax * bx + ay * by) / (na * nb), -1, 1)) * RAD2DEG;
    }
    return tot;
}

function detectC0Corners(pts, cfg, forcedCorners = null, suppressWindows = null, strictGuidedCornersOnly = false) {
    const n = pts.length, ds = cfg.resampleStep;
    const k0 = Math.max(2, Math.round(2.0 / ds)), k1 = Math.max(4, Math.round(4.5 / ds)), winFit = Math.max(8, Math.round(7.0 / ds));
    const nmsR = Math.max(3, Math.round(4.5 / ds)), flankR = Math.max(nmsR + 2, Math.round(9.0 / ds));
    const corners = [];
    if (forcedCorners && forcedCorners.length > 0) {
        const kChk1 = Math.max(2, Math.round(2.5 / ds)), kChk2 = Math.max(4, Math.round(5.0 / ds));
        const measureTurn = (idx, k) => {
            const i0 = Math.max(0, idx - k), i1 = Math.min(n - 1, idx + k);
            const bx = pts[idx][0] - pts[i0][0], by = pts[idx][1] - pts[i0][1];
            const fx = pts[i1][0] - pts[idx][0], fy = pts[i1][1] - pts[idx][1];
            const nb = hypot(bx, by), nf = hypot(fx, fy);
            if (nb < 1e-5 || nf < 1e-5) return 0;
            return Math.acos(clamp((bx * fx + by * fy) / (nb * nf), -1, 1)) * RAD2DEG;
        };
        for (const fc of forcedCorners) {
            if (typeof fc === 'number') {
                if (fc >= 3 && fc <= n - 4) corners.push(fc);
            } else if (fc && fc.length >= 2) {
                let bestI = -1, bestD2 = 25.0; // <= 5.0 px match tolerance
                for (let i = 3; i <= n - 4; i++) {
                    const dx = pts[i][0] - fc[0], dy = pts[i][1] - fc[1], d2 = dx * dx + dy * dy;
                    if (d2 < bestD2) { bestD2 = d2; bestI = i; }
                }
                if (bestI >= 3 && !corners.some(c => Math.abs(c - bestI) <= 3)) {
                    const turnDeg = Math.max(measureTurn(bestI, kChk1), measureTurn(bestI, kChk2));
                    if (turnDeg >= 14.0) corners.push(bestI);
                }
            }
        }
    }
    const isSuppressed = (idx) => {
        if (!suppressWindows || suppressWindows.length === 0) return false;
        const px = pts[idx][0], py = pts[idx][1];
        for (let k = 0; k < suppressWindows.length; k++) {
            const w = suppressWindows[k];
            if (w.length === 2) { if (idx >= w[0] && idx <= w[1]) return true; }
            else if (w.length >= 3) { if (hypot(px - w[0], py - w[1]) <= w[2]) return true; }
        }
        return false;
    };
    if (!strictGuidedCornersOnly && n >= 2 * winFit + 3) {
        const a0 = turningAnglesAtScale(pts, k0), a1 = turningAnglesAtScale(pts, k1);
        for (let i = winFit; i < n - winFit; i++) {
            if (isSuppressed(i)) continue;
            if (a0[i] < cfg.cornerBendAngle2px || a1[i] < cfg.cornerBendAngle45px) continue;
            let maxA = -1; for (let j = Math.max(k0, i - nmsR); j <= Math.min(n - k0 - 1, i + nmsR); j++) if (a0[j] > maxA) maxA = a0[j];
            if (a0[i] < maxA - 1e-9) continue;
            if (corners.some(c => Math.abs(c - i) <= nmsR)) continue;
            if (a0[i] >= cfg.cornerCuspAngle2px && a1[i] >= 70.0) { corners.push(i); continue; }
            const fVals = [];
            for (let j = Math.max(k0, i - flankR); j < Math.max(k0, i - nmsR); j++) fVals.push(a0[j]);
            for (let j = Math.min(n - k0, i + nmsR + 1); j < Math.min(n - k0, i + flankR + 1); j++) fVals.push(a0[j]);
            if (a0[i] / (medianArray(fVals) + 2.0) < 2.2) continue;
            const fit = fitSingleCubicFree(pts.slice(i - winFit, i + winFit + 1), 4, 40);
            if (!fit.ok || fit.maxE >= cfg.cornerSmoothFitErr) corners.push(i);
        }
    }
    corners.sort((a, b) => a - b);
    return corners;
}

function smoothSegmentCurvatureAdaptive(pts, cfg, guidedSmooth = false) {
    const n = pts.length, ds = cfg.resampleStep;
    const baseWinPx = guidedSmooth ? Math.max(cfg.savgolWindowPx, 8.5) : cfg.savgolWindowPx;
    let wWide = Math.round(baseWinPx / ds); if (wWide % 2 === 0) wWide++;
    wWide = Math.min(wWide, n % 2 === 1 ? n : n - 1);
    if (wWide < 5 || n < 6) return pts.map(p => p.slice());
    const xs = new Float64Array(n), ys = new Float64Array(n);
    for (let i = 0; i < n; i++) { xs[i] = pts[i][0]; ys[i] = pts[i][1]; }
    const xW = savgolFilter1D(xs, wWide, 3), yW = savgolFilter1D(ys, wWide, 3);
    if (guidedSmooth) {
        // Guided smooth hairlines use cubic Savitzky-Golay without retreating to tight 2.5px windows on local bumps
        const out = new Array(n);
        for (let i = 0; i < n; i++) out[i] = [xW[i], yW[i]];
        out[0] = pts[0].slice(); out[n - 1] = pts[n - 1].slice();
        return out;
    }
    let wTight = Math.round(cfg.savgolTightWindowPx / ds); if (wTight % 2 === 0) wTight++;
    wTight = Math.min(Math.max(wTight, 5), n % 2 === 1 ? n : n - 1);
    const xT = (wTight >= 5 && wTight < wWide) ? savgolFilter1D(xs, wTight, 2) : xs;
    const yT = (wTight >= 5 && wTight < wWide) ? savgolFilter1D(ys, wTight, 2) : ys;
    const angS = gaussian1D(turningAnglesAtScale(pts, Math.max(2, Math.round(2.5 / ds))), 2.0 / ds);
    const out = new Array(n);
    for (let i = 0; i < n; i++) { const al = clamp((angS[i] - 18.0) / 22.0, 0, 1); out[i] = [(1 - al) * xW[i] + al * xT[i], (1 - al) * yW[i] + al * yT[i]]; }
    out[0] = pts[0].slice(); out[n - 1] = pts[n - 1].slice();
    return out;
}

function computeGlobalConvexitySigns(pts, knots, ds = 0.5, guidedSmooth = false) {
    const n = pts.length, K = knots.length - 1;
    if (K <= 0 || n < 8) return new Int8Array(Math.max(K, 0));
    const xs0 = new Float64Array(n), ys0 = new Float64Array(n);
    for (let i = 0; i < n; i++) { xs0[i] = pts[i][0]; ys0[i] = pts[i][1]; }
    const sig = Math.max(2.0, (guidedSmooth ? 6.0 : 4.5) / ds), xs = gaussian1D(xs0, sig), ys = gaussian1D(ys0, sig);
    const dx = new Float64Array(n), dy = new Float64Array(n), ddx = new Float64Array(n), ddy = new Float64Array(n);
    for (let i = 0; i < n; i++) { const a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1), d = Math.max(b - a, 1); dx[i] = (xs[b] - xs[a]) / d; dy[i] = (ys[b] - ys[a]) / d; }
    for (let i = 0; i < n; i++) { const a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1), d = Math.max(b - a, 1); ddx[i] = (dx[b] - dx[a]) / d; ddy[i] = (dy[b] - dy[a]) / d; }
    const rawSgn = new Int8Array(n), dth = new Float64Array(n), sp = new Float64Array(n);
    let totArc = 0;
    for (let i = 0; i < n; i++) {
        const s = Math.max(hypot(dx[i], dy[i]), 1e-6); sp[i] = s; totArc += s;
        const kap = (dx[i] * ddy[i] - dy[i] * ddx[i]) / (s * s * s);
        dth[i] = kap * s; rawSgn[i] = kap >= 0 ? 1 : -1;
    }
    let lobes = [];
    for (let i = 0; i < n; ) {
        let j = i + 1, tS = 0, aS = 0; while (j < n && rawSgn[j] === rawSgn[i]) j++;
        for (let k = i; k < j; k++) { tS += dth[k]; aS += sp[k]; }
        lobes.push([i, j, rawSgn[i], Math.abs(tS * RAD2DEG), aS]); i = j;
    }
    const isGen = (idx, lb) => {
        if (totArc > 120 && (idx === 0 || idx === lobes.length - 1) && lb[4] < 24 && lb[3] < 32) return false;
        if (guidedSmooth) return lb[3] >= 28.0 || (lb[3] >= 18.0 && lb[4] >= 32.0);
        return lb[3] >= 18.0 || (lb[3] >= 11.0 && lb[4] >= 18.0);
    };
    while (lobes.length > 1) {
        let wi = -1, wt = 1e9;
        for (let idx = 0; idx < lobes.length; idx++) if (!isGen(idx, lobes[idx]) && lobes[idx][3] < wt) { wt = lobes[idx][3]; wi = idx; }
        if (wi < 0) break;
        if (wi > 0 && wi < lobes.length - 1) {
            const L = lobes[wi - 1], R = lobes[wi + 1];
            lobes.splice(wi - 1, 3, [L[0], R[1], L[2], L[3] + R[3] - lobes[wi][3], L[4] + lobes[wi][4] + R[4]]);
        } else if (wi === 0) {
            const nx = lobes[1]; lobes[1] = [0, nx[1], nx[2], Math.max(0, nx[3] - lobes[0][3]), lobes[0][4] + nx[4]]; lobes.shift();
        } else {
            const pr = lobes[lobes.length - 2]; lobes[lobes.length - 2] = [pr[0], lobes[lobes.length - 1][1], pr[2], Math.max(0, pr[3] - lobes[lobes.length - 1][3]), pr[4] + lobes[lobes.length - 1][4]]; lobes.pop();
        }
    }
    const sSgn = new Int8Array(n);
    if (lobes.length === 1 && lobes[0][3] >= 4.0) sSgn.fill(lobes[0][2]);
    else if (lobes.length > 1) for (const [a, b, sg] of lobes) sSgn.fill(sg, a, b);
    const segS = new Int8Array(K);
    for (let k = 0; k < K; k++) {
        const a = knots[k], b = knots[k + 1], len = b - a + 1; let np = 0, nn = 0;
        for (let i = a; i <= b; i++) { if (sSgn[i] > 0) np++; else if (sSgn[i] < 0) nn++; }
        if (np > 0 && nn === 0) segS[k] = 1; else if (nn > 0 && np === 0) segS[k] = -1;
        else if (np >= 0.85 * len) segS[k] = 1; else if (nn >= 0.85 * len) segS[k] = -1;
    }
    return segS;
}

function projectCubicConvexG1(bez, sgn, freeStart = false, freeEnd = false) {
    if (sgn === 0) return bez;
    const [p0, p1, p2, p3] = bez;
    const d0 = [p1[0] - p0[0], p1[1] - p0[1]], d1 = [p2[0] - p1[0], p2[1] - p1[1]], d2 = [p3[0] - p2[0], p3[1] - p2[1]];
    if (sgn * (d0[0] * d1[1] - d0[1] * d1[0]) >= 0 && sgn * (d0[0] * d2[1] - d0[1] * d2[0]) >= 0 && sgn * (d1[0] * d2[1] - d1[1] * d2[0]) >= 0) return bez;
    const a0 = hypot(d0[0], d0[1]), a1 = hypot(d2[0], d2[1]); if (a0 < 1e-6 || a1 < 1e-6) return bez;
    let t0 = [d0[0] / a0, d0[1] / a0], t3 = [d2[0] / a1, d2[1] / a1];
    const ch = [p3[0] - p0[0], p3[1] - p0[1]], chLen = hypot(ch[0], ch[1]);
    if (chLen > 1e-4) {
        const ux = ch[0] / chLen, uy = ch[1] / chLen, nx = -uy, ny = ux;
        if (freeStart && sgn * (t0[0] * ch[1] - t0[1] * ch[0]) < 0) {
            const tx = ux - 0.04 * sgn * nx, ty = uy - 0.04 * sgn * ny, tn = Math.max(hypot(tx, ty), 1e-6); t0 = [tx / tn, ty / tn];
        }
        if (freeEnd && sgn * (ch[0] * t3[1] - ch[1] * t3[0]) < 0) {
            const tx = ux + 0.04 * sgn * nx, ty = uy + 0.04 * sgn * ny, tn = Math.max(hypot(tx, ty), 1e-6); t3 = [tx / tn, ty / tn];
        }
    }
    const det = t0[0] * t3[1] - t0[1] * t3[0];
    if (sgn * det > 1e-4) {
        const uMax = (ch[0] * t3[1] - ch[1] * t3[0]) / det, vMax = (t0[0] * ch[1] - t0[1] * ch[0]) / det;
        if (uMax > 0.2 && vMax > 0.2) {
            const na0 = Math.min(a0, 0.96 * uMax), na1 = Math.min(a1, 0.96 * vMax);
            return [p0.slice(), [p0[0] + na0 * t0[0], p0[1] + na0 * t0[1]], [p3[0] - na1 * t3[0], p3[1] - na1 * t3[1]], p3.slice()];
        }
    }
    return bez;
}

// Pure-JS Damped Levenberg-Marquardt Least-Squares Optimizer (replaces scipy.optimize.least_squares)
function runLevenbergMarquardt(resFn, x0, maxIter = 14) {
    const p = x0.length;
    let x = Float64Array.from(x0), r = resFn(x), m = r.length;
    let cost = 0; for (let i = 0; i < m; i++) cost += r[i] * r[i];
    let lam = 1e-2;
    const J = new Array(p), diagScale = new Float64Array(p);
    for (let j = 0; j < p; j++) J[j] = new Float64Array(m);

    for (let iter = 0; iter < maxIter; iter++) {
        for (let j = 0; j < p; j++) {
            const orig = x[j], eps = Math.max(1e-6, 1e-4 * Math.abs(orig));
            x[j] = orig + eps;
            const rp = resFn(x);
            x[j] = orig;
            const invE = 1.0 / eps, col = J[j];
            let norm2 = 0;
            for (let i = 0; i < m; i++) { const v = (rp[i] - r[i]) * invE; col[i] = v; norm2 += v * v; }
            diagScale[j] = Math.max(diagScale[j], norm2);
        }
        const JTJ = Array.from({ length: p }, () => new Float64Array(p));
        const g = new Float64Array(p);
        for (let j = 0; j < p; j++) {
            const cj = J[j];
            let gr = 0; for (let i = 0; i < m; i++) gr += cj[i] * r[i];
            g[j] = -gr;
            for (let k = j; k < p; k++) {
                const ck = J[k]; let s = 0; for (let i = 0; i < m; i++) s += cj[i] * ck[i];
                JTJ[j][k] = s; JTJ[k][j] = s;
            }
        }
        let accepted = false;
        for (let tr = 0; tr < 5; tr++) {
            const A = JTJ.map((row, j) => {
                const c = Float64Array.from(row);
                c[j] += lam * Math.max(diagScale[j], 1e-4) + 1e-7;
                return c;
            });
            const dx = solveLinear(A, g);
            const xn = new Float64Array(p); let stepN = 0;
            for (let j = 0; j < p; j++) { xn[j] = x[j] + dx[j]; stepN += dx[j] * dx[j]; }
            const rn = resFn(xn);
            let cn = 0; for (let i = 0; i < m; i++) cn += rn[i] * rn[i];
            if (cn < cost - 1e-8) {
                const relImp = (cost - cn) / Math.max(cost, 1e-8);
                x = xn; r = rn; cost = cn; lam = Math.max(lam * 0.30, 1e-6); accepted = true;
                if (relImp < 1e-5 || stepN < 1e-9) return x;
                break;
            }
            lam = Math.min(lam * 4.0, 1e5);
        }
        if (!accepted) break;
    }
    return x;
}

function polishChainG1(pts, knots, beziers, closedSeam = false, clampTStart = null, clampTEnd = null, guidedSmooth = false) {
    const K = beziers.length;
    if (K < 2) return beziers;
    const segTargets = [], segUs = [], segArcLens = [];
    for (let k = 0; k < K; k++) {
        const sub = pts.slice(knots[k], knots[k + 1] + 1);
        segArcLens.push(Math.max(polylineLength(sub), 1.0));
        let ss = sub;
        if (sub.length > 18) { ss = new Array(18); for (let i = 0; i < 18; i++) ss[i] = sub[Math.round((i * (sub.length - 1)) / 17)]; }
        segTargets.push(ss); segUs.push(chordParam(ss).u);
    }
    const QBase = [], thetas = [], aOut = [], aIn = [];
    const v0x = beziers[0][1][0] - beziers[0][0][0], v0y = beziers[0][1][1] - beziers[0][0][1];
    aOut.push(Math.max(hypot(v0x, v0y), 0.4));
    const thSFix = clampTStart ? Math.atan2(clampTStart[1], clampTStart[0]) : null;
    thetas.push(thSFix !== null ? thSFix : Math.atan2(v0y, v0x));
    for (let k = 1; k < K; k++) {
        QBase.push(beziers[k - 1][3].slice());
        const vix = beziers[k - 1][3][0] - beziers[k - 1][2][0], viy = beziers[k - 1][3][1] - beziers[k - 1][2][1];
        const vox = beziers[k][1][0] - beziers[k][0][0], voy = beziers[k][1][1] - beziers[k][0][1];
        const lin = Math.max(hypot(vix, viy), 0.4), lout = Math.max(hypot(vox, voy), 0.4);
        aIn.push(lin); aOut.push(lout);
        let ax = vix / lin + vox / lout, ay = viy / lin + voy / lout;
        if (hypot(ax, ay) < 1e-6) { ax = vox / lout; ay = voy / lout; }
        thetas.push(Math.atan2(ay, ax));
    }
    const vKx = beziers[K - 1][3][0] - beziers[K - 1][2][0], vKy = beziers[K - 1][3][1] - beziers[K - 1][2][1];
    aIn.push(Math.max(hypot(vKx, vKy), 0.4));
    const thEFix = clampTEnd ? Math.atan2(clampTEnd[1], clampTEnd[0]) : null;
    thetas.push(thEFix !== null ? thEFix : Math.atan2(vKy, vKx));
    const useClosed = closedSeam && thSFix === null && thEFix === null;
    if (useClosed) {
        const ax = Math.cos(thetas[0]) + Math.cos(thetas[K]), ay = Math.sin(thetas[0]) + Math.sin(thetas[K]);
        if (hypot(ax, ay) > 1e-6) { const ts = Math.atan2(ay, ax); thetas[0] = ts; thetas[K] = ts; }
    }

    const pStart = beziers[0][0].slice(), pEnd = beziers[K - 1][3].slice();
    const freeThIdx = [];
    if (useClosed) { for (let k = 0; k < K; k++) freeThIdx.push(k); }
    else { if (thSFix === null) freeThIdx.push(0); for (let k = 1; k < K; k++) freeThIdx.push(k); if (thEFix === null) freeThIdx.push(K); }
    const nQ = 2 * (K - 1), nTh = freeThIdx.length;
    let xCur = new Float64Array(nQ + nTh + 2 * K);
    for (let i = 0; i < nTh; i++) xCur[nQ + i] = thetas[freeThIdx[i]];
    for (let k = 0; k < K; k++) { xCur[nQ + nTh + k] = Math.log(Math.max(aOut[k], 0.2)); xCur[nQ + nTh + K + k] = Math.log(Math.max(aIn[k], 0.2)); }

    function unpack(x) {
        const thF = new Float64Array(K + 1);
        if (useClosed) { for (let k = 0; k < K; k++) thF[k] = x[nQ + k]; thF[K] = thF[0]; }
        else { if (thSFix !== null) thF[0] = thSFix; if (thEFix !== null) thF[K] = thEFix; for (let i = 0; i < nTh; i++) thF[freeThIdx[i]] = x[nQ + i]; }
        const ao = new Float64Array(K), ai = new Float64Array(K), out = new Array(K);
        for (let k = 0; k < K; k++) { ao[k] = Math.exp(clamp(x[nQ + nTh + k], -3.0, 5.5)); ai[k] = Math.exp(clamp(x[nQ + nTh + K + k], -3.0, 5.5)); }
        for (let k = 0; k < K; k++) {
            const q0 = k === 0 ? pStart : [QBase[k - 1][0] + x[2 * (k - 1)], QBase[k - 1][1] + x[2 * (k - 1) + 1]];
            const q3 = k === K - 1 ? pEnd : [QBase[k][0] + x[2 * k], QBase[k][1] + x[2 * k + 1]];
            const c0 = Math.cos(thF[k]), s0 = Math.sin(thF[k]), c3 = Math.cos(thF[k + 1]), s3 = Math.sin(thF[k + 1]);
            out[k] = [q0, [q0[0] + ao[k] * c0, q0[1] + ao[k] * s0], [q3[0] - ai[k] * c3, q3[1] - ai[k] * s3], q3];
        }
        return { out, ao, ai };
    }

    const segCvx = computeGlobalConvexitySigns(pts, knots, 0.5, guidedSmooth);
    const Qt = [], Qn = [], slideCaps = [];
    for (let k = 1; k < K; k++) {
        const tx = Math.cos(thetas[k]), ty = Math.sin(thetas[k]);
        Qt.push([tx, ty]); Qn.push([-ty, tx]);
        slideCaps.push(0.28 * Math.min(segArcLens[k - 1], segArcLens[k]) + 2.0);
    }

    if (K <= 24) {
        const maxLmIter = guidedSmooth ? (K <= 12 ? 22 : 14) : (K <= 10 ? 14 : 9);
        const nOuter = guidedSmooth ? 3 : 2;
        const dnW = guidedSmooth ? 1.55 : 2.2;
        const dkSegW = guidedSmooth ? 1.35 : 0.32;
        const g2JointW = guidedSmooth ? 5.50 : 1.65;
        const lrLinW = guidedSmooth ? 0.55 : 0.32;
        const lrCapW = guidedSmooth ? 2.40 : 1.65;
        const lrCapMax = guidedSmooth ? Math.log(1.85) : Math.log(2.0);
        for (let outer = 0; outer < nOuter; outer++) {
            const curB = unpack(xCur).out;
            for (let k = 0; k < K; k++) segUs[k] = reparamCubic(segTargets[k], segUs[k], curB[k]);
            xCur = runLevenbergMarquardt((x) => {
                const { out: bzs, ao, ai } = unpack(x);
                const res = [];
                for (let k = 0; k < K; k++) {
                    const tg = segTargets[k], uc = segUs[k], bz = bzs[k];
                    for (let i = 0; i < tg.length; i++) { const q = evalCubic(bz, uc[i]); res.push(q[0] - tg[i][0], q[1] - tg[i][1]); }
                }
                for (let k = 0; k < K - 1; k++) {
                    const dqx = x[2 * k], dqy = x[2 * k + 1];
                    const dn = dqx * Qn[k][0] + dqy * Qn[k][1], dt = dqx * Qt[k][0] + dqy * Qt[k][1];
                    res.push(dn * dnW, dt * 0.14, Math.max(0, Math.abs(dt) - slideCaps[k]) * 2.5);
                }
                const kappas = new Array(K);
                for (let k = 0; k < K; k++) {
                    const b = bzs[k], d0x = b[1][0] - b[0][0], d0y = b[1][1] - b[0][1], d1x = b[2][0] - b[1][0], d1y = b[2][1] - b[1][1], d2x = b[3][0] - b[2][0], d2y = b[3][1] - b[2][1];
                    const n0 = Math.max(hypot(d0x, d0y), 0.5), n2 = Math.max(hypot(d2x, d2y), 0.5);
                    const k0 = (2 / 3) * (d0x * d1y - d0y * d1x) / (n0 * n0 * n0), k1 = (2 / 3) * (d1x * d2y - d1y * d2x) / (n2 * n2 * n2);
                    kappas[k] = [k0, k1];
                    const Lk = segArcLens[k], cap = 0.65 * Lk;
                    res.push(Math.max(0, ao[k] - cap) * 2.0, Math.max(0, ai[k] - cap) * 2.0);
                    res.push(Math.max(0, Math.abs(Math.log(Math.max(ao[k], 0.2) / Math.max(ai[k], 0.2))) - Math.log(3.0)) * (guidedSmooth ? 1.25 : 0.85));
                    res.push(dkSegW * (k1 - k0) * Math.min(Lk, 100.0));
                    const sg = segCvx[k], L2 = Math.max(Lk * Lk, 9.0), chx = b[3][0] - b[0][0], chy = b[3][1] - b[0][1];
                    res.push(
                        85.0 * Math.max(0, -sg * (d0x * d1y - d0y * d1x)) / L2,
                        60.0 * Math.max(0, -sg * (d0x * d2y - d0y * d2x)) / L2,
                        85.0 * Math.max(0, -sg * (d1x * d2y - d1y * d2x)) / L2,
                        70.0 * Math.max(0, -sg * (d0x * chy - d0y * chx)) / L2,
                        70.0 * Math.max(0, -sg * (chx * d2y - chy * d2x)) / L2
                    );
                }
                for (let k = 1; k < K; k++) {
                    const lr = Math.log(Math.max(ao[k], 0.2) / Math.max(ai[k - 1], 0.2));
                    const kin = kappas[k - 1][1], kout = kappas[k][0];
                    res.push(lr * lrLinW, Math.max(0, Math.abs(lr) - lrCapMax) * lrCapW, g2JointW * (kout - kin) / (Math.abs(kin) + Math.abs(kout) + 0.025));
                }
                return Float64Array.from(res);
            }, xCur, maxLmIter);
        }
        const fin = unpack(xCur).out;
        return enforceChainC0(fin.map((bz, k) => projectCubicConvexG1(bz, segCvx[k], k === 0 && !useClosed && thSFix === null, k === K - 1 && !useClosed && thEFix === null)), useClosed);
    }
    // For ultra-long chains (K > 24), apply overlapping sliding-window LM blocks so G1/G2 polishing is NEVER skipped!
    let curChain = unpack(xCur).out;
    const winW = 12, strideW = 8;
    for (let s0 = 0; s0 < K; s0 += strideW) {
        const s1 = Math.min(K, s0 + winW);
        if (s1 - s0 < 2) break;
        const subKnots = knots.slice(s0, s1 + 1);
        const subPts = pts.slice(subKnots[0], subKnots[subKnots.length - 1] + 1);
        const relKnots = subKnots.map(idx => idx - subKnots[0]);
        const subB = curChain.slice(s0, s1);
        const tsWin = s0 === 0 ? clampTStart : (() => {
            const v = [curChain[s0 - 1][3][0] - curChain[s0 - 1][2][0], curChain[s0 - 1][3][1] - curChain[s0 - 1][2][1]];
            const vn = hypot(v[0], v[1]); return vn > 1e-6 ? [v[0] / vn, v[1] / vn] : null;
        })();
        const teWin = s1 === K ? clampTEnd : (() => {
            const v = [curChain[s1][1][0] - curChain[s1][0][0], curChain[s1][1][1] - curChain[s1][0][1]];
            const vn = hypot(v[0], v[1]); return vn > 1e-6 ? [v[0] / vn, v[1] / vn] : null;
        })();
        const polished = polishChainG1(subPts, relKnots, subB, false, tsWin, teWin, guidedSmooth);
        for (let j = 0; j < polished.length; j++) curChain[s0 + j] = polished[j];
        if (s1 === K) break;
    }
    return enforceChainC0(curChain, useClosed);
}

function buildFontCandidateKnots(pts, stepPx = 0.5) {
    const n = pts.length;
    if (n <= 6) return { cands: [0, n - 1], keyPts: new Set([0, n - 1]), apexPts: new Set() };
    const xs0 = new Float64Array(n), ys0 = new Float64Array(n);
    for (let i = 0; i < n; i++) { xs0[i] = pts[i][0]; ys0[i] = pts[i][1]; }
    const sig = Math.max(1.5, 2.5 / stepPx), xs = gaussian1D(xs0, sig), ys = gaussian1D(ys0, sig);
    const dx = new Float64Array(n), dy = new Float64Array(n), ddx = new Float64Array(n), ddy = new Float64Array(n), kappa = new Float64Array(n);
    for (let i = 0; i < n; i++) { const a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1), d = Math.max(b - a, 1); dx[i] = (xs[b] - xs[a]) / d; dy[i] = (ys[b] - ys[a]) / d; }
    for (let i = 0; i < n; i++) { const a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1), d = Math.max(b - a, 1); ddx[i] = (dx[b] - dx[a]) / d; ddy[i] = (dy[b] - dy[a]) / d; kappa[i] = (dx[i] * ddy[i] - dy[i] * ddx[i]) / Math.max((dx[i] * dx[i] + dy[i] * dy[i]) ** 1.5, 1e-6); }

    const keyPts = new Set([0, n - 1]), apexPts = new Set();
    for (const arr of [dx, dy]) {
        for (let z = 0; z < n - 1; z++) if (arr[z] * arr[z + 1] <= 0) { const idx = Math.abs(arr[z]) <= Math.abs(arr[z + 1]) ? z : z + 1; if (idx >= 4 && idx <= n - 5) keyPts.add(idx); }
    }
    const kSm = gaussian1D(kappa, Math.max(1.5, 2.0 / stepPx));
    for (let z = 6; z <= n - 7; z++) {
        if (kSm[z] * kSm[z + 1] < 0) {
            let lm = 0, rm = 0;
            for (let j = Math.max(0, z - 10); j <= z; j++) if (Math.abs(kSm[j]) > lm) lm = Math.abs(kSm[j]);
            for (let j = z + 1; j < Math.min(n, z + 11); j++) if (Math.abs(kSm[j]) > rm) rm = Math.abs(kSm[j]);
            if (lm > 0.008 && rm > 0.008) keyPts.add(z);
        }
    }
    for (let i = 4; i < n - 4; i++) {
        const ak = Math.abs(kappa[i]);
        if (ak > 0.050) { let mx = 0; for (let j = i - 4; j <= i + 4; j++) if (Math.abs(kappa[j]) > mx) mx = Math.abs(kappa[j]); if (ak >= mx - 1e-9) { keyPts.add(i); apexPts.add(i); } }
    }
    const arcLen = polylineLength(pts), fillPx = arcLen < 60 ? 6.0 : (arcLen < 180 ? 9.0 : 13.0);
    const fillStep = Math.max(4, Math.round(fillPx / stepPx)), allC = new Set(keyPts);
    for (let i = fillStep; i < n - (fillStep >> 1); i += fillStep) allC.add(i);
    const minGap = Math.max(3, Math.round(3.5 / stepPx)), sorted = Array.from(allC).sort((a, b) => a - b), filtered = [0];
    for (let k = 1; k < sorted.length - 1; k++) {
        const idx = sorted[k];
        if (idx - filtered[filtered.length - 1] < minGap) { if (keyPts.has(idx) && !keyPts.has(filtered[filtered.length - 1]) && filtered[filtered.length - 1] !== 0) filtered[filtered.length - 1] = idx; }
        else if ((n - 1) - idx >= minGap) filtered.push(idx);
    }
    filtered.push(n - 1);
    return { cands: filtered, keyPts, apexPts };
}

function segmentDenseMaxErr(sub, bez) {
    let u = chordParam(sub).u;
    for (let it = 0; it < 3; it++) u = reparamCubic(sub, u, bez);
    let maxE = 0, idx = 0;
    for (let i = 0; i < sub.length; i++) { const q = evalCubic(bez, u[i]), e = hypot(q[0] - sub[i][0], q[1] - sub[i][1]); if (e > maxE) { maxE = e; idx = i; } }
    return { maxE, idx };
}

function fitMinimalBezierDpAndG1(pts, maxErr, stepPx = 0.5, maxTurnDeg = 135.0, closedSeam = false, clampTStart = null, clampTEnd = null, guidedSmooth = false) {
    const n = pts.length; if (n < 2) return [];
    const dpErr = guidedSmooth ? maxErr * 1.30 : maxErr;
    if (n <= 3) return [fitSingleCubicFree(pts, 2, 36, clampTStart, clampTEnd, guidedSmooth).bez];
    if (!closedSeam && cumulativeTurningDeg(pts) <= maxTurnDeg) {
        const f1 = fitSingleCubicFree(pts, 4, 50, clampTStart, clampTEnd, guidedSmooth);
        if (f1.ok && f1.maxE <= dpErr && segmentDenseMaxErr(pts, f1.bez).maxE <= dpErr * 1.08) {
            return [projectCubicConvexG1(f1.bez, computeGlobalConvexitySigns(pts, [0, n - 1], stepPx, guidedSmooth)[0])];
        }
    }
    const { cands, keyPts, apexPts } = buildFontCandidateKnots(pts, stepPx), M = cands.length, totArc = polylineLength(pts);
    const xs0 = new Float64Array(n), ys0 = new Float64Array(n); for (let i = 0; i < n; i++) { xs0[i] = pts[i][0]; ys0[i] = pts[i][1]; }
    const sig = Math.max(1.0, 1.5 / stepPx), xs = gaussian1D(xs0, sig), ys = gaussian1D(ys0, sig);
    const ux = new Float64Array(n), uy = new Float64Array(n), cumTurn = new Float64Array(n);
    for (let i = 0; i < n; i++) { const a = Math.max(0, i - 1), b = Math.min(n - 1, i + 1), dx = xs[b] - xs[a], dy = ys[b] - ys[a], nm = Math.max(hypot(dx, dy), 1e-6); ux[i] = dx / nm; uy[i] = dy / nm; }
    for (let i = 1; i < n; i++) cumTurn[i] = cumTurn[i - 1] + Math.acos(clamp(ux[i - 1] * ux[i] + uy[i - 1] * uy[i], -1, 1)) * RAD2DEG;

    const dpSegs = new Int32Array(M).fill(1e9), dpTie = new Float64Array(M).fill(1e18), parent = new Int32Array(M).fill(-1);
    const bestBez = new Map(), bKey = (i, j) => i * M + j;
    dpSegs[0] = 0; dpTie[0] = 0;

    for (let i = 0; i < M - 1; i++) {
        if (dpSegs[i] >= 1e8) continue;
        const ci = cands[i], tsI = i === 0 ? clampTStart : null;
        let prevHIn = null;
        if (parent[i] >= 0 && bestBez.has(bKey(parent[i], i))) { const pb = bestBez.get(bKey(parent[i], i)); prevHIn = Math.max(hypot(pb[3][0] - pb[2][0], pb[3][1] - pb[2][1]), 0.5); }
        for (let j = i + 1; j < M; j++) {
            const cj = cands[j];
            if (cumTurn[cj] - cumTurn[ci] > maxTurnDeg && j > i + 1) break;
            if (dpSegs[i] + 1 > dpSegs[j]) continue;
            const teJ = j === M - 1 ? clampTEnd : null, sub = pts.slice(ci, cj + 1);
            const f = fitSingleCubicFree(sub, 3, 32, tsI, teJ, guidedSmooth);
            if (f.ok && f.maxE <= dpErr) {
                const bez = f.bez, keyB = apexPts.has(cj) ? -0.14 : (keyPts.has(cj) ? -0.05 : 0);
                const segL = (cj - ci) * stepPx;
                const microLim = guidedSmooth ? 22 : 16;
                const microP = (totArc > 50 && segL < microLim) ? (guidedSmooth ? 0.85 : 0.30) * (1 - segL / microLim) ** 2 : 0;
                const hOut = Math.max(hypot(bez[1][0] - bez[0][0], bez[1][1] - bez[0][1]), 0.5), hIn = Math.max(hypot(bez[3][0] - bez[2][0], bez[3][1] - bez[2][1]), 0.5);
                const intraP = 0.14 * Math.max(0, Math.abs(Math.log(hOut / hIn)) - Math.log(2.6)) ** 2;
                const interP = prevHIn !== null ? 0.28 * Math.max(0, Math.abs(Math.log(hOut / prevHIn)) - Math.log(2.2)) ** 2 : 0;
                const d0x = bez[1][0] - bez[0][0], d0y = bez[1][1] - bez[0][1], d1x = bez[2][0] - bez[1][0], d1y = bez[2][1] - bez[1][1], d2x = bez[3][0] - bez[2][0], d2y = bez[3][1] - bez[2][1];
                let inflP = 0;
                if ((d0x * d1y - d0y * d1x) * (d1x * d2y - d1y * d2x) < 0) {
                    const stP = Math.max(1, Math.floor(sub.length / 14)); let posA = 0, negA = 0;
                    for (let k = stP; k < sub.length - stP; k += stP) {
                        const ax = sub[k][0] - sub[k - stP][0], ay = sub[k][1] - sub[k - stP][1], bx = sub[k + stP][0] - sub[k][0], by = sub[k + stP][1] - sub[k][1];
                        const na = hypot(ax, ay), nb = hypot(bx, by);
                        if (na > 1e-8 && nb > 1e-8) { const a = Math.atan2(ax * by - ay * bx, clamp(ax * bx + ay * by, -na * nb, na * nb)); if (a > 0) posA += a; else negA -= a; }
                    }
                    const minS = (guidedSmooth ? 18 : 10) * DEG2RAD;
                    if (!(posA > minS && negA > minS)) inflP = guidedSmooth ? 1.85 : 0.45;
                }
                const tie = dpTie[i] + 0.08 * (f.rms / Math.max(maxErr, 0.1)) ** 2 + 0.02 * (f.maxE / Math.max(maxErr, 0.1)) ** 2 + keyB + microP + intraP + interP + inflP;
                const cs = dpSegs[i] + 1;
                if (cs < dpSegs[j] || (cs === dpSegs[j] && tie < dpTie[j])) { dpSegs[j] = cs; dpTie[j] = tie; parent[j] = i; bestBez.set(bKey(i, j), bez); }
            }
        }
        if (dpSegs[i + 1] >= 1e8) {
            const sub = pts.slice(ci, cands[i + 1] + 1), f = fitSingleCubicFree(sub, 3, 32, tsI, (i + 1) === M - 1 ? clampTEnd : null);
            dpSegs[i + 1] = dpSegs[i] + 1; dpTie[i + 1] = dpTie[i] + 10.0 + f.maxE; parent[i + 1] = i; bestBez.set(bKey(i, i + 1), f.bez);
        }
    }
    const knotPairs = []; let cur = M - 1;
    while (cur > 0) { const pr = parent[cur]; knotPairs.push([pr, cur]); cur = pr; }
    knotPairs.reverse();
    let knots = [cands[0]].concat(knotPairs.map(p => cands[p[1]])), beziers = knotPairs.map(p => bestBez.get(bKey(p[0], p[1])));
    if (beziers.length === 1) return beziers;
    // Sync knots monotonically to slid Bezier interior anchors so error checks & splits NEVER detach from the polished chain!
    const syncKnotsToAnchors = () => {
        const K = beziers.length;
        knots[0] = 0; knots[K] = n - 1;
        for (let k = 1; k < K; k++) {
            const q = beziers[k - 1][3];
            const lo = knots[k - 1] + 2, hi = Math.min(n - 3, (k + 1 < K ? knots[k + 1] - 2 : n - 3));
            if (lo > hi) continue;
            let bestI = clamp(knots[k], lo, hi), bestD2 = 1e18;
            const sLo = Math.max(lo, bestI - 40), sHi = Math.min(hi, bestI + 40);
            for (let i = sLo; i <= sHi; i++) {
                const dx = pts[i][0] - q[0], dy = pts[i][1] - q[1], d2 = dx * dx + dy * dy;
                if (d2 < bestD2) { bestD2 = d2; bestI = i; }
            }
            knots[k] = bestI;
        }
    };
    const maxSplits = 2;
    for (let it = 0; it <= maxSplits; it++) {
        beziers = polishChainG1(pts, knots, beziers, closedSeam, clampTStart, clampTEnd, guidedSmooth);
        syncKnotsToAnchors();
        // NEVER split on the final pass without a follow-up polishChainG1 (prevents detached nodes & spurious C0 kinks!)
        if (it >= maxSplits) break;
        let wk = -1, we = 0, wli = 0;
        for (let k = 0; k < beziers.length; k++) {
            const sub = pts.slice(knots[k], knots[k + 1] + 1); if (sub.length < 6) continue;
            const { maxE, idx } = segmentDenseMaxErr(sub, beziers[k]);
            if (maxE > we) { we = maxE; wk = k; wli = idx; }
        }
        if (we <= maxErr * (guidedSmooth ? 1.65 : 1.25) || wk < 0) break;
        const k0 = knots[wk], k1 = knots[wk + 1], mm = Math.max(4, Math.floor(0.15 * (k1 - k0)));
        const kMid = clamp(k0 + wli, k0 + mm, k1 - mm); if (kMid <= k0 + 3 || kMid >= k1 - 3) break;
        const subL = pts.slice(k0, kMid + 1).map(p => [p[0], p[1]]);
        const subR = pts.slice(kMid, k1 + 1).map(p => [p[0], p[1]]);
        if (wk > 0) subL[0] = beziers[wk - 1][3].slice();
        if (wk < beziers.length - 1) subR[subR.length - 1] = beziers[wk + 1][0].slice();
        const bL = fitSingleCubicFree(subL, 3, 32, wk === 0 ? clampTStart : null, null, guidedSmooth).bez;
        const bR = fitSingleCubicFree(subR, 3, 32, null, wk === beziers.length - 1 ? clampTEnd : null, guidedSmooth).bez;
        knots.splice(wk + 1, 0, kMid); beziers.splice(wk, 1, bL, bR);
    }
    return enforceChainC0(beziers, closedSeam);
}

function fitPolylineMinimalG1(pts, cfg, offsetXY, opts = {}) {
    const { detectCorners = true, maxErrOverride = null, applySmoothing = true, clampTStart = null, clampTEnd = null, forcedCorners = null, suppressWindows = null, isGuided = false } = opts;
    const rpts = resamplePolyline(pts, cfg.resampleStep);
    if (rpts.length < 2) return { beziers: [], corners: [] };
    const [ox, oy] = offsetXY;
    const cornersIdx = detectCorners ? detectC0Corners(rpts, cfg, forcedCorners, suppressWindows, !!isGuided) : [];
    const breaks = [0, ...cornersIdx, rpts.length - 1];
    const errTol = maxErrOverride !== null ? maxErrOverride : cfg.bezierMaxError;
    const isClosed = cornersIdx.length === 0 && hypot(rpts[0][0] - rpts[rpts.length - 1][0], rpts[0][1] - rpts[rpts.length - 1][1]) < 1.5 && !clampTStart && !clampTEnd;
    const nChunks = breaks.length - 1;
    const beziers = [];
    for (let k = 0; k < nChunks; k++) {
        const sub = rpts.slice(breaks[k], breaks[k + 1] + 1); if (sub.length < 2) continue;
        let guidedSmooth = !!(isGuided && detectCorners && applySmoothing);
        if (!guidedSmooth && detectCorners && applySmoothing && suppressWindows && suppressWindows.length > 0 && sub.length >= 6) {
            let covCnt = 0, totCnt = 0;
            const stepC = Math.max(1, Math.floor(sub.length / 24));
            for (let si = 0; si < sub.length; si += stepC) {
                totCnt++;
                const px = sub[si][0], py = sub[si][1];
                for (let wi = 0; wi < suppressWindows.length; wi++) {
                    const w = suppressWindows[wi];
                    if (w.length >= 3 && hypot(px - w[0], py - w[1]) <= w[2] + 2.0) { covCnt++; break; }
                }
            }
            if (totCnt > 0 && (covCnt / totCnt) >= 0.48) guidedSmooth = true;
        }
        const subS = applySmoothing ? smoothSegmentCurvatureAdaptive(sub, cfg, guidedSmooth) : sub;
        const tsK = k === 0 ? clampTStart : null;
        const teK = k === nChunks - 1 ? clampTEnd : null;
        const segs = fitMinimalBezierDpAndG1(subS, errTol, cfg.resampleStep, cfg.maxSingleCubicTurnDeg, isClosed && nChunks === 1, tsK, teK, guidedSmooth);
        for (const seg of segs) beziers.push(seg.map(p => [p[0] + ox, p[1] + oy]));
    }
    enforceChainC0(beziers, isClosed);
    const corners = cornersIdx.map(i => [rpts[i][0] + ox, rpts[i][1] + oy]);
    return { beziers, corners };
}

function detectShadeIntervalsAndSplit(rec, domSlantDeg, wHairBase, tier0, juncInfo, cfg, fitErrWork, caches = null) {
    const cwHash = hashCornersAndWindows(rec.forcedCorners, rec.suppressWindows) + (rec.isGuided ? '|G' : '');
    const s4Key = (caches && rec.geomKey) ? `${rec.geomKey}|${cwHash}|${domSlantDeg}|${wHairBase}|${fitErrWork}` : null;
    if (s4Key && caches.stage4Cache.has(s4Key)) {
        const hit = caches.stage4Cache.get(s4Key);
        return {
            hairlines: hit.hairlines.map(h => ({ ...h, pts: h.pts.slice() })),
            shades: hit.shades.map(s => ({ ...s }))
        };
    }
    const { fg2, W2, H2, S, maxU, roughPaper, juncHash, juncMaxR } = tier0;
    const ds = cfg.resampleStep, n = rec.pts.length;
    const sigPts = cfg.shadeWidthSigmaPx / ds;
    const wLS = gaussian1D(rec.wL, sigPts), wRS = gaussian1D(rec.wR, sigPts), WS = new Float64Array(n);
    for (let i = 0; i < n; i++) WS[i] = wLS[i] + wRS[i];

    const wHigh = Math.max(cfg.shadeWidthHigh, wHairBase * cfg.shadeRatio);
    const wLow = Math.max(cfg.shadeWidthLow, wHairBase + Math.max(0.30, 0.22 * (wHigh - wHairBase)));
    const wFloor = Math.max(cfg.shadeTaperFloor, wHairBase + 0.04);

    // Neighbor-immune & direction-verified hairline ridge recentering (prevents acute-crossing ink attraction!)
    const shiftRaw = new Float64Array(n), shScale = roughPaper ? 0.25 : 0.72;
    const zVol = tier0.zDirVol, nZVol = tier0.nAngVol || 32, W1 = tier0.W, H1 = tier0.H;
    const cL = rec.cleanL, cR = rec.cleanR;
    for (let i = 0; i < n; i++) {
        if (rec.masked[i] || WS[i] >= wHigh || rec.priorMode[i] > 0) continue;
        // Require a +-2 sample clean two-sided background margin so nearby crossing strokes NEVER pull the spine!
        if (cL && cR) {
            let cleanOk = true;
            const loC = Math.max(0, i - 2), hiC = Math.min(n - 1, i + 2);
            for (let k = loC; k <= hiC; k++) if (!cL[k] || !cR[k]) { cleanOk = false; break; }
            if (!cleanOk) continue;
        }
        let uSh = clamp(rec.uPeak[i], -0.95, 0.95);
        if (Math.abs(uSh) > 0.08 && zVol) {
            let ang = Math.atan2(rec.T[i][1], rec.T[i][0]);
            if (ang < 0) ang += Math.PI;
            if (ang >= Math.PI) ang -= Math.PI;
            const zSlice = zVol[Math.round(ang / (Math.PI / nZVol)) % nZVol];
            const px = rec.pts[i][0], py = rec.pts[i][1], nx = rec.N[i][0], ny = rec.N[i][1];
            const z0 = bilinearSampleClamped(zSlice, W1, H1, px, py);
            const z1 = bilinearSampleClamped(zSlice, W1, H1, px + uSh * nx, py + uSh * ny);
            if (z1 < z0 * 0.98) uSh = 0.0; // Suppress shift if directional channel doesn't confirm ridge peak
        }
        shiftRaw[i] = uSh * shScale;
    }
    const shift = gaussian1D(shiftRaw, 1.2 / ds);
    const pts = rec.pts.map((p, i) => [p[0] + shift[i] * rec.N[i][0], p[1] + shift[i] * rec.N[i][1]]);
    const tUnif = smoothTangentsNormals(pts, rec.closed, 6.5, ds).T;

    const coreI = new Float64Array(n);
    for (let i = 0; i < n; i++) coreI[i] = bilinearSample(fg2, W2, H2, pts[i][0] * S, pts[i][1] * S);
    const coreIS = gaussian1D(coreI, 1.2 / ds);

    const angDiff = new Float64Array(n), seed = new Uint8Array(n), support = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
        let ang = Math.atan2(rec.T[i][1], rec.T[i][0]) * RAD2DEG; ang = ((ang % 180) + 180) % 180;
        let df = Math.abs(ang - domSlantDeg); df = Math.min(df, 180 - df); angDiff[i] = df;
        const pr = rec.priorMode[i];
        if (pr < 0) { seed[i] = 0; support[i] = 0; continue; } // User explicitly marked Hairline!
        if (pr > 0) {
            // User explicitly marked Shade: relax slant & seed threshold while keeping real image width profiling!
            if (WS[i] >= Math.max(1.85, wHairBase * 1.15) && coreIS[i] >= 0.28) seed[i] = 1;
            if (WS[i] >= Math.max(1.45, wHairBase * 0.90) && coreIS[i] >= 0.16) support[i] = 1;
            continue;
        }
        const solidC = coreIS[i] >= 0.80 || (WS[i] >= 4.4 && coreIS[i] >= cfg.shadeSeedMinCoreFg) || (WS[i] >= wHigh * 1.45 && coreIS[i] >= 0.50);
        if (!rec.masked[i] && solidC && ((WS[i] >= wHigh && df <= cfg.shadeMaxSlantDevDeg) || WS[i] >= wHigh * cfg.shadeOverrideMult)) seed[i] = 1;
        if (WS[i] >= wLow && (!rec.masked[i] || WS[i] >= wLow + 0.45 || (df <= cfg.shadeMaxSlantDevDeg && coreIS[i] >= 0.75))) support[i] = 1;
    }

    const minStepDrop = cfg.shadeMinTaperSlope * ds, maxExt = Math.round(cfg.shadeMaxTaperExtPx / ds);
    const shadeIntervals = [];
    for (let i = 0; i < n; ) {
        if (!support[i]) { i++; continue; }
        let j = i, hasSeed = false, hasUserSh = false;
        while (j < n && support[j]) { if (seed[j]) hasSeed = true; if (rec.priorMode[j] > 0) hasUserSh = true; j++; }
        if (hasSeed) {
            let jointCnt = 0;
            for (let k = i; k < j; k++) {
                if (rec.priorMode[k] > 0) { jointCnt++; continue; }
                const wr = rec.wL[k] + rec.wR[k], ir = coreI[k];
                const sr = ir >= 0.66 || (wr >= wHigh * 1.45 && ir >= 0.48);
                if (!rec.masked[k] && sr && ((wr >= wHigh && angDiff[k] <= cfg.shadeMaxSlantDevDeg) || wr >= wHigh * cfg.shadeOverrideMult)) jointCnt++;
            }
            if (jointCnt >= (hasUserSh ? 4 : Math.max(5, Math.round(3.0 / ds)))) {
                let a = i, b = j - 1;
                while (a > 0 && (i - a) < maxExt && WS[a - 1] > wFloor && rec.priorMode[a - 1] >= 0) {
                    if (!hasUserSh && angDiff[a - 1] > 58.0 && WS[a - 1] < wLow + 0.8) break;
                    const look = Math.max(0, a - 4); if ((WS[a] - WS[look]) / Math.max(a - look, 1) < minStepDrop) break;
                    if (rec.masked[a - 1] && WS[a - 1] > WS[a] + 0.02) break;
                    a--;
                }
                while (b < n - 1 && (b - (j - 1)) < maxExt && WS[b + 1] > wFloor && rec.priorMode[b + 1] >= 0) {
                    if (!hasUserSh && angDiff[b + 1] > 58.0 && WS[b + 1] < wLow + 0.8) break;
                    const look = Math.min(n - 1, b + 4); if ((WS[b] - WS[look]) / Math.max(look - b, 1) < minStepDrop) break;
                    if (rec.masked[b + 1] && WS[b + 1] > WS[b] + 0.02) break;
                    b++;
                }
                if ((b - a) * ds >= cfg.shadeMinLen) shadeIntervals.push([a, b, hasUserSh]);
            }
        }
        i = j;
    }

    const merged = [];
    for (const [a, b, us] of shadeIntervals) {
        if (merged.length > 0 && (a - merged[merged.length - 1][1]) * ds < 3.0) {
            let anyM = false; for (let k = merged[merged.length - 1][1]; k <= a; k++) if (rec.masked[k]) { anyM = true; break; }
            if (!anyM) { merged[merged.length - 1][1] = Math.max(merged[merged.length - 1][1], b); merged[merged.length - 1][2] ||= us; continue; }
        }
        merged.push([a, b, us]);
    }

    const hairlines = [], shades = [], edgeCap = maxU - 0.5;

    // Unified Master-Stroke Fairing (v22/v25): fits the whole stroke ONCE before De Casteljau slicing!
    const mErr = clamp(fitErrWork, 0.20, roughPaper ? 1.20 : 1.05);
    let masterSegs = null, masterLocs = [], ptsMaster = pts.slice(), extStart = false, extEnd = false;
    if (merged.length > 0) {
        const a0 = merged[0][0], bl = merged[merged.length - 1][1];
        const stub0 = a0 > 0 ? polylineLength(pts.slice(0, a0 + 1)) : 0;
        const stubL = bl < n - 1 ? polylineLength(pts.slice(bl)) : 0;
        extStart = (a0 <= 3) || (stub0 < 5.0 && a0 <= 12);
        extEnd = (bl >= n - 4) || (stubL < 5.0 && bl >= n - 13);
        if (extStart) ptsMaster = extendOpenShadeTip(ptsMaster.slice(a0), false, fg2, W2, H2, S, ds, 18.0);
        if (extEnd) {
            const td = (n - 1) - bl;
            ptsMaster = extendOpenShadeTip(td > 0 ? ptsMaster.slice(0, ptsMaster.length - td) : ptsMaster, true, fg2, W2, H2, S, ds, 18.0);
        }
        let mfBeziers = null;
        const mKey = caches ? `${hashPtsExact(ptsMaster)}|${mErr}|${cwHash}` : null;
        if (mKey && caches.stage4MasterCache.has(mKey)) {
            mfBeziers = caches.stage4MasterCache.get(mKey);
        } else {
            const mf = fitPolylineMinimalG1(ptsMaster, cfg, [0, 0], {
                detectCorners: true, maxErrOverride: mErr,
                forcedCorners: rec.forcedCorners, suppressWindows: rec.suppressWindows, isGuided: !!rec.isGuided
            });
            mfBeziers = mf.beziers;
            if (mKey) lruSet(caches.stage4MasterCache, mKey, mfBeziers, 2048);
        }
        if (mfBeziers.length > 0) {
            masterSegs = mfBeziers;
            const qPts = [];
            for (let idx = 0; idx < merged.length; idx++) {
                qPts.push((idx === 0 && extStart) ? ptsMaster[0] : pts[merged[idx][0]]);
                qPts.push((idx === merged.length - 1 && extEnd) ? ptsMaster[ptsMaster.length - 1] : pts[merged[idx][1]]);
            }
            masterLocs = projectMonotonicOntoChain(masterSegs, qPts);
        }
    }

    let cursor = 0, cursorLoc = [0, 0.0], prevTOut = null;
    for (let ii = 0; ii < merged.length; ii++) {
        const [a, b, isUserSh] = merged[ii];
        let tSplit = tUnif[a].slice(), tMerge = tUnif[b].slice();
        let hasBefore = a > cursor + 2;
        const nextA = ii + 1 < merged.length ? merged[ii + 1][0] : (n - 1);
        let hasAfter = (ii + 1 < merged.length) ? (nextA > b + 2) : (b < n - 3);
        if (hasAfter && ii + 1 === merged.length && polylineLength(pts.slice(b)) < 5.0) hasAfter = false;
        if (hasBefore && !prevTOut && polylineLength(pts.slice(cursor, a + 1)) < 5.0) hasBefore = false;

        const locA = masterLocs.length ? masterLocs[2 * ii] : null;
        const locB = masterLocs.length ? masterLocs[2 * ii + 1] : null;

        if (hasBefore) {
            let hPts = pts.slice(cursor, a + 1), hSegs = null;
            if (masterSegs && locA) { const sl = sliceBezierChain(masterSegs, cursorLoc, locA); if (sl.length > 0) { hPts = sampleBezierChainWithFrame(sl, ds).C; if (fitErrWork <= mErr + 0.05) hSegs = sl; } }
            hairlines.push({ pts: hPts, preSegs: hSegs, tStart: prevTOut, tEnd: tSplit, linkedStart: !!prevTOut, linkedEnd: true, forcedCorners: rec.forcedCorners, suppressWindows: rec.suppressWindows, isGuided: !!rec.isGuided });
        }

        let spineSegs = (masterSegs && locA && locB) ? sliceBezierChain(masterSegs, locA, locB) : [];
        if (spineSegs.length === 0) {
            let rawSp = pts.slice(a, b + 1);
            if (!hasBefore && a <= 3) { rawSp = extendOpenShadeTip(rawSp, false, fg2, W2, H2, S, ds, 18.0); const t0 = estimateTerminalDirCurv(rawSp, false, 6.0).tOut; tSplit = [-t0[0], -t0[1]]; }
            if (!hasAfter && b >= n - 4) { rawSp = extendOpenShadeTip(rawSp, true, fg2, W2, H2, S, ds, 18.0); tMerge = estimateTerminalDirCurv(rawSp, true, 6.0).tOut; }
            spineSegs = fitPolylineMinimalG1(rawSp, cfg, [0, 0], { detectCorners: true, maxErrOverride: clamp(fitErrWork, 0.20, 1.05), clampTStart: hasBefore ? tSplit : null, clampTEnd: hasAfter ? tMerge : null }).beziers;
        }
        if (spineSegs.length === 0) { cursor = b; if (locB) cursorLoc = locB; prevTOut = null; continue; }

        const spKey = caches ? hashBeziersExact(spineSegs) : null;
        let spData = (spKey && caches.stage4SpineCache.has(spKey)) ? caches.stage4SpineCache.get(spKey) : null;
        if (!spData) {
            const { C, T: Tc, N: Nc } = sampleBezierChainWithFrame(spineSegs, ds);
            const m = C.length, cp = chordParam(C), u = cp.u, arcLen = Math.max(cp.arcLen, 1.0);
            const ed = measureSignedEdgesFromSpine(C, Nc, fg2, W2, H2, S, cfg.shadeEdgeThrRatio, maxU);
            const obsL = ed.dLeft, obsR = ed.dRight, cleanL = ed.cleanL, cleanR = ed.cleanR;

            const nearJ = new Uint8Array(m);
            if (juncInfo && juncInfo.length > 0) {
                if (juncHash && juncMaxR > 0) {
                    const qR = Math.min(juncMaxR, 8.5);
                    for (let i = 0; i < m; i++) {
                        const px = C[i][0], py = C[i][1], hits = juncHash.queryRadius(px, py, qR);
                        for (let k = 0; k < hits.length; k++) {
                            const ji = juncInfo[hits[k]], r = Math.min(ji[2], 8.5), dx = px - ji[0], dy = py - ji[1];
                            if (dx * dx + dy * dy < r * r) { nearJ[i] = 1; break; }
                        }
                    }
                } else {
                    for (let i = 0; i < m; i++) {
                        const px = C[i][0], py = C[i][1];
                        for (let j = 0; j < juncInfo.length; j++) { const r = Math.min(juncInfo[j][2], 8.5), dx = px - juncInfo[j][0], dy = py - juncInfo[j][1]; if (dx * dx + dy * dy < r * r) { nearJ[i] = 1; break; } }
                    }
                }
            }
            let mw = Math.max(5, Math.round(12.0 / ds) | 1); mw = Math.min(mw, m % 2 === 1 ? m : Math.max(1, m - 1));
            const medL = medianFilter1D(obsL, mw), medR = medianFilter1D(obsR, mw);
            const valL = new Uint8Array(m), valR = new Uint8Array(m); let cL = 0, cR = 0;
            for (let i = 0; i < m; i++) {
                const spL = nearJ[i] && (obsL[i] > medL[i] + 1.25 || obsL[i] < medL[i] - 1.5);
                const spR = nearJ[i] && (obsR[i] > medR[i] + 1.25 || obsR[i] < medR[i] - 1.5);
                if (cleanL[i] && !spL && obsL[i] < edgeCap) { valL[i] = 1; cL++; }
                if (cleanR[i] && !spR && obsR[i] < edgeCap) { valR[i] = 1; cR++; }
            }
            if (cL < Math.max(6, Math.floor(0.25 * m))) { cL = 0; for (let i = 0; i < m; i++) { const spL = nearJ[i] && (obsL[i] > medL[i] + 1.25 || obsL[i] < medL[i] - 1.5); valL[i] = (!spL && obsL[i] < edgeCap) ? 1 : 0; cL += valL[i]; } }
            if (cR < Math.max(6, Math.floor(0.25 * m))) { cR = 0; for (let i = 0; i < m; i++) { const spR = nearJ[i] && (obsR[i] > medR[i] + 1.25 || obsR[i] < medR[i] - 1.5); valR[i] = (!spR && obsR[i] < edgeCap) ? 1 : 0; cR += valR[i]; } }
            if (cL < 4) valL.fill(1); if (cR < 4) valR.fill(1);
            const midI = [];
            for (let i = 0; i < m; i++) if (u[i] >= 0.25 && u[i] <= 0.75) midI.push(bilinearSample(fg2, W2, H2, C[i][0] * S, C[i][1] * S));
            const medIMid = medianArray(midI), chLen = Math.max(hypot(C[m - 1][0] - C[0][0], C[m - 1][1] - C[0][1]), 1e-3);
            let chAng = Math.atan2(C[m - 1][1] - C[0][1], C[m - 1][0] - C[0][0]) * RAD2DEG; chAng = ((chAng % 180) + 180) % 180;
            spData = { C, t0: Tc[0].slice(), t1: Tc[Tc.length - 1].slice(), Nc, m, u, arcLen, obsL, obsR, valL, valR, medIMid, chLen, chAng };
            if (spKey) lruSet(caches.stage4SpineCache, spKey, spData, 2048);
        }
        const { C, Nc, m, u, arcLen, obsL, obsR, valL, valR, medIMid, chLen, chAng } = spData;
        tSplit = spData.t0.slice(); tMerge = spData.t1.slice();

        // Pure v25 adaptive tip feathering: C1-feathers linked/tapered tips, keeps blunt/free tips slope-free!
        const featherS = !!(hasBefore || (obsL[0] + obsR[0] < Math.max(2.2, wHairBase * 1.05)));
        const featherE = !!(hasAfter || (obsL[m - 1] + obsR[m - 1] < Math.max(2.2, wHairBase * 1.05)));
        const splKey = spKey ? `${spKey}|${featherS ? 1 : 0}|${featherE ? 1 : 0}` : null;
        let splData = (splKey && caches.stage4SplineCache.has(splKey)) ? caches.stage4SplineCache.get(splKey) : null;
        if (!splData) {
            const fitWL = fitUnbiasedTineOffsetSpline(u, obsL, valL, arcLen, cfg, featherS, featherE);
            const fitWR = fitUnbiasedTineOffsetSpline(u, obsR, valR, arcLen, cfg, featherS, featherE);
            let maxWSh = 0;
            for (let i = 0; i < m; i++) { const tw = fitWL[i] + fitWR[i]; if (tw > maxWSh) maxWSh = tw; }
            const leftPts = C.map((p, i) => [p[0] - fitWL[i] * Nc[i][0], p[1] - fitWL[i] * Nc[i][1]]);
            const rightPts = C.map((p, i) => [p[0] + fitWR[i] * Nc[i][0], p[1] + fitWR[i] * Nc[i][1]]);
            splData = { maxWSh, leftPts, rightPts };
            if (splKey) lruSet(caches.stage4SplineCache, splKey, splData, 2048);
        }
        const { maxWSh, leftPts, rightPts } = splData;
        const rejectAuto = !isUserSh && ((medIMid < 0.42 || (medIMid < 0.56 && maxWSh < wHigh * 1.45)) || (arcLen / chLen > 2.35 && maxWSh < 10.0) || ((chAng < 15 || chAng > 165) && maxWSh < wHigh * 1.48));
        if (rejectAuto) {
            if (hairlines.length > 0 && hairlines[hairlines.length - 1].linkedEnd && hypot(hairlines[hairlines.length - 1].pts[hairlines[hairlines.length - 1].pts.length - 1][0] - pts[a][0], hairlines[hairlines.length - 1].pts[hairlines[hairlines.length - 1].pts.length - 1][1] - pts[a][1]) < 1.5) {
                hairlines[hairlines.length - 1].pts = hairlines[hairlines.length - 1].pts.concat(pts.slice(a + 1, b + 1));
                hairlines[hairlines.length - 1].tEnd = null; hairlines[hairlines.length - 1].linkedEnd = false; hairlines[hairlines.length - 1].preSegs = null;
            } else {
                hairlines.push({ pts: pts.slice(a, b + 1), preSegs: null, tStart: prevTOut, tEnd: null, linkedStart: !!prevTOut, linkedEnd: false, forcedCorners: rec.forcedCorners, suppressWindows: rec.suppressWindows, isGuided: !!rec.isGuided });
            }
            cursor = b; if (locB) cursorLoc = locB; prevTOut = null; continue;
        }
        shades.push({
            spineSegs, spinePts: C, left: leftPts, right: rightPts, tSplit, tMerge,
            linkedStart: hasBefore, linkedEnd: hasAfter, obsWL: obsL, obsWR: obsR, validL: valL, validR: valR,
            u, N: Nc, arcLen, featherStart: featherS, featherEnd: featherE, maxWidth: maxWSh
        });
        cursor = b; if (locB) cursorLoc = locB; prevTOut = tMerge;
    }

    if (cursor < n - 2) {
        let tailPts = pts.slice(cursor);
        if (!prevTOut || polylineLength(tailPts) >= 5.0) {
            let tailSegs = null;
            if (masterSegs && prevTOut) { const sl = sliceBezierChain(masterSegs, cursorLoc, [masterSegs.length - 1, 1.0]); if (sl.length > 0) { tailPts = sampleBezierChainWithFrame(sl, ds).C; if (fitErrWork <= mErr + 0.05) tailSegs = sl; } }
            hairlines.push({
                pts: tailPts, preSegs: tailSegs, tStart: prevTOut, tEnd: null, linkedStart: !!prevTOut, linkedEnd: false,
                forcedCorners: rec.forcedCorners, suppressWindows: rec.suppressWindows, isGuided: !!rec.isGuided
            });
        }
    }
    if (s4Key) {
        lruSet(caches.stage4Cache, s4Key, {
            hairlines: hairlines.map(h => ({ ...h, pts: h.pts.slice() })),
            shades: shades.map(s => ({ ...s }))
        }, 2048);
    }
    return { hairlines, shades };
}

// Stage 4B: Explicit Shade-Tip <-> Hairline Topological Coupling (exact v25.py)
function stage4BLinkShadeTips(allHairs, allShades, tier0, cfg, breakZones = null) {
    if (!allHairs.length || !allShades.length) return;
    const { fg2Raw, ridge2, W2, H2, S } = tier0;
    const maxDist = 22.0;
    const hEnds = [], hHash = new SpatialHash2D(maxDist);
    for (let hi = 0; hi < allHairs.length; hi++) {
        const hItem = allHairs[hi], hPts = hItem.pts; if (hPts.length < 4) continue;
        if (!hItem.linkedStart) {
            const pH = hPts[0];
            hHash.add(pH[0], pH[1], hEnds.length);
            hEnds.push({ hi, isHEnd: false, pH, tHOut: estimateTerminalDirCurv(hPts, false, 7.0).tOut });
        }
        if (!hItem.linkedEnd) {
            const pH = hPts[hPts.length - 1];
            hHash.add(pH[0], pH[1], hEnds.length);
            hEnds.push({ hi, isHEnd: true, pH, tHOut: estimateTerminalDirCurv(hPts, true, 7.0).tOut });
        }
    }
    if (hEnds.length === 0) return;
    const cands = [];
    for (let si = 0; si < allShades.length; si++) {
        const sh = allShades[si];
        for (const isShEnd of [false, true]) {
            if (isShEnd ? sh.linkedEnd : sh.linkedStart) continue;
            const pSh = isShEnd ? sh.spinePts[sh.spinePts.length - 1] : sh.spinePts[0];
            const tShOut = isShEnd ? sh.tMerge : [-sh.tSplit[0], -sh.tSplit[1]];
            const hits = hHash.queryRadius(pSh[0], pSh[1], maxDist);
            for (let hk = 0; hk < hits.length; hk++) {
                    const { hi, isHEnd, pH, tHOut } = hEnds[hits[hk]];
                    const vx = pSh[0] - pH[0], vy = pSh[1] - pH[1], dist = hypot(vx, vy);
                    if (dist > maxDist) continue;
                    if (dist < 1.2) {
                        if (breakZones && breakZones.length > 0 && segIntersectsBreakZones(pH[0], pH[1], pSh[0], pSh[1], breakZones)) continue;
                        const cTan = -(tHOut[0] * tShOut[0] + tHOut[1] * tShOut[1]);
                        if (cTan >= 0.45) cands.push({ sc: dist + 10.0 * (1 - cTan), si, isShEnd, hi, isHEnd, br: null });
                        continue;
                    }
                    const ux = vx / dist, uy = vy / dist;
                    const cH = tHOut[0] * ux + tHOut[1] * uy, cSh = -(tShOut[0] * ux + tShOut[1] * uy);
                    const cTurn = -(tHOut[0] * tShOut[0] + tHOut[1] * tShOut[1]);
                    const isSmooth = cH >= 0.65 && cSh >= 0.65 && cTurn >= 0.35;
                    const isHairpin = dist <= Math.min(15.0, maxDist) && cH >= 0.25 && cSh >= -0.35 && (tHOut[0] * tShOut[0] + tHOut[1] * tShOut[1]) >= -0.55;
                    if (!isSmooth && !isHairpin) continue;
                    let br;
                    if (isSmooth) {
                        br = hermiteBridge(pH, tHOut, pSh, [-tShOut[0], -tShOut[1]], 0.5, 1 / 3);
                    } else {
                        const hLen = Math.max(dist * 0.42, 1.5);
                        const c1x = pH[0] + hLen * tHOut[0], c1y = pH[1] + hLen * tHOut[1];
                        const c2x = pSh[0] + hLen * tShOut[0], c2y = pSh[1] + hLen * tShOut[1];
                        const nBr = Math.max(4, Math.round((dist * 1.4) / 0.5) + 1);
                        br = new Array(nBr);
                        for (let kb = 0; kb < nBr; kb++) {
                            const tb = kb / (nBr - 1), om = 1 - tb;
                            const b0 = om * om * om, b1 = 3 * om * om * tb, b2 = 3 * om * tb * tb, b3 = tb * tb * tb;
                            br[kb] = [b0 * pH[0] + b1 * c1x + b2 * c2x + b3 * pSh[0], b0 * pH[1] + b1 * c1y + b2 * c2y + b3 * pSh[1]];
                        }
                    }
                    if (breakZones && breakZones.length > 0 && polylineHitsBreakZones(br, breakZones)) continue;
                    const m0 = br.length > 2 ? 1 : 0, m1 = br.length > 2 ? br.length - 1 : br.length;
                    let sF = 0, sR = 0;
                    for (let k = m0; k < m1; k++) {
                        sF += bilinearSampleClamped(fg2Raw, W2, H2, br[k][0] * S, br[k][1] * S);
                        sR += bilinearSampleClamped(ridge2, W2, H2, br[k][0] * S, br[k][1] * S);
                    }
                    const mF = sF / Math.max(1, m1 - m0), mR = sR / Math.max(1, m1 - m0);
                    if (dist > 3.5 && mF < 0.032 && mR < 0.10) continue;
                    if (isHairpin && !isSmooth && mF < 0.032 && mR < 0.12) continue;
                    cands.push({ sc: dist + (2 - cH - cSh) * (isSmooth ? 8.0 : 14.0) - 5.0 * mF - 10.0 * mR, si, isShEnd, hi, isHEnd, br });
            }
        }
    }
    cands.sort((a, b) => (a.sc - b.sc) || (a.si - b.si) || ((a.isShEnd ? 1 : 0) - (b.isShEnd ? 1 : 0)) || (a.hi - b.hi) || ((a.isHEnd ? 1 : 0) - (b.isHEnd ? 1 : 0)));
    const usedSh = new Set(), usedH = new Set();
    for (const { si, isShEnd, hi, isHEnd, br } of cands) {
        const sk = `${si}_${isShEnd ? 1 : 0}`, hk = `${hi}_${isHEnd ? 1 : 0}`;
        if (usedSh.has(sk) || usedH.has(hk)) continue;
        usedSh.add(sk); usedH.add(hk);
        const sh = allShades[si], hItem = allHairs[hi];
        const pSh = isShEnd ? sh.spinePts[sh.spinePts.length - 1] : sh.spinePts[0];
        const tShIn = isShEnd ? [-sh.tMerge[0], -sh.tMerge[1]] : sh.tSplit.slice();
        hItem.preSegs = null;
        if (br && br.length >= 2) {
            if (isHEnd) { hItem.pts = hItem.pts.concat(br.slice(1)); hItem.tEnd = tShIn.slice(); hItem.linkedEnd = true; }
            else { hItem.pts = br.slice().reverse().slice(0, -1).concat(hItem.pts); hItem.tStart = [-tShIn[0], -tShIn[1]]; hItem.linkedStart = true; }
        } else {
            if (isHEnd) { hItem.pts[hItem.pts.length - 1] = pSh.slice(); hItem.tEnd = tShIn.slice(); hItem.linkedEnd = true; }
            else { hItem.pts[0] = pSh.slice(); hItem.tStart = [-tShIn[0], -tShIn[1]]; hItem.linkedStart = true; }
        }
        if (isShEnd) { sh.linkedEnd = true; sh.featherEnd = true; } else { sh.linkedStart = true; sh.featherStart = true; }
        const fL = fitUnbiasedTineOffsetSpline(sh.u, sh.obsWL, sh.validL, sh.arcLen, cfg, sh.featherStart, sh.featherEnd);
        const fR = fitUnbiasedTineOffsetSpline(sh.u, sh.obsWR, sh.validR, sh.arcLen, cfg, sh.featherStart, sh.featherEnd);
        sh.left = sh.spinePts.map((p, i) => [p[0] - fL[i] * sh.N[i][0], p[1] - fL[i] * sh.N[i][1]]);
        sh.right = sh.spinePts.map((p, i) => [p[0] + fR[i] * sh.N[i][0], p[1] + fR[i] * sh.N[i][1]]);
    }
}

// ============================================================================
// W7. 4-Tier Incremental Cache & Web Worker Message Dispatcher
// ============================================================================
const docCache = new Map();

function buildConfigForTier0(tier0) {
    const cfg = createDefaultV25Config();
    if (tier0.roughPaper) {
        cfg.spurMinLen = Math.max(cfg.spurMinLen, tier0.didNotch ? 14.0 : 10.5);
        cfg.gapBridgeMaxDist = Math.max(cfg.gapBridgeMaxDist, 28.0);
        cfg.gapBridgeMinRidge = 0.16;
        cfg.gapBridgeMinFg = 0.06;
        cfg.gapBridgeArchMaxSymDeg = 26.0;
    } else if (tier0.blueSuppressed) {
        cfg.spurMinLen = Math.max(cfg.spurMinLen, 9.0);
        cfg.savgolWindowPx = Math.max(cfg.savgolWindowPx, 7.0);
    }
    return cfg;
}

function canonicalizeUserStroke(userStroke) {
    const rawPts = userStroke && Array.isArray(userStroke.pts) ? userStroke.pts : [];
    const n = rawPts.length;
    if (n < 2) return null;
    const fwd = new Array(n);
    for (let i = 0; i < n; i++) {
        const p = rawPts[i];
        fwd[i] = {
            x: Number(p.x),
            y: Number(p.y),
            kind: p.kind === 'corner' ? 'corner' : 'smooth',
            shadeAfter: (i < n - 1) ? !!p.shadeAfter : false
        };
    }
    // Preserve exact user-drawn direction (avoid arbitrary 180-deg flip when slightly nudging an endpoint!)
    const fwdKey = fwd.map((p, idx) =>
        `${p.x.toFixed(2)},${p.y.toFixed(2)},${p.kind === 'corner' ? 1 : 0},${idx < n - 1 ? (p.shadeAfter ? 1 : 0) : 0}`
    ).join(';');
    return { stroke: { pts: fwd }, canonKey: fwdKey };
}

function otherSegsSigInBox(otherSegs, box, pad) {
    if (!otherSegs || otherSegs.length === 0 || !box || box[0] > box[2]) return '0';
    const x0 = box[0] - pad, y0 = box[1] - pad, x1 = box[2] + pad, y1 = box[3] + pad;
    const hp = [0x811c9dc5, 0x811c9dc5];
    let cnt = 0;
    for (let i = 0; i < otherSegs.length; i++) {
        const s = otherSegs[i];
        if (s.maxX < x0 || s.minX > x1 || s.maxY < y0 || s.minY > y1) continue;
        cnt++;
        _hashMixF64(hp, s.ax); _hashMixF64(hp, s.ay); _hashMixF64(hp, s.bx); _hashMixF64(hp, s.by);
    }
    return cnt === 0 ? '0' : `${cnt}_${hp[0].toString(16)}_${hp[1].toString(16)}`;
}

// Local 1:1 High-Res ROI Skeleton Extraction for Guided Strokes on Downsampled Full-Page Scans (workToOrig > 1.55)
function getOrBuildLocalRoiForGuidedStroke(entry, userStroke, searchR, hairSens) {
    const { rawRgba, origW, origH, tier0 } = entry;
    if (!rawRgba || tier0.workToOrig <= 1.55 || searchR <= 0.01) return null;
    const ptsU = userStroke.pts;
    if (!ptsU || ptsU.length < 2) return null;
    let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
    for (let i = 0; i < ptsU.length; i++) {
        const x = ptsU[i].x, y = ptsU[i].y;
        if (x < minX) minX = x; if (x > maxX) maxX = x;
        if (y < minY) minY = y; if (y > maxY) maxY = y;
    }
    const pad = Math.max(96, Math.round(searchR * 3.5));
    // Quantize ROI bounds to 64px grid so nudging a guide point hits the cached local high-res ROI instantly!
    const q = 64;
    const ox0 = Math.max(0, Math.floor((minX - pad) / q) * q);
    const oy0 = Math.max(0, Math.floor((minY - pad) / q) * q);
    const ox1 = Math.min(origW, Math.ceil((maxX + pad) / q) * q);
    const oy1 = Math.min(origH, Math.ceil((maxY + pad) / q) * q);
    const rw = ox1 - ox0, rh = oy1 - oy0;
    if (rw < 48 || rh < 48) return null;
    const localMaxDim = 960;
    // Only worthwhile if local resolution is meaningfully sharper than global tier0
    const localScale = Math.max(rw, rh) > localMaxDim ? (Math.max(rw, rh) / localMaxDim) : 1.0;
    if (localScale >= tier0.workToOrig * 0.80) return null;

    const roiKey = `${ox0}_${oy0}_${ox1}_${oy1}_${hairSens}`;
    if (!entry.localRoiCache) entry.localRoiCache = new Map();
    if (entry.localRoiCache.has(roiKey)) return entry.localRoiCache.get(roiKey);

    const subRgba = new Uint8ClampedArray(rw * rh * 4);
    const srcStride = origW * 4, dstStride = rw * 4;
    for (let y = 0; y < rh; y++) {
        const sOff = (oy0 + y) * srcStride + ox0 * 4;
        subRgba.set(rawRgba.subarray(sOff, sOff + dstStride), y * dstStride);
    }
    const localCfgBase = createDefaultV25Config();
    localCfgBase.workSize = Math.max(rw, rh) > localMaxDim ? localMaxDim : 0;
    localCfgBase.plateMargin = 0;
    const noopProgress = () => {};
    const localTier0 = extractPaperInkAndMaskV25(subRgba, rw, rh, localCfgBase, noopProgress, hairSens, { isLocalRoi: true, forcedPolarity: tier0.polarity });
    const localCfg = buildConfigForTier0(localTier0);
    const { nodes, edges, nodeRadii } = extractSkeletonGraph(localTier0.mask2, localTier0.edt2, localTier0.W2, localTier0.H2, localTier0.S, localCfg);
    const { strokeObjs } = disentangleCrossingsPreSnap(nodes, edges, nodeRadii, localTier0.edt2, localTier0.fg2Raw, localTier0.ridge2, localTier0.mask2, localTier0.W2, localTier0.H2, localTier0.S, localCfg);
    localTier0.skelGraph = buildSkelRoutingGraph(nodes, edges, nodeRadii, strokeObjs, localTier0, 1.2);
    const roiPack = { ox0, oy0, rw, rh, localTier0 };
    lruSet(entry.localRoiCache, roiKey, roiPack, 16);
    return roiPack;
}

function traceGuidedStrokeHighResAware(entry, canonEntries, selfIdx, searchR, breakZonesOrig, globalBreakZones, exploredBoxGlobal, hairSens) {
    const { tier0 } = entry;
    const st = canonEntries[selfIdx].stroke;
    const invS = 1.0 / tier0.workToOrig, rx0 = tier0.roi[0], ry0 = tier0.roi[1];
    const roiPack = getOrBuildLocalRoiForGuidedStroke(entry, st, searchR, hairSens);
    if (!roiPack) {
        const otherSegsG = buildOtherChainsInteriorSegs(canonEntries, selfIdx, invS, rx0, ry0);
        return traceSingleGuidedStroke(st, tier0, searchR, globalBreakZones, exploredBoxGlobal, otherSegsG);
    }
    const { ox0, oy0, localTier0 } = roiPack;
    const locInvS = 1.0 / localTier0.workToOrig;
    const shiftStrokeToLocal = (s) => ({
        pts: s.pts.map(p => ({ x: p.x - ox0, y: p.y - oy0, kind: p.kind, shadeAfter: p.shadeAfter }))
    });
    const localCanon = canonEntries.map(c => ({ stroke: shiftStrokeToLocal(c.stroke), canonKey: c.canonKey }));
    const localOtherSegs = buildOtherChainsInteriorSegs(localCanon, selfIdx, locInvS, localTier0.roi[0], localTier0.roi[1]);
    const localBreakZones = (breakZonesOrig || [])
        .map(b => [(b[0] - ox0) * locInvS - localTier0.roi[0], (b[1] - oy0) * locInvS - localTier0.roi[1], b[2] * locInvS])
        .filter(b => b[0] + b[2] >= 0 && b[0] - b[2] <= localTier0.W && b[1] + b[2] >= 0 && b[1] - b[2] <= localTier0.H);
    const localExplored = [Infinity, Infinity, -Infinity, -Infinity];
    const locRes = traceSingleGuidedStroke(localCanon[selfIdx].stroke, localTier0, searchR, localBreakZones, localExplored, localOtherSegs);
    if (localExplored[0] <= localExplored[2]) {
        const toGlobalW = (lx, ly) => [
            ((lx + localTier0.roi[0]) * localTier0.workToOrig + ox0) * invS - rx0,
            ((ly + localTier0.roi[1]) * localTier0.workToOrig + oy0) * invS - ry0
        ];
        const p0 = toGlobalW(localExplored[0], localExplored[1]);
        const p1 = toGlobalW(localExplored[2], localExplored[3]);
        expandBBoxRect(exploredBoxGlobal, p0[0], p0[1], p1[0], p1[1]);
    }
    if (!locRes || !locRes.pts || locRes.pts.length < 2) {
        const otherSegsG = buildOtherChainsInteriorSegs(canonEntries, selfIdx, invS, rx0, ry0);
        return traceSingleGuidedStroke(st, tier0, searchR, globalBreakZones, exploredBoxGlobal, otherSegsG);
    }
    const mapPtW = (p) => [
        ((p[0] + localTier0.roi[0]) * localTier0.workToOrig + ox0) * invS - rx0,
        ((p[1] + localTier0.roi[1]) * localTier0.workToOrig + oy0) * invS - ry0
    ];
    const mappedPts = locRes.pts.map(mapPtW);
    const resamp = resamplePolylineWithAux(mappedPts, locRes.bridgeMask, locRes.priorMode, 0.5);
    const scaleRad = localTier0.workToOrig * invS;
    const mappedCorners = (locRes.forcedCorners || []).map(mapPtW);
    const mappedSup = (locRes.suppressWindows || []).map(w => {
        const mp = mapPtW([w[0], w[1]]);
        return [mp[0], mp[1], Math.max(2.5, w[2] * scaleRad)];
    });
    return {
        pts: resamp.pts, bridgeMask: resamp.mask, priorMode: resamp.prior,
        forcedCorners: mappedCorners, suppressWindows: mappedSup,
        isGuided: true, closed: false, startJunc: false, startR: 1.0, endJunc: false, endR: 1.0
    };
}

function solveDocIncremental(docId, jobId, params) {
    const entry = docCache.get(docId);
    if (!entry) throw new Error('Document not initialized in worker.');
    const t0 = performance.now();
    const { tier0, cfg } = entry;
    const { strokes = [], breaks = [], searchR = 22, breakR = 11, fitErr = 0.9, solveMode = 'auto_guide' } = params;
    const hairSens = (typeof params?.hairSens === 'number' && Number.isFinite(params.hairSens)) ? clamp(params.hairSens, -50, 100) : 0;
    const invS = 1.0 / tier0.workToOrig;
    const guideTolW = searchR * invS;
    const defaultBreakRadOrig = clamp((typeof breakR === 'number' && Number.isFinite(breakR)) ? breakR : Math.max(2.5, 0.5 * searchR), 1.0, 60.0);
    // Use per-break stored radius `b.r` (falling back to defaultBreakRadOrig for legacy saved projects);
    // sort canonically so insertion order never alters routing, carving, or cache keys.
    const breakZonesOrig = (breaks || [])
        .filter(b => b && Number.isFinite(Number(b.x)) && Number.isFinite(Number(b.y)))
        .map(b => {
            const rOrig = (b.r !== undefined && b.r !== null && Number.isFinite(Number(b.r)))
                ? clamp(Number(b.r), 1.0, 60.0)
                : defaultBreakRadOrig;
            return [Number(b.x), Number(b.y), rOrig];
        })
        .sort((a, b) => (a[0] - b[0]) || (a[1] - b[1]) || (a[2] - b[2]));
    const breakZones = breakZonesOrig.map(b => [b[0] * invS - tier0.roi[0], b[1] * invS - tier0.roi[1], b[2] * invS]);
    const breaksHash = breakZones.length > 0
        ? fnv1aHash(breakZones.map(b => `${b[0].toFixed(2)},${b[1].toFixed(2)},${b[2].toFixed(2)}`).join(';'))
        : '0';
    const fitErrWork = clamp(fitErr, 0.20, 12.0);
    const shadeEdgeErrWork = clamp(0.60 * fitErrWork, 0.15, 7.2);

    const progress = (pct, msg) => self.postMessage({ type: 'progress', docId, jobId, pct, message: msg });

    if (solveMode === 'guide_only' && (!strokes || strokes.every(st => !st || !st.pts || st.pts.length < 2))) {
        progress(100, 'Guide Only: place keypoints on the canvas to trace specific strokes.');
        self.postMessage({ type: 'result', docId, jobId, result: { hairPaths: [], shadePaths: [] }, stats: { elapsedMs: 0, hairCount: 0, shadeCount: 0, t1Hits: 0, t1Computed: 0 } });
        return;
    }

    // --- TIER 1: Order-Invariant Incremental Per-Stroke Guided SE(2) Cache ---
    // Canonicalize each stroke's traversal direction and sort strokes by canonical key so output depends
    // strictly on final positions & connectivity, never on the order in which points/strokes were added.
    const canonEntries = [];
    for (let i = 0; i < strokes.length; i++) {
        const c = canonicalizeUserStroke(strokes[i]);
        if (c) canonEntries.push(c);
    }
    canonEntries.sort((a, b) => (a.canonKey < b.canonKey ? -1 : (a.canonKey > b.canonKey ? 1 : 0)));

    let t1Hits = 0, t1Computed = 0;
    const guidedObjs = [];
    const guidedHashes = [];
    const activeBaseKeys = [];
    for (let i = 0; i < canonEntries.length; i++) {
        const { canonKey } = canonEntries[i];
        const baseKey = fnv1aHash(`${searchR.toFixed(2)}|${canonKey}`);
        activeBaseKeys.push(baseKey);
        const otherSegsGlobal = buildOtherChainsInteriorSegs(canonEntries, i, invS, tier0.roi[0], tier0.roi[1]);
        const recCached = entry.guidedStrokeCache.get(baseKey);
        let hitObj = undefined, localBreakSig = '0', localCrossSig = '0';
        if (recCached) {
            const curLocalBreaks = filterBreakZonesByBox(breakZones, recCached.exploredBox[0], recCached.exploredBox[1], recCached.exploredBox[2], recCached.exploredBox[3]);
            const curSig = breakZonesSig(curLocalBreaks);
            const curCrossSig = otherSegsSigInBox(otherSegsGlobal, recCached.exploredBox, Math.max(guideTolW, 6.0));
            if (curSig === recCached.localBreakSig && curCrossSig === recCached.localCrossSig) {
                hitObj = recCached.obj;
                localBreakSig = curSig;
                localCrossSig = curCrossSig;
                t1Hits++;
            }
        }
        if (hitObj === undefined) {
            t1Computed++;
            progress(20 + Math.min(35, t1Computed * 10), `Tier 1 (Incremental): Routing guided stroke #${i + 1} (high-res topology)...`);
            const exploredBox = [Infinity, Infinity, -Infinity, -Infinity];
            hitObj = traceGuidedStrokeHighResAware(entry, canonEntries, i, searchR, breakZonesOrig, breakZones, exploredBox, hairSens);
            const curLocalBreaks = filterBreakZonesByBox(breakZones, exploredBox[0], exploredBox[1], exploredBox[2], exploredBox[3]);
            localBreakSig = breakZonesSig(curLocalBreaks);
            localCrossSig = otherSegsSigInBox(otherSegsGlobal, exploredBox, Math.max(guideTolW, 6.0));
            entry.guidedStrokeCache.set(baseKey, { obj: hitObj, exploredBox, localBreakSig, localCrossSig });
        }
        guidedHashes.push(`${baseKey}_${localBreakSig}_${localCrossSig}`);
        if (hitObj) guidedObjs.push(hitObj);
    }
    if (entry.guidedStrokeCache.size > 128) {
        const activeSet = new Set(activeBaseKeys);
        for (const k of entry.guidedStrokeCache.keys()) if (!activeSet.has(k)) entry.guidedStrokeCache.delete(k);
    }

    // --- TIER 2: Merge + v25 Stage 3C/3D/3E Bridging (Exact SE(2) Pair Memoization) + Exact Per-Stroke Width Cache ---
    const t2Key = `${solveMode}|${searchR.toFixed(2)}|${breaksHash}|${guidedHashes.join(',')}`;
    let t2 = entry.tier2Cache;
    if (!t2 || t2.key !== t2Key) {
        progress(58, `Tier 2: Merging topology (${solveMode === 'guide_only' ? 'Guide Only' : 'Auto + Guide'}, ${t1Hits} cached / ${t1Computed} traced) & v25 bridging...`);
        const baseCarved = (solveMode === 'guide_only')
            ? []
            : carveStrokesWithBreakZones(entry.baseAutoStrokes, breakZones);
        const guidedCarved = carveStrokesWithBreakZones(guidedObjs, breakZones);
        const mergedPreSnap = (solveMode === 'guide_only')
            ? guidedCarved
            : mergeGuidedWithAutoBaseline(baseCarved, guidedCarved, guideTolW);
        const bridged = applyEndpointSnapBridging(mergedPreSnap, tier0, cfg, breakZones, entry.se2GeoCache);

        progress(70, `Tier 2: Profiling stroke widths & estimating slant (${bridged.length} strokes)...`);
        const records = [];
        for (const st of bridged) {
            if (!st.pts || st.pts.length < 2) continue;
            const geomKey = hashStrokeGeomExact(st);
            let prof = entry.profileCache.get(geomKey);
            if (!prof || !strokeGeomEquals(prof, st)) {
                const res = resamplePolylineWithAux(st.pts, st.bridgeMask, st.priorMode, cfg.resampleStep);
                if (res.pts.length < 4) {
                    prof = {
                        tooShort: true, srcClosed: !!st.closed,
                        srcPts: st.pts.map(p => [p[0], p[1]]), srcMask: Uint8Array.from(st.bridgeMask), srcPrior: Int8Array.from(st.priorMode)
                    };
                } else {
                    const closed = !!(st.closed || hypot(res.pts[0][0] - res.pts[res.pts.length - 1][0], res.pts[0][1] - res.pts[res.pts.length - 1][1]) < 1.5);
                    const { T, N } = smoothTangentsNormals(res.pts, closed, 5.0, cfg.resampleStep);
                    const wp = profileStrokeWidths(res.pts, res.mask, N, tier0.fg2, tier0.W2, tier0.H2, entry.junctionInfo, cfg, tier0.maxU, tier0.juncHash, tier0.juncMaxR);
                    prof = {
                        tooShort: false, geomKey, srcClosed: !!st.closed,
                        srcPts: st.pts.map(p => [p[0], p[1]]), srcMask: Uint8Array.from(st.bridgeMask), srcPrior: Int8Array.from(st.priorMode),
                        pts: res.pts, closed, T, N, wL: wp.wL, wR: wp.wR, uPeak: wp.uPeak, masked: wp.masked,
                        cleanL: wp.cleanL, cleanR: wp.cleanR, priorMode: res.prior
                    };
                }
                lruSet(entry.profileCache, geomKey, prof, 2048);
            }
            if (prof.tooShort) continue;
            records.push({
                geomKey: prof.geomKey, pts: prof.pts, closed: prof.closed, T: prof.T, N: prof.N,
                wL: prof.wL, wR: prof.wR, uPeak: prof.uPeak, masked: prof.masked,
                cleanL: prof.cleanL, cleanR: prof.cleanR, priorMode: prof.priorMode,
                forcedCorners: st.forcedCorners || [], suppressWindows: st.suppressWindows || [], isGuided: !!st.isGuided
            });
        }
        let wHairBase, domSlant;
        // Reuse Tier 0 global autoMetrics so nudging a local guide point NEVER causes global butterfly-effect shifts!
        if (entry.autoMetrics) {
            wHairBase = entry.autoMetrics.wHairBase;
            domSlant = entry.autoMetrics.domSlant;
        } else {
            wHairBase = estimateHairlineBaselineWidth(records);
            domSlant = estimateDominantSlant(records, wHairBase, cfg);
        }
        t2 = { key: t2Key, records, wHairBase, domSlant };
        entry.tier2Cache = t2;
    } else {
        progress(72, 'Tier 2: Cache hit! Jumping directly to Stage 4/5 curve optimization...');
    }

    // --- TIER 3: Stage 4 (Exact 2-Level Cached Fairing & B-Splines) + Stage 4B + Stage 5 (Exact Curve Fit Cache) ---
    progress(80, 'Tier 3: Stage 4 shade-hairline splitting & exact B-spline width fitting...');
    const allHairs = [], allShades = [];
    for (const rec of t2.records) {
        const sp = detectShadeIntervalsAndSplit(rec, t2.domSlant, t2.wHairBase, tier0, entry.junctionInfo, cfg, fitErrWork, entry);
        for (const h of sp.hairlines) allHairs.push(h);
        for (const s of sp.shades) allShades.push(s);
    }

    stage4BLinkShadeTips(allHairs, allShades, tier0, cfg, breakZones);

    progress(90, `Tier 3: Stage 5 minimal-node G1/soft-G2 Bezier fitting (${allHairs.length} hairlines, ${allShades.length} shades)...`);
    const offsetXY = [tier0.roi[0], tier0.roi[1]];
    const w2o = tier0.workToOrig;
    const scaleChain = (segs) => segs.map(b => b.map(p => [p[0] * w2o, p[1] * w2o]));

    const hairPaths = [];
    for (const hItem of allHairs) {
        if (hItem.preSegs && hItem.preSegs.length > 0) {
            const shifted = enforceChainC0(hItem.preSegs.map(b => b.map(p => [p[0] + offsetXY[0], p[1] + offsetXY[1]])), false);
            hairPaths.push(scaleChain(shifted));
            continue;
        }
        let hPts = hItem.pts;
        if (hPts.length < 3) continue;
        if (tier0.roughPaper && hPts.length >= 32) {
            let rChk = resamplePolyline(hPts, cfg.resampleStep);
            const aChk = turningAnglesAtScale(rChk, Math.max(2, Math.round(2.5 / cfg.resampleStep)));
            const lim = Math.min(Math.round(12.0 / cfg.resampleStep), rChk.length >> 2);
            if (!hItem.linkedStart && lim > 3) {
                let pk = 0, pa = -1; for (let k = 0; k < lim; k++) if (aChk[k] > pa) { pa = aChk[k]; pk = k; }
                if (pa >= 105.0 && pk >= 3) rChk = rChk.slice(pk);
            }
            if (!hItem.linkedEnd && rChk.length >= 24) {
                const a2 = turningAnglesAtScale(rChk, Math.max(2, Math.round(2.5 / cfg.resampleStep)));
                const lim2 = Math.min(Math.round(12.0 / cfg.resampleStep), rChk.length >> 2);
                const off = rChk.length - lim2;
                let pk = 0, pa = -1; for (let k = 0; k < lim2; k++) if (a2[off + k] > pa) { pa = a2[off + k]; pk = k; }
                if (pa >= 105.0 && (lim2 - pk) >= 3) rChk = rChk.slice(0, off + pk + 1);
            }
            hPts = rChk;
        }
        const tsStr = hItem.tStart ? `${hItem.tStart[0]},${hItem.tStart[1]}` : '';
        const teStr = hItem.tEnd ? `${hItem.tEnd[0]},${hItem.tEnd[1]}` : '';
        const hFitKey = `H|${hashPtsExact(hPts)}|${fitErrWork}|${tsStr}|${teStr}|${hashCornersAndWindows(hItem.forcedCorners, hItem.suppressWindows)}|${hItem.isGuided ? 1 : 0}|${offsetXY[0]},${offsetXY[1]}`;
        let hBeziers = entry.stage5FitCache.get(hFitKey);
        if (!hBeziers) {
            hBeziers = fitPolylineMinimalG1(hPts, cfg, offsetXY, {
                detectCorners: true, maxErrOverride: fitErrWork,
                clampTStart: hItem.tStart, clampTEnd: hItem.tEnd,
                forcedCorners: hItem.forcedCorners, suppressWindows: hItem.suppressWindows, isGuided: !!hItem.isGuided
            }).beziers;
            lruSet(entry.stage5FitCache, hFitKey, hBeziers, 4096);
        }
        if (hBeziers.length > 0) hairPaths.push(scaleChain(hBeziers));
    }

    const shadePaths = [];
    for (const sh of allShades) {
        // Per-shade adaptive edge tolerance cap (<= 22% of max shade width) prevents thin shades from collapsing at high Curve Fit Error
        const shEdgeErr = Math.min(shadeEdgeErrWork, Math.max(0.20, 0.22 * (sh.maxWidth || 3.0)));
        const cTS = sh.featherStart ? sh.tSplit : null;
        const cTE = sh.featherEnd ? sh.tMerge : null;
        const sTStr = cTS ? `${cTS[0]},${cTS[1]}` : '';
        const sEStr = cTE ? `${cTE[0]},${cTE[1]}` : '';
        const lKey = `S|${hashPtsExact(sh.left)}|${shEdgeErr}|${sTStr}|${sEStr}|${offsetXY[0]},${offsetXY[1]}`;
        let lBeziers = entry.stage5FitCache.get(lKey);
        if (!lBeziers) {
            lBeziers = fitPolylineMinimalG1(sh.left, cfg, offsetXY, {
                detectCorners: false, maxErrOverride: shEdgeErr, applySmoothing: false,
                clampTStart: cTS, clampTEnd: cTE
            }).beziers;
            lruSet(entry.stage5FitCache, lKey, lBeziers, 4096);
        }
        const rKey = `S|${hashPtsExact(sh.right)}|${shEdgeErr}|${sTStr}|${sEStr}|${offsetXY[0]},${offsetXY[1]}`;
        let rBeziers = entry.stage5FitCache.get(rKey);
        if (!rBeziers) {
            rBeziers = fitPolylineMinimalG1(sh.right, cfg, offsetXY, {
                detectCorners: false, maxErrOverride: shEdgeErr, applySmoothing: false,
                clampTStart: cTS, clampTEnd: cTE
            }).beziers;
            lruSet(entry.stage5FitCache, rKey, rBeziers, 4096);
        }
        if (lBeziers.length > 0 && rBeziers.length > 0) {
            const left = scaleChain(lBeziers), right = scaleChain(rBeziers);
            const pSp = [(sh.spinePts[0][0] + offsetXY[0]) * w2o, (sh.spinePts[0][1] + offsetXY[1]) * w2o];
            const pMg = [(sh.spinePts[sh.spinePts.length - 1][0] + offsetXY[0]) * w2o, (sh.spinePts[sh.spinePts.length - 1][1] + offsetXY[1]) * w2o];
            const shiftStart = (seg, pNew) => { const dx = pNew[0] - seg[0][0], dy = pNew[1] - seg[0][1]; seg[0] = pNew.slice(); seg[1] = [seg[1][0] + dx, seg[1][1] + dy]; };
            const shiftEnd = (seg, pNew) => { const dx = pNew[0] - seg[3][0], dy = pNew[1] - seg[3][1]; seg[3] = pNew.slice(); seg[2] = [seg[2][0] + dx, seg[2][1] + dy]; };
            shiftStart(left[0], pSp); shiftStart(right[0], pSp);
            shiftEnd(left[left.length - 1], pMg); shiftEnd(right[right.length - 1], pMg);
            enforceChainC0(left, false); enforceChainC0(right, false);
            shadePaths.push({ left, right });
        }
    }

    const elapsedMs = Math.round(performance.now() - t0);
    progress(100, `Done in ${elapsedMs} ms (${hairPaths.length} hairlines, ${shadePaths.length} shades).`);
    self.postMessage({
        type: 'result', docId, jobId,
        result: { hairPaths, shadePaths },
        stats: { elapsedMs, hairCount: hairPaths.length, shadeCount: shadePaths.length, t1Hits, t1Computed }
    });
}

function runTier0ExtractionForDoc(docId, jobId, rgba, origW, origH, params) {
    const t0 = performance.now();
    const workSize = (typeof params?.workSize === 'number' && Number.isFinite(params.workSize)) ? params.workSize : 1400;
    const hairSens = (typeof params?.hairSens === 'number' && Number.isFinite(params.hairSens)) ? clamp(params.hairSens, -50, 100) : 0;
    const tier0Key = `${workSize}|${hairSens}`;
    const cfgBase = createDefaultV25Config();
    cfgBase.workSize = workSize;
    const progress = (pct, text) => self.postMessage({ type: 'progress', docId, jobId, pct, message: text });

    const tier0 = extractPaperInkAndMaskV25(rgba, origW, origH, cfgBase, progress, hairSens);
    const cfg = buildConfigForTier0(tier0);

    progress(48, `Stage 2/5: Extracting & reducing 2x skeleton graph (${tier0.consensusWinner})...`);
    const { nodes, edges, nodeRadii } = extractSkeletonGraph(tier0.mask2, tier0.edt2, tier0.W2, tier0.H2, tier0.S, cfg);

    progress(55, `Stage 3/5: Disentangling crossings & bowties (${edges.size} edges)...`);
    const { strokeObjs, junctionInfo } = disentangleCrossingsPreSnap(nodes, edges, nodeRadii, tier0.edt2, tier0.fg2Raw, tier0.ridge2, tier0.mask2, tier0.W2, tier0.H2, tier0.S, cfg);

    const juncHash = new SpatialHash2D(12.0);
    let juncMaxR = 0;
    for (let j = 0; j < junctionInfo.length; j++) {
        juncHash.add(junctionInfo[j][0], junctionInfo[j][1], j);
        if (junctionInfo[j][2] > juncMaxR) juncMaxR = junctionInfo[j][2];
    }
    tier0.juncHash = juncHash;
    tier0.juncMaxR = juncMaxR;
    tier0.skelGraph = buildSkelRoutingGraph(nodes, edges, nodeRadii, strokeObjs, tier0, 1.2);
    let autoMetrics = null;
    if (strokeObjs.length > 0) {
        const autoRecs = [];
        for (const st of strokeObjs) {
            const res = resamplePolylineWithAux(st.pts, st.bridgeMask, st.priorMode, cfg.resampleStep);
            if (res.pts.length < 4) continue;
            const closed = !!(st.closed || hypot(res.pts[0][0] - res.pts[res.pts.length - 1][0], res.pts[0][1] - res.pts[res.pts.length - 1][1]) < 1.5);
            const { T, N } = smoothTangentsNormals(res.pts, closed, 5.0, cfg.resampleStep);
            const wp = profileStrokeWidths(res.pts, res.mask, N, tier0.fg2, tier0.W2, tier0.H2, junctionInfo, cfg, tier0.maxU, juncHash, juncMaxR);
            autoRecs.push({ pts: res.pts, closed, T, N, wL: wp.wL, wR: wp.wR, uPeak: wp.uPeak, masked: wp.masked });
        }
        if (autoRecs.length > 0) {
            const wHairBase = estimateHairlineBaselineWidth(autoRecs);
            const domSlant = estimateDominantSlant(autoRecs, wHairBase, cfg);
            autoMetrics = { wHairBase, domSlant };
        }
    }
    docCache.set(docId, {
        rawRgba: rgba, origW, origH, tier0Key,
        tier0, cfg, baseAutoStrokes: strokeObjs, junctionInfo, autoMetrics,
        guidedStrokeCache: new Map(), localRoiCache: new Map(), tier2Cache: null,
        se2GeoCache: new Map(), profileCache: new Map(),
        stage4Cache: new Map(), stage4MasterCache: new Map(),
        stage4SpineCache: new Map(), stage4SplineCache: new Map(),
        stage5FitCache: new Map()
    });
    const initMs = Math.round(performance.now() - t0);
    progress(60, `Tier 0 cached (${initMs} ms, ${tier0.W}x${tier0.H}, ${strokeObjs.length} base strokes). Running curve fit...`);
}

self.onmessage = (ev) => {
    const msg = ev.data;
    if (!msg) return;
    try {
        if (msg.type === 'initDoc') {
            const { docId, jobId, rgbaBuffer, origW, origH, params } = msg;
            const rgba = new Uint8ClampedArray(rgbaBuffer);
            runTier0ExtractionForDoc(docId, jobId, rgba, origW, origH, params || {});
            solveDocIncremental(docId, jobId, params || {});
        } else if (msg.type === 'reextractDoc' || msg.type === 'solveDoc') {
            const entry = docCache.get(msg.docId);
            if (!entry) throw new Error('Document not initialized in worker.');
            const params = msg.params || {};
            const workSize = (typeof params.workSize === 'number' && Number.isFinite(params.workSize)) ? params.workSize : 1400;
            const hairSens = (typeof params.hairSens === 'number' && Number.isFinite(params.hairSens)) ? clamp(params.hairSens, -50, 100) : 0;
            const wantedKey = `${workSize}|${hairSens}`;
            if (msg.type === 'reextractDoc' || entry.tier0Key !== wantedKey) {
                runTier0ExtractionForDoc(msg.docId, msg.jobId, entry.rawRgba, entry.origW, entry.origH, params);
            }
            solveDocIncremental(msg.docId, msg.jobId, params);
        } else if (msg.type === 'disposeDoc') {
            docCache.delete(msg.docId);
        }
    } catch (err) {
        self.postMessage({ type: 'error', docId: msg.docId, jobId: msg.jobId, error: String(err && err.stack ? err.stack : err) });
    }
};

