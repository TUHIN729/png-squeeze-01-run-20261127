'use strict';
/*
 * Squeeze — adaptive palette + optimal-parse DEFLATE PNG optimizer.
 *
 * Entry for make.fun bounty png-squeeze-01-run-20261127
 * ("Squeeze screenshots into the smallest PNG, 27 November 2026").
 *
 * Reads /input/<id>/image.png (1280x720 RGBA screenshots) and writes
 * /output/<id>/image.png — pixel-exact, losslessly, as small as possible.
 *
 * Pipeline per image:
 *   1. Decode the stored PNG (colour type 6, unfiltered rows).
 *   2. Pick the smallest exact representation: grey (type 0), palette
 *      (type 3 + tRNS), grey+alpha (type 4), RGB (type 2) or RGBA (type 6).
 *   3. Choose the best PNG row filter per image from 5 candidates
 *      (one fixed filter for the whole image, or per-row picks by
 *      entropy), ranked by the entry's own optimal-parse cost on the
 *      first quarter of rows. A single fixed filter often wins: it
 *      keeps filtered bytes consistent across rows, which the LZ77
 *      stage exploits with long cross-row matches.
 *   4. Compress the filtered stream with a hand-written zopfli-style
 *      optimal-parsing DEFLATE encoder: LZ77 hash chains (fixed probe
 *      budget), dynamic-programming parse, two cost-model iterations
 *      (fixed Huffman, then dynamic Huffman), length-limited Huffman
 *      codes via package-merge, one dynamic block per 256 KiB chunk,
 *      zlib wrapper.
 *
 * Determinism: no clock, no randomness, no environment-dependent
 * variation. Every budget is a fixed count. Same input always yields
 * byte-identical output.
 *
 * Plain JavaScript only; Node 22+ runs this file as-is.
 * Node built-in modules only (fs, path, zlib for DECODING inputs).
 */

const fs = require('node:fs');
const path = require('node:path');
const zlib = require('node:zlib');

/* ------------------------------------------------------------------ */
/* DEFLATE tables                                                      */
/* ------------------------------------------------------------------ */

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
  35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
  3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
  257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289,
  16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
  7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const CLEN_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2,
  14, 1, 15];

/* length -> (code, extra bits), built once at load. */
const LEN_CODE = new Uint16Array(259); /* codes run 257..285: need 16 bits */
const LEN_EXT = new Uint8Array(259);
for (let c = 0; c < 29; c++) {
  const base = LEN_BASE[c];
  const next = c + 1 < 29 ? LEN_BASE[c + 1] : 259;
  const count = Math.min(1 << LEN_EXTRA[c], next - base);
  for (let k = 0; k < count; k++) {
    LEN_CODE[base + k] = 257 + c;
    LEN_EXT[base + k] = LEN_EXTRA[c];
  }
}
/* distance -> (code, extra bits). */
const DIST_CODE = new Uint8Array(32769);
const DIST_EXT = new Uint8Array(32769);
for (let c = 0; c < 30; c++) {
  const base = DIST_BASE[c];
  const next = c + 1 < 30 ? DIST_BASE[c + 1] : 32769;
  const count = Math.min(1 << DIST_EXTRA[c], next - base);
  for (let k = 0; k < count; k++) {
    DIST_CODE[base + k] = c;
    DIST_EXT[base + k] = DIST_EXTRA[c];
  }
}

/* Fixed Huffman code lengths (first cost-model iteration). */
const FIXED_LIT_LEN = new Uint8Array(286);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 286; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

/* ------------------------------------------------------------------ */
/* Checksums                                                           */
/* ------------------------------------------------------------------ */

const CRC_TABLE = new Int32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xEDB88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c;
}
function crc32(buf, start, end) {
  let c = 0xFFFFFFFF;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xFF] ^ (c >>> 8);
  return (c ^ 0xFFFFFFFF) >>> 0;
}

function adler32(data) {
  const MOD = 65521;
  const NMAX = 5552;
  let a = 1;
  let b = 0;
  let i = 0;
  const n = data.length;
  while (i < n) {
    const end = Math.min(i + NMAX, n);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= MOD;
    b %= MOD;
  }
  return (((b << 16) | a) >>> 0);
}

/* ------------------------------------------------------------------ */
/* PNG decoding (input: 8-bit, colour type 6)                          */
/* ------------------------------------------------------------------ */

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p - a < 0 ? a - p : p - a;
  const pb = p - b < 0 ? b - p : p - b;
  const pc = p - c < 0 ? c - p : p - c;
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

function decodePNG(buf) {
  if (buf.length < 8 ||
      buf[0] !== 0x89 || buf[1] !== 0x50 || buf[2] !== 0x4E || buf[3] !== 0x47 ||
      buf[4] !== 0x0D || buf[5] !== 0x0A || buf[6] !== 0x1A || buf[7] !== 0x0A) {
    throw new Error('not a PNG');
  }
  let pos = 8;
  let width = 0;
  let height = 0;
  let bitDepth = 0;
  let colorType = 0;
  const idatParts = [];
  while (pos + 8 <= buf.length) {
    const len = buf.readUInt32BE(pos);
    const type = buf.toString('ascii', pos + 4, pos + 8);
    const dataStart = pos + 8;
    if (dataStart + len > buf.length) throw new Error('truncated chunk');
    if (type === 'IHDR') {
      width = buf.readUInt32BE(dataStart);
      height = buf.readUInt32BE(dataStart + 4);
      bitDepth = buf[dataStart + 8];
      colorType = buf[dataStart + 9];
    } else if (type === 'IDAT') {
      idatParts.push(buf.subarray(dataStart, dataStart + len));
    } else if (type === 'IEND') {
      break;
    }
    pos = dataStart + len + 4;
  }
  if (width === 0 || height === 0) throw new Error('missing IHDR');
  if (bitDepth !== 8 || colorType !== 6) {
    throw new Error('unsupported input: bitDepth ' + bitDepth +
      ' colorType ' + colorType);
  }
  const raw = zlib.inflateSync(Buffer.concat(idatParts));
  const bpp = 4;
  const stride = width * bpp;
  const need = height * (stride + 1);
  if (raw.length < need) throw new Error('short IDAT data');
  const pixels = new Uint8Array(width * height * bpp);
  let src = 0;
  for (let y = 0; y < height; y++) {
    const filter = raw[src++];
    const rowStart = y * stride;
    const prevStart = rowStart - stride;
    for (let x = 0; x < stride; x++) {
      const v = raw[src++];
      const a = x >= bpp ? pixels[rowStart + x - bpp] : 0;
      const b = y > 0 ? pixels[prevStart + x] : 0;
      const c = (x >= bpp && y > 0) ? pixels[prevStart + x - bpp] : 0;
      let pred = 0;
      if (filter === 0) pred = 0;
      else if (filter === 1) pred = a;
      else if (filter === 2) pred = b;
      else if (filter === 3) pred = (a + b) >> 1;
      else if (filter === 4) pred = paeth(a, b, c);
      else throw new Error('bad filter type ' + filter);
      pixels[rowStart + x] = (v + pred) & 0xFF;
    }
  }
  return { width, height, pixels };
}

/* ------------------------------------------------------------------ */
/* Representation choice                                               */
/* ------------------------------------------------------------------ */

function analyse(pixels, width, height) {
  const n = width * height;
  const seen = new Set();
  let allGrey = true;
  let allOpaque = true;
  for (let i = 0; i < n; i++) {
    const o = i * 4;
    const r = pixels[o];
    const g = pixels[o + 1];
    const b = pixels[o + 2];
    const a = pixels[o + 3];
    if (r !== g || g !== b) allGrey = false;
    if (a !== 255) allOpaque = false;
    if (seen.size <= 256) {
      seen.add((((r << 24) | (g << 16) | (b << 8) | a) >>> 0));
    }
  }
  const uniqueCount = seen.size;
  let type;
  if (allGrey && allOpaque) type = 0;
  else if (uniqueCount <= 256) type = 3;
  else if (allGrey) type = 4;
  else if (allOpaque) type = 2;
  else type = 6;
  return { type, uniqueCount, allGrey, allOpaque };
}

/* Build the unfiltered scanline bytes for the chosen representation. */
function buildRaw(rep, pixels, width, height) {
  const n = width * height;
  if (rep.type === 0) {
    const raw = new Uint8Array(n);
    for (let i = 0; i < n; i++) raw[i] = pixels[i * 4];
    return { raw, bpp: 1, palette: null, trns: null };
  }
  if (rep.type === 3) {
    const map = new Map();
    const palette = [];
    const alphas = [];
    const raw = new Uint8Array(n);
    for (let i = 0; i < n; i++) {
      const o = i * 4;
      const r = pixels[o];
      const g = pixels[o + 1];
      const b = pixels[o + 2];
      const a = pixels[o + 3];
      const key = (((r << 24) | (g << 16) | (b << 8) | a) >>> 0);
      let idx = map.get(key);
      if (idx === undefined) {
        idx = palette.length;
        map.set(key, idx);
        palette.push([r, g, b]);
        alphas.push(a);
      }
      raw[i] = idx;
    }
    let trns = null;
    let lastNonOpaque = -1;
    for (let i = 0; i < alphas.length; i++) {
      if (alphas[i] !== 255) lastNonOpaque = i;
    }
    if (lastNonOpaque >= 0) trns = alphas.slice(0, lastNonOpaque + 1);
    return { raw, bpp: 1, palette, trns };
  }
  if (rep.type === 4) {
    const raw = new Uint8Array(n * 2);
    for (let i = 0; i < n; i++) {
      raw[i * 2] = pixels[i * 4];
      raw[i * 2 + 1] = pixels[i * 4 + 3];
    }
    return { raw, bpp: 2, palette: null, trns: null };
  }
  if (rep.type === 2) {
    const raw = new Uint8Array(n * 3);
    for (let i = 0; i < n; i++) {
      raw[i * 3] = pixels[i * 4];
      raw[i * 3 + 1] = pixels[i * 4 + 1];
      raw[i * 3 + 2] = pixels[i * 4 + 2];
    }
    return { raw, bpp: 3, palette: null, trns: null };
  }
  return { raw: pixels, bpp: 4, palette: null, trns: null };
}

/* ------------------------------------------------------------------ */
/* Per-row filter selection                                            */
/* ------------------------------------------------------------------ */

/* Compute all 5 filtered versions of every row (versions[f] holds the
   filtered bytes of every row under filter f, without filter bytes),
   plus the per-row pick by sum-of-absolute-values (SAD). */
function allFilterVersions(raw, width, height, bpp) {
  const rowBytes = width * bpp;
  const versions = [];
  for (let f = 0; f < 5; f++) versions.push(new Uint8Array(height * rowBytes));
  const cur = new Uint8Array(rowBytes);
  const sadPick = new Uint8Array(height);
  for (let y = 0; y < height; y++) {
    const rowStart = y * rowBytes;
    const priorStart = y > 0 ? rowStart - rowBytes : -1;
    let bestFilter = 0;
    let bestCost = Infinity;
    for (let f = 0; f < 5; f++) {
      let cost = 0;
      for (let x = 0; x < rowBytes; x++) {
        const v = raw[rowStart + x];
        const a = x >= bpp ? raw[rowStart + x - bpp] : 0;
        const b = priorStart >= 0 ? raw[priorStart + x] : 0;
        const c = (x >= bpp && priorStart >= 0) ? raw[priorStart + x - bpp] : 0;
        let pred = 0;
        if (f === 1) pred = a;
        else if (f === 2) pred = b;
        else if (f === 3) pred = (a + b) >> 1;
        else if (f === 4) pred = paeth(a, b, c);
        const d = (v - pred) & 0xFF;
        cur[x] = d;
        cost += d > 127 ? 256 - d : d;
      }
      versions[f].set(cur, y * rowBytes);
      if (cost < bestCost) {
        bestCost = cost;
        bestFilter = f;
      }
    }
    sadPick[y] = bestFilter;
  }
  return { versions, sadPick };
}

/* Assemble a filtered stream (filter byte + filtered bytes per row)
   from the row versions, picking filter pickRow(y) for row y. */
function assembleFiltered(versions, width, height, bpp, pickRow) {
  const rowBytes = width * bpp;
  const out = new Uint8Array(height * (rowBytes + 1));
  for (let y = 0; y < height; y++) {
    const f = pickRow(y);
    out[y * (rowBytes + 1)] = f;
    out.set(versions[f].subarray(y * rowBytes, (y + 1) * rowBytes),
      y * (rowBytes + 1) + 1);
  }
  return out;
}

/* SAD per-row filtering (kept for the test harness's scale estimate). */
function filterRows(raw, width, height, bpp) {
  const { versions, sadPick } = allFilterVersions(raw, width, height, bpp);
  return assembleFiltered(versions, width, height, bpp, (y) => sadPick[y]);
}

/*
 * Cost estimate for a filtered sample: one optimal-parse round with
 * literal costs from dynamic Huffman lengths built from the sample's
 * own byte frequencies (length/distance costs fixed). The parse is
 * the entry's own compressor, so the estimate tracks what the real
 * encoding will cost. Used only to rank filter candidates.
 */
function estimateFilterCost(sample) {
  const freq = new Uint32Array(286);
  for (let i = 0; i < sample.length; i++) freq[sample[i]]++;
  freq[256] = 1;
  const litLens = packageMerge(freq, 15);
  for (let s = 256; s < 286; s++) litLens[s] = FIXED_LIT_LEN[s];
  const tokens = optimalParse(sample, litLens, FIXED_DIST_LEN);
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    lenCost[len] = litLens[LEN_CODE[len]] + LEN_EXT[len];
  }
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    distCost[d] = FIXED_DIST_LEN[DIST_CODE[d]] + DIST_EXT[d];
  }
  let bits = 0;
  for (let k = 0; k < tokens.isLit.length; k++) {
    if (tokens.isLit[k]) bits += litLens[tokens.a[k]];
    else bits += lenCost[tokens.a[k]] + distCost[tokens.b[k]];
  }
  return bits;
}

/*
 * Choose the best filtered stream among 5 candidates — one fixed
 * filter for the whole image (None/Sub/Up/Paeth), and per-row picks by
 * entropy — ranked by estimateFilterCost on the first quarter of rows.
 * A single fixed filter often beats per-row picks: it keeps the
 * filtered bytes consistent across rows, which the LZ77 stage then
 * exploits with long cross-row matches. Deterministic.
 */
function chooseFiltered(raw, width, height, bpp) {
  const rowBytes = width * bpp;
  const { versions, sadPick } = allFilterVersions(raw, width, height, bpp);
  const sadStream = assembleFiltered(versions, width, height, bpp,
    (y) => sadPick[y]);
  /* Global byte frequencies from the SAD stream -> log costs. */
  const freq = new Float64Array(256);
  for (let i = 0; i < sadStream.length; i++) freq[sadStream[i]]++;
  const logFreq = new Float64Array(256);
  const total = sadStream.length;
  for (let b = 0; b < 256; b++) {
    logFreq[b] = freq[b] > 0 ? -Math.log2(freq[b] / total) : 24;
  }
  const entPick = new Uint8Array(height);
  for (let y = 0; y < height; y++) {
    let best = 0;
    let bestCost = Infinity;
    for (let f = 0; f < 5; f++) {
      let cost = 0;
      const base = y * rowBytes;
      const ver = versions[f];
      for (let i = 0; i < rowBytes; i++) cost += logFreq[ver[base + i]];
      if (cost < bestCost) {
        bestCost = cost;
        best = f;
      }
    }
    entPick[y] = best;
  }
  const entStream = assembleFiltered(versions, width, height, bpp,
    (y) => entPick[y]);
  /* Rank candidates by the entry's own optimal-parse cost on three
     60-row blocks spread across the image (top, middle, bottom), so
     the sample represents the whole image instead of just its top.
     A top-only sample misranks noisy images whose top is smooth. */
  const blockRows = 60;
  const starts = [0, Math.floor(height / 2) - 30, height - blockRows];
  let bestStream = null;
  let bestCost = Infinity;
  let bestName = '';
  const candidates = [];
  /* Fixed Sub and fixed None win by keeping filtered bytes consistent
     across rows (long cross-row LZ77 matches); per-row entropy picks
     cover the cases where a single filter does not fit. Up and Paeth
     as whole-image filters never beat the entropy pick under this
     compressor's own cost model, so they are not separate candidates. */
  for (const f of [0, 1]) {
    candidates.push(['fixed' + f,
      assembleFiltered(versions, width, height, bpp, () => f)]);
  }
  candidates.push(['entropy', entStream]);
  for (const [name, stream] of candidates) {
    let cost = 0;
    for (const start of starts) {
      const off = start * (rowBytes + 1);
      const len = blockRows * (rowBytes + 1);
      cost += estimateFilterCost(stream.subarray(off, off + len));
    }
    if (cost < bestCost) {
      bestCost = cost;
      bestStream = stream;
      bestName = name;
    }
  }
  return { filtered: bestStream, strategy: bestName };
}

/* ------------------------------------------------------------------ */
/* Length-limited Huffman codes (package-merge)                        */
/* ------------------------------------------------------------------ */

/*
 * Package-merge: returns the optimal length-limited Huffman code
 * lengths for the given symbol frequencies (max length maxBits).
 * The working list is kept at 2n-2 smallest items after every merge;
 * a symbol's code length is the number of times it occurs in the
 * final list (as a leaf or inside a package).
 */
function packageMerge(freqs, maxBits) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  const m = syms.length;
  const cap = 2 * m - 2;
  /* leaves sorted by (frequency, symbol) — deterministic order. */
  const leaves = syms.map((s) => ({ f: freqs[s], syms: [s] }));
  leaves.sort((a, b) => (a.f - b.f) || (a.syms[0] - b.syms[0]));
  let cur = leaves;
  for (let iter = 0; iter < maxBits - 1; iter++) {
    /* Package: pair adjacent items; a leftover largest item passes on. */
    const packaged = [];
    for (let i = 0; i + 1 < cur.length; i += 2) {
      packaged.push({
        f: cur[i].f + cur[i + 1].f,
        syms: cur[i].syms.concat(cur[i + 1].syms),
      });
    }
    if (cur.length % 2 === 1) packaged.push(cur[cur.length - 1]);
    /* Merge packaged + leaves, sorted by weight (packaged first on ties),
       keeping the cap smallest items. */
    const merged = [];
    let a = 0;
    let b = 0;
    while (merged.length < cap && (a < packaged.length || b < leaves.length)) {
      if (b >= leaves.length) {
        merged.push(packaged[a++]);
      } else if (a >= packaged.length) {
        merged.push(leaves[b++]);
      } else if (packaged[a].f <= leaves[b].f) {
        merged.push(packaged[a++]);
      } else {
        merged.push(leaves[b++]);
      }
    }
    cur = merged;
  }
  for (const node of cur) {
    for (const s of node.syms) lengths[s]++;
  }
  return lengths;
}

/* Canonical Huffman codes from lengths; returned bit-reversed so they
   can be written LSB-first into the DEFLATE bit stream. */
function buildCodes(lengths) {
  const n = lengths.length;
  const rev = new Uint16Array(n);
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  if (maxLen === 0) return rev;
  const blCount = new Uint16Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Uint16Array(maxLen + 1);
  let code = 0;
  for (let l = 1; l <= maxLen; l++) {
    code = (code + blCount[l - 1]) << 1;
    nextCode[l] = code;
  }
  for (let i = 0; i < n; i++) {
    const l = lengths[i];
    if (l === 0) continue;
    const c = nextCode[l]++;
    let r = 0;
    for (let k = 0; k < l; k++) r = (r << 1) | ((c >> k) & 1);
    rev[i] = r;
  }
  return rev;
}

/* ------------------------------------------------------------------ */
/* Bit writer (DEFLATE writes bits LSB-first)                          */
/* ------------------------------------------------------------------ */

class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(capacity);
    this.pos = 0;
    this.bitBuf = 0;
    this.bitCnt = 0;
  }
  ensure(n) {
    if (this.pos + n > this.buf.length) {
      const nb = new Uint8Array(this.buf.length * 2 + 1024);
      nb.set(this.buf);
      this.buf = nb;
    }
  }
  writeBits(value, count) {
    this.bitBuf |= (value << this.bitCnt);
    this.bitCnt += count;
    while (this.bitCnt >= 8) {
      this.ensure(1);
      this.buf[this.pos++] = this.bitBuf & 0xFF;
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  writeCode(revCode, len) {
    this.writeBits(revCode, len);
  }
  align() {
    if (this.bitCnt > 0) {
      this.ensure(1);
      this.buf[this.pos++] = this.bitBuf & 0xFF;
      this.bitBuf = 0;
      this.bitCnt = 0;
    }
  }
  bytes() {
    return this.buf.subarray(0, this.pos);
  }
}

/* ------------------------------------------------------------------ */
/* Optimal-parse DEFLATE                                               */
/* ------------------------------------------------------------------ */

let MAX_CHAIN = 128; /* fixed hash-chain probe budget */
let GOOD_LEN = 128; /* stop probing once a match this long is found */

/* Test-harness tuning hook (the entry itself never calls this). */
function setTuning(chain, good) {
  MAX_CHAIN = chain;
  GOOD_LEN = good;
}

/*
 * Dynamic-programming optimal parse of `data` under the given Huffman
 * code lengths. Returns tokens in three parallel arrays:
 *   isLit[k] = 1 -> literal, lit[k] = byte
 *   isLit[k] = 0 -> match, len[k] = length, dist[k] = distance
 */
function optimalParse(data, litLen, distLen) {
  const n = data.length;
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    lenCost[len] = litLen[LEN_CODE[len]] + LEN_EXT[len];
  }
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    distCost[d] = distLen[DIST_CODE[d]] + DIST_EXT[d];
  }
  const cost = new Float64Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const choiceLen = new Int32Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    let bestLen = 0;
    let bestDist = 0;
    if (i + 3 <= n) {
      const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & 32767;
      let p = head[h];
      const maxLen = n - i < 258 ? n - i : 258;
      let probes = 0;
      while (p >= 0 && probes < MAX_CHAIN) {
        const dist = i - p;
        if (dist > 32768) break;
        if (bestLen < maxLen && data[p + bestLen] === data[i + bestLen]) {
          let len = 0;
          while (len < maxLen && data[p + len] === data[i + len]) len++;
          if (len > bestLen) {
            bestLen = len;
            bestDist = dist;
            if (len >= GOOD_LEN || len >= maxLen) break;
          }
        }
        p = prev[p];
        probes++;
      }
    }
    /* Literal step. */
    const lc = ci + litLen[data[i]];
    if (lc < cost[i + 1]) {
      cost[i + 1] = lc;
      choiceLen[i + 1] = 0;
    }
    /* Longest-match step. */
    if (bestLen >= 3) {
      const mc = ci + lenCost[bestLen] + distCost[bestDist];
      const j = i + bestLen;
      if (mc < cost[j]) {
        cost[j] = mc;
        choiceLen[j] = bestLen;
        choiceDist[j] = bestDist;
      }
    }
    /* Insert position i into its hash chain for later positions. */
    if (i + 3 <= n) {
      const h2 = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & 32767;
      prev[i] = head[h2];
      head[h2] = i;
    }
  }
  /* Walk back from n, filling token arrays from the end. */
  const isLit = new Uint8Array(n + 1);
  const tokA = new Int32Array(n + 1);
  const tokB = new Int32Array(n + 1);
  let w = n + 1;
  let j = n;
  while (j > 0) {
    const l = choiceLen[j];
    w--;
    if (l === 0) {
      isLit[w] = 1;
      tokA[w] = data[j - 1];
      j--;
    } else {
      isLit[w] = 0;
      tokA[w] = l;
      tokB[w] = choiceDist[j];
      j -= l;
    }
  }
  return {
    isLit: isLit.subarray(w),
    a: tokA.subarray(w),
    b: tokB.subarray(w),
  };
}

function countFrequencies(tokens) {
  const litFreq = new Uint32Array(286);
  const distFreq = new Uint32Array(30);
  const count = tokens.isLit.length;
  let hasMatch = false;
  for (let k = 0; k < count; k++) {
    if (tokens.isLit[k]) {
      litFreq[tokens.a[k]]++;
    } else {
      hasMatch = true;
      litFreq[LEN_CODE[tokens.a[k]]]++;
      distFreq[DIST_CODE[tokens.b[k]]]++;
    }
  }
  litFreq[256]++; /* end of block */
  if (!hasMatch) distFreq[0] = 1;
  return { lit: litFreq, dist: distFreq };
}

/* Run-length encode the combined literal/length + distance code lengths
   for the dynamic block header (symbols 16/17/18). */
function rleCodeLengths(lengths) {
  const tokens = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    let run = 1;
    while (i + run < n && lengths[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = r > 138 ? 138 : r;
        tokens.push({ sym: 18, extra: take - 11, extraBits: 7 });
        r -= take;
      }
      if (r >= 3) {
        tokens.push({ sym: 17, extra: r - 3, extraBits: 3 });
        r = 0;
      }
      while (r > 0) {
        tokens.push({ sym: 0, extra: 0, extraBits: 0 });
        r--;
      }
    } else {
      tokens.push({ sym: v, extra: 0, extraBits: 0 });
      let r = run - 1;
      while (r >= 3) {
        const take = r > 6 ? 6 : r;
        tokens.push({ sym: 16, extra: take - 3, extraBits: 2 });
        r -= take;
      }
      while (r > 0) {
        tokens.push({ sym: v, extra: 0, extraBits: 0 });
        r--;
      }
    }
    i += run;
  }
  return tokens;
}

/* Encode one dynamic block into the shared bit writer. Blocks pack
   contiguously at the bit level (only stored blocks align); the
   stream is aligned once, after the final block. */
function encodeDynamicBlock(bw, tokens, litLens, distLens, isFinal) {
  const litCodes = buildCodes(litLens);
  const distCodes = buildCodes(distLens);
  let hlit = 286;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  const allLens = new Uint8Array(hlit + hdist);
  allLens.set(litLens.subarray(0, hlit), 0);
  allLens.set(distLens.subarray(0, hdist), hlit);
  const rle = rleCodeLengths(allLens);
  const clenFreq = new Uint32Array(19);
  for (const t of rle) clenFreq[t.sym]++;
  const clenLens = packageMerge(clenFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clenLens[CLEN_ORDER[hclen - 1]] === 0) hclen--;
  const clenCodes = buildCodes(clenLens);
  bw.writeBits(isFinal === false ? 0 : 1, 1); /* BFINAL */
  bw.writeBits(2, 2); /* BTYPE = dynamic */
  bw.writeBits(hlit - 257, 5);
  bw.writeBits(hdist - 1, 5);
  bw.writeBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) {
    bw.writeBits(clenLens[CLEN_ORDER[k]], 3);
  }
  for (const t of rle) {
    bw.writeCode(clenCodes[t.sym], clenLens[t.sym]);
    if (t.extraBits) bw.writeBits(t.extra, t.extraBits);
  }
  const count = tokens.isLit.length;
  for (let k = 0; k < count; k++) {
    if (tokens.isLit[k]) {
      const b = tokens.a[k];
      bw.writeCode(litCodes[b], litLens[b]);
    } else {
      const len = tokens.a[k];
      const dist = tokens.b[k];
      const lc = LEN_CODE[len];
      bw.writeCode(litCodes[lc], litLens[lc]);
      if (LEN_EXT[len]) bw.writeBits(len - LEN_BASE[lc - 257], LEN_EXT[len]);
      const dc = DIST_CODE[dist];
      bw.writeCode(distCodes[dc], distLens[dc]);
      if (DIST_EXT[dist]) bw.writeBits(dist - DIST_BASE[dc], DIST_EXT[dist]);
    }
  }
  bw.writeCode(litCodes[256], litLens[256]); /* end of block */
}

/* Full optimal-parse DEFLATE: split the input into fixed-size blocks
   (chunkSize bytes per block; Infinity = a single block), run the
   optimal parse with `iterations` cost-model rounds per block
   (round 1: fixed Huffman costs, then dynamic costs), and emit one
   dynamic Huffman block per chunk into a single bit stream, aligned
   once at the end, wrapped as zlib. */
function deflateWithChunks(data, chunkSize, iterations) {
  const bw = new BitWriter(Math.max(1024, data.length >> 2));
  const nChunks = Math.max(1, Math.ceil(data.length / chunkSize));
  for (let c = 0; c < nChunks; c++) {
    const chunk = data.subarray(c * chunkSize,
      Math.min((c + 1) * chunkSize, data.length));
    let tokens = optimalParse(chunk, FIXED_LIT_LEN, FIXED_DIST_LEN);
    let freqs = countFrequencies(tokens);
    let litLens = packageMerge(freqs.lit, 15);
    let distLens = packageMerge(freqs.dist, 15);
    for (let it = 1; it < iterations; it++) {
      tokens = optimalParse(chunk, litLens, distLens);
      freqs = countFrequencies(tokens);
      litLens = packageMerge(freqs.lit, 15);
      distLens = packageMerge(freqs.dist, 15);
    }
    encodeDynamicBlock(bw, tokens, litLens, distLens, c === nChunks - 1);
  }
  bw.align();
  const deflate = bw.bytes();
  const out = new Uint8Array(deflate.length + 6);
  out[0] = 0x78;
  out[1] = 0x9C;
  out.set(deflate, 2);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 0xFF;
  out[out.length - 3] = (ad >>> 16) & 0xFF;
  out[out.length - 2] = (ad >>> 8) & 0xFF;
  out[out.length - 1] = ad & 0xFF;
  return out;
}

/* Default compressor: 256 KiB blocks, two cost-model iterations. */
const BLOCK_CHUNK = 256 * 1024;
function deflateOptimal(data) {
  return deflateWithChunks(data, BLOCK_CHUNK, 2);
}

/* ------------------------------------------------------------------ */
/* PNG encoding                                                        */
/* ------------------------------------------------------------------ */

function makeChunk(type, data) {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, 'ascii');
  data.copy(out, 8);
  out.writeUInt32BE(crc32(out, 4, 8 + data.length), 8 + data.length);
  return out;
}

function encodePNG(width, height, colorType, filtered, palette, trns) {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(width, 0);
  ihdr.writeUInt32BE(height, 4);
  ihdr[8] = 8; /* bit depth */
  ihdr[9] = colorType;
  ihdr[10] = 0; /* compression */
  ihdr[11] = 0; /* filter */
  ihdr[12] = 0; /* interlace */
  const parts = [Buffer.from([137, 80, 78, 71, 13, 10, 26, 10])];
  parts.push(makeChunk('IHDR', ihdr));
  if (colorType === 3) {
    const plte = Buffer.alloc(palette.length * 3);
    for (let i = 0; i < palette.length; i++) {
      plte[i * 3] = palette[i][0];
      plte[i * 3 + 1] = palette[i][1];
      plte[i * 3 + 2] = palette[i][2];
    }
    parts.push(makeChunk('PLTE', plte));
    if (trns) parts.push(makeChunk('tRNS', Buffer.from(trns)));
  }
  parts.push(makeChunk('IDAT', Buffer.from(deflateOptimal(filtered))));
  parts.push(makeChunk('IEND', Buffer.alloc(0)));
  return Buffer.concat(parts);
}

/* ------------------------------------------------------------------ */
/* Driver                                                              */
/* ------------------------------------------------------------------ */

function processImage(inPath, outPath) {
  const buf = fs.readFileSync(inPath);
  const decoded = decodePNG(buf);
  const rep = analyse(decoded.pixels, decoded.width, decoded.height);
  const built = buildRaw(rep, decoded.pixels, decoded.width, decoded.height);
  const chosen = chooseFiltered(built.raw, decoded.width, decoded.height,
    built.bpp);
  const png = encodePNG(decoded.width, decoded.height, rep.type,
    chosen.filtered, built.palette, built.trns);
  fs.mkdirSync(path.dirname(outPath), { recursive: true });
  fs.writeFileSync(outPath, png);
  return {
    inBytes: buf.length,
    outBytes: png.length,
    type: rep.type,
    unique: rep.uniqueCount,
    strategy: chosen.strategy,
  };
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  for (let k = 1; k <= 8; k++) {
    const id = 'i' + String(k).padStart(3, '0');
    const inPath = path.join(inputDir, id, 'image.png');
    const outPath = path.join(outputDir, id, 'image.png');
    try {
      const r = processImage(inPath, outPath);
      console.error(id + ': ' + r.inBytes + ' -> ' + r.outBytes +
        ' bytes (colour type ' + r.type + ', unique ' + r.unique +
        ', filter ' + r.strategy + ')');
    } catch (e) {
      console.error(id + ': ERROR ' + (e && e.message ? e.message : e));
    }
  }
}

if (typeof module !== 'undefined' && module.exports) {
  module.exports = {
    decodePNG,
    analyse,
    buildRaw,
    filterRows,
    packageMerge,
    deflateOptimal,
    encodePNG,
    processImage,
    /* internals exported for the test harness only */
    optimalParse,
    BitWriter,
    buildCodes,
    rleCodeLengths,
    encodeDynamicBlock,
    countFrequencies,
    deflateWithChunks,
    setTuning,
    chooseFiltered,
    LEN_CODE,
    LEN_EXT,
    DIST_CODE,
    DIST_EXT,
    FIXED_LIT_LEN,
    FIXED_DIST_LEN,
  };
}
if (require.main === module) main();
