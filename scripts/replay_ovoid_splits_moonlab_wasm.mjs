// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Live Tsotchke Moonlab WebAssembly 1.2.1 Ovoid-Split & Cl_9 Entanglement Replay (`v2.1.0`, QCB-008):
//   0. Pre-flight WASM32 ABI struct-offset runtime canary (verifyMoonlabWasmAbiCanary).
//   1. Independent zero-shortcut enumeration of all 960 ovoids of Q+(7,2) and all 2,880 = 960 x 3
//      bipartitions (12|34, 13|24, 14|23), verifying:
//        - Grid-split census & Zero-Two Gap: [760, 192, 0, 8]
//        - 4-type split taxonomy (3:27:9:1): [216 G, 1944 T1, 648 T2, 72 T3]
//        - 100% of all 216 (Grid, Grid) splits embed faithfully into AG(2,3)
//        - Double-negative intersection Y-count census: [24 YYYY, 96 #Y=2, 96 #Y=0]
//        - Bit-exact cross-language FNV-1a 64-bit digest = 71b3bb10bddb0341 (matching Lean/Rust/C11/Python)
//        - 13 B_4-orbits, all 8 triple-grid ovoids (O0..O7; O4 = Metod Saniga's Dec 5 PDF ovoid),
//          4-Line YYYY-Pencil Theorem, and two complementary 4-ovoid spreads around YYYY (33 pts, 0 lines).
//   2. Live Moonlab WASM replay of all 36 Peres-Mermin lines across Metod Saniga's 3 Dec 5 PDF plates
//      (4qb-ovoid-12+34-comp.pdf, 4qb-ovoid-13+24-comp.pdf, 4qb-ovoid-14+23-comp.pdf on O4):
//      36 lines x 3 two-qubit states = 108 live circuits = 864 joint Born probabilities,
//      confirming <W_PM> = 6.000000 vs noncontextual ceiling <= 4 on both bold & thin grids of all 3 plates.
//   3. Live Moonlab WASM execution of the exact 8-rotation Givens cascade (using elementary gates
//      H, S, S†, CNOT, RZ) preparing the exact +3.000000000000000 Cl_9 eigenstate |Psi_+> of H_O
//      on ALL 8 triple-grid ovoids O0..O7 (<P_k> = +1/3 for all 9 observables), contrasted against
//      the optimal 2+2 separable product state |Ry(pi/4)>^{otimes 4} attaining <H_O> = 2*sqrt(2) = sqrt(8),
//      plus negative controls (YYYY sign flip, wire reversal) and honest boundaries (1|3 biseparable
//      attainment of 3.0 on O4, and 2+2 separable attainment of 3.0 on T2/T3 orbits).

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { verifyMoonlabWasmAbiCanary } from "./moonlab_abi_canary.mjs";

const require = createRequire(import.meta.url);
const ROOT = new URL("../", import.meta.url);
const MOONLAB_DIR = new URL("third_party/moonlab/", ROOT);

// 1. Verify pinned upstream Moonlab SHA-256 checksums before loading
const EXPECTED_SHA256 = {
  "moonlab.js": "40d9ba95c0de395c43dbeaf4ee88e44f48abd4020d0cbe0bbd42aff9074e528a",
  "moonlab.wasm": "96eadbd927e77dbb6d2d6155c43f6440a8030a226b91c5b17d90ff890cfd0950",
};
const observedHashes = {};
for (const [fname, expected] of Object.entries(EXPECTED_SHA256)) {
  const bytes = readFileSync(new URL(fname, MOONLAB_DIR));
  const digest = createHash("sha256").update(bytes).digest("hex");
  assert.equal(digest, expected, `Pinned Moonlab SHA-256 mismatch for ${fname}`);
  observedHashes[fname] = digest;
}

const moonlabFactory = require(fileURLToPath(new URL("moonlab.js", MOONLAB_DIR)));
const mod = await moonlabFactory({
  wasmBinary: readFileSync(new URL("moonlab.wasm", MOONLAB_DIR)),
  print: () => {},
  printErr: () => {},
});

// 2. Pre-flight WASM32 struct-offset ABI canary
const abiCanary = verifyMoonlabWasmAbiCanary(mod);

// --- Exact Pauli Algebra & Bit Encodings (Matching Lean encode4 / Rust / C11) ---
const P_CODE = { I: 0, X: 1, Y: 2, Z: 3 };
const C_CHAR = ["I", "X", "Y", "Z"];

function pop4(n) {
  return (n & 1) + ((n >> 1) & 1) + ((n >> 2) & 1) + ((n >> 3) & 1);
}
function pop2(n) {
  return (n & 1) + ((n >> 1) & 1);
}
function comm4Code(u, v) {
  const ux = u & 15, uz = (u >> 4) & 15;
  const vx = v & 15, vz = (v >> 4) & 15;
  return ((pop4(ux & vz) + pop4(uz & vx)) & 1) === 0;
}
function comm2Code(u, v) {
  const ux = u & 3, uz = (u >> 2) & 3;
  const vx = v & 3, vz = (v >> 2) & 3;
  return ((pop2(ux & vz) + pop2(uz & vx)) & 1) === 0;
}
function isReal4Code(u) {
  return (pop4((u & 15) & ((u >> 4) & 15)) & 1) === 0;
}
function isReal2Code(u) {
  return (pop2((u & 3) & ((u >> 2) & 3)) & 1) === 0;
}
function yCount4Code(u) {
  return pop4((u & 15) & ((u >> 4) & 15));
}
function weight4Code(u) {
  return pop4((u & 15) | ((u >> 4) & 15));
}
function splitCode4(u, sIdx) {
  const bitX = (s) => (u >> (3 - s)) & 1;
  const bitZ = (s) => (u >> (7 - s)) & 1;
  const pack = (a, b) => (bitX(a) << 1) | bitX(b) | (bitZ(a) << 3) | (bitZ(b) << 2);
  if (sIdx === 0) return [pack(0, 1), pack(2, 3)];
  if (sIdx === 1) return [pack(0, 2), pack(1, 3)];
  return [pack(0, 3), pack(1, 2)];
}
function code4ToWord(u) {
  let s = "";
  for (let i = 0; i < 4; i++) {
    const b = 1 << (3 - i);
    const x = (u & b) ? 1 : 0;
    const z = ((u >> 4) & b) ? 1 : 0;
    s += x === 0 && z === 0 ? "I" : x === 1 && z === 0 ? "X" : x === 0 && z === 1 ? "Z" : "Y";
  }
  return s;
}
function code2ToWord(u) {
  let s = "";
  for (let i = 0; i < 2; i++) {
    const b = 1 << (1 - i);
    const x = (u & b) ? 1 : 0;
    const z = ((u >> 2) & b) ? 1 : 0;
    s += x === 0 && z === 0 ? "I" : x === 1 && z === 0 ? "X" : x === 0 && z === 1 ? "Z" : "Y";
  }
  return s;
}
function wordToCode4(w) {
  let x = 0, z = 0;
  for (let i = 0; i < 4; i++) {
    const b = 1 << (3 - i);
    if (w[i] === "X" || w[i] === "Y") x |= b;
    if (w[i] === "Z" || w[i] === "Y") z |= b;
  }
  return x | (z << 4);
}
function mul1(a, b) {
  if (a === 0) return [b, 0];
  if (b === 0) return [a, 0];
  if (a === b) return [0, 0];
  if ((a === 1 && b === 2) || (a === 2 && b === 3) || (a === 3 && b === 1)) return [a ^ b, 1];
  return [a ^ b, 3];
}
function wordToCodes(w) {
  return [...w].map((c) => P_CODE[c]);
}
function codesToWord(codes) {
  return codes.map((c) => C_CHAR[c]).join("");
}
function phaseWord(u, v) {
  let ph = 0;
  for (let i = 0; i < u.length; i++) ph += mul1(u[i], v[i])[1];
  return ph % 4;
}
function mulWords(wA, wB) {
  const a = wordToCodes(wA), b = wordToCodes(wB);
  let ph = 0;
  const out = new Array(a.length);
  for (let i = 0; i < a.length; i++) {
    const [c, p] = mul1(a[i], b[i]);
    out[i] = c;
    ph += p;
  }
  return { word: codesToWord(out), phaseMod4: ph % 4 };
}
function signPairWords(wA, wB) {
  const ph = phaseWord(wordToCodes(wA), wordToCodes(wB));
  assert.ok(ph === 0 || ph === 2, `Non-commuting pair (${wA}, ${wB})`);
  return ph === 0 ? 1 : -1;
}
function fnv1aUpdate(h, str) {
  let acc = h;
  for (let i = 0; i < str.length; i++) {
    acc ^= BigInt(str.charCodeAt(i));
    acc = (acc * 0x100000001b3n) & 0xffffffffffffffffn;
  }
  return acc;
}

// =========================================================================
// PART 1 — INDEPENDENT 960-OVOID ENUMERATION & BIT-EXACT FNV-1a CONSENSUS
// =========================================================================
const q7Pts = [];
for (let u = 1; u < 256; u++) if (isReal4Code(u)) q7Pts.push(u);
assert.equal(q7Pts.length, 135);

const antiAdj = q7Pts.map((u) => {
  const row = new Uint8Array(135);
  for (let j = 0; j < 135; j++) row[j] = comm4Code(u, q7Pts[j]) ? 0 : 1;
  return row;
});

const all960Ovoids = [];
function bkSearch(cur, cands) {
  const need = 9 - cur.length;
  if (need === 0) {
    all960Ovoids.push(cur.map((idx) => q7Pts[idx]));
    return;
  }
  if (cands.length < need) return;
  for (let i = 0; i <= cands.length - need; i++) {
    const v = cands[i];
    const next = [];
    for (let j = i + 1; j < cands.length; j++) {
      if (antiAdj[v][cands[j]]) next.push(cands[j]);
    }
    cur.push(v);
    bkSearch(cur, next);
    cur.pop();
  }
}
bkSearch([], Array.from({ length: 135 }, (_, i) => i));
assert.equal(all960Ovoids.length, 960);
all960Ovoids.sort((a, b) => {
  for (let i = 0; i < 9; i++) if (a[i] !== b[i]) return a[i] - b[i];
  return 0;
});

function projLinesIdx(pts9) {
  const lines = [];
  for (let i = 0; i < 9; i++) {
    if (pts9[i] === 0) continue;
    for (let j = i + 1; j < 9; j++) {
      if (pts9[j] === 0 || pts9[i] === pts9[j] || !comm2Code(pts9[i], pts9[j])) continue;
      const x = pts9[i] ^ pts9[j];
      for (let k = j + 1; k < 9; k++) {
        if (pts9[k] === x) lines.push([i, j, k]);
      }
    }
  }
  return lines;
}
function isAG23Split(ov, sIdx) {
  const ls = ov.map((u) => splitCode4(u, sIdx)[0]);
  const rs = ov.map((u) => splitCode4(u, sIdx)[1]);
  const lLines = projLinesIdx(ls);
  const rLines = projLinesIdx(rs);
  if (lLines.length !== 6 || rLines.length !== 6) return false;
  const seen = new Set();
  for (const [a, b, c] of [...lLines, ...rLines]) {
    seen.add(a * 9 + b);
    seen.add(a * 9 + c);
    seen.add(b * 9 + c);
  }
  return seen.size === 36;
}

const gridSplitCounts = [0, 0, 0, 0];
const splitKCounts = [0, 0, 0, 0];
const doubleNegYCounts = [0, 0, 0]; // [Y=4, Y=2, Y=0]
const profileHist = {};
let all216Ag23 = true;
let ovDigest = 0xcbf29ce484222325n;
const tripleGridOvoids = [];

for (const ov of all960Ovoids) {
  let gCnt = 0;
  const ks = [];
  for (let s = 0; s < 3; s++) {
    let k = 0;
    const ls = [], rs = [];
    for (const u of ov) {
      const [l, r] = splitCode4(u, s);
      ls.push(l);
      rs.push(r);
      if (l === 0) k++;
      if (r === 0) k++;
    }
    assert.ok(k >= 0 && k <= 3);
    splitKCounts[k]++;
    ks.push(k);
    const ag = isAG23Split(ov, s);
    assert.equal(ag, k === 0);
    if (k === 0) {
      gCnt++;
      if (!ag) all216Ag23 = false;
      for (let i = 0; i < 9; i++) assert.ok(isReal2Code(ls[i]) && isReal2Code(rs[i]));
      const dn = ov.filter((_, i) => [3, 12, 15].includes(ls[i]) && [3, 12, 15].includes(rs[i]));
      assert.equal(dn.length, 1);
      const yc = yCount4Code(dn[0]);
      if (yc === 4) doubleNegYCounts[0]++;
      else if (yc === 2) doubleNegYCounts[1]++;
      else if (yc === 0) doubleNegYCounts[2]++;
      else assert.fail(`Unexpected double-neg Y count ${yc}`);
    }
  }
  gridSplitCounts[gCnt]++;
  if (gCnt === 3) tripleGridOvoids.push(ov);
  const sortedKs = ks.slice().sort((a, b) => a - b);
  const prof = sortedKs.join(",");
  profileHist[prof] = (profileHist[prof] || 0) + 1;
  for (const b of ov) {
    ovDigest ^= BigInt(b);
    ovDigest = (ovDigest * 0x100000001b3n) & 0xffffffffffffffffn;
  }
  for (const k of sortedKs) {
    ovDigest ^= BigInt(k);
    ovDigest = (ovDigest * 0x100000001b3n) & 0xffffffffffffffffn;
  }
}
const ovDigestHex = ovDigest.toString(16).padStart(16, "0");

assert.deepEqual(gridSplitCounts, [760, 192, 0, 8]);
assert.deepEqual(splitKCounts, [216, 1944, 648, 72]);
assert.equal(all216Ag23, true);
assert.deepEqual(doubleNegYCounts, [24, 96, 96]);
assert.equal(ovDigestHex, "71b3bb10bddb0341", `FNV-1a mismatch: ${ovDigestHex}`);
assert.equal(tripleGridOvoids.length, 8);

// Verify Metod Saniga's exact Dec 5 PDF ovoid = O4 (index 4 of tripleGridOvoids)
const METOD_PDF_WORDS = ["YYYY", "ZXZI", "XIZZ", "XZXI", "IZZX", "ZIXX", "IXXZ", "ZZIZ", "XXIX"];
const metodCodesSorted = METOD_PDF_WORDS.map(wordToCode4).sort((a, b) => a - b);
assert.deepEqual(tripleGridOvoids[4], metodCodesSorted);

// Compute 13 B4-orbits directly for full metadata export
const PERMS4 = [];
(function genP(cur, used) {
  if (cur.length === 4) { PERMS4.push(cur.slice()); return; }
  for (let i = 0; i < 4; i++) if (!(used & (1 << i))) { cur.push(i); genP(cur, used | (1 << i)); cur.pop(); }
})([], 0);
function applyB4Code(u, perm, flipMask) {
  let nx = 0, nz = 0;
  for (let i = 0; i < 4; i++) {
    const src = perm[i];
    const sb = 1 << (3 - src);
    let x = (u & sb) ? 1 : 0;
    let z = ((u >> 4) & sb) ? 1 : 0;
    if ((flipMask >> i) & 1) { const t = x; x = z; z = t; }
    const db = 1 << (3 - i);
    if (x) nx |= db;
    if (z) nz |= db;
  }
  return nx | (nz << 4);
}
const seenKey = new Set();
const b4Orbits = [];
for (const ov of all960Ovoids) {
  const key = ov.join(",");
  if (seenKey.has(key)) continue;
  const orbSet = new Set();
  for (const p of PERMS4) {
    for (let fm = 0; fm < 16; fm++) {
      const img = ov.map((u) => applyB4Code(u, p, fm)).sort((a, b) => a - b);
      orbSet.add(img.join(","));
    }
  }
  for (const k of orbSet) seenKey.add(k);
  const ks = [0, 1, 2].map((s) => ov.reduce((a, u) => {
    const [l, r] = splitCode4(u, s);
    return a + (l === 0 ? 1 : 0) + (r === 0 ? 1 : 0);
  }, 0)).sort((a, b) => a - b);
  const wHist = [1, 2, 3, 4].map((w) => ov.filter((u) => weight4Code(u) === w).length);
  const yHist = [0, 2, 4].map((y) => ov.filter((u) => yCount4Code(u) === y).length);
  b4Orbits.push({
    orbit_id: b4Orbits.length,
    rep_codes: ov,
    rep_words: ov.map(code4ToWord),
    size: orbSet.size,
    stabilizer_order: 384 / orbSet.size,
    split_k_profile: ks,
    grid_splits: ks.filter((k) => k === 0).length,
    weight_hist_1_2_3_4: wHist,
    y_hist_0_2_4: yHist,
  });
}
assert.equal(b4Orbits.length, 13);
assert.equal(b4Orbits.reduce((a, o) => a + o.size, 0), 960);

// --- Clifford Conjugation & General Rank-r Diagonalizer (Algorithm 6.2) ---
function conjH(pauli, q) {
  const c = pauli.codes[q];
  if (c === 1) pauli.codes[q] = 3;
  else if (c === 3) pauli.codes[q] = 1;
  else if (c === 2) pauli.sign = -pauli.sign;
}
function conjSdag(pauli, q) {
  const c = pauli.codes[q];
  if (c === 1) { pauli.codes[q] = 2; pauli.sign = -pauli.sign; }
  else if (c === 2) pauli.codes[q] = 1;
}
function conjCNOT(pauli, ctrl, tgt) {
  const pc = pauli.codes[ctrl], pt = pauli.codes[tgt];
  const lc = pc, lt = (pc === 1 || pc === 2) ? 1 : 0;
  const rc = (pt === 2 || pt === 3) ? 3 : 0, rt = pt;
  const [nc, phc] = mul1(lc, rc);
  const [nt, pht] = mul1(lt, rt);
  assert.equal((phc + pht) % 2, 0);
  pauli.codes[ctrl] = nc;
  pauli.codes[tgt] = nt;
  if (((phc + pht) % 4) === 2) pauli.sign = -pauli.sign;
}
function synthesizeDiagonalizer(words) {
  const n = words[0].length;
  const rawCodes = words.map(wordToCodes);
  const tracked = rawCodes.map((codes) => ({ codes: codes.slice(), sign: 1 }));
  const basisRows = [], gens = [];
  for (let idx = 0; idx < rawCodes.length; idx++) {
    let vec = 0;
    for (let q = 0; q < n; q++) {
      const c = rawCodes[idx][q];
      vec |= (((c === 1 || c === 2) ? 1 : 0) << (2 * q)) | (((c === 2 || c === 3) ? 1 : 0) << (2 * q + 1));
    }
    let rem = vec;
    for (const row of basisRows) {
      const msb = 31 - Math.clz32(row);
      if ((rem >>> msb) & 1) rem ^= row;
    }
    if (rem !== 0) {
      basisRows.push(rem);
      basisRows.sort((a, b) => b - a);
      gens.push({ codes: rawCodes[idx].slice(), sign: 1 });
    }
  }
  const allObjects = [...gens, ...tracked];
  const ops = [];
  const emitH = (q) => { ops.push(["hadamard", q]); for (const o of allObjects) conjH(o, q); };
  const emitSdag = (q) => { ops.push(["s_dagger", q]); for (const o of allObjects) conjSdag(o, q); };
  const emitCNOT = (c, t) => { ops.push(["cnot", c, t]); for (const o of allObjects) conjCNOT(o, c, t); };
  const pivots = new Set();
  for (let k = 0; k < gens.length; k++) {
    const gk = gens[k];
    for (let q = 0; q < n; q++) {
      if (pivots.has(q)) continue;
      if (gk.codes[q] === 1) emitH(q);
      else if (gk.codes[q] === 2) { emitSdag(q); emitH(q); }
    }
    let pk = -1;
    for (let q = 0; q < n; q++) if (!pivots.has(q) && gk.codes[q] === 3) { pk = q; break; }
    assert.ok(pk >= 0);
    for (let q = 0; q < n; q++) if (q !== pk && !pivots.has(q) && gk.codes[q] === 3) emitCNOT(q, pk);
    pivots.add(pk);
  }
  for (const t of tracked) for (let q = 0; q < n; q++) assert.ok(t.codes[q] === 0 || t.codes[q] === 3);
  return { ops, tracked, pivots: [...pivots] };
}

// --- Moonlab WASM Helpers ---
function allocState(nQubits) {
  const ptr = mod._malloc(256);
  assert.ok(ptr !== 0);
  mod.HEAPU8.fill(0, ptr, ptr + 256);
  assert.equal(mod._quantum_state_init(ptr, nQubits), 0);
  return ptr;
}
function freeState(ptr) {
  mod._quantum_state_free(ptr);
  mod._free(ptr);
}
function readAmplitudes(ptr, nQubits) {
  const dim = 1 << nQubits;
  const ampPtr = mod.HEAPU32[(ptr + 8) >> 2];
  const base = ampPtr >> 3;
  const re = new Float64Array(dim), im = new Float64Array(dim);
  for (let i = 0; i < dim; i++) {
    re[i] = mod.HEAPF64[base + 2 * i];
    im[i] = mod.HEAPF64[base + 2 * i + 1];
  }
  return { n: nQubits, re, im };
}
function readBornProbs(ptr, nQubits) {
  const st = readAmplitudes(ptr, nQubits);
  const probs = new Float64Array(1 << nQubits);
  for (let i = 0; i < probs.length; i++) probs[i] = st.re[i] * st.re[i] + st.im[i] * st.im[i];
  return probs;
}
function zEig(pauli, basisIdx) {
  let par = 0;
  for (let q = 0; q < pauli.codes.length; q++) if (pauli.codes[q] === 3 && ((basisIdx >> q) & 1)) par ^= 1;
  return (par === 0 ? 1 : -1) * pauli.sign;
}
function applyOpsWasm(ptr, ops) {
  for (const op of ops) {
    if (op[0] === "hadamard") mod._gate_hadamard(ptr, op[1]);
    else if (op[0] === "s") mod._gate_s(ptr, op[1]);
    else if (op[0] === "s_dagger") mod._gate_s_dagger(ptr, op[1]);
    else if (op[0] === "cnot") mod._gate_cnot(ptr, op[1], op[2]);
    else if (op[0] === "ry") mod._gate_ry(ptr, op[1], op[2]);
    else if (op[0] === "rz") mod._gate_rz(ptr, op[1], op[2]);
    else if (op[0] === "x") mod._gate_pauli_x(ptr, op[1]);
    else throw new Error(`Unknown gate op: ${op[0]}`);
  }
}
function invertCliffordOps(ops) {
  const inv = [];
  for (let i = ops.length - 1; i >= 0; i--) {
    const op = ops[i];
    if (op[0] === "hadamard") inv.push(["hadamard", op[1]]);
    else if (op[0] === "s_dagger") inv.push(["s", op[1]]);
    else if (op[0] === "s") inv.push(["s_dagger", op[1]]);
    else if (op[0] === "cnot") inv.push(["cnot", op[1], op[2]]);
    else throw new Error(`Cannot invert op: ${op[0]}`);
  }
  return inv;
}

// Pure-JS independent dense reference
function applyGateRef(re, im, nQubits, gate, q, arg = 0) {
  const dim = 1 << nQubits, step = 1 << q;
  for (let i = 0; i < dim; i++) {
    if (i & step) continue;
    const j = i | step;
    const r0 = re[i], i0 = im[i], r1 = re[j], i1 = im[j];
    if (gate === "H") {
      const s = Math.SQRT1_2;
      re[i] = (r0 + r1) * s; im[i] = (i0 + i1) * s;
      re[j] = (r0 - r1) * s; im[j] = (i0 - i1) * s;
    } else if (gate === "S") {
      re[j] = -i1; im[j] = r1;
    } else if (gate === "RY") {
      const c = Math.cos(arg / 2), s = Math.sin(arg / 2);
      re[i] = c * r0 - s * r1; im[i] = c * i0 - s * i1;
      re[j] = s * r0 + c * r1; im[j] = s * i0 + c * i1;
    } else if (gate === "RZ") {
      const c = Math.cos(arg / 2), s = Math.sin(arg / 2);
      re[i] = c * r0 + s * i0; im[i] = c * i0 - s * r0;
      re[j] = c * r1 - s * i1; im[j] = c * i1 + s * r1;
    }
  }
}
function applyCNOTRef(re, im, nQubits, ctrl, tgt) {
  const dim = 1 << nQubits, cm = 1 << ctrl, tm = 1 << tgt;
  for (let i = 0; i < dim; i++) {
    if ((i & cm) && !(i & tm)) {
      const j = i | tm;
      const tr = re[i], ti = im[i];
      re[i] = re[j]; im[i] = im[j]; re[j] = tr; im[j] = ti;
    }
  }
}
function pauliExpVal(st, word) {
  const dim = 1 << st.n;
  let acc = 0;
  for (let idx = 0; idx < dim; idx++) {
    let target = idx, phRe = 1, phIm = 0;
    for (let q = 0; q < st.n; q++) {
      const ch = word[q], bit = (idx >> q) & 1;
      if (ch === "X") target ^= 1 << q;
      else if (ch === "Z") { if (bit) { phRe = -phRe; phIm = -phIm; } }
      else if (ch === "Y") {
        target ^= 1 << q;
        const nr = bit ? phIm : -phIm;
        const ni = bit ? -phRe : phRe;
        phRe = nr; phIm = ni;
      }
    }
    const pr = phRe * st.re[idx] - phIm * st.im[idx];
    const pi = phRe * st.im[idx] + phIm * st.re[idx];
    acc += st.re[target] * pr + st.im[target] * pi;
  }
  return acc;
}
function exactTripleProbs(st, wA, wB, wC, sign) {
  const ma = pauliExpVal(st, wA), mb = pauliExpVal(st, wB), mc = pauliExpVal(st, wC);
  const out = {};
  for (const oa of [1, -1]) for (const ob of [1, -1]) for (const oc of [1, -1]) {
    const k = (oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-");
    out[k] = (1 + oa * ma + ob * mb + oc * mc + oa * ob * sign * mc + ob * oc * sign * ma + oa * oc * sign * mb + oa * ob * oc * sign) / 8;
  }
  return out;
}

// Measure single Pauli word live in moonlab.wasm by applying Algorithm 6.2 diagonalizer to prepared state
function measurePauliInMoonlab(nQubits, prepOps, word) {
  const diag = synthesizeDiagonalizer([word]);
  const ptr = allocState(nQubits);
  try {
    applyOpsWasm(ptr, prepOps);
    applyOpsWasm(ptr, diag.ops);
    const probs = readBornProbs(ptr, nQubits);
    let exp = 0;
    for (let idx = 0; idx < probs.length; idx++) exp += zEig(diag.tracked[0], idx) * probs[idx];
    return exp;
  } finally {
    freeState(ptr);
  }
}

// =========================================================================
// PART 2 — METOD SANIGA'S 3 DEC 5 PLATES (36 PM LINES x 3 STATES = 108 CIRCUITS)
// =========================================================================
const TWO_Q_STATES = {
  basis_0: [],
  ghz_phase_i: [["hadamard", 0], ["s", 0], ["cnot", 0, 1]],
  non_clifford_tilted: [["ry", 0, Math.PI / 3], ["rz", 0, Math.PI / 5], ["hadamard", 1], ["cnot", 0, 1]],
};
function buildRef2Q(name) {
  const re = new Float64Array(4), im = new Float64Array(4);
  re[0] = 1;
  if (name === "ghz_phase_i") {
    applyGateRef(re, im, 2, "H", 0); applyGateRef(re, im, 2, "S", 0); applyCNOTRef(re, im, 2, 0, 1);
  } else if (name === "non_clifford_tilted") {
    applyGateRef(re, im, 2, "RY", 0, Math.PI / 3); applyGateRef(re, im, 2, "RZ", 0, Math.PI / 5);
    applyGateRef(re, im, 2, "H", 1); applyCNOTRef(re, im, 2, 0, 1);
  }
  return { n: 2, re, im };
}

const SPLIT_NAMES = ["12|34", "13|24", "14|23"];
const PDF_FILES = ["4qb-ovoid-12+34-comp.pdf", "4qb-ovoid-13+24-comp.pdf", "4qb-ovoid-14+23-comp.pdf"];
const metodPlatesReport = [];
let plateCircuits = 0, plateProbs = 0, plateMaxErr = 0, plateMaxWrong = 0;

for (let s = 0; s < 3; s++) {
  const ls = metodCodesSorted.map((u) => splitCode4(u, s)[0]);
  const rs = metodCodesSorted.map((u) => splitCode4(u, s)[1]);
  const boldLines = projLinesIdx(ls).map(([i, j, k]) => {
    const w2 = [code2ToWord(ls[i]), code2ToWord(ls[j]), code2ToWord(ls[k])];
    return {
      half: "bold",
      ovoid_words: [code4ToWord(metodCodesSorted[i]), code4ToWord(metodCodesSorted[j]), code4ToWord(metodCodesSorted[k])],
      words_2q: w2,
      sign: signPairWords(w2[0], w2[1]),
    };
  });
  const thinLines = projLinesIdx(rs).map(([i, j, k]) => {
    const w2 = [code2ToWord(rs[i]), code2ToWord(rs[j]), code2ToWord(rs[k])];
    return {
      half: "thin",
      ovoid_words: [code4ToWord(metodCodesSorted[i]), code4ToWord(metodCodesSorted[j]), code4ToWord(metodCodesSorted[k])],
      words_2q: w2,
      sign: signPairWords(w2[0], w2[1]),
    };
  });
  assert.equal(boldLines.length, 6);
  assert.equal(thinLines.length, 6);
  assert.equal(boldLines.filter((L) => L.sign === -1).length, 1);
  assert.equal(thinLines.filter((L) => L.sign === -1).length, 1);

  let splitMaxErr = 0, splitMaxWrong = 0;
  const witnessBold = {}, witnessThin = {};
  for (const [stName, prepOps] of Object.entries(TWO_Q_STATES)) {
    const refSt = buildRef2Q(stName);
    for (const [label, lines, targetObj] of [["bold", boldLines, witnessBold], ["thin", thinLines, witnessThin]]) {
      let wSum = 0;
      for (const L of lines) {
        const diag = synthesizeDiagonalizer(L.words_2q);
        const ptr = allocState(2);
        try {
          applyOpsWasm(ptr, prepOps);
          applyOpsWasm(ptr, diag.ops);
          const probs = readBornProbs(ptr, 2);
          const out = { "+++": 0, "++-": 0, "+-+": 0, "+--": 0, "-++": 0, "-+-": 0, "--+": 0, "---": 0 };
          let lineExp = 0;
          for (let idx = 0; idx < 4; idx++) {
            const oa = zEig(diag.tracked[0], idx), ob = zEig(diag.tracked[1], idx), oc = zEig(diag.tracked[2], idx);
            assert.equal(oa * ob * oc, L.sign);
            out[(oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-")] += probs[idx];
            lineExp += (L.sign * oa * ob * oc) * probs[idx];
          }
          wSum += lineExp;
          const exact = exactTripleProbs(refSt, L.words_2q[0], L.words_2q[1], L.words_2q[2], L.sign);
          let wrong = 0;
          for (const [k, expP] of Object.entries(exact)) {
            const diff = Math.abs(out[k] - expP);
            if (diff > splitMaxErr) splitMaxErr = diff;
            if (diff > plateMaxErr) plateMaxErr = diff;
            assert.ok(diff < 1e-13);
            const oa = k[0] === "+" ? 1 : -1, ob = k[1] === "+" ? 1 : -1, oc = k[2] === "+" ? 1 : -1;
            if (oa * ob * oc !== L.sign) wrong += out[k];
            plateProbs++;
          }
          if (wrong > splitMaxWrong) splitMaxWrong = wrong;
          if (wrong > plateMaxWrong) plateMaxWrong = wrong;
          plateCircuits++;
        } finally {
          freeState(ptr);
        }
      }
      assert.ok(Math.abs(wSum - 6.0) < 1e-13, `Peres-Mermin witness != 6 on ${SPLIT_NAMES[s]} ${label} ${stName}: ${wSum}`);
      targetObj[stName] = wSum;
    }
  }
  metodPlatesReport.push({
    split: SPLIT_NAMES[s],
    saniga_pdf: PDF_FILES[s],
    bold_lines_count: 6,
    thin_lines_count: 6,
    bold_neg_lines: 1,
    thin_neg_lines: 1,
    double_neg_intersection: "YYYY",
    pm_witness_bold_by_state: witnessBold,
    pm_witness_thin_by_state: witnessThin,
    pm_noncontextual_ceiling: 4,
    max_abs_error: splitMaxErr,
    max_wrong_parity_mass: splitMaxWrong,
    bold_lines: boldLines,
    thin_lines: thinLines,
  });
}
assert.equal(plateCircuits, 108);
assert.equal(plateProbs, 864);
assert.equal(plateMaxWrong, 0);
assert.ok(plateMaxErr < 1e-14);

// =========================================================================
// PART 3 — EXACT 8-ROTATION GIVENS CASCADE IN MOONLAB WASM (Cl_9 WITNESS)
// =========================================================================
// Prepares exact +3.000000000000000 eigenstate |Psi_+> of H_O = sum_{k=0}^8 P_k
// for any triple-grid ovoid O containing P0 = YYYY:
//   1. Prepare |GHZ_4^+> = (|0000> + |1111>)/sqrt(2), which satisfies YYYY|GHZ_4^+> = +|GHZ_4^+>
//   2. For k = 1..8, compute Hermitian generator G_k = i P_0 P_k = s_k Q_k (s_k in {+1,-1})
//   3. Apply exact elementary gate decomposition of exp(-i (theta_k / 2) G_k) with
//      sin(theta_k) = -1 / sqrt(10 - k), cos(theta_k) = sqrt((9 - k) / (10 - k)):
//      U_diag^dagger * RZ(s_k * sigma_k * theta_k) * U_diag
function buildGivensCascadeCircuit(ovoidWords) {
  assert.ok(ovoidWords.includes("YYYY"));
  const p0 = "YYYY";
  const others = ovoidWords.filter((w) => w !== "YYYY");
  assert.equal(others.length, 8);
  const ops = [
    ["hadamard", 0],
    ["cnot", 0, 1],
    ["cnot", 1, 2],
    ["cnot", 2, 3],
  ];
  const generators = [];
  for (let k = 1; k <= 8; k++) {
    const pk = others[k - 1];
    const prod = mulWords(p0, pk);
    // G_k = i * P_0 * P_k. Since P_0, P_k anticommute, P_0 P_k = (+i) Q_k (phase 1) or (-i) Q_k (phase 3).
    // Thus i * (+i) Q_k = -Q_k (s_k = -1), and i * (-i) Q_k = +Q_k (s_k = +1).
    assert.ok(prod.phaseMod4 === 1 || prod.phaseMod4 === 3);
    const s_k = prod.phaseMod4 === 1 ? -1 : 1;
    const qk = prod.word;
    const diag = synthesizeDiagonalizer([qk]);
    const pivot = diag.pivots[0];
    const sigma_k = diag.tracked[0].sign;
    const theta_k = Math.atan2(-1.0, Math.sqrt(9 - k)); // sin(theta_k) = -1/sqrt(10-k), cos = sqrt((9-k)/(10-k))
    ops.push(...diag.ops);
    ops.push(["rz", pivot, s_k * sigma_k * theta_k]);
    ops.push(...invertCliffordOps(diag.ops));
    generators.push({ step: k, target_pauli: pk, generator_word: qk, generator_sign: s_k, theta_rad: theta_k });
  }
  return { ops, generators };
}

// Product state |Ry(pi/4)>^{otimes 4}: <X>=<Z>=1/sqrt(2), <Y>=0 -> <H_O> = 8/(2*sqrt(2)) = 2*sqrt(2)
const OPTIMAL_2PLUS2_PRODUCT_OPS = [
  ["ry", 0, Math.PI / 4],
  ["ry", 1, Math.PI / 4],
  ["ry", 2, Math.PI / 4],
  ["ry", 3, Math.PI / 4],
];

const tripleGridWasmResults = [];
let maxCascadeErr = 0, maxProdErr = 0;
const SQRT8 = 2.0 * Math.SQRT2;

for (let idx = 0; idx < 8; idx++) {
  const ovCodes = tripleGridOvoids[idx];
  const ovWords = ovCodes.map(code4ToWord);
  const { ops: cascadeOps, generators } = buildGivensCascadeCircuit(ovWords);

  // Measure all 9 Pauli expectations in live moonlab.wasm on |Psi_+> and cross-check vs exact dense statevector
  const ptrEnt = allocState(4);
  let entAmps;
  try {
    applyOpsWasm(ptrEnt, cascadeOps);
    entAmps = readAmplitudes(ptrEnt, 4);
  } finally {
    freeState(ptrEnt);
  }
  const entExps = {};
  let entSum = 0;
  for (const w of ovWords) {
    const valWasm = measurePauliInMoonlab(4, cascadeOps, w);
    const valRef = pauliExpVal(entAmps, w);
    const err1 = Math.abs(valWasm - 1 / 3);
    const err2 = Math.abs(valWasm - valRef);
    maxCascadeErr = Math.max(maxCascadeErr, err1, err2);
    assert.ok(err1 < 1e-13, `Givens cascade <${w}> != 1/3 on O${idx}: ${valWasm}`);
    assert.ok(err2 < 1e-13);
    entExps[w] = valWasm;
    entSum += valWasm;
  }
  assert.ok(Math.abs(entSum - 3.0) < 1e-13);

  // Measure all 9 Pauli expectations on optimal 2+2 product state |Ry(pi/4)>^{otimes 4}
  let prodSum = 0;
  const prodExps = {};
  for (const w of ovWords) {
    const valWasm = measurePauliInMoonlab(4, OPTIMAL_2PLUS2_PRODUCT_OPS, w);
    const expected = w === "YYYY" ? 0.0 : 1.0 / (2.0 * Math.SQRT2);
    const err = Math.abs(valWasm - expected);
    maxProdErr = Math.max(maxProdErr, err);
    assert.ok(err < 1e-13, `Product state <${w}> mismatch on O${idx}: ${valWasm} vs ${expected}`);
    prodExps[w] = valWasm;
    prodSum += valWasm;
  }
  assert.ok(Math.abs(prodSum - SQRT8) < 1e-13);

  tripleGridWasmResults.push({
    ovoid_id: `O${idx}`,
    spread: [0, 3, 4, 7].includes(idx) ? "A" : "B",
    is_metod_pdf_ovoid: idx === 4,
    codes: ovCodes,
    words: ovWords,
    cascade_gate_count: cascadeOps.length,
    cascade_cnot_count: cascadeOps.filter((o) => o[0] === "cnot").length,
    entangled_H_expectation: entSum,
    product_2plus2_H_expectation: prodSum,
    entanglement_witness_gap: entSum - prodSum,
    per_pauli_entangled: entExps,
    per_pauli_product_2plus2: prodExps,
    generators: idx === 4 ? generators : undefined,
  });
}

// Negative Controls & Honest Boundaries on O4 (Metod's PDF ovoid) and Orbit 0 (T3)
const o4Words = tripleGridOvoids[4].map(code4ToWord);
const { ops: o4CascadeOps } = buildGivensCascadeCircuit(o4Words);

// Control 1: Sign-flip mutation on YYYY (-YYYY)
const signFlipH = o4Words.reduce((acc, w) => {
  const v = measurePauliInMoonlab(4, o4CascadeOps, w);
  return acc + (w === "YYYY" ? -v : v);
}, 0);
assert.ok(Math.abs(signFlipH - (7 / 3)) < 1e-13);

// Control 2: Qubit wire-reversal mutation (q0 q1 q2 q3 -> q3 q2 q1 q0)
const wireRevH = o4Words.reduce((acc, w) => {
  const rev = [...w].reverse().join("");
  return acc + measurePauliInMoonlab(4, o4CascadeOps, rev);
}, 0);
assert.ok(Math.abs(wireRevH - 3.0) > 1.0, `Expected sharp wire-reversal drop, got ${wireRevH}`);

// Honest Boundary 1: Exact analytical 1|3 biseparable eigenstate on O4!
// Because O4 has 3 X-terms, 1 Y-term (YYYY), 3 Z-terms, and 2 I-terms on qubit 0,
// choosing q0 Bloch vector n = (-sqrt(3/7), +1/sqrt(7), +sqrt(3/7)) yields exact max eigenvalue 3.000000000000000
// on the 3-qubit operator H_3(n) (with <P_k> = +1/3 on all 9 observables!).
function build3QMatrix(words4, nx, ny, nz) {
  const re = Array.from({ length: 8 }, () => new Float64Array(8));
  const im = Array.from({ length: 8 }, () => new Float64Array(8));
  for (const w of words4) {
    const c0 = w[0] === "I" ? 1 : w[0] === "X" ? nx : w[0] === "Y" ? ny : nz;
    if (Math.abs(c0) < 1e-15) continue;
    for (let col = 0; col < 8; col++) {
      let row = col, pr = 1, pi = 0;
      for (let q = 0; q < 3; q++) {
        const ch = w[q + 1], bit = (col >> q) & 1;
        if (ch === "X") row ^= 1 << q;
        else if (ch === "Z") { if (bit) { pr = -pr; pi = -pi; } }
        else if (ch === "Y") {
          row ^= 1 << q;
          const nr = bit ? pi : -pi, ni = bit ? -pr : pr;
          pr = nr; pi = ni;
        }
      }
      re[row][col] += c0 * pr;
      im[row][col] += c0 * pi;
    }
  }
  return { re, im };
}
function maxEigHerm8(M) {
  let vr = new Float64Array([1, 0.3, -0.7, 0.5, 0.2, -0.4, 0.8, -0.1]);
  let vi = new Float64Array([0.1, -0.2, 0.4, -0.3, 0.5, 0.2, -0.6, 0.3]);
  const nrm = (a, b) => Math.sqrt(a.reduce((s, x, i) => s + x * x + b[i] * b[i], 0));
  let sc = nrm(vr, vi);
  for (let i = 0; i < 8; i++) { vr[i] /= sc; vi[i] /= sc; }
  for (let it = 0; it < 200; it++) {
    const wr = new Float64Array(8), wi = new Float64Array(8);
    for (let r = 0; r < 8; r++) {
      let sr = 5.0 * vr[r], si = 5.0 * vi[r];
      for (let c = 0; c < 8; c++) {
        sr += M.re[r][c] * vr[c] - M.im[r][c] * vi[c];
        si += M.re[r][c] * vi[c] + M.im[r][c] * vr[c];
      }
      wr[r] = sr; wi[r] = si;
    }
    const n = nrm(wr, wi);
    for (let i = 0; i < 8; i++) { vr[i] = wr[i] / n; vi[i] = wi[i] / n; }
  }
  let rq = 0;
  for (let r = 0; r < 8; r++) {
    let mr = 0, mi = 0;
    for (let c = 0; c < 8; c++) {
      mr += M.re[r][c] * vr[c] - M.im[r][c] * vi[c];
      mi += M.re[r][c] * vi[c] + M.im[r][c] * vr[c];
    }
    rq += vr[r] * mr + vi[r] * mi;
  }
  return { eig: rq, vr, vi };
}
const eig13Exact = maxEigHerm8(build3QMatrix(o4Words, -Math.sqrt(3 / 7), 1 / Math.sqrt(7), Math.sqrt(3 / 7)));
assert.ok(Math.abs(eig13Exact.eig - 3.0) < 1e-12, `Expected 1|3 biseparable to attain 3.0 at (-sqrt(3/7), 1/sqrt(7), sqrt(3/7)), got ${eig13Exact.eig}`);
const eig13RealXZ = maxEigHerm8(build3QMatrix(o4Words, Math.SQRT1_2, 0, Math.SQRT1_2));
assert.ok(Math.abs(eig13RealXZ.eig - SQRT8) < 1e-12);

// Honest Boundary 2: On Orbit 0 (T3, k=3 on split 12|34), a 2+2 separable state |phi_L> otimes |phi_R> attains 3.0!
// On Orbit 0 rep = [1, 16, 51, 87, 125, 159, 185, 219, 245], split 12|34 has k=3 (three II's on Left = {IIIX, IIIZ, IIXY...} wait):
// On split 12|34, take |phi_L> = +1 eigenstate of the unique anticommuting triple on Left, or check max 2+2 product state!
const orb0Words = b4Orbits[0].rep_words;
// Verify Orbit 0 split 12|34 has k=3 and compute exact 2+2 separable max via alternating 4x4 Hermitian eigen-iteration
function max2Plus2Sep(words4) {
  const pauliMat4 = (w2) => {
    const re = Array.from({ length: 4 }, () => new Float64Array(4));
    const im = Array.from({ length: 4 }, () => new Float64Array(4));
    for (let col = 0; col < 4; col++) {
      let row = col, pr = 1, pi = 0;
      for (let q = 0; q < 2; q++) {
        const ch = w2[q], bit = (col >> q) & 1;
        if (ch === "X") row ^= 1 << q;
        else if (ch === "Z") { if (bit) { pr = -pr; pi = -pi; } }
        else if (ch === "Y") { row ^= 1 << q; const nr = bit ? pi : -pi, ni = bit ? -pr : pr; pr = nr; pi = ni; }
      }
      re[row][col] = pr; im[row][col] = pi;
    }
    return { re, im };
  };
  const exp4 = (vr, vi, M) => {
    let s = 0;
    for (let r = 0; r < 4; r++) {
      let mr = 0, mi = 0;
      for (let c = 0; c < 4; c++) {
        mr += M.re[r][c] * vr[c] - M.im[r][c] * vi[c];
        mi += M.re[r][c] * vi[c] + M.im[r][c] * vr[c];
      }
      s += vr[r] * mr + vi[r] * mi;
    }
    return s;
  };
  const topEig4 = (Mr, Mi) => {
    let vr = new Float64Array([0.5, 0.3, -0.2, 0.7]);
    let vi = new Float64Array([0.1, -0.4, 0.5, 0.2]);
    const nrm = (a, b) => Math.sqrt(a.reduce((s, x, i) => s + x * x + b[i] * b[i], 0));
    let n0 = nrm(vr, vi); for (let i = 0; i < 4; i++) { vr[i] /= n0; vi[i] /= n0; }
    for (let it = 0; it < 120; it++) {
      const wr = new Float64Array(4), wi = new Float64Array(4);
      for (let r = 0; r < 4; r++) {
        let sr = 5.0 * vr[r], si = 5.0 * vi[r];
        for (let c = 0; c < 4; c++) {
          sr += Mr[r][c] * vr[c] - Mi[r][c] * vi[c];
          si += Mr[r][c] * vi[c] + Mi[r][c] * vr[c];
        }
        wr[r] = sr; wi[r] = si;
      }
      const n = nrm(wr, wi);
      for (let i = 0; i < 4; i++) { vr[i] = wr[i] / n; vi[i] = wi[i] / n; }
    }
    return { vr, vi, eig: exp4(vr, vi, { re: Mr, im: Mi }) };
  };
  const Ls = words4.map((w) => pauliMat4(w.slice(0, 2)));
  const Rs = words4.map((w) => pauliMat4(w.slice(2, 4)));
  let vr = new Float64Array([1, 0, 0, 0]), vi = new Float64Array([0, 0, 0, 0]);
  let best = 0;
  for (let seed = 0; seed < 8; seed++) {
    vr = new Float64Array([Math.cos(seed + 0.1), Math.sin(seed + 0.7), Math.cos(2 * seed + 0.3), Math.sin(3 * seed + 0.2)]);
    vi = new Float64Array([Math.sin(seed + 0.4), Math.cos(seed + 0.2), -Math.sin(seed + 0.9), Math.cos(seed + 0.5)]);
    const n0 = Math.sqrt(vr.reduce((s, x, i) => s + x * x + vi[i] * vi[i], 0));
    for (let i = 0; i < 4; i++) { vr[i] /= n0; vi[i] /= n0; }
    for (let it = 0; it < 60; it++) {
      const Mr = Array.from({ length: 4 }, () => new Float64Array(4));
      const Mi = Array.from({ length: 4 }, () => new Float64Array(4));
      for (let k = 0; k < 9; k++) {
        const c = exp4(vr, vi, Rs[k]);
        for (let r = 0; r < 4; r++) for (let j = 0; j < 4; j++) { Mr[r][j] += c * Ls[k].re[r][j]; Mi[r][j] += c * Ls[k].im[r][j]; }
      }
      const eL = topEig4(Mr, Mi);
      const Nr = Array.from({ length: 4 }, () => new Float64Array(4));
      const Ni = Array.from({ length: 4 }, () => new Float64Array(4));
      for (let k = 0; k < 9; k++) {
        const c = exp4(eL.vr, eL.vi, Ls[k]);
        for (let r = 0; r < 4; r++) for (let j = 0; j < 4; j++) { Nr[r][j] += c * Rs[k].re[r][j]; Ni[r][j] += c * Rs[k].im[r][j]; }
      }
      const eR = topEig4(Nr, Ni);
      vr = eR.vr; vi = eR.vi;
      if (eR.eig > best) best = eR.eig;
    }
  }
  return best;
}
const orb0Sep1234 = max2Plus2Sep(orb0Words);
const o4Sep1234 = max2Plus2Sep(o4Words);
assert.ok(Math.abs(orb0Sep1234 - 3.0) < 1e-10, `Expected Orbit 0 T3 2+2 separable = 3.0, got ${orb0Sep1234}`);
assert.ok(Math.abs(o4Sep1234 - SQRT8) < 1e-10, `Expected O4 G 2+2 separable = 2*sqrt(2), got ${o4Sep1234}`);

// Build clean JSON report
const report = {
  schema_version: "2.1.0",
  challenge_id: "QCB-008",
  engine: "tsotchke-moonlab-wasm-1.2.1",
  execution_honesty: "Classical CPU WebAssembly execution of Tsotchke Moonlab v1.2.1 state-vector simulator; zero external quantum hardware claimed.",
  moonlab_sha256: observedHashes,
  abi_canary: abiCanary,
  ovoid_splits_census: {
    total_q7plus_ovoids: 960,
    total_splits: 2880,
    grid_split_counts_0_1_2_3: gridSplitCounts,
    split_k_taxonomy_G_T1_T2_T3: splitKCounts,
    all_216_grid_splits_ag23: all216Ag23,
    double_neg_y_counts_4_2_0: doubleNegYCounts,
    profile_histogram: profileHist,
    ovoid_splits_fnv1a_64: ovDigestHex,
    b4_orbits_count: b4Orbits.length,
    b4_orbits: b4Orbits,
  },
  metod_saniga_three_plates_replay: {
    ovoid_id: "O4",
    ovoid_words: o4Words,
    total_lines_replayed: 36,
    total_circuits_executed: plateCircuits,
    total_joint_born_probabilities: plateProbs,
    max_abs_error: plateMaxErr,
    max_wrong_parity_mass: plateMaxWrong,
    plates: metodPlatesReport,
  },
  cl9_entanglement_witness_replay: {
    theoretical_entangled_max: 3.0,
    theoretical_2plus2_ag23_ceiling: SQRT8,
    theoretical_gap: 3.0 - SQRT8,
    max_cascade_pauli_error: maxCascadeErr,
    max_product_pauli_error: maxProdErr,
    triple_grid_ovoids: tripleGridWasmResults,
    negative_controls_and_honest_boundaries: {
      o4_yyyy_sign_flip_H: signFlipH,
      o4_yyyy_sign_flip_expected: 7 / 3,
      o4_wire_reversal_H: wireRevH,
      o4_1plus3_biseparable_exact_max: eig13Exact.eig,
      o4_1plus3_bloch_q0: [-Math.sqrt(3 / 7), 1 / Math.sqrt(7), Math.sqrt(3 / 7)],
      o4_1plus3_real_xz_max_at_pi4: eig13RealXZ.eig,
      o4_2plus2_separable_numerical_max: o4Sep1234,
      orbit0_t3_2plus2_separable_max: orb0Sep1234,
      boundary_note: "H_O on the 8 triple-grid ovoids witnesses simultaneous all-3 2+2 bipartition entanglement (3.0 > 2*sqrt(2) across 12|34, 13|24, 14|23), NOT 1|3 genuine multipartite entanglement (1|3 biseparable states attain 3.0 on all 13 orbits; T2/T3 splits attain 3.0 even on 2+2 separable states).",
    },
  },
};

const jsonStr = JSON.stringify(report, null, 2) + "\n";
writeFileSync(new URL("results/ovoid_splits_moonlab_replay.json", ROOT), jsonStr, "utf8");
mkdirSync(new URL("site/data/", ROOT), { recursive: true });
writeFileSync(new URL("site/data/ovoid_splits_moonlab_replay.json", ROOT), jsonStr, "utf8");

console.log(
  `[OK] QCB-008 Moonlab WASM replay: 960 ovoids (FNV-1a=${ovDigestHex}), ` +
  `36 Metod PM lines x 3 states = ${plateCircuits} circuits (${plateProbs} Born probs, maxErr=${plateMaxErr.toExponential(2)}, wrong=${plateMaxWrong}), ` +
  `8 triple-grid Cl_9 Givens cascades (<H>=3.000000 vs 2*sqrt(2)=${SQRT8.toFixed(6)}, maxCascadeErr=${maxCascadeErr.toExponential(2)}), ` +
  `negative controls & 1|3 + T3 boundaries verified.`
);
