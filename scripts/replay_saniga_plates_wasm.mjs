// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Live Tsotchke Moonlab WebAssembly 1.2.1 Replay across ALL THREE of Metod Saniga's
// Four-Qubit Geometric Plates:
//   - Plate 1 (ppig_bw.pdf): Q+(7,2) (135 observables, 1,575 signed contexts)
//   - Plate 2 (linear-troily-heptad.pdf): 4Q Conwell heptad W(5,2) (63 observables,
//     315 signed contexts, incl. 105 contexts of embedded Klein quadric Q+(5,2))
//   - Plate 3 (octad-of-troilies2.pdf): Octad of 8 quadratic W(5,2) troilies around YZYZ
//     (exact 1,540 union contexts + 35 omitted YZYZ contexts, mult {1:840, 2:420, 3:280})
// Executed on 2 entangled 4-qubit quantum states (non_clifford_tilted & ghz_phase_i) =
// 3,780 live 4-qubit Moonlab WASM circuits = 30,240 joint Born probabilities, plus
// explicit sign-flip, wire-swap, and non-commuting negative controls.

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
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
const abiCanary = verifyMoonlabWasmAbiCanary(mod);

// Exact Pauli algebra helpers (8-bit symplectic code: low 4 bits = X, high 4 bits = Z, MSB = slot 0)
const P_CODE = { I: 0, X: 1, Y: 2, Z: 3 };

function pop4(n) {
  return (n & 1) + ((n >> 1) & 1) + ((n >> 2) & 1) + ((n >> 3) & 1);
}
function p2c(s) {
  let x = 0, z = 0;
  for (let i = 0; i < 4; i++) {
    const b = 1 << (3 - i);
    if (s[i] === "X" || s[i] === "Y") x |= b;
    if (s[i] === "Z" || s[i] === "Y") z |= b;
  }
  return x | (z << 4);
}
function c2p(u) {
  let s = "";
  for (let i = 0; i < 4; i++) {
    const b = 1 << (3 - i);
    s += "IXZY"[((u & b) ? 1 : 0) + (((u >> 4) & b) ? 2 : 0)];
  }
  return s;
}
function comm4(u, v) {
  return ((pop4((u & 15) & (v >> 4)) + pop4((u >> 4) & (v & 15))) & 1) === 0;
}
function isReal4(u) {
  return (pop4((u & 15) & (u >> 4)) & 1) === 0;
}
function sign4(u, v) {
  const ux = u & 15, uz = u >> 4, vx = v & 15, vz = v >> 4;
  const wx = ux ^ vx, wz = uz ^ vz;
  const ph = (pop4(ux & uz) + pop4(vx & vz) + 2 * pop4(uz & vx) + 4 - pop4(wx & wz)) % 4;
  assert.ok(ph === 0 || ph === 2, "Non-commuting pair passed to sign4");
  return ph === 0 ? 1 : -1;
}

function compileLines(codes) {
  const sorted = [...new Set(codes)].sort((a, b) => a - b);
  const set = new Set(sorted);
  const lines = [];
  for (let i = 0; i < sorted.length; i++) {
    const u = sorted[i];
    for (let j = i + 1; j < sorted.length; j++) {
      const v = sorted[j];
      const w = u ^ v;
      if (w > v && set.has(w) && comm4(u, v)) {
        lines.push({ codes: [u, v, w], words: [c2p(u), c2p(v), c2p(w)], sign: sign4(u, v) });
      }
    }
  }
  return lines;
}

// Clifford diagonalizer matching replay_moonlab_wasm.mjs
function mul1(a, b) {
  if (a === 0) return [b, 0];
  if (b === 0) return [a, 0];
  if (a === b) return [0, 0];
  if ((a === 1 && b === 2) || (a === 2 && b === 3) || (a === 3 && b === 1)) return [a ^ b, 1];
  return [a ^ b, 3];
}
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
function synthesizeDiagonalizer(wordA, wordB) {
  const n = wordA.length;
  const pa = { codes: [...wordA].map((c) => P_CODE[c]), sign: 1 };
  const pb = { codes: [...wordB].map((c) => P_CODE[c]), sign: 1 };
  const ops = [];
  const emitH = (q) => { ops.push(["hadamard", q]); conjH(pa, q); conjH(pb, q); };
  const emitSdag = (q) => { ops.push(["s_dagger", q]); conjSdag(pa, q); conjSdag(pb, q); };
  const emitCNOT = (c, t) => { ops.push(["cnot", c, t]); conjCNOT(pa, c, t); conjCNOT(pb, c, t); };
  for (let q = 0; q < n; q++) {
    if (pa.codes[q] === 1) emitH(q);
    else if (pa.codes[q] === 2) { emitSdag(q); emitH(q); }
  }
  const p0 = pa.codes.findIndex((c) => c === 3);
  assert.ok(p0 >= 0);
  for (let q = 0; q < n; q++) if (q !== p0 && pa.codes[q] === 3) emitCNOT(q, p0);
  assert.ok(pb.codes[p0] === 0 || pb.codes[p0] === 3, "Non-commuting pair");
  for (let q = 0; q < n; q++) {
    if (q === p0) continue;
    if (pb.codes[q] === 1) emitH(q);
    else if (pb.codes[q] === 2) { emitSdag(q); emitH(q); }
  }
  const p1 = pb.codes.findIndex((c, q) => q !== p0 && c === 3);
  assert.ok(p1 >= 0);
  for (let q = 0; q < n; q++) if (q !== p0 && q !== p1 && pb.codes[q] === 3) emitCNOT(q, p1);
  return { ops, pa, pb };
}
function allocState(nQubits) {
  const ptr = mod._malloc(256);
  assert.ok(ptr !== 0);
  mod.HEAPU8.fill(0, ptr, ptr + 256);
  assert.equal(mod._quantum_state_init(ptr, nQubits), 0);
  return ptr;
}
function prepareState(ptr, stateName) {
  if (stateName === "ghz_phase_i") {
    mod._gate_hadamard(ptr, 0);
    mod._gate_s(ptr, 0);
    for (let q = 0; q < 3; q++) mod._gate_cnot(ptr, q, q + 1);
  } else if (stateName === "non_clifford_tilted") {
    mod._gate_ry(ptr, 0, Math.PI / 3.0);
    mod._gate_rz(ptr, 0, Math.PI / 5.0);
    mod._gate_hadamard(ptr, 1);
    mod._gate_cnot(ptr, 0, 1);
    mod._gate_ry(ptr, 2, Math.PI / 4.0);
    mod._gate_rz(ptr, 3, Math.PI / 7.0);
    mod._gate_cnot(ptr, 1, 2);
    mod._gate_cnot(ptr, 2, 3);
    mod._gate_hadamard(ptr, 3);
  } else {
    throw new Error(`Unknown state ${stateName}`);
  }
}
function readBornProbs(ptr) {
  const ampPtr = mod.HEAPU32[(ptr + 8) >> 2];
  const base = ampPtr >> 3;
  const probs = new Float64Array(16);
  for (let i = 0; i < 16; i++) {
    const re = mod.HEAPF64[base + 2 * i];
    const im = mod.HEAPF64[base + 2 * i + 1];
    probs[i] = re * re + im * im;
  }
  return probs;
}
function zEig(pauli, idx) {
  let par = 0;
  for (let q = 0; q < 4; q++) if (pauli.codes[q] === 3 && ((idx >> q) & 1)) par ^= 1;
  return (par === 0 ? 1 : -1) * pauli.sign;
}
function runContext(stateName, wordA, wordB, sign) {
  const { ops, pa, pb } = synthesizeDiagonalizer(wordA, wordB);
  const ptr = allocState(4);
  try {
    prepareState(ptr, stateName);
    for (const op of ops) {
      if (op[0] === "hadamard") mod._gate_hadamard(ptr, op[1]);
      else if (op[0] === "s_dagger") mod._gate_s_dagger(ptr, op[1]);
      else if (op[0] === "cnot") mod._gate_cnot(ptr, op[1], op[2]);
    }
    const probs = readBornProbs(ptr);
    const out = { "+++": 0, "++-": 0, "+-+": 0, "+--": 0, "-++": 0, "-+-": 0, "--+": 0, "---": 0 };
    for (let idx = 0; idx < 16; idx++) {
      const oa = zEig(pa, idx);
      const ob = zEig(pb, idx);
      const oc = sign * oa * ob;
      out[(oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-")] += probs[idx];
    }
    return { outcomes: out, gateCount: ops.length };
  } finally {
    mod._quantum_state_free(ptr);
    mod._free(ptr);
  }
}

// Also compute exact independent 16x16 complex-matrix expectation check in pure JS
// to cross-check every single Moonlab WASM probability (sum_{oa,ob,oc} oa*p == <psi|A|psi>, etc.)!
function applyGate16(re, im, gate, q, arg) {
  const step = 1 << q;
  for (let i = 0; i < 16; i++) {
    if ((i & step) !== 0) continue;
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
function applyCNOT16(re, im, ctrl, tgt) {
  const cm = 1 << ctrl, tm = 1 << tgt;
  for (let i = 0; i < 16; i++) {
    if ((i & cm) && !(i & tm)) {
      const j = i | tm;
      const tr = re[i], ti = im[i];
      re[i] = re[j]; im[i] = im[j];
      re[j] = tr; im[j] = ti;
    }
  }
}
function refState16(stateName) {
  const re = new Float64Array(16), im = new Float64Array(16);
  re[0] = 1;
  if (stateName === "ghz_phase_i") {
    applyGate16(re, im, "H", 0);
    applyGate16(re, im, "S", 0);
    for (let q = 0; q < 3; q++) applyCNOT16(re, im, q, q + 1);
  } else {
    applyGate16(re, im, "RY", 0, Math.PI / 3.0);
    applyGate16(re, im, "RZ", 0, Math.PI / 5.0);
    applyGate16(re, im, "H", 1);
    applyCNOT16(re, im, 0, 1);
    applyGate16(re, im, "RY", 2, Math.PI / 4.0);
    applyGate16(re, im, "RZ", 3, Math.PI / 7.0);
    applyCNOT16(re, im, 1, 2);
    applyCNOT16(re, im, 2, 3);
    applyGate16(re, im, "H", 3);
  }
  return { re, im };
}
function pauliExpVal(state, word) {
  // <psi|P|psi> where word[q] acts on qubit bit q (matching Moonlab qubit index q = 0..3!)
  let acc = 0;
  for (let idx = 0; idx < 16; idx++) {
    let target = idx;
    let phRe = 1, phIm = 0;
    for (let q = 0; q < 4; q++) {
      const ch = word[q];
      const bit = (idx >> q) & 1;
      if (ch === "X") target ^= 1 << q;
      else if (ch === "Z") { if (bit) { phRe = -phRe; phIm = -phIm; } }
      else if (ch === "Y") {
        target ^= 1 << q;
        // Y|0> = i|1>, Y|1> = -i|0>
        const nr = bit ? phIm : -phIm;
        const ni = bit ? -phRe : phRe;
        phRe = nr; phIm = ni;
      }
    }
    // conj(psi[target]) * (ph * psi[idx])
    const pr = phRe * state.re[idx] - phIm * state.im[idx];
    const pi = phRe * state.im[idx] + phIm * state.re[idx];
    acc += state.re[target] * pr + state.im[target] * pi;
  }
  return acc;
}
function exactProjectorProbs(state, wordA, wordB, wordC, sign) {
  const ma = pauliExpVal(state, wordA);
  const mb = pauliExpVal(state, wordB);
  const mc = pauliExpVal(state, wordC);
  const out = {};
  for (const oa of [1, -1]) {
    for (const ob of [1, -1]) {
      for (const oc of [1, -1]) {
        const key = (oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-");
        // For commuting Hermitian Paulis with A*B = sign*C:
        // P(oa,ob,oc) = (1/8) * (1 + oa*ma + ob*mb + oc*mc + oa*ob*sign*mc + ob*oc*sign*ma + oa*oc*sign*mb + oa*ob*oc*sign)
        out[key] =
          (1 + oa * ma + ob * mb + oc * mc +
            oa * ob * sign * mc + ob * oc * sign * ma + oa * oc * sign * mb + oa * ob * oc * sign) / 8;
      }
    }
  }
  return out;
}

// Build all three Saniga plates
const qPlus72Codes = Array.from({ length: 255 }, (_, i) => i + 1).filter(isReal4);
assert.equal(qPlus72Codes.length, 135);
const qPlus72Lines = compileLines(qPlus72Codes);
assert.equal(qPlus72Lines.length, 1575);

const HEPTAD_4Q = ["YZIX", "YXII", "IZYZ", "XIYX", "YYYI", "ZXZY", "IYXX"].map(p2c);
const linTroilySet = new Set();
for (let m = 1; m < 64; m++) {
  let acc = 0;
  for (let b = 0; b < 6; b++) if ((m >> b) & 1) acc ^= HEPTAD_4Q[b];
  linTroilySet.add(acc);
}
assert.equal(linTroilySet.size, 63);
const linTroilyLines = compileLines([...linTroilySet]);
assert.equal(linTroilyLines.length, 315);
const kleinLines = linTroilyLines.filter((L) => L.codes.every(isReal4));
assert.equal(kleinLines.length, 105);

const OCTAD_POLES = ["IIIY", "ZZYZ", "XZYZ", "IYZX", "IYXX", "IXYZ", "IYIZ", "IIYX"].map(p2c);
const YZYZ_CODE = p2c("YZYZ");
const multHist = { 0: 0, 1: 0, 2: 0, 3: 0 };
for (const L of qPlus72Lines) {
  const m = OCTAD_POLES.filter((p) => comm4(p, L.codes[0]) && comm4(p, L.codes[1])).length;
  multHist[m]++;
}
assert.deepEqual(multHist, { 0: 35, 1: 840, 2: 420, 3: 280 });

const STATES = ["non_clifford_tilted", "ghz_phase_i"];
const refStates = Object.fromEntries(STATES.map((s) => [s, refState16(s)]));

function sweepGeometry(name, lines) {
  let maxAbsErr = 0;
  let maxWrong = 0;
  let maxNormErr = 0;
  let totalGates = 0;
  let executions = 0;
  let probsVerified = 0;
  for (const stateName of STATES) {
    const st = refStates[stateName];
    for (const L of lines) {
      const { outcomes, gateCount } = runContext(stateName, L.words[0], L.words[1], L.sign);
      const exact = exactProjectorProbs(st, L.words[0], L.words[1], L.words[2], L.sign);
      let sum = 0, wrong = 0;
      for (const [k, expP] of Object.entries(exact)) {
        const gotP = outcomes[k];
        const diff = Math.abs(gotP - expP);
        if (diff > maxAbsErr) maxAbsErr = diff;
        assert.ok(diff < 1e-12, `${name} mismatch on ${stateName} ${L.words.join(",")}: diff=${diff}`);
        sum += gotP;
        const oa = k[0] === "+" ? 1 : -1, ob = k[1] === "+" ? 1 : -1, oc = k[2] === "+" ? 1 : -1;
        if (oa * ob * oc !== L.sign) wrong += gotP;
        probsVerified++;
      }
      maxNormErr = Math.max(maxNormErr, Math.abs(sum - 1));
      maxWrong = Math.max(maxWrong, wrong);
      totalGates += gateCount;
      executions++;
    }
  }
  assert.equal(maxWrong, 0);
  assert.ok(maxAbsErr < 1e-13);
  return {
    contexts: lines.length,
    states: STATES.length,
    executions,
    joint_probabilities_verified: probsVerified,
    total_clifford_gates: totalGates,
    max_abs_error_vs_exact_projectors: maxAbsErr,
    max_wrong_parity_mass: maxWrong,
    max_normalization_error: maxNormErr,
  };
}

const plate1Stats = sweepGeometry("Plate 1 PPIG Q+(7,2)", qPlus72Lines);
const plate2Stats = sweepGeometry("Plate 2 Conwell Heptad W(5,2)", linTroilyLines);

// Negative mutation controls across Plates 1, 2, 3
const negLineP1 = qPlus72Lines.find((L) => L.sign === -1);
const p1Clean = exactProjectorProbs(refStates.non_clifford_tilted, negLineP1.words[0], negLineP1.words[1], negLineP1.words[2], -1);
const p1Flip = runContext("non_clifford_tilted", negLineP1.words[0], negLineP1.words[1], +1);
const p1FlipL1 = Object.entries(p1Clean).reduce((a, [k, p]) => a + Math.abs(p - p1Flip.outcomes[k]), 0);
assert.ok(Math.abs(p1FlipL1 - 2.0) < 1e-12);

const negLineP2 = linTroilyLines.find((L) => L.sign === -1);
const p2Clean = exactProjectorProbs(refStates.non_clifford_tilted, negLineP2.words[0], negLineP2.words[1], negLineP2.words[2], -1);
const p2Flip = runContext("non_clifford_tilted", negLineP2.words[0], negLineP2.words[1], +1);
const p2FlipL1 = Object.entries(p2Clean).reduce((a, [k, p]) => a + Math.abs(p - p2Flip.outcomes[k]), 0);
assert.ok(Math.abs(p2FlipL1 - 2.0) < 1e-12);

let wireSwapMaxDiff = 0, wireSwapCaught = 0;
for (const L of linTroilyLines) {
  const exact = exactProjectorProbs(refStates.non_clifford_tilted, L.words[0], L.words[1], L.words[2], L.sign);
  const sw = runContext("non_clifford_tilted", [...L.words[0]].reverse().join(""), [...L.words[1]].reverse().join(""), L.sign);
  const d = Math.max(...Object.entries(exact).map(([k, p]) => Math.abs(p - sw.outcomes[k])));
  if (d > wireSwapMaxDiff) wireSwapMaxDiff = d;
  if (d > 1e-3) wireSwapCaught++;
}
assert.ok(wireSwapMaxDiff > 0.2 && wireSwapCaught > 200);

let nonCommHeptadRejected = false;
try { synthesizeDiagonalizer("YZIX", "YXII"); } catch { nonCommHeptadRejected = true; }
assert.equal(nonCommHeptadRejected, true);

let nonCommPpigRejected = false;
try { synthesizeDiagonalizer("ZZZZ", "XXXI"); } catch { nonCommPpigRejected = true; }
assert.equal(nonCommPpigRejected, true);

// Build lightweight deterministic digest over all 1,575 + 315 contexts
const receipt = {
  engine: "tsotchke-moonlab-wasm-1.2.1",
  upstream_repo: "https://github.com/tsotchke/moonlab",
  pinned_commit: "cd3b2347e3739327548708073d7e4ac710cc6a6c",
  pinned_sha256: observedHashes,
  wasm32_abi_canary: abiCanary,
  states_replayed: STATES,
  plate1_ppig_qplus72: {
    observables: 135,
    ...plate1Stats,
  },
  plate2_conwell_heptad_linear_troily: {
    observables: 63,
    klein_quadric_qplus52_observables: 35,
    klein_quadric_qplus52_contexts: 105,
    ...plate2Stats,
  },
  plate3_octad_of_eight_troilies: {
    observables_union: 134,
    omitted_pole: "YZYZ",
    omitted_lines: 35,
    union_contexts: 1540,
    multiplicity_histogram: multHist,
    note: "All 1,540 octad-union contexts and 35 omitted YZYZ contexts are exact subsets of the 1,575 verified Plate 1 Q+(7,2) Moonlab WASM executions above.",
  },
  totals: {
    distinct_4q_contexts_replayed: 1575 + 315,
    total_circuit_executions: plate1Stats.executions + plate2Stats.executions,
    total_joint_probabilities_verified: plate1Stats.joint_probabilities_verified + plate2Stats.joint_probabilities_verified,
    total_clifford_gates: plate1Stats.total_clifford_gates + plate2Stats.total_clifford_gates,
    max_abs_error: Math.max(plate1Stats.max_abs_error_vs_exact_projectors, plate2Stats.max_abs_error_vs_exact_projectors),
    max_wrong_parity_mass: 0,
  },
  negative_controls: {
    plate1_sign_flip_l1_error: p1FlipL1,
    plate2_sign_flip_l1_error: p2FlipL1,
    plate2_wire_swap_max_diff: wireSwapMaxDiff,
    plate2_wire_swap_detected_contexts: wireSwapCaught,
    non_commuting_heptad_pair_rejected: nonCommHeptadRejected,
    non_commuting_ppig_offset_rejected: nonCommPpigRejected,
  },
};

const jsonStr = JSON.stringify(receipt, null, 2) + "\n";
writeFileSync(new URL("results/saniga_plates_moonlab_replay.json", ROOT), jsonStr, "utf8");
writeFileSync(new URL("site/data/saniga_plates_moonlab_replay.json", ROOT), jsonStr, "utf8");
console.log(jsonStr);
