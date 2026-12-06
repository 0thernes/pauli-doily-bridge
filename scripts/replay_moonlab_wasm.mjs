// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Live Tsotchke Moonlab WebAssembly Replay across ALL 33 doilies (495 signed contexts)
// x 8 pure test states = 3,960 circuit executions = 31,680 joint Born probabilities,
// verified against the independent Python/NumPy dense-projector oracle + negative controls.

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

// Exact single-qubit Pauli conjugation under U P U† for Moonlab Clifford gates:
//   H:      X <-> Z, Y -> -Y
//   S†:     X -> -Y, Y -> X, Z -> Z   (since S† = diag(1, -i), S† Y S = X, S† X S = -Y)
//   CNOT(c,t):
//     I_c I_t -> I_c I_t     X_c I_t -> X_c X_t    Y_c I_t -> Y_c X_t    Z_c I_t -> Z_c I_t
//     I_c X_t -> I_c X_t     I_c Y_t -> Z_c Y_t    I_c Z_t -> Z_c Z_t
//     For general product (P_c ⊗ P_t), conjugate P_c⊗I and I⊗P_t and multiply (tracking phase)!
const P_CODE = { I: 0, X: 1, Y: 2, Z: 3 };
const C_CHAR = ["I", "X", "Y", "Z"];

function mul1(a, b) {
  // Returns [code, phasePowI] where P_a * P_b = i^phasePowI * P_code
  if (a === 0) return [b, 0];
  if (b === 0) return [a, 0];
  if (a === b) return [0, 0];
  if ((a === 1 && b === 2) || (a === 2 && b === 3) || (a === 3 && b === 1)) return [a ^ b, 1];
  return [a ^ b, 3];
}

function conjH(pauli) {
  // pauli = { codes: int[], sign: +1 | -1 }
  return (q) => {
    const c = pauli.codes[q];
    if (c === 1) pauli.codes[q] = 3;
    else if (c === 3) pauli.codes[q] = 1;
    else if (c === 2) pauli.sign = -pauli.sign;
  };
}

function conjSdag(pauli) {
  return (q) => {
    const c = pauli.codes[q];
    if (c === 1) {
      pauli.codes[q] = 2;
      pauli.sign = -pauli.sign;
    } else if (c === 2) {
      pauli.codes[q] = 1;
    }
  };
}

function conjCNOT(pauli, ctrl, tgt) {
  const pc = pauli.codes[ctrl];
  const pt = pauli.codes[tgt];
  // Image of P_c ⊗ I:
  let lc = pc;
  let lt = (pc === 1 || pc === 2) ? 1 : 0;
  // Image of I ⊗ P_t:
  let rc = (pt === 2 || pt === 3) ? 3 : 0;
  let rt = pt;
  // Multiply (lc ⊗ lt) * (rc ⊗ rt)
  const [nc, phc] = mul1(lc, rc);
  const [nt, pht] = mul1(lt, rt);
  const ph = (phc + pht) % 4;
  assert.equal(ph % 2, 0, "Clifford conjugation must preserve Hermiticity");
  pauli.codes[ctrl] = nc;
  pauli.codes[tgt] = nt;
  if (ph === 2) pauli.sign = -pauli.sign;
}

/**
 * Synthesize an exact Clifford diagonalization circuit U (from H, S†, CNOT) that maps
 * a commuting Pauli pair (wordA, wordB) simultaneously into diagonal Z-strings.
 */
function synthesizeDiagonalizer(wordA, wordB) {
  const n = wordA.length;
  const pa = { codes: [...wordA].map((c) => P_CODE[c]), sign: 1 };
  const pb = { codes: [...wordB].map((c) => P_CODE[c]), sign: 1 };
  const ops = [];

  const emitH = (q) => {
    ops.push(["hadamard", q]);
    conjH(pa)(q);
    conjH(pb)(q);
  };
  const emitSdag = (q) => {
    ops.push(["s_dagger", q]);
    conjSdag(pa)(q);
    conjSdag(pb)(q);
  };
  const emitCNOT = (c, t) => {
    ops.push(["cnot", c, t]);
    conjCNOT(pa, c, t);
    conjCNOT(pb, c, t);
  };

  // Step 1: Map pa to pure Z, then collapse to single pivot p0
  for (let q = 0; q < n; q++) {
    if (pa.codes[q] === 1) emitH(q);
    else if (pa.codes[q] === 2) {
      emitSdag(q);
      emitH(q);
    }
  }
  const p0 = pa.codes.findIndex((c) => c === 3);
  assert.ok(p0 >= 0, `Non-identity wordA expected: ${wordA}`);
  for (let q = 0; q < n; q++) {
    if (q !== p0 && pa.codes[q] === 3) emitCNOT(q, p0);
  }
  // Verify pa is now ±Z_{p0}
  for (let q = 0; q < n; q++) {
    assert.equal(pa.codes[q], q === p0 ? 3 : 0);
  }
  // Since pb commutes with pa = ±Z_{p0}, pb[p0] MUST be I (0) or Z (3)
  assert.ok(pb.codes[p0] === 0 || pb.codes[p0] === 3, "Non-commuting pair passed to diagonalizer");

  // Step 2: Map pb on qubits q != p0 to pure Z (leaves pa = ±Z_{p0} untouched!)
  for (let q = 0; q < n; q++) {
    if (q === p0) continue;
    if (pb.codes[q] === 1) emitH(q);
    else if (pb.codes[q] === 2) {
      emitSdag(q);
      emitH(q);
    }
  }
  const p1 = pb.codes.findIndex((c, q) => q !== p0 && c === 3);
  assert.ok(p1 >= 0, `Distinct wordB expected: ${wordA}, ${wordB}`);
  for (let q = 0; q < n; q++) {
    if (q !== p0 && q !== p1 && pb.codes[q] === 3) emitCNOT(q, p1);
  }
  // Now both pa and pb are strictly diagonal Z-strings!
  for (let q = 0; q < n; q++) {
    assert.ok(pa.codes[q] === 0 || pa.codes[q] === 3);
    assert.ok(pb.codes[q] === 0 || pb.codes[q] === 3);
  }
  return { ops, pa, pb };
}

function allocState(nQubits) {
  const ptr = mod._malloc(256);
  assert.ok(ptr !== 0, "Moonlab _malloc failed");
  mod.HEAPU8.fill(0, ptr, ptr + 256);
  const rc = mod._quantum_state_init(ptr, nQubits);
  assert.equal(rc, 0, "Moonlab _quantum_state_init failed");
  return ptr;
}

function freeState(ptr) {
  mod._quantum_state_free(ptr);
  mod._free(ptr);
}

function prepareState(ptr, nQubits, stateName) {
  if (stateName.startsWith("basis_")) {
    const bits = stateName.slice(6); // MSB..LSB binary string of index
    const idx = parseInt(bits, 2);
    for (let q = 0; q < nQubits; q++) {
      if ((idx >> q) & 1) mod._gate_pauli_x(ptr, q);
    }
  } else if (stateName === "plus_all") {
    for (let q = 0; q < nQubits; q++) mod._gate_hadamard(ptr, q);
  } else if (stateName === "ghz_plus") {
    mod._gate_hadamard(ptr, 0);
    for (let q = 0; q < nQubits - 1; q++) mod._gate_cnot(ptr, q, q + 1);
  } else if (stateName === "ghz_phase_i") {
    mod._gate_hadamard(ptr, 0);
    mod._gate_s(ptr, 0);
    for (let q = 0; q < nQubits - 1; q++) mod._gate_cnot(ptr, q, q + 1);
  } else if (stateName === "non_clifford_tilted") {
    mod._gate_ry(ptr, 0, Math.PI / 3.0);
    mod._gate_rz(ptr, 0, Math.PI / 5.0);
    mod._gate_hadamard(ptr, 1);
    mod._gate_cnot(ptr, 0, 1);
    if (nQubits === 4) {
      mod._gate_ry(ptr, 2, Math.PI / 4.0);
      mod._gate_rz(ptr, 3, Math.PI / 7.0);
      mod._gate_cnot(ptr, 1, 2);
      mod._gate_cnot(ptr, 2, 3);
      mod._gate_hadamard(ptr, 3);
    }
  } else {
    throw new Error(`Unknown state: ${stateName}`);
  }
}

function readBornProbs(ptr, nQubits) {
  const dim = 1 << nQubits;
  const ampPtr = mod.HEAPU32[(ptr + 8) >> 2];
  const base = ampPtr >> 3;
  const probs = new Float64Array(dim);
  for (let i = 0; i < dim; i++) {
    const re = mod.HEAPF64[base + 2 * i];
    const im = mod.HEAPF64[base + 2 * i + 1];
    probs[i] = re * re + im * im;
  }
  return probs;
}

function zEigenvalue(pauli, basisIdx) {
  let parity = 0;
  for (let q = 0; q < pauli.codes.length; q++) {
    if (pauli.codes[q] === 3 && ((basisIdx >> q) & 1)) parity ^= 1;
  }
  return (parity === 0 ? 1 : -1) * pauli.sign;
}

function runMoonlabContext(nQubits, stateName, wordA, wordB, sign) {
  const { ops, pa, pb } = synthesizeDiagonalizer(wordA, wordB);
  const ptr = allocState(nQubits);
  try {
    prepareState(ptr, nQubits, stateName);
    for (const op of ops) {
      if (op[0] === "hadamard") mod._gate_hadamard(ptr, op[1]);
      else if (op[0] === "s_dagger") mod._gate_s_dagger(ptr, op[1]);
      else if (op[0] === "cnot") mod._gate_cnot(ptr, op[1], op[2]);
    }
    const probs = readBornProbs(ptr, nQubits);
    const out = {
      "+++": 0, "++-": 0, "+-+": 0, "+--": 0,
      "-++": 0, "-+-": 0, "--+": 0, "---": 0,
    };
    for (let idx = 0; idx < probs.length; idx++) {
      const oa = zEigenvalue(pa, idx);
      const ob = zEigenvalue(pb, idx);
      const oc = sign * oa * ob;
      const key =
        (oa > 0 ? "+" : "-") +
        (ob > 0 ? "+" : "-") +
        (oc > 0 ? "+" : "-");
      out[key] += probs[idx];
    }
    return { outcomes: out, gateCount: ops.length };
  } finally {
    freeState(ptr);
  }
}

// 2. Load exact Python dense-projector reference (33 doilies x 15 lines x 8 states = 3,960 cases)
const ref = JSON.parse(
  readFileSync(new URL("results/dense_projector_reference.json", ROOT), "utf8")
);

let maxAbsError = 0;
let maxWrongParityMass = 0;
let maxNormError = 0;
let totalCases = 0;
let totalProbs = 0;
let totalGates = 0;
const byDoilyType = { two_qubit: 0, four_qubit_projected: 0 };

for (const c of ref.cases) {
  const { outcomes, gateCount } = runMoonlabContext(
    c.qubits,
    c.state,
    c.words[0],
    c.words[1],
    c.sign
  );
  let sum = 0;
  let wrong = 0;
  for (const [k, expectedP] of Object.entries(c.outcomes)) {
    const gotP = outcomes[k];
    const diff = Math.abs(gotP - expectedP);
    if (diff > maxAbsError) maxAbsError = diff;
    assert.ok(
      diff < 1e-12,
      `Moonlab mismatch on ${c.doily_id} ${c.state} ${c.words.join(",")} outcome ${k}: got=${gotP}, expected=${expectedP}`
    );
    sum += gotP;
    const oa = k[0] === "+" ? 1 : -1;
    const ob = k[1] === "+" ? 1 : -1;
    const oc = k[2] === "+" ? 1 : -1;
    if (oa * ob * oc !== c.sign) wrong += gotP;
    totalProbs++;
  }
  maxNormError = Math.max(maxNormError, Math.abs(sum - 1.0));
  maxWrongParityMass = Math.max(maxWrongParityMass, wrong);
  totalCases++;
  totalGates += gateCount;
  if (c.qubits === 2) byDoilyType.two_qubit++;
  else byDoilyType.four_qubit_projected++;
}

assert.equal(totalCases, 3960);
assert.equal(totalProbs, 31680);
assert.equal(maxWrongParityMass, 0);
assert.ok(maxAbsError < 1e-13);

// 3. Explicit Negative Mutation Controls (proving the bridge catches every P0 fault class!)
//    (a) Wrong sign mutation on (XX, YY, ZZ): flipping -1 -> +1 yields L1 error = 2.0 (100% wrong parity!)
const trueRef = ref.cases.find(
  (c) =>
    c.doily_id === "two-qubit-doily" &&
    c.state === "non_clifford_tilted" &&
    c.sign === -1 &&
    c.words.includes("XX") &&
    c.words.includes("YY")
);
const negSignRun = runMoonlabContext(2, "non_clifford_tilted", trueRef.words[0], trueRef.words[1], +1);
const negSignL1 = Object.entries(trueRef.outcomes).reduce(
  (acc, [k, p]) => acc + Math.abs(p - negSignRun.outcomes[k]),
  0
);
assert.ok(Math.abs(negSignL1 - 2.0) < 1e-12, `Expected L1=2.0 on flipped sign, got ${negSignL1}`);

//    (b) Endianness / wire-order swap mutation across all 4-qubit contexts on non_clifford_tilted
let wireSwapMaxDiff = 0;
let wireSwapDetectedCount = 0;
for (const c4 of ref.cases.filter((c) => c.qubits === 4 && c.state === "non_clifford_tilted")) {
  const swappedRun = runMoonlabContext(
    4,
    "non_clifford_tilted",
    [...c4.words[0]].reverse().join(""),
    [...c4.words[1]].reverse().join(""),
    c4.sign
  );
  const diff = Math.max(
    ...Object.entries(c4.outcomes).map(([k, p]) => Math.abs(p - swappedRun.outcomes[k]))
  );
  if (diff > wireSwapMaxDiff) wireSwapMaxDiff = diff;
  if (diff > 1e-3) wireSwapDetectedCount++;
}
assert.ok(wireSwapMaxDiff > 0.2, `Wire-swap negative control must diverge visibly, got ${wireSwapMaxDiff}`);
assert.ok(wireSwapDetectedCount > 100, `Expected >100 contexts to catch wire swap, got ${wireSwapDetectedCount}`);

//    (c) Non-commuting pair rejected by Clifford diagonalizer
let rejectedNonCommuting = false;
try {
  synthesizeDiagonalizer("XI", "ZI");
} catch {
  rejectedNonCommuting = true;
}
assert.equal(rejectedNonCommuting, true);

const report = {
  engine: "tsotchke-moonlab-wasm-1.2.1",
  upstream_repo: "https://github.com/tsotchke/moonlab",
  pinned_commit: "cd3b2347e3739327548708073d7e4ac710cc6a6c",
  pinned_sha256: observedHashes,
  wasm32_abi_canary: abiCanary,
  canonical_fnv1a_64: ref.canonical_fnv1a_64,
  doilies_replayed: 33,
  signed_contexts_replayed: 495,
  states_per_context: 8,
  total_circuit_executions: totalCases,
  total_joint_probabilities_verified: totalProbs,
  cases_by_dimension: byDoilyType,
  total_clifford_diagonalization_gates: totalGates,
  max_abs_error_vs_numpy_dense_projectors: maxAbsError,
  max_wrong_parity_mass: maxWrongParityMass,
  max_normalization_error: maxNormError,
  negative_controls: {
    wrong_sign_mutation_l1_error: negSignL1,
    wire_swap_mutation_max_diff: wireSwapMaxDiff,
    wire_swap_detected_contexts: wireSwapDetectedCount,
    non_commuting_pair_rejected: rejectedNonCommuting,
  },
};

writeFileSync(
  new URL("results/moonlab_wasm_replay.json", ROOT),
  JSON.stringify(report, null, 2) + "\n",
  "utf8"
);
console.log(JSON.stringify(report, null, 2));
