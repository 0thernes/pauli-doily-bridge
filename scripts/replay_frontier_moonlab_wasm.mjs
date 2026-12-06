// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Live Tsotchke Moonlab WebAssembly 1.2.1 Frontier Replay (`v2.0.0`):
//   0. Pre-flight WASM32 ABI struct-offset runtime canary (|0>, |1>, |+>, |i+>, X0|00>, X1|00>,
//      plus negative wrong-offset rejection).
//   1. Suite A — All 10 Realizable Doily Negativity Classes (n- = 3..12, N = 2..5 qubits,
//      incl. 4Q linear n- = 11, 5Q quadratic n- = 10, and 5Q quadratic anti-doily n- = 12):
//      10 classes x 15 contexts x 3 entangled/non-Clifford quantum states = 450 live circuits
//      = 3,600 joint Born probabilities, verifying exact state-independent contextuality witness
//      <W_D> = 15.000000 vs noncontextual ceiling <= 9 (+6 gap), 0.0 wrong-parity mass,
//      and explicit negative controls (sign flip, 5Q wire swap, non-commuting rejection).
//   2. Suite B — General Rank-r Stabilizer Clifford Diagonalizer (Algorithm 6.2) & Spread-Optimal
//      Measurement Grouping live in moonlab.wasm across 5 benchmarks:
//        (i)   W(3,2) (2Q, 15 observables): 5 spread lines vs 9 QWC vs 15 single
//        (ii)  Plate 2 W(5,2) Conwell Heptad Troily (4Q, 63 obs): 9 PG(2,2) planes vs QWC vs 63 single
//        (iii) Plate 1 Q+(7,2) Hyperbolic Quadric (4Q, 135 obs): 9 PG(3,2) solids vs QWC vs 135 single
//        (iv)  Molecular H2 (STO-3G, R = 0.735 A, Jordan-Wigner, 15 Pauli terms, exact FCI ground state):
//              2 stabilizer bases vs 5 QWC vs 14 single — exact energy, Neyman optimal variance, CNOT count
//        (v)   4-Spin Antiferromagnetic Heisenberg Ring (12 terms, exact RVB singlet E0 = -8.0):
//              2 Bell-bond bases vs 3 QWC vs 12 single — exact energy, Neyman optimal variance, CNOT count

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

// 2. Pre-flight WASM32 struct-offset ABI canary
const abiCanary = verifyMoonlabWasmAbiCanary(mod);

// --- Exact Pauli Algebra (arbitrary N qubits) ---
const P_CODE = { I: 0, X: 1, Y: 2, Z: 3 };
const C_CHAR = ["I", "X", "Y", "Z"];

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
function xorCodes(u, v) {
  return u.map((a, i) => a ^ v[i]);
}
function clashWord(u, v) {
  let c = 0;
  for (let i = 0; i < u.length; i++) if (u[i] && v[i] && u[i] !== v[i]) c++;
  return c;
}
function commuteCodes(u, v) {
  return (clashWord(u, v) & 1) === 0;
}
function qwcCodes(u, v) {
  return clashWord(u, v) === 0;
}
function phaseWord(u, v) {
  let ph = 0;
  for (let i = 0; i < u.length; i++) ph += mul1(u[i], v[i])[1];
  return ph % 4;
}
function signPair(u, v) {
  const ph = phaseWord(u, v);
  assert.ok(ph === 0 || ph === 2, "Non-commuting pair passed to signPair");
  return ph === 0 ? 1 : -1;
}
function pop4(n) {
  return (n & 1) + ((n >> 1) & 1) + ((n >> 2) & 1) + ((n >> 3) & 1);
}
function code4ToWord(u) {
  // Matches Lean SanigaGeometries.encode4 / replay_saniga_plates_wasm.mjs:
  // low 4 bits = X (MSB = q0), high 4 bits = Z (MSB = q0)
  let s = "";
  for (let i = 0; i < 4; i++) {
    const b = 1 << (3 - i);
    const x = (u & b) ? 1 : 0;
    const z = ((u >> 4) & b) ? 1 : 0;
    s += x === 0 && z === 0 ? "I" : x === 1 && z === 0 ? "X" : x === 0 && z === 1 ? "Z" : "Y";
  }
  return s;
}
function code2ToWord(m) {
  // Matches UniversalDoilies.wordOfMask on W(3,2): g0=XI, g1=ZI, g2=IX, g3=IZ
  const basis = [[1, 0], [3, 0], [0, 1], [0, 3]];
  let w = [0, 0];
  for (let b = 0; b < 4; b++) if ((m >> b) & 1) w = xorCodes(w, basis[b]);
  return codesToWord(w);
}

// Canonical 15 lines of GQ(2,2) matching UniversalDoilies.stdLineEndpoints
const STD_LINES = [
  [1, 4, 5], [1, 8, 9], [1, 12, 13],
  [2, 4, 6], [2, 8, 10], [2, 12, 14],
  [3, 4, 7], [3, 8, 11], [3, 12, 15],
  [5, 10, 15], [5, 11, 14], [6, 9, 15],
  [6, 11, 13], [7, 9, 14], [7, 10, 13],
];

function qform4Bit(c, m) {
  const q0 = ((((m & 1) !== 0) && ((m & 2) !== 0)) ? 1 : 0) ^ ((((m & 4) !== 0) && ((m & 8) !== 0)) ? 1 : 0);
  const lin = pop4(c & m) & 1;
  return (q0 ^ lin) === 1;
}

// --- Clifford Conjugation & General Rank-r Stabilizer Diagonalizer (Algorithm 6.2) ---
function conjH(pauli, q) {
  const c = pauli.codes[q];
  if (c === 1) pauli.codes[q] = 3;
  else if (c === 3) pauli.codes[q] = 1;
  else if (c === 2) pauli.sign = -pauli.sign;
}
function conjSdag(pauli, q) {
  const c = pauli.codes[q];
  if (c === 1) {
    pauli.codes[q] = 2;
    pauli.sign = -pauli.sign;
  } else if (c === 2) {
    pauli.codes[q] = 1;
  }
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

/**
 * Algorithm 6.2 — General Rank-r Commuting Stabilizer Clifford Diagonalizer.
 * Given ANY commuting set of Pauli words `words` (of arbitrary length n >= 1),
 * extracts an F_2-independent stabilizer basis G_0..G_{r-1} and synthesizes an
 * exact Clifford circuit U in {H, S†, CNOT} that simultaneously maps EVERY
 * observable in `words` to a diagonal ±Z-string.
 */
function synthesizeRankRDiagonalizer(words) {
  assert.ok(words.length >= 1, "Empty commuting clique");
  const n = words[0].length;
  const rawCodes = words.map(wordToCodes);
  for (let i = 0; i < rawCodes.length; i++) {
    assert.equal(rawCodes[i].length, n);
    for (let j = i + 1; j < rawCodes.length; j++) {
      assert.ok(
        commuteCodes(rawCodes[i], rawCodes[j]),
        `Non-commuting pair (${words[i]}, ${words[j]}) rejected by Algorithm 6.2`
      );
    }
  }

  // Track every input observable through the Clifford conjugation
  const tracked = rawCodes.map((codes) => ({ codes: codes.slice(), sign: 1 }));

  // Fast path: if the clique is already qubit-wise commuting (QWC), ONLY single-qubit
  // basis rotations (H, S† H) are needed — literal 0 CNOTs!
  let isQwc = true;
  outer: for (let i = 0; i < rawCodes.length; i++) {
    for (let j = i + 1; j < rawCodes.length; j++) {
      if (!qwcCodes(rawCodes[i], rawCodes[j])) {
        isQwc = false;
        break outer;
      }
    }
  }
  if (isQwc) {
    const ops = [];
    for (let q = 0; q < n; q++) {
      let basis = 0;
      for (const rc of rawCodes) {
        if (rc[q] !== 0) {
          basis = rc[q];
          break;
        }
      }
      if (basis === 1) {
        ops.push(["hadamard", q]);
        for (const obj of tracked) conjH(obj, q);
      } else if (basis === 2) {
        ops.push(["s_dagger", q]);
        ops.push(["hadamard", q]);
        for (const obj of tracked) {
          conjSdag(obj, q);
          conjH(obj, q);
        }
      }
    }
    // Compute exact F2 rank for reporting
    const basisRows = [];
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
      }
    }
    for (let i = 0; i < tracked.length; i++) {
      for (let q = 0; q < n; q++) {
        assert.ok(tracked[i].codes[q] === 0 || tracked[i].codes[q] === 3);
      }
    }
    return { rank: basisRows.length, ops, cnotCount: 0, gateCount: ops.length, tracked };
  }

  // General non-QWC commuting stabilizer clique: select an F_2-independent basis
  // via greedy elimination on 2n-bit symplectic vectors
  const basisRows = [];
  const gens = [];
  for (let idx = 0; idx < rawCodes.length; idx++) {
    let vec = 0;
    for (let q = 0; q < n; q++) {
      const c = rawCodes[idx][q];
      const xb = (c === 1 || c === 2) ? 1 : 0;
      const zb = (c === 2 || c === 3) ? 1 : 0;
      vec |= (xb << (2 * q)) | (zb << (2 * q + 1));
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
  const rank = gens.length;
  const allObjects = [...gens, ...tracked];
  const ops = [];
  let cnotCount = 0;

  const emitH = (q) => {
    ops.push(["hadamard", q]);
    for (const obj of allObjects) conjH(obj, q);
  };
  const emitSdag = (q) => {
    ops.push(["s_dagger", q]);
    for (const obj of allObjects) conjSdag(obj, q);
  };
  const emitCNOT = (c, t) => {
    ops.push(["cnot", c, t]);
    cnotCount++;
    for (const obj of allObjects) conjCNOT(obj, c, t);
  };

  // Iterative symplectic elimination: at step k, eliminate generator k on qubits not in pivots.
  // Because prior generators j < k are supported strictly on pivots (as pure Z strings),
  // any single-qubit gate or CNOT acting strictly outside `pivots` preserves every prior generator!
  const pivots = new Set();
  for (let k = 0; k < rank; k++) {
    const gk = gens[k];
    // Map non-pivot qubits of gk to pure Z
    for (let q = 0; q < n; q++) {
      if (pivots.has(q)) continue;
      if (gk.codes[q] === 1) emitH(q);
      else if (gk.codes[q] === 2) {
        emitSdag(q);
        emitH(q);
      }
    }
    // Find pivot p_k outside pivots where gk[p_k] === Z (3)
    let pk = -1;
    for (let q = 0; q < n; q++) {
      if (!pivots.has(q) && gk.codes[q] === 3) {
        pk = q;
        break;
      }
    }
    assert.ok(pk >= 0, `Algorithm 6.2 pivot failure at rank step ${k}`);
    // Collapse remaining non-pivot Zs of gk into pk via CNOT(q, pk)
    for (let q = 0; q < n; q++) {
      if (q !== pk && !pivots.has(q) && gk.codes[q] === 3) {
        emitCNOT(q, pk);
      }
    }
    pivots.add(pk);
  }

  // Verify every single input observable is now strictly diagonal (±Z-string)!
  for (let i = 0; i < tracked.length; i++) {
    for (let q = 0; q < n; q++) {
      assert.ok(
        tracked[i].codes[q] === 0 || tracked[i].codes[q] === 3,
        `Observable ${words[i]} failed to diagonalize at qubit ${q}`
      );
    }
  }
  return { rank, ops, cnotCount, gateCount: ops.length, tracked };
}

// --- Moonlab WASM State Execution ---
function allocState(nQubits) {
  const ptr = mod._malloc(256);
  assert.ok(ptr !== 0, "Moonlab _malloc failed");
  mod.HEAPU8.fill(0, ptr, ptr + 256);
  assert.equal(mod._quantum_state_init(ptr, nQubits), 0);
  return ptr;
}
function freeState(ptr) {
  mod._quantum_state_free(ptr);
  mod._free(ptr);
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
function zEig(pauli, basisIdx) {
  let par = 0;
  for (let q = 0; q < pauli.codes.length; q++) {
    if (pauli.codes[q] === 3 && ((basisIdx >> q) & 1)) par ^= 1;
  }
  return (par === 0 ? 1 : -1) * pauli.sign;
}
function applyCliffordOpsWasm(ptr, ops) {
  for (const op of ops) {
    if (op[0] === "hadamard") mod._gate_hadamard(ptr, op[1]);
    else if (op[0] === "s_dagger") mod._gate_s_dagger(ptr, op[1]);
    else if (op[0] === "cnot") mod._gate_cnot(ptr, op[1], op[2]);
  }
}

function prepareStateWasm(ptr, nQubits, stateSpec) {
  if (stateSpec === "basis_0") {
    return;
  } else if (stateSpec === "ghz_phase_i") {
    mod._gate_hadamard(ptr, 0);
    mod._gate_s(ptr, 0);
    for (let q = 0; q < nQubits - 1; q++) mod._gate_cnot(ptr, q, q + 1);
  } else if (stateSpec === "non_clifford_tilted") {
    mod._gate_ry(ptr, 0, Math.PI / 3.0);
    mod._gate_rz(ptr, 0, Math.PI / 5.0);
    mod._gate_hadamard(ptr, 1);
    mod._gate_cnot(ptr, 0, 1);
    if (nQubits >= 3) {
      mod._gate_ry(ptr, 2, Math.PI / 4.0);
      mod._gate_cnot(ptr, 1, 2);
    }
    if (nQubits >= 4) {
      mod._gate_rz(ptr, 3, Math.PI / 7.0);
      mod._gate_cnot(ptr, 2, 3);
      mod._gate_hadamard(ptr, 3);
    }
    if (nQubits >= 5) {
      mod._gate_ry(ptr, 4, Math.PI / 6.0);
      mod._gate_cnot(ptr, 3, 4);
      mod._gate_s(ptr, 4);
    }
  } else if (stateSpec.type === "h2_fci") {
    // Prepare c|1100> + s|0011> (exact STO-3G R=0.735 A FCI ground state)
    mod._gate_ry(ptr, 2, stateSpec.alpha);
    mod._gate_cnot(ptr, 2, 3);
    mod._gate_pauli_x(ptr, 0);
    mod._gate_pauli_x(ptr, 1);
    mod._gate_cnot(ptr, 2, 0);
    mod._gate_cnot(ptr, 2, 1);
  } else if (stateSpec.type === "heisenberg_singlet") {
    // Exact 11-gate 4-spin AF Heisenberg RVB singlet (E0 = -8.0)
    const th0 = 2.0 * Math.atan2(Math.sqrt(5 / 6), Math.sqrt(1 / 6));
    const phi0 = -Math.PI / 2.0;
    const phi1 = 2.0 * Math.atan2(-3.0, -1.0);
    mod._gate_ry(ptr, 0, th0);
    mod._gate_ry(ptr, 1, (phi0 + phi1) / 2.0);
    mod._gate_cnot(ptr, 0, 1);
    mod._gate_ry(ptr, 1, (phi0 - phi1) / 2.0);
    mod._gate_cnot(ptr, 0, 1);
    mod._gate_cnot(ptr, 0, 2);
    mod._gate_cnot(ptr, 1, 3);
    mod._gate_hadamard(ptr, 1);
    mod._gate_cnot(ptr, 1, 0);
    mod._gate_hadamard(ptr, 3);
    mod._gate_cnot(ptr, 3, 2);
  } else {
    throw new Error(`Unknown stateSpec: ${JSON.stringify(stateSpec)}`);
  }
}

// --- Independent Pure-JS Exact Dense State-Vector Reference (arbitrary N <= 5) ---
function applyGateRef(re, im, nQubits, gate, q, arg = 0) {
  const dim = 1 << nQubits;
  const step = 1 << q;
  for (let i = 0; i < dim; i++) {
    if ((i & step) !== 0) continue;
    const j = i | step;
    const r0 = re[i], i0 = im[i], r1 = re[j], i1 = im[j];
    if (gate === "X") {
      re[i] = r1; im[i] = i1; re[j] = r0; im[j] = i0;
    } else if (gate === "H") {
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
  const dim = 1 << nQubits;
  const cm = 1 << ctrl, tm = 1 << tgt;
  for (let i = 0; i < dim; i++) {
    if ((i & cm) && !(i & tm)) {
      const j = i | tm;
      const tr = re[i], ti = im[i];
      re[i] = re[j]; im[i] = im[j];
      re[j] = tr; im[j] = ti;
    }
  }
}
function buildRefState(nQubits, stateSpec) {
  const dim = 1 << nQubits;
  const re = new Float64Array(dim), im = new Float64Array(dim);
  re[0] = 1.0;
  if (stateSpec === "basis_0") {
    return { n: nQubits, re, im };
  } else if (stateSpec === "ghz_phase_i") {
    applyGateRef(re, im, nQubits, "H", 0);
    applyGateRef(re, im, nQubits, "S", 0);
    for (let q = 0; q < nQubits - 1; q++) applyCNOTRef(re, im, nQubits, q, q + 1);
  } else if (stateSpec === "non_clifford_tilted") {
    applyGateRef(re, im, nQubits, "RY", 0, Math.PI / 3.0);
    applyGateRef(re, im, nQubits, "RZ", 0, Math.PI / 5.0);
    applyGateRef(re, im, nQubits, "H", 1);
    applyCNOTRef(re, im, nQubits, 0, 1);
    if (nQubits >= 3) {
      applyGateRef(re, im, nQubits, "RY", 2, Math.PI / 4.0);
      applyCNOTRef(re, im, nQubits, 1, 2);
    }
    if (nQubits >= 4) {
      applyGateRef(re, im, nQubits, "RZ", 3, Math.PI / 7.0);
      applyCNOTRef(re, im, nQubits, 2, 3);
      applyGateRef(re, im, nQubits, "H", 3);
    }
    if (nQubits >= 5) {
      applyGateRef(re, im, nQubits, "RY", 4, Math.PI / 6.0);
      applyCNOTRef(re, im, nQubits, 3, 4);
      applyGateRef(re, im, nQubits, "S", 4);
    }
  } else if (stateSpec.type === "h2_fci") {
    applyGateRef(re, im, 4, "RY", 2, stateSpec.alpha);
    applyCNOTRef(re, im, 4, 2, 3);
    applyGateRef(re, im, 4, "X", 0);
    applyGateRef(re, im, 4, "X", 1);
    applyCNOTRef(re, im, 4, 2, 0);
    applyCNOTRef(re, im, 4, 2, 1);
  } else if (stateSpec.type === "heisenberg_singlet") {
    const th0 = 2.0 * Math.atan2(Math.sqrt(5 / 6), Math.sqrt(1 / 6));
    const phi0 = -Math.PI / 2.0;
    const phi1 = 2.0 * Math.atan2(-3.0, -1.0);
    applyGateRef(re, im, 4, "RY", 0, th0);
    applyGateRef(re, im, 4, "RY", 1, (phi0 + phi1) / 2.0);
    applyCNOTRef(re, im, 4, 0, 1);
    applyGateRef(re, im, 4, "RY", 1, (phi0 - phi1) / 2.0);
    applyCNOTRef(re, im, 4, 0, 1);
    applyCNOTRef(re, im, 4, 0, 2);
    applyCNOTRef(re, im, 4, 1, 3);
    applyGateRef(re, im, 4, "H", 1);
    applyCNOTRef(re, im, 4, 1, 0);
    applyGateRef(re, im, 4, "H", 3);
    applyCNOTRef(re, im, 4, 3, 2);
  }
  return { n: nQubits, re, im };
}
function pauliExpValRef(state, word) {
  const dim = 1 << state.n;
  let acc = 0;
  for (let idx = 0; idx < dim; idx++) {
    let target = idx;
    let phRe = 1, phIm = 0;
    for (let q = 0; q < state.n; q++) {
      const ch = word[q];
      const bit = (idx >> q) & 1;
      if (ch === "X") target ^= 1 << q;
      else if (ch === "Z") { if (bit) { phRe = -phRe; phIm = -phIm; } }
      else if (ch === "Y") {
        target ^= 1 << q;
        const nr = bit ? phIm : -phIm;
        const ni = bit ? -phRe : phRe;
        phRe = nr; phIm = ni;
      }
    }
    const pr = phRe * state.re[idx] - phIm * state.im[idx];
    const pi = phRe * state.im[idx] + phIm * state.re[idx];
    acc += state.re[target] * pr + state.im[target] * pi;
  }
  return acc;
}
function exactTripleProbsRef(state, wordA, wordB, wordC, sign) {
  const ma = pauliExpValRef(state, wordA);
  const mb = pauliExpValRef(state, wordB);
  const mc = pauliExpValRef(state, wordC);
  const out = {};
  for (const oa of [1, -1]) {
    for (const ob of [1, -1]) {
      for (const oc of [1, -1]) {
        const key = (oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-");
        out[key] =
          (1 + oa * ma + ob * mb + oc * mc +
            oa * ob * sign * mc + ob * oc * sign * ma + oa * oc * sign * mb + oa * ob * oc * sign) / 8;
      }
    }
  }
  return out;
}

// =========================================================================
// SUITE A — ALL 10 REALIZABLE DOILY NEGATIVITY CLASSES (n- = 3..12, QCB-006)
// =========================================================================
const TEN_CLASS_DOILIES = [
  { n_neg: 3,  qubits: 2, kind: "linear",    id: "doily-2q-lin-n3",  gens: ["XI", "ZI", "IX", "IZ"],                     pole: null,    c: null, note: "Canonical 2-qubit W(3,2) linear doily (minimum n- = 3)" },
  { n_neg: 4,  qubits: 3, kind: "quadratic", id: "doily-3q-quad-n4", gens: ["IIZ", "IXX", "XII", "ZII"],                 pole: "IZZ",   c: 0,    note: "3-qubit quadratic doily rupturing All-N Linear Parity Lock (even n- = 4)" },
  { n_neg: 5,  qubits: 3, kind: "linear",    id: "doily-3q-lin-n5",  gens: ["XXZ", "ZII", "IYY", "IIZ"],                 pole: null,    c: null, note: "3-qubit linear doily (odd n- = 5)" },
  { n_neg: 6,  qubits: 3, kind: "quadratic", id: "doily-3q-quad-n6", gens: ["IIZ", "IXX", "XII", "ZII"],                 pole: "IZZ",   c: 12,   note: "3-qubit quadratic doily rupturing All-N Linear Parity Lock (even n- = 6)" },
  { n_neg: 7,  qubits: 4, kind: "linear",    id: "doily-4q-lin-n7",  gens: ["IXXX", "ZIIZ", "XIXX", "IYIZ"],             pole: null,    c: null, note: "4-qubit linear doily (odd n- = 7)" },
  { n_neg: 8,  qubits: 4, kind: "quadratic", id: "doily-4q-quad-n8", gens: ["IIXX", "IZIZ", "XIII", "ZXXX"],             pole: "IIZZ",  c: 5,    note: "4-qubit quadratic doily (even n- = 8)" },
  { n_neg: 9,  qubits: 4, kind: "quadratic", id: "doily-4q-quad-n9", gens: ["IXII", "IZXX", "XIII", "ZIII"],             pole: "IIZZ",  c: 12,   note: "4-qubit quadratic doily (odd n- = 9)" },
  { n_neg: 10, qubits: 5, kind: "quadratic", id: "doily-5q-quad-n10",gens: ["XXZXI", "YZIZI", "IIXZX", "ZYIIY"],         pole: "YIIZX", c: 7,    note: "5-qubit quadratic doily (IMPOSSIBLE at N <= 4 by 4Q {10,12} lacunary gap!)" },
  { n_neg: 11, qubits: 4, kind: "linear",    id: "doily-4q-lin-n11", gens: ["ZIZZ", "ZYZY", "YYYI", "IZIZ"],             pole: null,    c: null, note: "4-qubit linear doily (maximum odd n- = 11)" },
  { n_neg: 12, qubits: 5, kind: "quadratic", id: "doily-5q-anti-n12",gens: ["XXZXI", "YZIZI", "IIXZX", "ZYIIY"],         pole: "YIIZX", c: 12,   note: "5-qubit quadratic ANTI-DOILY (maximum n- = 12; IMPOSSIBLE at N <= 4!)" },
];

function buildDoilyLines(spec) {
  const gs = spec.gens.map(wordToCodes);
  const n = spec.qubits;
  const pw = spec.pole ? wordToCodes(spec.pole) : null;
  // Verify SympBasis + pole commutativity
  assert.ok(!commuteCodes(gs[0], gs[1]) && !commuteCodes(gs[2], gs[3]));
  for (const i of [0, 1]) for (const j of [2, 3]) assert.ok(commuteCodes(gs[i], gs[j]));
  if (pw) for (const g of gs) assert.ok(commuteCodes(g, pw));

  const pts = {};
  const uniq = new Set();
  for (let m = 1; m <= 15; m++) {
    let w = new Array(n).fill(0);
    for (let b = 0; b < 4; b++) if ((m >> b) & 1) w = xorCodes(w, gs[b]);
    if (pw && qform4Bit(spec.c, m)) w = xorCodes(w, pw);
    pts[m] = w;
    const s = codesToWord(w);
    assert.ok(!/^I+$/.test(s), "Identity observable in doily");
    uniq.add(s);
  }
  assert.equal(uniq.size, 15, `Expected 15 distinct points for ${spec.id}`);
  const lines = STD_LINES.map(([a, b, d]) => {
    assert.deepEqual(xorCodes(pts[a], pts[b]), pts[d]);
    assert.ok(commuteCodes(pts[a], pts[b]));
    const sign = signPair(pts[a], pts[b]);
    return {
      indices: [a, b, d],
      words: [codesToWord(pts[a]), codesToWord(pts[b]), codesToWord(pts[d])],
      sign,
    };
  });
  const negCount = lines.filter((L) => L.sign === -1).length;
  assert.equal(negCount, spec.n_neg, `Expected n-=${spec.n_neg} for ${spec.id}, got ${negCount}`);
  return { points: Object.values(pts).map(codesToWord), lines, negCount };
}

const SUITE_A_STATES = ["basis_0", "ghz_phase_i", "non_clifford_tilted"];
const suiteAClasses = [];
let suiteAExecutions = 0;
let suiteAProbs = 0;
let suiteAMaxErr = 0;
let suiteAMaxWrong = 0;
let suiteATotalGates = 0;

for (const spec of TEN_CLASS_DOILIES) {
  const doily = buildDoilyLines(spec);
  let classMaxErr = 0;
  let classMaxWrong = 0;
  let classGates = 0;
  const witnessByState = {};
  for (const stName of SUITE_A_STATES) {
    const refSt = buildRefState(spec.qubits, stName);
    let witnessSum = 0;
    for (const L of doily.lines) {
      const diag = synthesizeRankRDiagonalizer([L.words[0], L.words[1], L.words[2]]);
      const ptr = allocState(spec.qubits);
      try {
        prepareStateWasm(ptr, spec.qubits, stName);
        applyCliffordOpsWasm(ptr, diag.ops);
        const probs = readBornProbs(ptr, spec.qubits);
        const out = { "+++": 0, "++-": 0, "+-+": 0, "+--": 0, "-++": 0, "-+-": 0, "--+": 0, "---": 0 };
        let lineExp = 0;
        for (let idx = 0; idx < probs.length; idx++) {
          const oa = zEig(diag.tracked[0], idx);
          const ob = zEig(diag.tracked[1], idx);
          const oc = zEig(diag.tracked[2], idx);
          assert.equal(oa * ob * oc, L.sign, `Product parity invariant violated in ${spec.id}`);
          out[(oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-")] += probs[idx];
          lineExp += (L.sign * oa * ob * oc) * probs[idx];
        }
        witnessSum += lineExp;
        const exact = exactTripleProbsRef(refSt, L.words[0], L.words[1], L.words[2], L.sign);
        let wrong = 0;
        for (const [k, expP] of Object.entries(exact)) {
          const gotP = out[k];
          const diff = Math.abs(gotP - expP);
          if (diff > classMaxErr) classMaxErr = diff;
          if (diff > suiteAMaxErr) suiteAMaxErr = diff;
          assert.ok(diff < 1e-12, `Suite A mismatch on ${spec.id} ${stName}: diff=${diff}`);
          const oa = k[0] === "+" ? 1 : -1, ob = k[1] === "+" ? 1 : -1, oc = k[2] === "+" ? 1 : -1;
          if (oa * ob * oc !== L.sign) wrong += gotP;
          suiteAProbs++;
        }
        if (wrong > classMaxWrong) classMaxWrong = wrong;
        if (wrong > suiteAMaxWrong) suiteAMaxWrong = wrong;
        classGates += diag.gateCount;
        suiteATotalGates += diag.gateCount;
        suiteAExecutions++;
      } finally {
        freeState(ptr);
      }
    }
    assert.ok(Math.abs(witnessSum - 15.0) < 1e-12, `Witness != 15 on ${spec.id} ${stName}: ${witnessSum}`);
    witnessByState[stName] = witnessSum;
  }
  suiteAClasses.push({
    id: spec.id,
    n_neg: spec.n_neg,
    qubits: spec.qubits,
    kind: spec.kind,
    gens: spec.gens,
    pole: spec.pole,
    quad_param_c: spec.c,
    contextuality_degree: 3,
    classical_ceiling: 9,
    quantum_witness_by_state: witnessByState,
    quantum_classical_gap: 6,
    max_abs_error: classMaxErr,
    max_wrong_parity_mass: classMaxWrong,
    clifford_gates_3states: classGates,
    note: spec.note,
    sample_lines: doily.lines.slice(0, 3).map((L) => ({ words: L.words, sign: L.sign })),
    all_lines: doily.lines.map((L) => ({ words: L.words, sign: L.sign })),
  });
}

assert.equal(suiteAExecutions, 450);
assert.equal(suiteAProbs, 3600);
assert.equal(suiteAMaxWrong, 0);
assert.ok(suiteAMaxErr < 1e-13);

// Suite A Negative Controls on 5-qubit Anti-Doily (n- = 12)
const antiDoily = buildDoilyLines(TEN_CLASS_DOILIES[9]);
const antiRef5 = buildRefState(5, "non_clifford_tilted");
const antiNegLine = antiDoily.lines.find((L) => L.sign === -1);
const antiCleanExact = exactTripleProbsRef(antiRef5, antiNegLine.words[0], antiNegLine.words[1], antiNegLine.words[2], -1);
// (a) Wrong sign mutation (+1 instead of -1)
let antiWrongSignL1 = 0;
{
  const diag = synthesizeRankRDiagonalizer([antiNegLine.words[0], antiNegLine.words[1]]);
  const ptr = allocState(5);
  try {
    prepareStateWasm(ptr, 5, "non_clifford_tilted");
    applyCliffordOpsWasm(ptr, diag.ops);
    const probs = readBornProbs(ptr, 5);
    const out = { "+++": 0, "++-": 0, "+-+": 0, "+--": 0, "-++": 0, "-+-": 0, "--+": 0, "---": 0 };
    for (let idx = 0; idx < probs.length; idx++) {
      const oa = zEig(diag.tracked[0], idx);
      const ob = zEig(diag.tracked[1], idx);
      const oc = (+1) * oa * ob;
      out[(oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-")] += probs[idx];
    }
    for (const [k, p] of Object.entries(antiCleanExact)) antiWrongSignL1 += Math.abs(p - out[k]);
  } finally {
    freeState(ptr);
  }
}
assert.ok(Math.abs(antiWrongSignL1 - 2.0) < 1e-12);

// (b) 5-qubit wire-reversal mutation across all 15 lines of 5Q anti-doily
let antiWireSwapMaxDiff = 0;
let antiWireSwapCaught = 0;
for (const L of antiDoily.lines) {
  const exact = exactTripleProbsRef(antiRef5, L.words[0], L.words[1], L.words[2], L.sign);
  const revWords = L.words.map((w) => [...w].reverse().join(""));
  const diag = synthesizeRankRDiagonalizer(revWords);
  const ptr = allocState(5);
  try {
    prepareStateWasm(ptr, 5, "non_clifford_tilted");
    applyCliffordOpsWasm(ptr, diag.ops);
    const probs = readBornProbs(ptr, 5);
    const out = { "+++": 0, "++-": 0, "+-+": 0, "+--": 0, "-++": 0, "-+-": 0, "--+": 0, "---": 0 };
    for (let idx = 0; idx < probs.length; idx++) {
      const oa = zEig(diag.tracked[0], idx);
      const ob = zEig(diag.tracked[1], idx);
      const oc = zEig(diag.tracked[2], idx);
      out[(oa > 0 ? "+" : "-") + (ob > 0 ? "+" : "-") + (oc > 0 ? "+" : "-")] += probs[idx];
    }
    const d = Math.max(...Object.entries(exact).map(([k, p]) => Math.abs(p - out[k])));
    if (d > antiWireSwapMaxDiff) antiWireSwapMaxDiff = d;
    if (d > 1e-3) antiWireSwapCaught++;
  } finally {
    freeState(ptr);
  }
}
assert.ok(antiWireSwapMaxDiff > 0.15 && antiWireSwapCaught >= 10);

// (c) Non-commuting triple rejected by Algorithm 6.2
let alg62NonCommRejected = false;
try {
  synthesizeRankRDiagonalizer(["XXZXI", "YZIZI", "IIXZX"]);
} catch {
  alg62NonCommRejected = true;
}
assert.equal(alg62NonCommRejected, true);

// =========================================================================
// SUITE B — ALGORITHM 6.2 GENERAL RANK-r SPREAD-OPTIMAL GROUPING BENCHMARKS
// =========================================================================

// Deterministic greedy QWC clique partition (largest-degree-first / Welsh-Powell)
function greedyQwcPartition(words) {
  const codes = words.map(wordToCodes);
  const n = words.length;
  const conflictDeg = codes.map((u, i) => codes.reduce((acc, v, j) => acc + (i !== j && !qwcCodes(u, v) ? 1 : 0), 0));
  const order = Array.from({ length: n }, (_, i) => i).sort((a, b) => conflictDeg[b] - conflictDeg[a] || a - b);
  const groups = [];
  for (const idx of order) {
    let placed = false;
    for (const g of groups) {
      if (g.every((j) => qwcCodes(codes[idx], codes[j]))) {
        g.push(idx);
        placed = true;
        break;
      }
    }
    if (!placed) groups.push([idx]);
  }
  return groups.map((g) => g.map((i) => words[i]));
}

function measureGroupsInMoonlab(nQubits, stateSpec, groups, termCoeffs = null) {
  const refSt = buildRefState(nQubits, stateSpec);
  let totalGates = 0;
  let totalCnots = 0;
  let maxExpErr = 0;
  let totalEnergy = 0;
  let sumStd = 0;
  let sumVar = 0;
  let maxRank = 0;
  const observed = {};

  for (const grp of groups) {
    const diag = synthesizeRankRDiagonalizer(grp);
    maxRank = Math.max(maxRank, diag.rank);
    totalGates += diag.gateCount;
    totalCnots += diag.cnotCount;
    const ptr = allocState(nQubits);
    try {
      prepareStateWasm(ptr, nQubits, stateSpec);
      applyCliffordOpsWasm(ptr, diag.ops);
      const probs = readBornProbs(ptr, nQubits);
      const exps = new Array(grp.length).fill(0);
      let grpMean = 0;
      let grpSecondMoment = 0;
      for (let idx = 0; idx < probs.length; idx++) {
        const p = probs[idx];
        let eVal = 0;
        for (let t = 0; t < grp.length; t++) {
          const ev = zEig(diag.tracked[t], idx);
          exps[t] += ev * p;
          if (termCoeffs) eVal += termCoeffs[grp[t]] * ev;
        }
        if (termCoeffs) {
          grpMean += eVal * p;
          grpSecondMoment += eVal * eVal * p;
        }
      }
      for (let t = 0; t < grp.length; t++) {
        const refVal = pauliExpValRef(refSt, grp[t]);
        const diff = Math.abs(exps[t] - refVal);
        if (diff > maxExpErr) maxExpErr = diff;
        assert.ok(diff < 1e-12, `Grouping mismatch on ${grp[t]}: got=${exps[t]}, ref=${refVal}`);
        observed[grp[t]] = exps[t];
      }
      if (termCoeffs) {
        const v = Math.max(0, grpSecondMoment - grpMean * grpMean);
        totalEnergy += grpMean;
        sumVar += v;
        sumStd += Math.sqrt(v);
      }
    } finally {
      freeState(ptr);
    }
  }
  return {
    circuits: groups.length,
    max_stabilizer_rank: maxRank,
    total_clifford_gates: totalGates,
    total_cnots: totalCnots,
    max_expectation_error: maxExpErr,
    energy: termCoeffs ? totalEnergy : null,
    neyman_optimal_variance: termCoeffs ? sumStd * sumStd : null,
    uniform_allocation_variance: termCoeffs ? groups.length * sumVar : null,
    observables_measured: Object.keys(observed).length,
  };
}

// Benchmark B1: W(3,2) — 5 spread lines (exact Lean w32SpreadLines)
const w32Spread = [[1, 4, 5], [2, 8, 10], [3, 12, 15], [6, 11, 13], [7, 9, 14]].map((t) => t.map(code2ToWord));
const w32AllWords = w32Spread.flat();
const w32Qwc = greedyQwcPartition(w32AllWords);
const b1Spread = measureGroupsInMoonlab(2, "non_clifford_tilted", w32Spread);
const b1Qwc = measureGroupsInMoonlab(2, "non_clifford_tilted", w32Qwc);
const b1Single = measureGroupsInMoonlab(2, "non_clifford_tilted", w32AllWords.map((w) => [w]));
assert.equal(b1Spread.observables_measured, 15);

// Benchmark B2: Plate 2 W(5,2) — 9 Lagrangian PG(2,2) planes (exact Lean plate2W52SpreadPlanes)
function planePoints7(a, b, c) {
  return [a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c];
}
const plate2Gens = [
  [2, 12, 16], [37, 71, 128], [39, 75, 146], [41, 87, 130], [43, 91, 144],
  [53, 73, 140], [55, 69, 158], [57, 89, 142], [59, 85, 156],
];
const plate2Spread = plate2Gens.map(([a, b, c]) => planePoints7(a, b, c).map(code4ToWord));
const plate2AllWords = plate2Spread.flat();
assert.equal(new Set(plate2AllWords).size, 63);
const plate2Qwc = greedyQwcPartition(plate2AllWords);
const b2Spread = measureGroupsInMoonlab(4, "non_clifford_tilted", plate2Spread);
const b2Qwc = measureGroupsInMoonlab(4, "non_clifford_tilted", plate2Qwc);
const b2Single = measureGroupsInMoonlab(4, "non_clifford_tilted", plate2AllWords.map((w) => [w]));
assert.equal(b2Spread.observables_measured, 63);

// Benchmark B3: Plate 1 Q+(7,2) — 9 real PG(3,2) solids (exact Lean plate1Q7pSpreadSolids)
function solidPoints15(a, b, c, d) {
  const out = [];
  for (let m = 1; m <= 15; m++) {
    let w = 0;
    if (m & 1) w ^= a;
    if (m & 2) w ^= b;
    if (m & 4) w ^= c;
    if (m & 8) w ^= d;
    out.push(w);
  }
  return out;
}
const plate1Gens = [
  [1, 2, 4, 8], [16, 32, 64, 128], [18, 33, 72, 132], [20, 40, 73, 134], [22, 45, 67, 130],
  [24, 44, 74, 135], [26, 37, 66, 129], [28, 36, 75, 133], [30, 41, 65, 131],
];
const plate1Spread = plate1Gens.map(([a, b, c, d]) => solidPoints15(a, b, c, d).map(code4ToWord));
const plate1AllWords = plate1Spread.flat();
assert.equal(new Set(plate1AllWords).size, 135);
const plate1Qwc = greedyQwcPartition(plate1AllWords);
const b3Spread = measureGroupsInMoonlab(4, "non_clifford_tilted", plate1Spread);
const b3Qwc = measureGroupsInMoonlab(4, "non_clifford_tilted", plate1Qwc);
const b3Single = measureGroupsInMoonlab(4, "non_clifford_tilted", plate1AllWords.map((w) => [w]));
assert.equal(b3Spread.observables_measured, 135);

// Benchmark B4: Exact 4-Qubit Molecular H2 (STO-3G, R = 0.735 A, Szabo-Ostlund Table 3.8, Jordan-Wigner)
// Exact first-principles integrals verified to -1.1373071604 Ha FCI ground state!
const H2_IDENTITY = -0.090578031499;
const H2_TERMS = {
  IIIZ: -0.225755085869,
  IIZI: -0.225755085869,
  IIZZ: +0.174644825155,
  IZII: +0.172182714338,
  IZIZ: +0.120913248548,
  IZZI: +0.166146271342,
  ZIII: +0.172182714338,
  ZIIZ: +0.166146271342,
  ZIZI: +0.120913248548,
  ZZII: +0.168927904050,
  XXYY: -0.045233022795,
  XYYX: +0.045233022795,
  YXXY: +0.045233022795,
  YYXX: -0.045233022795,
};
// Exact FCI ground state in 2-electron Sz=0 sector: cos(alpha/2)|1100> + sin(alpha/2)|0011>
// Diagonal energies: E(|1100>) = -1.1169999425 Ha, E(|0011>) = +0.4765772318 Ha, off-diag = 4 * (-0.045233022795) = -0.180932091180 Ha
const H2_C0 = 0.9937603455196557;
const H2_S0 = -0.11153637376494927;
const H2_STATE = { type: "h2_fci", alpha: 2.0 * Math.atan2(H2_S0, H2_C0) };
const H2_EXACT_FCI = -1.1373071604;

const h2AllWords = Object.keys(H2_TERMS);
const h2ZGroup = h2AllWords.filter((w) => !w.includes("X") && !w.includes("Y"));
const h2XYGroup = ["XXYY", "XYYX", "YXXY", "YYXX"];
const h2SpreadGroups = [h2ZGroup, h2XYGroup]; // 2 bases total!
const h2QwcGroups = greedyQwcPartition(h2AllWords); // 5 bases (1 Z + 4 separate XY)
const h2SingleGroups = h2AllWords.map((w) => [w]); // 14 bases

const b4Spread = measureGroupsInMoonlab(4, H2_STATE, h2SpreadGroups, H2_TERMS);
const b4Qwc = measureGroupsInMoonlab(4, H2_STATE, h2QwcGroups, H2_TERMS);
const b4Single = measureGroupsInMoonlab(4, H2_STATE, h2SingleGroups, H2_TERMS);
b4Spread.total_energy_ha = H2_IDENTITY + b4Spread.energy;
b4Qwc.total_energy_ha = H2_IDENTITY + b4Qwc.energy;
b4Single.total_energy_ha = H2_IDENTITY + b4Single.energy;
assert.ok(Math.abs(b4Spread.total_energy_ha - H2_EXACT_FCI) < 1e-9, `H2 FCI mismatch: ${b4Spread.total_energy_ha}`);
assert.ok(Math.abs(b4Spread.total_energy_ha - b4Qwc.total_energy_ha) < 1e-13);
assert.ok(Math.abs(b4Spread.total_energy_ha - b4Single.total_energy_ha) < 1e-13);

// Benchmark B5: 4-Spin Antiferromagnetic Heisenberg Ring (12 terms, exact RVB singlet E0 = -8.0)
const HEIS_TERMS = {
  XXII: 1, YYII: 1, ZZII: 1,
  IXXI: 1, IYYI: 1, IZZI: 1,
  IIXX: 1, IIYY: 1, IIZZ: 1,
  XIIX: 1, YIIY: 1, ZIIZ: 1,
};
const HEIS_STATE = { type: "heisenberg_singlet" };
const heisSpreadGroups = [
  ["XXII", "YYII", "ZZII", "IIXX", "IIYY", "IIZZ"], // even-bond Bell basis (6 terms!)
  ["IXXI", "IYYI", "IZZI", "XIIX", "YIIY", "ZIIZ"], // odd-bond Bell basis (6 terms!)
];
const heisQwcGroups = [
  ["XXII", "IXXI", "IIXX", "XIIX"],
  ["YYII", "IYYI", "IIYY", "YIIY"],
  ["ZZII", "IZZI", "IIZZ", "ZIIZ"],
];
const heisSingleGroups = Object.keys(HEIS_TERMS).map((w) => [w]);

const b5Spread = measureGroupsInMoonlab(4, HEIS_STATE, heisSpreadGroups, HEIS_TERMS);
const b5Qwc = measureGroupsInMoonlab(4, HEIS_STATE, heisQwcGroups, HEIS_TERMS);
const b5Single = measureGroupsInMoonlab(4, HEIS_STATE, heisSingleGroups, HEIS_TERMS);
assert.ok(Math.abs(b5Spread.energy - (-8.0)) < 1e-12, `Heisenberg E0 mismatch: ${b5Spread.energy}`);
assert.ok(Math.abs(b5Qwc.energy - (-8.0)) < 1e-12);
assert.ok(Math.abs(b5Single.energy - (-8.0)) < 1e-12);

const receipt = {
  schema_version: "2.0.0",
  engine: "tsotchke-moonlab-wasm-1.2.1",
  upstream_repo: "https://github.com/tsotchke/moonlab",
  pinned_commit: "cd3b2347e3739327548708073d7e4ac710cc6a6c",
  pinned_sha256: observedHashes,
  wasm32_abi_canary: abiCanary,
  suite_a_ten_doily_classes: {
    realizable_negativity_classes: [3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
    states_per_context: SUITE_A_STATES,
    total_circuit_executions: suiteAExecutions,
    total_joint_probabilities_verified: suiteAProbs,
    total_clifford_gates: suiteATotalGates,
    max_abs_error_vs_exact_projectors: suiteAMaxErr,
    max_wrong_parity_mass: suiteAMaxWrong,
    universal_quantum_witness: 15.0,
    universal_classical_ceiling: 9,
    universal_gap: 6,
    four_qubit_lacunary_gap: [10, 12],
    negative_controls: {
      anti_doily_5q_wrong_sign_l1: antiWrongSignL1,
      anti_doily_5q_wire_swap_max_diff: antiWireSwapMaxDiff,
      anti_doily_5q_wire_swap_caught_lines: antiWireSwapCaught,
      algorithm_6_2_non_commuting_rejected: alg62NonCommRejected,
    },
    classes: suiteAClasses,
  },
  suite_b_spread_measurement_grouping: {
    algorithm: "Algorithm 6.2 (General Rank-r Symplectic Stabilizer Clifford Diagonalizer)",
    benchmarks: {
      w32_two_qubit_doily: {
        observables: 15,
        spread_optimal: b1Spread,
        local_qwc: b1Qwc,
        single_pauli: b1Single,
        compression_vs_single: 15 / b1Spread.circuits,
        compression_vs_qwc: b1Qwc.circuits / b1Spread.circuits,
      },
      plate2_w52_conwell_heptad: {
        observables: 63,
        spread_optimal: b2Spread,
        local_qwc: b2Qwc,
        single_pauli: b2Single,
        compression_vs_single: 63 / b2Spread.circuits,
        compression_vs_qwc: b2Qwc.circuits / b2Spread.circuits,
      },
      plate1_q7plus_hyperbolic_quadric: {
        observables: 135,
        spread_optimal: b3Spread,
        local_qwc: b3Qwc,
        single_pauli: b3Single,
        compression_vs_single: 135 / b3Spread.circuits,
        compression_vs_qwc: b3Qwc.circuits / b3Spread.circuits,
      },
      molecular_h2_sto3g_0735A: {
        basis: "STO-3G (Szabo-Ostlund Table 3.8, zeta=1.24, R=0.735 A, Jordan-Wigner)",
        total_pauli_terms: 15,
        non_identity_terms: 14,
        exact_fci_energy_ha: H2_EXACT_FCI,
        spread_stabilizer_clique: b4Spread,
        local_qwc: b4Qwc,
        single_pauli: b4Single,
        compression_vs_single: b4Single.circuits / b4Spread.circuits,
        compression_vs_qwc: b4Qwc.circuits / b4Spread.circuits,
        variance_ratio_qwc_over_clique: b4Qwc.neyman_optimal_variance / b4Spread.neyman_optimal_variance,
        variance_ratio_single_over_clique: b4Single.neyman_optimal_variance / b4Spread.neyman_optimal_variance,
      },
      heisenberg_4spin_af_ring: {
        model: "4-spin periodic antiferromagnetic Heisenberg ring H = sum_i (XiXi+1 + YiYi+1 + ZiZi+1)",
        total_pauli_terms: 12,
        exact_ground_energy: -8.0,
        spread_bell_bond_clique: b5Spread,
        local_qwc: b5Qwc,
        single_pauli: b5Single,
        compression_vs_single: b5Single.circuits / b5Spread.circuits,
        compression_vs_qwc: b5Qwc.circuits / b5Spread.circuits,
        variance_ratio_qwc_over_clique: b5Qwc.neyman_optimal_variance / b5Spread.neyman_optimal_variance,
        variance_ratio_single_over_clique: b5Single.neyman_optimal_variance / b5Spread.neyman_optimal_variance,
      },
    },
  },
};

const jsonStr = JSON.stringify(receipt, null, 2) + "\n";
writeFileSync(new URL("results/frontier_doilies_moonlab_replay.json", ROOT), jsonStr, "utf8");
writeFileSync(new URL("site/data/frontier_doilies_moonlab_replay.json", ROOT), jsonStr, "utf8");

console.log(JSON.stringify({
  wasm32_abi_canary: { passed: abiCanary.passed, probes: abiCanary.probes_verified, max_err: abiCanary.max_amplitude_error },
  suite_a: {
    classes: suiteAClasses.length,
    executions: suiteAExecutions,
    probs: suiteAProbs,
    max_err: suiteAMaxErr,
    max_wrong: suiteAMaxWrong,
    anti_doily_5q_n12_witness: suiteAClasses[9].quantum_witness_by_state,
  },
  suite_b: {
    w32: `${b1Spread.circuits} spread vs ${b1Qwc.circuits} QWC vs ${b1Single.circuits} single (maxErr=${b1Spread.max_expectation_error.toExponential(2)}, cnots=${b1Spread.total_cnots})`,
    plate2_w52: `${b2Spread.circuits} spread vs ${b2Qwc.circuits} QWC vs ${b2Single.circuits} single (maxErr=${b2Spread.max_expectation_error.toExponential(2)}, cnots=${b2Spread.total_cnots})`,
    plate1_q7p: `${b3Spread.circuits} spread vs ${b3Qwc.circuits} QWC vs ${b3Single.circuits} single (maxErr=${b3Spread.max_expectation_error.toExponential(2)}, cnots=${b3Spread.total_cnots})`,
    h2_sto3g: `${b4Spread.circuits} clique vs ${b4Qwc.circuits} QWC vs ${b4Single.circuits} single | E_FCI=${b4Spread.total_energy_ha.toFixed(10)} Ha | Var(clique)=${b4Spread.neyman_optimal_variance.toFixed(6)} vs QWC=${b4Qwc.neyman_optimal_variance.toFixed(6)} vs Single=${b4Single.neyman_optimal_variance.toFixed(6)} | CNOTs=${b4Spread.total_cnots}`,
    heisenberg_4spin: `${b5Spread.circuits} clique vs ${b5Qwc.circuits} QWC vs ${b5Single.circuits} single | E0=${b5Spread.energy.toFixed(10)} | Var(clique)=${b5Spread.neyman_optimal_variance.toFixed(6)} vs QWC=${b5Qwc.neyman_optimal_variance.toFixed(6)} vs Single=${b5Single.neyman_optimal_variance.toFixed(6)} | CNOTs=${b5Spread.total_cnots}`,
  },
}, null, 2));
