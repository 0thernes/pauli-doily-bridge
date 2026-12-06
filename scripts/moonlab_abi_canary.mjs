// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// WASM32 Struct-Offset Runtime ABI Canary for Tsotchke Moonlab v1.2.1.
// Proves before any measurement that HEAPU32[(ptr + 8) >> 2] points to the
// 8-byte-aligned double _Complex amplitude array, that complex real/imag
// interleaving & S-gate (+i) conventions match, and that qubit 0 is LSB.

import assert from "node:assert/strict";

export const MOONLAB_AMP_PTR_OFFSET = 8;

function allocCanaryState(mod, nQubits) {
  const ptr = mod._malloc(256);
  assert.ok(ptr !== 0, "Moonlab ABI canary: _malloc failed");
  mod.HEAPU8.fill(0, ptr, ptr + 256);
  const rc = mod._quantum_state_init(ptr, nQubits);
  assert.equal(rc, 0, `Moonlab ABI canary: _quantum_state_init(${nQubits}) returned ${rc}`);
  return ptr;
}

function readAmplitudes(mod, ptr, nQubits, offset = MOONLAB_AMP_PTR_OFFSET) {
  const dim = 1 << nQubits;
  const ampPtr = mod.HEAPU32[(ptr + offset) >> 2];
  assert.ok(ampPtr !== 0 && (ampPtr & 7) === 0, `Moonlab ABI canary: invalid ampPtr=${ampPtr} at offset ${offset}`);
  const base = ampPtr >> 3;
  const out = [];
  for (let i = 0; i < dim; i++) {
    out.push([mod.HEAPF64[base + 2 * i], mod.HEAPF64[base + 2 * i + 1]]);
  }
  return out;
}

function maxAmpErr(got, expected) {
  let m = 0;
  for (let i = 0; i < expected.length; i++) {
    m = Math.max(m, Math.abs(got[i][0] - expected[i][0]), Math.abs(got[i][1] - expected[i][1]));
  }
  return m;
}

/**
 * Run all 6 pre-flight WASM32 ABI probes (|0>, |1>, |+>, |i+>, X_0|00>, X_1|00>).
 * Throws an AssertionError immediately if any struct offset, complex layout,
 * phase convention, or qubit-endianness bit deviates by > 1e-14.
 */
export function verifyMoonlabWasmAbiCanary(mod) {
  const s = Math.SQRT1_2;
  const probes = [
    { name: "|0>", n: 1, prep: () => {}, exp: [[1, 0], [0, 0]] },
    { name: "|1>", n: 1, prep: (p) => mod._gate_pauli_x(p, 0), exp: [[0, 0], [1, 0]] },
    { name: "|+>", n: 1, prep: (p) => mod._gate_hadamard(p, 0), exp: [[s, 0], [s, 0]] },
    {
      name: "|i+>",
      n: 1,
      prep: (p) => {
        mod._gate_hadamard(p, 0);
        mod._gate_s(p, 0);
      },
      exp: [[s, 0], [0, s]],
    },
    { name: "X0|00>=|01>", n: 2, prep: (p) => mod._gate_pauli_x(p, 0), exp: [[0, 0], [1, 0], [0, 0], [0, 0]] },
    { name: "X1|00>=|10>", n: 2, prep: (p) => mod._gate_pauli_x(p, 1), exp: [[0, 0], [0, 0], [1, 0], [0, 0]] },
  ];

  let maxError = 0;
  const results = [];
  for (const pr of probes) {
    const ptr = allocCanaryState(mod, pr.n);
    try {
      pr.prep(ptr);
      const amps = readAmplitudes(mod, ptr, pr.n, MOONLAB_AMP_PTR_OFFSET);
      const err = maxAmpErr(amps, pr.exp);
      assert.ok(
        err < 1e-14,
        `Moonlab WASM32 ABI canary failed on probe ${pr.name}: maxErr=${err}`
      );
      maxError = Math.max(maxError, err);
      results.push({ probe: pr.name, max_err: err, passed: true });
    } finally {
      mod._quantum_state_free(ptr);
      mod._free(ptr);
    }
  }

  // Negative self-check: reading at wrong offset (+12) must NOT pass |0> probe
  let wrongOffsetRejected = false;
  const ptrNeg = allocCanaryState(mod, 1);
  try {
    const badPtr = mod.HEAPU32[(ptrNeg + 12) >> 2];
    if (badPtr === 0 || (badPtr & 7) !== 0) {
      wrongOffsetRejected = true;
    } else {
      const amps = readAmplitudes(mod, ptrNeg, 1, 12);
      if (maxAmpErr(amps, [[1, 0], [0, 0]]) > 1e-6) wrongOffsetRejected = true;
    }
  } catch {
    wrongOffsetRejected = true;
  } finally {
    mod._quantum_state_free(ptrNeg);
    mod._free(ptrNeg);
  }
  assert.equal(wrongOffsetRejected, true, "Moonlab ABI canary negative offset check failed");

  return {
    passed: true,
    amp_ptr_offset_bytes: MOONLAB_AMP_PTR_OFFSET,
    probes_verified: results.length,
    max_amplitude_error: maxError,
    wrong_offset_rejected: wrongOffsetRejected,
    probes: results,
  };
}
