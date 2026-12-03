/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Dedicated clang libFuzzer harness (`make libfuzzer`, Build Standard B15).
 * Fuzzes arbitrary n-qubit Pauli word pairs (width 1..32) against exact commutation
 * symmetry, real-phase parity mod 2, and triple-sign symmetry laws (QCB-001).
 */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

static uint8_t clash1(uint8_t p, uint8_t q) {
    return (p != 0 && q != 0 && p != q) ? 1u : 0u;
}

static uint8_t phase1(uint8_t p, uint8_t q) {
    if ((p == 1 && q == 3) || (p == 3 && q == 2) || (p == 2 && q == 1)) return 1u;
    if ((p == 3 && q == 1) || (p == 2 && q == 3) || (p == 1 && q == 2)) return 3u;
    return 0u;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 2) return 0;
    size_t n = size / 2;
    if (n > 32) n = 32;

    unsigned cl_ab = 0, cl_ba = 0;
    unsigned ph_ab = 0, ph_ba = 0;
    for (size_t i = 0; i < n; i++) {
        uint8_t a = data[2 * i] & 3u;
        uint8_t b = data[2 * i + 1] & 3u;
        cl_ab += clash1(a, b);
        cl_ba += clash1(b, a);
        ph_ab += phase1(a, b);
        ph_ba += phase1(b, a);
    }

    /* T1d: Commutation symmetry */
    assert((cl_ab & 1u) == (cl_ba & 1u));
    /* T1e & T1f: Real phase parity & triple-sign symmetry on commuting pairs */
    if ((cl_ab & 1u) == 0u) {
        assert((ph_ab & 1u) == 0u);
        assert((ph_ba & 1u) == 0u);
        assert(((ph_ab & 3u) == 2u) == ((ph_ba & 3u) == 2u));
    }
    return 0;
}
