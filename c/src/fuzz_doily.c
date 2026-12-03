/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Deterministic 100k-iteration C11 fuzzer testing:
 * 1. Multi-qubit Pauli commutation symmetry, real-phase invariant, and triple-sign symmetry.
 * 2. Moment-to-probability zero-leakage on wrong-parity outcomes and exact sum = 8.
 * 3. DIMACS 4-clause CNF parity equivalence against XOR triple equation.
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static uint8_t phase1(uint8_t p, uint8_t q) {
    if ((p == 1 && q == 3) || (p == 3 && q == 2) || (p == 2 && q == 1)) return 1;
    if ((p == 3 && q == 1) || (p == 2 && q == 3) || (p == 1 && q == 2)) return 3;
    return 0;
}

static uint8_t clash1(uint8_t p, uint8_t q) {
    return (p != 0 && q != 0 && p != q) ? 1u : 0u;
}

int main(int argc, char **argv) {
    long iters = (argc > 1) ? strtol(argv[1], NULL, 10) : 100000L;
    uint64_t seed = 0x20261202deadbeefULL;
    long comm_pairs = 0;

    for (long t = 0; t < iters; t++) {
        uint64_t r1 = splitmix64(&seed);
        uint64_t r2 = splitmix64(&seed);
        int width = 1 + (int)(r1 % 12u);
        uint8_t u[12], v[12], w[12];
        int cl_uv = 0, cl_vu = 0, ph_uv = 0, ph_vu = 0;
        for (int k = 0; k < width; k++) {
            u[k] = (uint8_t)((r1 >> (unsigned)(2 * k)) & 3u);
            v[k] = (uint8_t)((r2 >> (unsigned)(2 * k)) & 3u);
            w[k] = u[k] ^ v[k];
            cl_uv += clash1(u[k], v[k]);
            cl_vu += clash1(v[k], u[k]);
            ph_uv += phase1(u[k], v[k]);
            ph_vu += phase1(v[k], u[k]);
        }
        assert(cl_uv == cl_vu);
        assert(((ph_uv + ph_vu) & 3) == 0);
        assert((ph_uv & 1) == (cl_uv & 1));
        if ((cl_uv & 1) == 0) {
            comm_pairs++;
            int neg_uv = ((ph_uv & 3) == 2);
            int neg_vu = ((ph_vu & 3) == 2);
            int ph_uw = 0;
            for (int k = 0; k < width; k++) ph_uw += phase1(u[k], w[k]);
            int neg_uw = ((ph_uw & 3) == 2);
            assert(neg_uv == neg_vu && neg_uv == neg_uw);

            /* Moment-to-probability exact zero-leakage & normalization check */
            int s = neg_uv ? -1 : 1;
            int ma = (int)((int64_t)(r1 % 11u) - 5);
            int mb = (int)((int64_t)(r2 % 11u) - 5);
            int mc = (int)((int64_t)((r1 >> 16) % 11u) - 5);
            int sum8 = 0;
            for (int oa = -1; oa <= 1; oa += 2) {
                for (int ob = -1; ob <= 1; ob += 2) {
                    for (int oc = -1; oc <= 1; oc += 2) {
                        int p8 = 1 + oa * ma + ob * mb + oc * mc
                               + oa * ob * (s * mc) + oa * oc * (s * mb) + ob * oc * (s * ma)
                               + oa * ob * oc * s;
                        if (oa * ob * oc == -s) assert(p8 == 0);
                        sum8 += p8;
                    }
                }
            }
            assert(sum8 == 8);
        }
        /* DIMACS 4-clause equivalence check */
        int a = (int)(r1 & 1u), b = (int)((r1 >> 1) & 1u), c = (int)((r1 >> 2) & 1u), neg = (int)((r1 >> 3) & 1u);
        int cnf = neg
            ? ((a || b || c) && (!a || !b || c) && (!a || b || !c) && (a || !b || !c))
            : ((!a || b || c) && (a || !b || c) && (a || b || !c) && (!a || !b || !c));
        assert(cnf == ((a ^ b ^ c) == neg));
    }
    printf("PASS fuzz_doily: %ld iterations (%ld commuting triples), 0 failures\n", iters, comm_pairs);
    return 0;
}
