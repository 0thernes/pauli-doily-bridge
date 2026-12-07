/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Strict ISO C11 exact verifier for pauli-doily-bridge:
 * - Two-qubit doily W(3,2) exhaustive 2^15 check (d=3, 640 optima)
 * - Complete 35 balanced 4+4 cuts of the 8-qubit PG(3,2) solid ({0:1, 2:18, 4:16})
 * - Exhaustive 2^15 check on all 32 projected 4-qubit doilies (495 total contexts)
 * - Exact cross-language FNV-1a 64-bit canonical digest matching Rust & Python
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const char *BASIS_8Q[4] = {
    "ZZZIXZIX", "IXIXXIXZ", "IXYIXYIZ", "XZXZYIIY"
};
static const char *GENS_2Q[4] = { "XI", "ZI", "IX", "IZ" };

static uint8_t enc_char(char c) {
    switch (c) {
        case 'I': return 0;
        case 'X': return 1;
        case 'Z': return 2;
        case 'Y': return 3;
        default: assert(0 && "invalid Pauli char"); return 0;
    }
}

static char dec_code(uint8_t c) {
    static const char T[4] = {'I', 'X', 'Z', 'Y'};
    return T[c & 3u];
}

static uint8_t phase1(uint8_t p, uint8_t q) {
    if ((p == 1 && q == 3) || (p == 3 && q == 2) || (p == 2 && q == 1)) return 1;
    if ((p == 3 && q == 1) || (p == 2 && q == 3) || (p == 1 && q == 2)) return 3;
    return 0;
}

static uint8_t clash1(uint8_t p, uint8_t q) {
    return (p != 0 && q != 0 && p != q) ? 1u : 0u;
}

static int pop4(uint8_t x) {
    return (int)((x & 1u) + ((x >> 1) & 1u) + ((x >> 2) & 1u) + ((x >> 3) & 1u));
}

static uint64_t fnv1a_str(uint64_t h, const char *s) {
    for (; *s; s++) {
        h ^= (uint64_t)(uint8_t)(*s);
        h *= 0x100000001b3ULL;
    }
    return h;
}

typedef struct {
    int a, b, c;
    int neg;
} Line;

static int compile_lines(uint8_t words[16][8], int width, Line out[35]) {
    int cnt = 0;
    for (int a = 1; a < 16; a++) {
        for (int b = a + 1; b < 16; b++) {
            int c = a ^ b;
            if (c <= b) continue;
            int cl = 0, ph = 0;
            for (int k = 0; k < width; k++) {
                cl += clash1(words[a][k], words[b][k]);
                ph += phase1(words[a][k], words[b][k]);
            }
            if ((cl & 1) == 0) {
                assert((ph & 1) == 0);
                out[cnt].a = a;
                out[cnt].b = b;
                out[cnt].c = c;
                out[cnt].neg = ((ph & 3) == 2) ? 1 : 0;
                cnt++;
            }
        }
    }
    return cnt;
}

static void gen_words(uint8_t gens[4][8], int width, uint8_t words[16][8]) {
    memset(words, 0, 16 * 8);
    for (int m = 1; m < 16; m++) {
        for (int i = 0; i < 4; i++) {
            if ((m >> i) & 1) {
                for (int k = 0; k < width; k++) words[m][k] ^= gens[i][k];
            }
        }
    }
}

static void check_doily_exhaustive(const Line lines[15], int *best_out, int *cnt_out) {
    int best = 15, cnt = 0;
    for (uint32_t assign = 0; assign < 32768u; assign++) {
        int misses = 0;
        for (int i = 0; i < 15; i++) {
            uint32_t ba = (assign >> (unsigned)(lines[i].a - 1)) & 1u;
            uint32_t bb = (assign >> (unsigned)(lines[i].b - 1)) & 1u;
            uint32_t bc = (assign >> (unsigned)(lines[i].c - 1)) & 1u;
            if ((int)(ba ^ bb ^ bc) != lines[i].neg) misses++;
        }
        if (misses < best) { best = misses; cnt = 1; }
        else if (misses == best) { cnt++; }
    }
    *best_out = best;
    *cnt_out = cnt;
}

static int gf2_rank4(const uint8_t in[4]) {
    uint8_t r[4];
    memcpy(r, in, 4);
    int row = 0;
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int i = row; i < 4; i++) {
            if ((r[i] >> col) & 1u) { piv = i; break; }
        }
        if (piv < 0) continue;
        uint8_t tmp = r[row]; r[row] = r[piv]; r[piv] = tmp;
        for (int i = row + 1; i < 4; i++) {
            if ((r[i] >> col) & 1u) r[i] ^= r[row];
        }
        row++;
    }
    return row;
}

static void fmt_word(const uint8_t w[8], int width, char buf[16]) {
    for (int k = 0; k < width; k++) buf[k] = dec_code(w[k]);
    buf[width] = '\0';
}

/* --- Frontier Exhaustive 3Q & 4Q Doily Census + 10-Class Witnesses (v2.0.0) --- */
static const int STD_LINES[15][3] = {
    {1, 4, 5}, {1, 8, 9}, {1, 12, 13},
    {2, 4, 6}, {2, 8, 10}, {2, 12, 14},
    {3, 4, 7}, {3, 8, 11}, {3, 12, 15},
    {5, 10, 15}, {5, 11, 14}, {6, 9, 15},
    {6, 11, 13}, {7, 9, 14}, {7, 10, 13}
};

static unsigned popcount16(uint16_t x) {
    unsigned c = 0;
    while (x) { x &= (uint16_t)(x - 1u); c++; }
    return c;
}

static unsigned pop4_u8(uint8_t x) {
    return (unsigned)((x & 1u) + ((x >> 1u) & 1u) + ((x >> 2u) & 1u) + ((x >> 3u) & 1u));
}

static int comm4_u8(uint8_t u, uint8_t v) {
    uint8_t ux = (uint8_t)(u & 15u), uz = (uint8_t)(u >> 4u);
    uint8_t vx = (uint8_t)(v & 15u), vz = (uint8_t)(v >> 4u);
    return (int)(((pop4_u8((uint8_t)(ux & vz)) + pop4_u8((uint8_t)(uz & vx))) & 1u) == 0u);
}

static int neg4_u8(uint8_t u, uint8_t v) {
    uint8_t ux = (uint8_t)(u & 15u), uz = (uint8_t)(u >> 4u);
    uint8_t vx = (uint8_t)(v & 15u), vz = (uint8_t)(v >> 4u);
    uint8_t wx = (uint8_t)(ux ^ vx), wz = (uint8_t)(uz ^ vz);
    unsigned ph = pop4_u8((uint8_t)(ux & uz)) + pop4_u8((uint8_t)(vx & vz))
                + 2u * pop4_u8((uint8_t)(uz & vx)) + 4u - pop4_u8((uint8_t)(wx & wz));
    return (ph & 3u) == 2u;
}

static int qform4_bit(unsigned c, unsigned m) {
    unsigned q0 = (unsigned)((((m & 1u) != 0u && (m & 2u) != 0u) ? 1u : 0u)
                           ^ (((m & 4u) != 0u && (m & 8u) != 0u) ? 1u : 0u));
    unsigned lin = pop4_u8((uint8_t)(c & m)) & 1u;
    return (int)((q0 ^ lin) == 1u);
}

static uint16_t coboundary_bits(uint16_t sw) {
    uint16_t out = 0;
    for (int i = 0; i < 15; i++) {
        unsigned ba = ((unsigned)sw >> (unsigned)(STD_LINES[i][0] - 1)) & 1u;
        unsigned bb = ((unsigned)sw >> (unsigned)(STD_LINES[i][1] - 1)) & 1u;
        unsigned bc = ((unsigned)sw >> (unsigned)(STD_LINES[i][2] - 1)) & 1u;
        if (ba ^ bb ^ bc) out |= (uint16_t)(1u << (unsigned)i);
    }
    return out;
}

static uint64_t run_frontier_census(uint64_t lin3[16], uint64_t quad3[16],
                                    uint64_t lin4[16], uint64_t quad4[16]) {
    uint16_t qmasks[16] = {0}, lmasks[16] = {0};
    for (unsigned c = 0; c < 16u; c++) {
        uint16_t qm = 0, lm = 0;
        for (unsigned m = 1u; m < 16u; m++) {
            if (qform4_bit(c, m)) qm |= (uint16_t)(1u << (m - 1u));
            if (pop4_u8((uint8_t)(c & m)) & 1u) lm |= (uint16_t)(1u << (m - 1u));
        }
        qmasks[c] = qm;
        lmasks[c] = lm;
    }

    /* 3-qubit exhaustive census: 63 poles -> 336 linear + 1,008 quadratic */
    uint8_t pts3[63];
    int n3 = 0;
    for (unsigned x = 0; x < 8u; x++) {
        for (unsigned z = 0; z < 8u; z++) {
            uint8_t u = (uint8_t)(x | (z << 4u));
            if (u != 0u) pts3[n3++] = u;
        }
    }
    assert(n3 == 63);
    uint64_t lin3_raw[16] = {0};
    memset(quad3, 0, 16 * sizeof(uint64_t));
    for (int pi = 0; pi < 63; pi++) {
        uint8_t p = pts3[pi];
        uint8_t cosets[15];
        int cn = 0;
        for (int ui = 0; ui < 63; ui++) {
            uint8_t u = pts3[ui];
            if (u != p && comm4_u8(u, p) && u < (uint8_t)(u ^ p)) cosets[cn++] = u;
        }
        assert(cn == 15);
        uint8_t g0 = cosets[0], g1 = 0, g2 = 0, g3 = 0;
        for (int i = 0; i < 15; i++) {
            if (!comm4_u8(g0, cosets[i])) { g1 = cosets[i]; break; }
        }
        for (int i = 0; i < 15; i++) {
            uint8_t v = cosets[i];
            if (comm4_u8(g0, v) && comm4_u8(g1, v)) {
                if (g2 == 0) g2 = v;
                else if (g3 == 0 && !comm4_u8(g2, v)) { g3 = v; break; }
            }
        }
        uint8_t w[16] = {0};
        for (unsigned m = 1u; m < 16u; m++) {
            uint8_t v = 0;
            if (m & 1u) v ^= g0;
            if (m & 2u) v ^= g1;
            if (m & 4u) v ^= g2;
            if (m & 8u) v ^= g3;
            w[m] = v;
        }
        uint16_t nu0 = 0, tau = 0;
        for (int i = 0; i < 15; i++) {
            if (neg4_u8(w[STD_LINES[i][0]], w[STD_LINES[i][1]])) nu0 |= (uint16_t)(1u << (unsigned)i);
        }
        for (unsigned m = 1u; m < 16u; m++) {
            if (neg4_u8(w[m], p)) tau |= (uint16_t)(1u << (m - 1u));
        }
        for (int c = 0; c < 16; c++) {
            unsigned nq = popcount16((uint16_t)(nu0 ^ coboundary_bits((uint16_t)(qmasks[c] & tau))));
            unsigned nl = popcount16((uint16_t)(nu0 ^ coboundary_bits((uint16_t)(lmasks[c] & tau))));
            quad3[nq]++;
            lin3_raw[nl]++;
        }
    }
    for (int k = 0; k < 16; k++) {
        assert(lin3_raw[k] % 3u == 0u);
        lin3[k] = lin3_raw[k] / 3u;
    }
    assert(lin3[3] == 147u && lin3[5] == 162u && lin3[7] == 27u);
    assert(quad3[3] == 333u && quad3[4] == 324u && quad3[5] == 162u && quad3[6] == 108u && quad3[7] == 81u);

    /* 4-qubit exhaustive census: 255 poles x 336 hyp lines x 16 = 1,370,880 quad + 91,392 lin */
    uint64_t lin4_raw[16] = {0};
    memset(quad4, 0, 16 * sizeof(uint64_t));
    for (unsigned pu = 1u; pu <= 255u; pu++) {
        uint8_t p = (uint8_t)pu;
        uint8_t cosets[63];
        int cn = 0;
        for (unsigned uu = 1u; uu <= 255u; uu++) {
            uint8_t u = (uint8_t)uu;
            if (u != p && comm4_u8(u, p) && u < (uint8_t)(u ^ p)) cosets[cn++] = u;
        }
        assert(cn == 63);
        int hyp_cnt = 0;
        for (int i = 0; i < 63; i++) {
            uint8_t h0 = cosets[i];
            for (int j = i + 1; j < 63; j++) {
                uint8_t h1 = cosets[j];
                if (comm4_u8(h0, h1)) continue;
                uint8_t raw2 = (uint8_t)(h0 ^ h1);
                uint8_t alt2 = (uint8_t)(raw2 ^ p);
                uint8_t h2 = raw2 < alt2 ? raw2 : alt2;
                if (h2 <= h1) continue;
                hyp_cnt++;
                uint8_t g0 = 0, g1 = 0, g2 = 0, g3 = 0;
                for (int k = 0; k < 63; k++) {
                    uint8_t v = cosets[k];
                    if (comm4_u8(v, h0) && comm4_u8(v, h1)) {
                        if (g0 == 0) g0 = v;
                        else if (g1 == 0 && !comm4_u8(v, g0)) g1 = v;
                    }
                }
                for (int k = 0; k < 63; k++) {
                    uint8_t v = cosets[k];
                    if (comm4_u8(v, h0) && comm4_u8(v, h1) && comm4_u8(v, g0) && comm4_u8(v, g1)) {
                        if (g2 == 0) g2 = v;
                        else if (g3 == 0 && !comm4_u8(v, g2)) { g3 = v; break; }
                    }
                }
                uint8_t w[16] = {0};
                for (unsigned m = 1u; m < 16u; m++) {
                    uint8_t v = 0;
                    if (m & 1u) v ^= g0;
                    if (m & 2u) v ^= g1;
                    if (m & 4u) v ^= g2;
                    if (m & 8u) v ^= g3;
                    w[m] = v;
                }
                uint16_t nu0 = 0, tau = 0;
                for (int li = 0; li < 15; li++) {
                    if (neg4_u8(w[STD_LINES[li][0]], w[STD_LINES[li][1]])) nu0 |= (uint16_t)(1u << (unsigned)li);
                }
                for (unsigned m = 1u; m < 16u; m++) {
                    if (neg4_u8(w[m], p)) tau |= (uint16_t)(1u << (m - 1u));
                }
                for (int c = 0; c < 16; c++) {
                    unsigned nq = popcount16((uint16_t)(nu0 ^ coboundary_bits((uint16_t)(qmasks[c] & tau))));
                    unsigned nl = popcount16((uint16_t)(nu0 ^ coboundary_bits((uint16_t)(lmasks[c] & tau))));
                    quad4[nq]++;
                    lin4_raw[nl]++;
                }
            }
        }
        assert(hyp_cnt == 336);
    }
    for (int k = 0; k < 16; k++) {
        assert(lin4_raw[k] % 15u == 0u);
        lin4[k] = lin4_raw[k] / 15u;
    }
    assert(lin4[3] == 22596u && lin4[5] == 33696u && lin4[7] == 32184u && lin4[9] == 2592u && lin4[11] == 324u);
    assert(lin4[4] == 0u && lin4[6] == 0u && lin4[8] == 0u && lin4[10] == 0u && lin4[12] == 0u);
    assert(quad4[3] == 210204u && quad4[4] == 313632u && quad4[5] == 255312u && quad4[6] == 183168u);
    assert(quad4[7] == 240408u && quad4[8] == 132192u && quad4[9] == 34992u && quad4[11] == 972u);
    assert(quad4[10] == 0u && quad4[12] == 0u); /* 4Q {10, 12} lacunary gap! */

    uint64_t fdig = 0xcbf29ce484222325ULL;
    for (int k = 0; k < 16; k++) {
        char buf[64];
        snprintf(buf, sizeof(buf), "H3:%d:%llu:%llu\n", k,
                 (unsigned long long)lin3[k], (unsigned long long)quad3[k]);
        fdig = fnv1a_str(fdig, buf);
    }
    for (int k = 0; k < 16; k++) {
        char buf[64];
        snprintf(buf, sizeof(buf), "H4:%d:%llu:%llu\n", k,
                 (unsigned long long)lin4[k], (unsigned long long)quad4[k]);
        fdig = fnv1a_str(fdig, buf);
    }

    /* All 10 realizable doily classes n- = 3..12 (incl. 5Q n-=10 & anti-doily n-=12) */
    typedef struct { int nneg; int width; const char *g[4]; const char *pole; unsigned c; } ClassSpec;
    static const ClassSpec SPECS[10] = {
        {3,  2, {"XI", "ZI", "IX", "IZ"}, NULL, 0},
        {4,  3, {"IIZ", "IXX", "XII", "ZII"}, "IZZ", 0},
        {5,  3, {"XXZ", "ZII", "IYY", "IIZ"}, NULL, 0},
        {6,  3, {"IIZ", "IXX", "XII", "ZII"}, "IZZ", 12},
        {7,  4, {"IXXX", "ZIIZ", "XIXX", "IYIZ"}, NULL, 0},
        {8,  4, {"IIXX", "IZIZ", "XIII", "ZXXX"}, "IIZZ", 5},
        {9,  4, {"IXII", "IZXX", "XIII", "ZIII"}, "IIZZ", 12},
        {10, 5, {"XXZXI", "YZIZI", "IIXZX", "ZYIIY"}, "YIIZX", 7},
        {11, 4, {"ZIZZ", "ZYZY", "YYYI", "IZIZ"}, NULL, 0},
        {12, 5, {"XXZXI", "YZIZI", "IIXZX", "ZYIIY"}, "YIIZX", 12}
    };
    for (int s = 0; s < 10; s++) {
        uint8_t gs[4][8] = {0}, ws[16][8] = {0}, pw[8] = {0};
        int wid = SPECS[s].width;
        for (int i = 0; i < 4; i++)
            for (int k = 0; k < wid; k++) gs[i][k] = enc_char(SPECS[s].g[i][k]);
        gen_words(gs, wid, ws);
        if (SPECS[s].pole) {
            for (int k = 0; k < wid; k++) pw[k] = enc_char(SPECS[s].pole[k]);
            for (unsigned m = 1u; m < 16u; m++) {
                if (qform4_bit(SPECS[s].c, m)) {
                    for (int k = 0; k < wid; k++) ws[m][k] ^= pw[k];
                }
            }
        }
        Line ls[15];
        int nc = 0;
        unsigned mask15 = 0;
        for (int i = 0; i < 15; i++) {
            int a = STD_LINES[i][0], b = STD_LINES[i][1], c = STD_LINES[i][2];
            int cl = 0, ph = 0;
            for (int k = 0; k < wid; k++) {
                assert((ws[a][k] ^ ws[b][k]) == ws[c][k]);
                cl += clash1(ws[a][k], ws[b][k]);
                ph += phase1(ws[a][k], ws[b][k]);
            }
            assert((cl & 1) == 0 && (ph & 1) == 0);
            ls[i].a = a; ls[i].b = b; ls[i].c = c;
            ls[i].neg = ((ph & 3) == 2) ? 1 : 0;
            if (ls[i].neg) { nc++; mask15 |= (1u << (unsigned)i); }
        }
        assert(nc == SPECS[s].nneg);
        int deg = 0, opt = 0;
        check_doily_exhaustive(ls, &deg, &opt);
        assert(deg == 3 && opt == 640);
        char buf[96];
        snprintf(buf, sizeof(buf), "CLASS:N=%d:nneg=%d:d=%d:opt=%d:mask=%04x\n", wid, nc, deg, opt, mask15);
        fdig = fnv1a_str(fdig, buf);
    }
    return fdig;
}

int main(int argc, char **argv) {
    int json_mode = (argc > 1 && strcmp(argv[1], "--json") == 0);

    uint8_t g2[4][8] = {0}, w2[16][8];
    for (int i = 0; i < 4; i++)
        for (int k = 0; k < 2; k++) g2[i][k] = enc_char(GENS_2Q[i][k]);
    gen_words(g2, 2, w2);
    Line l2[35];
    int n2 = compile_lines(w2, 2, l2);
    assert(n2 == 15);
    int d2 = 0, opt2 = 0;
    check_doily_exhaustive(l2, &d2, &opt2);
    assert(d2 == 3 && opt2 == 640);

    uint64_t digest = 0xcbf29ce484222325ULL;
    for (int i = 0; i < 15; i++) {
        char sa[16], sb[16], sc[16], linebuf[64];
        fmt_word(w2[l2[i].a], 2, sa);
        fmt_word(w2[l2[i].b], 2, sb);
        fmt_word(w2[l2[i].c], 2, sc);
        snprintf(linebuf, sizeof(linebuf), "W32:%s,%s,%s:%s\n", sa, sb, sc, l2[i].neg ? "-1" : "+1");
        digest = fnv1a_str(digest, linebuf);
    }

    uint8_t g8[4][8] = {0}, w8[16][8];
    for (int i = 0; i < 4; i++)
        for (int k = 0; k < 8; k++) g8[i][k] = enc_char(BASIS_8Q[i][k]);
    gen_words(g8, 8, w8);
    Line l8[35];
    int n8 = compile_lines(w8, 8, l8);
    assert(n8 == 35);

    int r0 = 0, r2 = 0, r4 = 0, proj = 0;
    for (int b = 1; b < 8; b++) {
        for (int c = b + 1; c < 8; c++) {
            for (int d = c + 1; d < 8; d++) {
                int left[4] = {0, b, c, d};
                int right[4], ri = 0;
                for (int s = 0; s < 8; s++) {
                    if (s != 0 && s != b && s != c && s != d) right[ri++] = s;
                }
                uint8_t ml[4] = {0}, mr[4] = {0};
                for (int i = 0; i < 4; i++) {
                    for (int j = 0; j < 4; j++) {
                        int cl = 0, cr = 0;
                        for (int k = 0; k < 4; k++) {
                            cl += clash1(g8[i][left[k]], g8[j][left[k]]);
                            cr += clash1(g8[i][right[k]], g8[j][right[k]]);
                        }
                        if (cl & 1) ml[i] |= (uint8_t)(1u << j);
                        if (cr & 1) mr[i] |= (uint8_t)(1u << j);
                    }
                }
                assert(memcmp(ml, mr, 4) == 0);
                int rk = gf2_rank4(ml);
                char llbl[64], rlbl[64], cbuf[160];
                snprintf(llbl, sizeof(llbl), "%d%d%d%d", left[0]+1, left[1]+1, left[2]+1, left[3]+1);
                snprintf(rlbl, sizeof(rlbl), "%d%d%d%d", right[0]+1, right[1]+1, right[2]+1, right[3]+1);
                snprintf(cbuf, sizeof(cbuf), "CUT:%s|%s=%d\n", llbl, rlbl, rk);
                digest = fnv1a_str(digest, cbuf);

                if (rk == 0) r0++;
                else if (rk == 2) r2++;
                else if (rk == 4) {
                    r4++;
                    const int *halves[2] = {left, right};
                    const char *hlbls[2] = {llbl, rlbl};
                    for (int h = 0; h < 2; h++) {
                        uint8_t hg[4][8] = {0}, hw[16][8];
                        for (int i = 0; i < 4; i++)
                            for (int k = 0; k < 4; k++) hg[i][k] = g8[i][halves[h][k]];
                        gen_words(hg, 4, hw);
                        Line hl[35];
                        int nh = compile_lines(hw, 4, hl);
                        assert(nh == 15);
                        int dh = 0, oh = 0;
                        check_doily_exhaustive(hl, &dh, &oh);
                        assert(dh == 3 && oh == 640);
                        for (int i = 0; i < 15; i++) {
                            char sa[16], sb[16], sc[16], linebuf[64];
                            fmt_word(hw[hl[i].a], 4, sa);
                            fmt_word(hw[hl[i].b], 4, sb);
                            fmt_word(hw[hl[i].c], 4, sc);
                            snprintf(linebuf, sizeof(linebuf), "%s:%s,%s,%s:%s\n",
                                     hlbls[h], sa, sb, sc, hl[i].neg ? "-1" : "+1");
                            digest = fnv1a_str(digest, linebuf);
                        }
                        proj++;
                    }
                } else {
                    assert(0 && "unexpected rank");
                }
            }
        }
    }
    assert(r0 == 1 && r2 == 18 && r4 == 16 && proj == 32);

    uint64_t lin3[16], quad3[16], lin4[16], quad4[16];
    uint64_t frontier_digest = run_frontier_census(lin3, quad3, lin4, quad4);

    /* Independent zero-shortcut exhaustive enumeration of all 960 ovoids of Q+(7,2) */
    uint8_t q7_pts[135];
    int q7_n = 0;
    for (int u = 1; u < 256; u++) {
        uint8_t b = (uint8_t)u;
        if ((pop4((uint8_t)((b & 15u) & (b >> 4))) & 1) == 0) q7_pts[q7_n++] = b;
    }
    assert(q7_n == 135);
    uint64_t anti_m[135][3];
    memset(anti_m, 0, sizeof(anti_m));
    for (int i = 0; i < 135; i++) {
        for (int j = 0; j < 135; j++) {
            if (!comm4_u8(q7_pts[i], q7_pts[j])) {
                anti_m[i][j / 64] |= (uint64_t)1u << (j % 64);
            }
        }
    }
    static uint8_t ov_list[1024][9];
    int ov_cnt = 0;
    /* Iterative stack-based Bron-Kerbosch over 135 vertices for 9-cliques */
    typedef struct {
        int depth;
        uint8_t cur[9];
        uint64_t cand[3];
    } BKFrame;
    static BKFrame stk[16];
    int sp = 0;
    stk[0].depth = 0;
    stk[0].cand[0] = ~((uint64_t)0u);
    stk[0].cand[1] = ~((uint64_t)0u);
    stk[0].cand[2] = (((uint64_t)1u) << (135 - 128)) - 1u;
    sp = 1;
    while (sp > 0) {
        BKFrame *fr = &stk[sp - 1];
        if (fr->depth == 9) {
            assert(ov_cnt < 1024);
            for (int i = 0; i < 9; i++) ov_list[ov_cnt][i] = fr->cur[i];
            /* Insertion sort 9 bytes ascending */
            for (int i = 1; i < 9; i++) {
                uint8_t key = ov_list[ov_cnt][i];
                int j = i - 1;
                while (j >= 0 && ov_list[ov_cnt][j] > key) {
                    ov_list[ov_cnt][j + 1] = ov_list[ov_cnt][j];
                    j--;
                }
                ov_list[ov_cnt][j + 1] = key;
            }
            ov_cnt++;
            sp--;
            continue;
        }
        int rem = 0;
        for (int w = 0; w < 3; w++) {
            uint64_t x = fr->cand[w];
            while (x) { x &= x - 1u; rem++; }
        }
        if (fr->depth + rem < 9) { sp--; continue; }
        int found = -1;
        for (int w = 0; w < 3; w++) {
            if (fr->cand[w] != 0u) {
                uint64_t lsb = fr->cand[w] & (0u - fr->cand[w]);
                int bit = 0;
                uint64_t t = lsb;
                while ((t >>= 1) != 0u) bit++;
                fr->cand[w] ^= lsb;
                found = w * 64 + bit;
                break;
            }
        }
        if (found < 0) { sp--; continue; }
        BKFrame *nf = &stk[sp];
        nf->depth = fr->depth + 1;
        for (int i = 0; i < fr->depth; i++) nf->cur[i] = fr->cur[i];
        nf->cur[fr->depth] = q7_pts[found];
        for (int w = 0; w < 3; w++) nf->cand[w] = fr->cand[w] & anti_m[found][w];
        sp++;
    }
    assert(ov_cnt == 960);
    /* Sort all 960 ovoids lexicographically */
    for (int i = 1; i < ov_cnt; i++) {
        uint8_t tmp[9];
        memcpy(tmp, ov_list[i], 9);
        int j = i - 1;
        while (j >= 0 && memcmp(ov_list[j], tmp, 9) > 0) {
            memcpy(ov_list[j + 1], ov_list[j], 9);
            j--;
        }
        memcpy(ov_list[j + 1], tmp, 9);
    }
    uint64_t ov_grid_hist[4] = {0, 0, 0, 0};
    uint64_t ov_k_hist[4] = {0, 0, 0, 0};
    uint64_t ov_ag23 = 0, ov_dneg4 = 0, ov_dneg2 = 0, ov_dneg0 = 0;
    uint64_t ov_digest = 0xcbf29ce484222325ULL;
    const int sp_pairs[3][4] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2}};
    for (int idx = 0; idx < 960; idx++) {
        for (int i = 0; i < 9; i++) {
            ov_digest ^= (uint64_t)ov_list[idx][i];
            ov_digest *= 0x100000001b3ULL;
        }
        int ks[3] = {0, 0, 0};
        int gg = 0;
        for (int s = 0; s < 3; s++) {
            uint8_t ls[9], rs[9];
            int k = 0;
            for (int i = 0; i < 9; i++) {
                uint8_t u = ov_list[idx][i];
                int a = sp_pairs[s][0], b = sp_pairs[s][1], c = sp_pairs[s][2], d = sp_pairs[s][3];
                uint8_t la = (uint8_t)((((u >> (3 - a)) & 1u) << 1) | ((u >> (3 - b)) & 1u) |
                                       (((u >> (7 - a)) & 1u) << 3) | (((u >> (7 - b)) & 1u) << 2));
                uint8_t ra = (uint8_t)((((u >> (3 - c)) & 1u) << 1) | ((u >> (3 - d)) & 1u) |
                                       (((u >> (7 - c)) & 1u) << 3) | (((u >> (7 - d)) & 1u) << 2));
                ls[i] = la; rs[i] = ra;
                if (la == 0u) k++;
                if (ra == 0u) k++;
            }
            assert(k <= 3);
            ks[s] = k;
            ov_k_hist[k]++;
            if (k == 0) {
                uint8_t cov[81];
                memset(cov, 0, sizeof(cov));
                int ll = 0, rl = 0;
                for (int i = 0; i < 9; i++) {
                    assert((pop4((uint8_t)((ls[i] & 3u) & (ls[i] >> 2))) & 1) == 0);
                    assert((pop4((uint8_t)((rs[i] & 3u) & (rs[i] >> 2))) & 1) == 0);
                    for (int j = i + 1; j < 9; j++) {
                        int cl_l = pop4((uint8_t)((ls[i] & 3u) & (ls[j] >> 2))) + pop4((uint8_t)((ls[i] >> 2) & (ls[j] & 3u)));
                        int cl_r = pop4((uint8_t)((rs[i] & 3u) & (rs[j] >> 2))) + pop4((uint8_t)((rs[i] >> 2) & (rs[j] & 3u)));
                        for (int m = j + 1; m < 9; m++) {
                            if ((cl_l & 1) == 0 && (uint8_t)(ls[i] ^ ls[j]) == ls[m]) {
                                ll++; cov[i * 9 + j]++; cov[i * 9 + m]++; cov[j * 9 + m]++;
                            }
                            if ((cl_r & 1) == 0 && (uint8_t)(rs[i] ^ rs[j]) == rs[m]) {
                                rl++; cov[i * 9 + j]++; cov[i * 9 + m]++; cov[j * 9 + m]++;
                            }
                        }
                    }
                }
                assert(ll == 6 && rl == 6);
                for (int i = 0; i < 9; i++)
                    for (int j = i + 1; j < 9; j++) assert(cov[i * 9 + j] == 1);
                int dn = 0; uint8_t dnu = 0;
                for (int i = 0; i < 9; i++) {
                    int nl = (ls[i] == 3u || ls[i] == 12u || ls[i] == 15u);
                    int nr = (rs[i] == 3u || rs[i] == 12u || rs[i] == 15u);
                    if (nl && nr) { dn++; dnu = ov_list[idx][i]; }
                }
                assert(dn == 1);
                int yc = pop4((uint8_t)((dnu & 15u) & (dnu >> 4)));
                if (yc == 4) ov_dneg4++;
                else if (yc == 2) ov_dneg2++;
                else { assert(yc == 0); ov_dneg0++; }
                gg++; ov_ag23++;
            }
        }
        ov_grid_hist[gg]++;
        /* Sort 3 ints */
        if (ks[0] > ks[1]) { int t = ks[0]; ks[0] = ks[1]; ks[1] = t; }
        if (ks[1] > ks[2]) { int t = ks[1]; ks[1] = ks[2]; ks[2] = t; }
        if (ks[0] > ks[1]) { int t = ks[0]; ks[0] = ks[1]; ks[1] = t; }
        for (int s = 0; s < 3; s++) {
            ov_digest ^= (uint64_t)ks[s];
            ov_digest *= 0x100000001b3ULL;
        }
    }
    assert(ov_grid_hist[0] == 760 && ov_grid_hist[1] == 192 && ov_grid_hist[2] == 0 && ov_grid_hist[3] == 8);
    assert(ov_k_hist[0] == 216 && ov_k_hist[1] == 1944 && ov_k_hist[2] == 648 && ov_k_hist[3] == 72);
    assert(ov_ag23 == 216 && ov_dneg4 == 24 && ov_dneg2 == 96 && ov_dneg0 == 96);
    assert(ov_digest == 0x71b3bb10bddb0341ULL);

    if (json_mode) {
        printf("{\"engine\":\"c11-strict\",\"two_qubit_degree\":%d,\"two_qubit_optima\":%d,"
               "\"rank_histogram\":{\"0\":%d,\"2\":%d,\"4\":%d},"
               "\"projected_doilies_checked\":%d,\"total_signed_doily_contexts\":%d,"
               "\"canonical_fnv1a_64\":\"%016llx\","
               "\"frontier_census\":{"
               "\"three_qubit_linear_total\":336,\"three_qubit_quadratic_total\":1008,"
               "\"four_qubit_linear_total\":91392,\"four_qubit_quadratic_total\":1370880,"
               "\"four_qubit_lacunary_gap\":[10,12],\"ten_class_all_d3_opt640\":true,"
               "\"frontier_fnv1a_64\":\"%016llx\"},"
               "\"ovoid_splits_census\":{"
               "\"total_q7plus_ovoids\":960,"
               "\"grid_split_counts_0_1_2_3\":[%llu,%llu,%llu,%llu],"
               "\"split_k_taxonomy_G_T1_T2_T3\":[%llu,%llu,%llu,%llu],"
               "\"all_216_grid_splits_ag23\":true,"
               "\"double_neg_y_counts_4_2_0\":[24,96,96],"
               "\"ovoid_splits_fnv1a_64\":\"%016llx\"}}\n",
               d2, opt2, r0, r2, r4, proj, 15 + 15 * proj,
               (unsigned long long)digest, (unsigned long long)frontier_digest,
               (unsigned long long)ov_grid_hist[0], (unsigned long long)ov_grid_hist[1],
               (unsigned long long)ov_grid_hist[2], (unsigned long long)ov_grid_hist[3],
               (unsigned long long)ov_k_hist[0], (unsigned long long)ov_k_hist[1],
               (unsigned long long)ov_k_hist[2], (unsigned long long)ov_k_hist[3],
               (unsigned long long)ov_digest);
    } else {
        printf("PASS c11-strict: W(3,2) d=%d (opt=%d); 35 cuts -> r0=%d r2=%d r4=%d; %d projected doilies (495 contexts) d=3; 4Q census 91,392 lin + 1,370,880 quad (gap {10,12}); 10/10 classes d=3; 960 ovoids [760,192,0,8] (216 AG(2,3)); digest=%016llx frontier=%016llx ovoids=%016llx\n",
               d2, opt2, r0, r2, r4, proj, (unsigned long long)digest, (unsigned long long)frontier_digest, (unsigned long long)ov_digest);
    }
    return 0;
}
