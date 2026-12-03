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

    if (json_mode) {
        printf("{\"engine\":\"c11-strict\",\"two_qubit_degree\":%d,\"two_qubit_optima\":%d,"
               "\"rank_histogram\":{\"0\":%d,\"2\":%d,\"4\":%d},"
               "\"projected_doilies_checked\":%d,\"total_signed_doily_contexts\":%d,"
               "\"canonical_fnv1a_64\":\"%016llx\"}\n",
               d2, opt2, r0, r2, r4, proj, 15 + 15 * proj, (unsigned long long)digest);
    } else {
        printf("PASS c11-strict: W(3,2) d=%d (opt=%d); 35 cuts -> r0=%d r2=%d r4=%d; %d projected doilies (495 contexts) d=3; digest=%016llx\n",
               d2, opt2, r0, r2, r4, proj, (unsigned long long)digest);
    }
    return 0;
}
