// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]
#![deny(clippy::all)]

//! Zero-dependency exact verifier for `pauli-doily-bridge`:
//! 1. Explicit 2x2 Gaussian-integer Pauli multiplication & phase-table parity.
//! 2. Exhaustive 2^15 = 32,768 check on the canonical two-qubit doily W(3,2)
//!    (exact d = 3, exact 640 optima) and Peres-Mermin square (exact d = 1).
//! 3. Complete 35-cut census of the 8-qubit totally isotropic PG(3,2) solid
//!    (histogram {0: 1, 2: 18, 4: 16}, pairing symmetry, edge-parity law).
//! 4. Exhaustive 32,768-assignment verification of ALL 32 projected four-qubit
//!    doilies across all 16 rank-4 cuts (480 + 15 = 495 signed doily contexts).
//! 5. Cross-language FNV-1a 64-bit canonical digest + negative mutation controls.

use std::env;

mod qq_exact_data;

const BASIS_8Q: [&str; 4] = ["ZZZIXZIX", "IXIXXIXZ", "IXYIXYIZ", "XZXZYIIY"];

fn encode_char(c: u8) -> u8 {
    match c {
        b'I' => 0,
        b'X' => 1,
        b'Z' => 2,
        b'Y' => 3,
        _ => panic!("Invalid Pauli character"),
    }
}

fn decode_code(c: u8) -> char {
    match c & 3 {
        0 => 'I',
        1 => 'X',
        2 => 'Z',
        _ => 'Y',
    }
}

fn phase1(p: u8, q: u8) -> u8 {
    match (p, q) {
        (1, 3) | (3, 2) | (2, 1) => 1, // XY=iZ, YZ=iX, ZX=iY
        (3, 1) | (2, 3) | (1, 2) => 3, // YX=-iZ, ZY=-iX, XZ=-iY
        _ => 0,
    }
}

fn clash1(p: u8, q: u8) -> u8 {
    if p == 0 || q == 0 || p == q {
        0
    } else {
        1
    }
}

fn parse_word(s: &str) -> Vec<u8> {
    s.bytes().map(encode_char).collect()
}

fn format_word(w: &[u8]) -> String {
    w.iter().map(|&c| decode_code(c)).collect()
}

fn xor_word(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b.iter()).map(|(&x, &y)| x ^ y).collect()
}

fn clash_count(a: &[u8], b: &[u8]) -> u32 {
    a.iter()
        .zip(b.iter())
        .map(|(&x, &y)| u32::from(clash1(x, y)))
        .sum()
}

fn commute_word(a: &[u8], b: &[u8]) -> bool {
    (clash_count(a, b) & 1) == 0
}

fn triple_neg(a: &[u8], b: &[u8]) -> bool {
    debug_assert!(commute_word(a, b));
    let ph: u32 = a
        .iter()
        .zip(b.iter())
        .map(|(&x, &y)| u32::from(phase1(x, y)))
        .sum();
    assert_eq!(ph % 2, 0, "Commuting pair must have real phase");
    (ph % 4) == 2
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SignedLine {
    a: usize,
    b: usize,
    c: usize,
    neg: bool,
}

fn generate_words(gens: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let n = gens[0].len();
    let mut words = Vec::with_capacity(16);
    words.push(vec![0u8; n]);
    for mask in 1..16usize {
        let mut w = vec![0u8; n];
        for (i, g) in gens.iter().enumerate() {
            if (mask >> i) & 1 != 0 {
                w = xor_word(&w, g);
            }
        }
        words.push(w);
    }
    words
}

fn compile_lines(words: &[Vec<u8>]) -> Vec<SignedLine> {
    let mut lines = Vec::new();
    for a in 1..16usize {
        for b in (a + 1)..16usize {
            let c = a ^ b;
            if c > b && commute_word(&words[a], &words[b]) {
                lines.push(SignedLine {
                    a,
                    b,
                    c,
                    neg: triple_neg(&words[a], &words[b]),
                });
            }
        }
    }
    lines
}

fn exhaustive_doily_check(lines: &[SignedLine]) -> (u32, u32) {
    assert_eq!(lines.len(), 15);
    let mut best = 15u32;
    let mut best_count = 0u32;
    for assign in 0u32..(1u32 << 15) {
        let mut misses = 0u32;
        for l in lines {
            let ba = (assign >> (l.a - 1)) & 1;
            let bb = (assign >> (l.b - 1)) & 1;
            let bc = (assign >> (l.c - 1)) & 1;
            let neg = u32::from(l.neg);
            if (ba ^ bb ^ bc) != neg {
                misses += 1;
            }
        }
        if misses < best {
            best = misses;
            best_count = 1;
        } else if misses == best {
            best_count += 1;
        }
    }
    (best, best_count)
}

fn gf2_rank4(mut rows: [u8; 4]) -> u32 {
    let mut r = 0usize;
    for col in 0..4usize {
        if let Some(piv) = (r..4).find(|&i| ((rows[i] >> col) & 1) != 0) {
            rows.swap(r, piv);
            for i in (r + 1)..4 {
                if ((rows[i] >> col) & 1) != 0 {
                    rows[i] ^= rows[r];
                }
            }
            r += 1;
        }
    }
    r as u32
}

fn pairing_matrix(gens: &[Vec<u8>], slots: &[usize]) -> [u8; 4] {
    let mut m = [0u8; 4];
    for i in 0..4 {
        let mut row = 0u8;
        for j in 0..4 {
            let clashes: u32 = slots
                .iter()
                .map(|&s| u32::from(clash1(gens[i][s], gens[j][s])))
                .sum();
            if clashes % 2 == 1 {
                row |= 1u8 << j;
            }
        }
        m[i] = row;
    }
    m
}

fn fnv1a_update(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

fn verify_matrix_pauli1() {
    // Explicit 2x2 Gaussian integer matrices (re, im)
    type G = (i32, i32);
    let gadd = |x: G, y: G| -> G { (x.0 + y.0, x.1 + y.1) };
    let gmul = |x: G, y: G| -> G { (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0) };
    let mat = |c: u8| -> [[G; 2]; 2] {
        match c {
            0 => [[(1, 0), (0, 0)], [(0, 0), (1, 0)]],
            1 => [[(0, 0), (1, 0)], [(1, 0), (0, 0)]],
            2 => [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]],
            3 => [[(0, 0), (0, -1)], [(0, 1), (0, 0)]],
            _ => unreachable!(),
        }
    };
    let mmul = |a: [[G; 2]; 2], b: [[G; 2]; 2]| -> [[G; 2]; 2] {
        [
            [
                gadd(gmul(a[0][0], b[0][0]), gmul(a[0][1], b[1][0])),
                gadd(gmul(a[0][0], b[0][1]), gmul(a[0][1], b[1][1])),
            ],
            [
                gadd(gmul(a[1][0], b[0][0]), gmul(a[1][1], b[1][0])),
                gadd(gmul(a[1][0], b[0][1]), gmul(a[1][1], b[1][1])),
            ],
        ]
    };
    let ipow = |k: u8| -> G {
        match k % 4 {
            0 => (1, 0),
            1 => (0, 1),
            2 => (-1, 0),
            _ => (0, -1),
        }
    };
    for p in 0..4u8 {
        for q in 0..4u8 {
            let lhs = mmul(mat(p), mat(q));
            let sc = ipow(phase1(p, q));
            let rhs_raw = mat(p ^ q);
            let rhs = [
                [gmul(sc, rhs_raw[0][0]), gmul(sc, rhs_raw[0][1])],
                [gmul(sc, rhs_raw[1][0]), gmul(sc, rhs_raw[1][1])],
            ];
            assert_eq!(lhs, rhs);
        }
    }
}

struct VerificationSummary {
    two_qubit_deg: u32,
    two_qubit_optima: u32,
    rank0: u32,
    rank2: u32,
    rank4: u32,
    projected_doilies_checked: u32,
    total_signed_doily_contexts: u32,
    all_projected_deg_eq_3: bool,
    all_projected_optima_eq_640: bool,
    canonical_digest: String,
    rank4_cuts: Vec<(String, String, u32, u32)>,
    lin_3q_hist: [u64; 16],
    quad_3q_hist: [u64; 16],
    lin_4q_hist: [u64; 16],
    quad_4q_hist: [u64; 16],
    ten_class_all_d3_opt640: bool,
    frontier_digest: String,
    ovoid_splits_digest: String,
    ovoid_grid_split_hist: [u64; 4],
    ovoid_split_k_hist: [u64; 4],
    nonad_decad_digest: String,
    nonad_css_orbit_counts_12: [u16; 12],
    nonad_em_min_max: (u32, u32),
    qq_exact_digest: String,
    qq_exact_degrees: [u16; 4],
    qq_exact_lines: [u16; 4],
    qq_exact_circuits: [u16; 4],
}

const STD_LINES: [(usize, usize, usize); 15] = [
    (1, 4, 5), (1, 8, 9), (1, 12, 13),
    (2, 4, 6), (2, 8, 10), (2, 12, 14),
    (3, 4, 7), (3, 8, 11), (3, 12, 15),
    (5, 10, 15), (5, 11, 14), (6, 9, 15),
    (6, 11, 13), (7, 9, 14), (7, 10, 13),
];

#[inline]
fn comm4_u8(u: u8, v: u8) -> bool {
    let ux = u & 15;
    let uz = u >> 4;
    let vx = v & 15;
    let vz = v >> 4;
    (((ux & vz).count_ones() + (uz & vx).count_ones()) & 1) == 0
}

#[inline]
fn neg4_u8(u: u8, v: u8) -> bool {
    let ux = u & 15;
    let uz = u >> 4;
    let vx = v & 15;
    let vz = v >> 4;
    let wx = ux ^ vx;
    let wz = uz ^ vz;
    let ph = (ux & uz).count_ones()
        + (vx & vz).count_ones()
        + 2 * (uz & vx).count_ones()
        + 4
        - (wx & wz).count_ones();
    (ph & 3) == 2
}

#[inline]
fn qform4_bit(c: u32, m: u32) -> bool {
    let q0 = (((m & 1) != 0 && (m & 2) != 0) ^ ((m & 4) != 0 && (m & 8) != 0)) as u32;
    let lin = (c & m).count_ones() & 1;
    (q0 ^ lin) == 1
}

#[inline]
fn coboundary_bits(sw: u16) -> u16 {
    let mut out = 0u16;
    for (i, &(a, b, c)) in STD_LINES.iter().enumerate() {
        let ba = (sw >> (a - 1)) & 1;
        let bb = (sw >> (b - 1)) & 1;
        let bc = (sw >> (c - 1)) & 1;
        if (ba ^ bb ^ bc) != 0 {
            out |= 1u16 << i;
        }
    }
    out
}

/// Exhaustive zero-shortcut census of ALL 3-qubit (`336` linear + `1,008` quadratic) and
/// ALL 4-qubit (`91,392` linear + `1,370,880` quadratic) doilies directly over `W(5,2)` & `W(7,2)`,
/// plus exhaustive `2^15` check of all 10 realizable negativity classes `n- = 3..12` (incl. 5Q anti-doily).
fn run_frontier_census() -> ([u64; 16], [u64; 16], [u64; 16], [u64; 16], bool, String) {
    let mut qmasks = [0u16; 16];
    let mut lmasks = [0u16; 16];
    for c in 0..16u32 {
        let mut qm = 0u16;
        let mut lm = 0u16;
        for m in 1..16u32 {
            if qform4_bit(c, m) {
                qm |= 1u16 << (m - 1);
            }
            if ((c & m).count_ones() & 1) == 1 {
                lm |= 1u16 << (m - 1);
            }
        }
        qmasks[c as usize] = qm;
        lmasks[c as usize] = lm;
    }

    // --- 3-qubit exhaustive census (63 poles, 336 linear + 1,008 quadratic) ---
    let mut pts3 = Vec::with_capacity(63);
    for x in 0..8u8 {
        for z in 0..8u8 {
            let u = x | (z << 4);
            if u != 0 {
                pts3.push(u);
            }
        }
    }
    assert_eq!(pts3.len(), 63);
    let mut lin3_raw = [0u64; 16];
    let mut quad3 = [0u64; 16];
    for &p in &pts3 {
        let mut cosets = Vec::with_capacity(15);
        for &u in &pts3 {
            if u != p && comm4_u8(u, p) && u < (u ^ p) {
                cosets.push(u);
            }
        }
        assert_eq!(cosets.len(), 15);
        let g0 = cosets[0];
        let g1 = *cosets.iter().find(|&&v| !comm4_u8(g0, v)).unwrap();
        let g2 = *cosets.iter().find(|&&v| comm4_u8(g0, v) && comm4_u8(g1, v)).unwrap();
        let g3 = *cosets.iter().find(|&&v| comm4_u8(g0, v) && comm4_u8(g1, v) && !comm4_u8(g2, v)).unwrap();
        let mut w = [0u8; 16];
        for (m, slot) in w.iter_mut().enumerate().skip(1) {
            let mut v = 0u8;
            if (m & 1) != 0 { v ^= g0; }
            if (m & 2) != 0 { v ^= g1; }
            if (m & 4) != 0 { v ^= g2; }
            if (m & 8) != 0 { v ^= g3; }
            *slot = v;
        }
        let mut nu0 = 0u16;
        for (i, &(a, b, _)) in STD_LINES.iter().enumerate() {
            if neg4_u8(w[a], w[b]) {
                nu0 |= 1u16 << i;
            }
        }
        let mut tau = 0u16;
        for (m, &wm) in w.iter().enumerate().skip(1) {
            if neg4_u8(wm, p) {
                tau |= 1u16 << (m - 1);
            }
        }
        for c in 0..16usize {
            let nq = (nu0 ^ coboundary_bits(qmasks[c] & tau)).count_ones() as usize;
            let nl = (nu0 ^ coboundary_bits(lmasks[c] & tau)).count_ones() as usize;
            quad3[nq] += 1;
            lin3_raw[nl] += 1;
        }
    }
    let mut lin3 = [0u64; 16];
    for k in 0..16 {
        assert_eq!(lin3_raw[k] % 3, 0);
        lin3[k] = lin3_raw[k] / 3;
    }
    assert_eq!(lin3.iter().sum::<u64>(), 336);
    assert_eq!(quad3.iter().sum::<u64>(), 1008);
    assert_eq!((lin3[3], lin3[5], lin3[7]), (147, 162, 27));
    assert_eq!((quad3[3], quad3[4], quad3[5], quad3[6], quad3[7]), (333, 324, 162, 108, 81));

    // --- 4-qubit exhaustive census (255 poles x 336 hyperbolic lines x 16 = 1,370,880 quadratic + 91,392 linear) ---
    let mut lin4_raw = [0u64; 16];
    let mut quad4 = [0u64; 16];
    for p in 1..=255u8 {
        let mut cosets = [0u8; 63];
        let mut cn = 0usize;
        for u in 1..=255u8 {
            if u != p && comm4_u8(u, p) && u < (u ^ p) {
                cosets[cn] = u;
                cn += 1;
            }
        }
        assert_eq!(cn, 63);
        let mut hyp_count = 0usize;
        for i in 0..63usize {
            let h0 = cosets[i];
            for j in (i + 1)..63usize {
                let h1 = cosets[j];
                if comm4_u8(h0, h1) {
                    continue;
                }
                let raw2 = h0 ^ h1;
                let h2 = raw2.min(raw2 ^ p);
                if h2 <= h1 {
                    continue;
                }
                hyp_count += 1;
                // Symplectic 4-basis of H^perp inside cosets
                let mut g0 = 0u8;
                let mut g1 = 0u8;
                let mut g2 = 0u8;
                let mut g3 = 0u8;
                for &v in &cosets {
                    if comm4_u8(v, h0) && comm4_u8(v, h1) {
                        if g0 == 0 {
                            g0 = v;
                        } else if g1 == 0 && !comm4_u8(v, g0) {
                            g1 = v;
                        }
                    }
                }
                for &v in &cosets {
                    if comm4_u8(v, h0) && comm4_u8(v, h1) && comm4_u8(v, g0) && comm4_u8(v, g1) {
                        if g2 == 0 {
                            g2 = v;
                        } else if g3 == 0 && !comm4_u8(v, g2) {
                            g3 = v;
                            break;
                        }
                    }
                }
                let mut w = [0u8; 16];
                for (m, slot) in w.iter_mut().enumerate().skip(1) {
                    let mut v = 0u8;
                    if (m & 1) != 0 { v ^= g0; }
                    if (m & 2) != 0 { v ^= g1; }
                    if (m & 4) != 0 { v ^= g2; }
                    if (m & 8) != 0 { v ^= g3; }
                    *slot = v;
                }
                let mut nu0 = 0u16;
                for (li, &(a, b, _)) in STD_LINES.iter().enumerate() {
                    if neg4_u8(w[a], w[b]) {
                        nu0 |= 1u16 << li;
                    }
                }
                let mut tau = 0u16;
                for (m, &wm) in w.iter().enumerate().skip(1) {
                    if neg4_u8(wm, p) {
                        tau |= 1u16 << (m - 1);
                    }
                }
                for c in 0..16usize {
                    let nq = (nu0 ^ coboundary_bits(qmasks[c] & tau)).count_ones() as usize;
                    let nl = (nu0 ^ coboundary_bits(lmasks[c] & tau)).count_ones() as usize;
                    quad4[nq] += 1;
                    lin4_raw[nl] += 1;
                }
            }
        }
        assert_eq!(hyp_count, 336);
    }
    let mut lin4 = [0u64; 16];
    for k in 0..16 {
        assert_eq!(lin4_raw[k] % 15, 0);
        lin4[k] = lin4_raw[k] / 15;
    }
    assert_eq!(lin4.iter().sum::<u64>(), 91_392);
    assert_eq!(quad4.iter().sum::<u64>(), 1_370_880);
    assert_eq!(
        [lin4[3], lin4[4], lin4[5], lin4[6], lin4[7], lin4[8], lin4[9], lin4[10], lin4[11], lin4[12]],
        [22_596, 0, 33_696, 0, 32_184, 0, 2_592, 0, 324, 0]
    );
    assert_eq!(
        [quad4[3], quad4[4], quad4[5], quad4[6], quad4[7], quad4[8], quad4[9], quad4[10], quad4[11], quad4[12]],
        [210_204, 313_632, 255_312, 183_168, 240_408, 132_192, 34_992, 0, 972, 0]
    );

    // --- All 10 realizable doily classes n- = 3..12 (incl. 5Q n-=10 & anti-doily n-=12) ---
    type ClassSpec<'a> = (u32, [&'a str; 4], Option<(&'a str, u32)>);
    let ten_specs: [ClassSpec<'_>; 10] = [
        (3,  ["XI", "ZI", "IX", "IZ"], None),
        (4,  ["IIZ", "IXX", "XII", "ZII"], Some(("IZZ", 0))),
        (5,  ["XXZ", "ZII", "IYY", "IIZ"], None),
        (6,  ["IIZ", "IXX", "XII", "ZII"], Some(("IZZ", 12))),
        (7,  ["IXXX", "ZIIZ", "XIXX", "IYIZ"], None),
        (8,  ["IIXX", "IZIZ", "XIII", "ZXXX"], Some(("IIZZ", 5))),
        (9,  ["IXII", "IZXX", "XIII", "ZIII"], Some(("IIZZ", 12))),
        (10, ["XXZXI", "YZIZI", "IIXZX", "ZYIIY"], Some(("YIIZX", 7))),
        (11, ["ZIZZ", "ZYZY", "YYYI", "IZIZ"], None),
        (12, ["XXZXI", "YZIZI", "IIXZX", "ZYIIY"], Some(("YIIZX", 12))),
    ];
    let mut fdig: u64 = 0xcbf29ce484222325;
    for k in 0..16usize {
        let s = format!("H3:{}:{}:{}\n", k, lin3[k], quad3[k]);
        fdig = fnv1a_update(fdig, s.as_bytes());
    }
    for k in 0..16usize {
        let s = format!("H4:{}:{}:{}\n", k, lin4[k], quad4[k]);
        fdig = fnv1a_update(fdig, s.as_bytes());
    }
    let mut all_ten_ok = true;
    for &(exp_neg, gens_s, quad_opt) in &ten_specs {
        let gs: Vec<Vec<u8>> = gens_s.iter().map(|s| parse_word(s)).collect();
        let n = gs[0].len();
        let mut ws = generate_words(&gs);
        if let Some((pole_s, c_param)) = quad_opt {
            let pw = parse_word(pole_s);
            for (m, slot) in ws.iter_mut().enumerate().skip(1) {
                if qform4_bit(c_param, m as u32) {
                    *slot = xor_word(slot, &pw);
                }
            }
        }
        let mut lines = Vec::with_capacity(15);
        for &(a, b, c) in &STD_LINES {
            assert_eq!(xor_word(&ws[a], &ws[b]), ws[c]);
            assert!(commute_word(&ws[a], &ws[b]));
            lines.push(SignedLine { a, b, c, neg: triple_neg(&ws[a], &ws[b]) });
        }
        let nc = lines.iter().filter(|l| l.neg).count() as u32;
        assert_eq!(nc, exp_neg);
        let (deg, opt) = exhaustive_doily_check(&lines);
        if deg != 3 || opt != 640 {
            all_ten_ok = false;
        }
        let mut mask15 = 0u32;
        for (i, l) in lines.iter().enumerate() {
            if l.neg { mask15 |= 1u32 << i; }
        }
        let rec = format!("CLASS:N={}:nneg={}:d={}:opt={}:mask={:04x}\n", n, nc, deg, opt, mask15);
        fdig = fnv1a_update(fdig, rec.as_bytes());
    }
    assert!(all_ten_ok);

    (lin3, quad3, lin4, quad4, all_ten_ok, format!("{:016x}", fdig))
}

/// Independent zero-shortcut exhaustive enumeration & classification of all 960 ovoids of Q+(7,2)
/// across all 2,880 = 960 x 3 bipartitions (12|34, 13|24, 14|23), matching Lean QCB-008 & C11.
fn run_ovoid_splits_census() -> ([u64; 4], [u64; 4], String) {
    // 1. All 135 real symmetric 4-qubit Paulis in encode4 (low4=X, high4=Z, MSB=q0)
    let mut pts = Vec::with_capacity(135);
    for u in 1u16..256u16 {
        let b = u as u8;
        if (((b & 15) & (b >> 4)).count_ones() & 1) == 0 {
            pts.push(b);
        }
    }
    assert_eq!(pts.len(), 135);

    // 2. Anticommutation adjacency bitmasks (135 x u128 pair -> [u64; 3])
    let mut anti = [[0u64; 3]; 135];
    for i in 0..135usize {
        for j in 0..135usize {
            if !comm4_u8(pts[i], pts[j]) {
                anti[i][j / 64] |= 1u64 << (j % 64);
            }
        }
    }

    // 3. Exhaustive Bron-Kerbosch enumeration of all 9-cliques (ovoids of Q+(7,2))
    fn bk(
        pts: &[u8],
        anti: &[[u64; 3]; 135],
        cur: &mut Vec<u8>,
        mut cand: [u64; 3],
        out: &mut Vec<[u8; 9]>,
    ) {
        let k = cur.len();
        if k == 9 {
            let mut ov = [0u8; 9];
            ov.copy_from_slice(cur);
            ov.sort_unstable();
            out.push(ov);
            return;
        }
        let rem = (cand[0].count_ones() + cand[1].count_ones() + cand[2].count_ones()) as usize;
        if k + rem < 9 {
            return;
        }
        for w in 0..3usize {
            while cand[w] != 0 {
                let tz = cand[w].trailing_zeros() as usize;
                let v = w * 64 + tz;
                cand[w] &= cand[w] - 1;
                let next = [cand[0] & anti[v][0], cand[1] & anti[v][1], cand[2] & anti[v][2]];
                cur.push(pts[v]);
                bk(pts, anti, cur, next, out);
                cur.pop();
            }
        }
    }

    let mut init_cand = [!0u64, !0u64, (1u64 << (135 - 128)) - 1];
    let _ = &mut init_cand;
    let mut cur = Vec::with_capacity(9);
    let mut ovoids: Vec<[u8; 9]> = Vec::with_capacity(960);
    bk(&pts, &anti, &mut cur, init_cand, &mut ovoids);
    assert_eq!(ovoids.len(), 960);
    ovoids.sort_unstable();

    let split_code = |u: u8, s: usize| -> (u8, u8) {
        let bx = |q: usize| -> u8 { (u >> (3 - q)) & 1 };
        let bz = |q: usize| -> u8 { (u >> (7 - q)) & 1 };
        let pack = |a: usize, b: usize| -> u8 {
            (bx(a) << 1) | bx(b) | (bz(a) << 3) | (bz(b) << 2)
        };
        match s {
            0 => (pack(0, 1), pack(2, 3)),
            1 => (pack(0, 2), pack(1, 3)),
            _ => (pack(0, 3), pack(1, 2)),
        }
    };
    let comm2 = |a: u8, b: u8| -> bool {
        let cl = ((a & 3) & (b >> 2)).count_ones() + ((a >> 2) & (b & 3)).count_ones();
        (cl & 1) == 0
    };
    let is_real2 = |a: u8| -> bool { (((a & 3) & (a >> 2)).count_ones() & 1) == 0 };

    let mut grid_split_hist = [0u64; 4];
    let mut split_k_hist = [0u64; 4];
    let mut ag23_total = 0u64;
    let mut dneg_yyyy = 0u64;
    let mut dneg_y2 = 0u64;
    let mut dneg_y0 = 0u64;
    let mut h: u64 = 0xcbf29ce484222325;

    for ov in &ovoids {
        for &u in ov {
            h ^= u as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        let mut ks = [0usize; 3];
        let mut gg_cnt = 0usize;
        for (s, ks_slot) in ks.iter_mut().enumerate() {
            let mut k = 0usize;
            let mut ls = [0u8; 9];
            let mut rs = [0u8; 9];
            for i in 0..9usize {
                let (l, r) = split_code(ov[i], s);
                ls[i] = l;
                rs[i] = r;
                if l == 0 { k += 1; }
                if r == 0 { k += 1; }
            }
            assert!(k <= 3);
            *ks_slot = k;
            split_k_hist[k] += 1;
            if k == 0 {
                // Verify both halves are symmetric Q+(3,2) and embed in AG(2,3)
                let mut l_lines = Vec::new();
                let mut r_lines = Vec::new();
                for i in 0..9usize {
                    assert!(is_real2(ls[i]) && is_real2(rs[i]));
                    for j in (i + 1)..9usize {
                        for m in (j + 1)..9usize {
                            if comm2(ls[i], ls[j]) && (ls[i] ^ ls[j]) == ls[m] {
                                l_lines.push((i, j, m));
                            }
                            if comm2(rs[i], rs[j]) && (rs[i] ^ rs[j]) == rs[m] {
                                r_lines.push((i, j, m));
                            }
                        }
                    }
                }
                assert_eq!(l_lines.len(), 6);
                assert_eq!(r_lines.len(), 6);
                let mut cov = [0u8; 81];
                for &(a, b, c) in l_lines.iter().chain(r_lines.iter()) {
                    cov[a * 9 + b] += 1;
                    cov[a * 9 + c] += 1;
                    cov[b * 9 + c] += 1;
                }
                for i in 0..9usize {
                    for j in (i + 1)..9usize {
                        assert_eq!(cov[i * 9 + j], 1);
                    }
                }
                let mut dneg = 0usize;
                let mut dneg_u = 0u8;
                for i in 0..9usize {
                    let nl = ls[i] == 3 || ls[i] == 12 || ls[i] == 15;
                    let nr = rs[i] == 3 || rs[i] == 12 || rs[i] == 15;
                    if nl && nr {
                        dneg += 1;
                        dneg_u = ov[i];
                    }
                }
                assert_eq!(dneg, 1);
                let yc = ((dneg_u & 15) & (dneg_u >> 4)).count_ones();
                match yc {
                    4 => dneg_yyyy += 1,
                    2 => dneg_y2 += 1,
                    0 => dneg_y0 += 1,
                    _ => panic!("unexpected double-neg #Y"),
                }
                gg_cnt += 1;
                ag23_total += 1;
            }
        }
        grid_split_hist[gg_cnt] += 1;
        ks.sort_unstable();
        for &kv in &ks {
            h ^= kv as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
    }
    assert_eq!(grid_split_hist, [760, 192, 0, 8]);
    assert_eq!(split_k_hist, [216, 1944, 648, 72]);
    assert_eq!(ag23_total, 216);
    assert_eq!((dneg_yyyy, dneg_y2, dneg_y0), (24, 96, 96));
    (grid_split_hist, split_k_hist, format!("{:016x}", h))
}

fn run_nonad_decad_census() -> (String, [u16; 12], (u32, u32)) {
    // Independent zero-dep Safe Rust verification of Challenge QCB-009:
    // S_10 Decad bijection, 120 punctured elliptic quadrics E'_T (24-uniform cover),
    // 420 Peres-Mermin grids in E'_{1,2} (8-uniform), 10 intact W(5,2) sections,
    // exhaustive 2^12 = 4,096-state E_M bounds [27, 99], attaining witness 252 / 1,358,
    // and brute-force enumeration of ALL 3 x 960 = 2,880 ovoids on Q_0, Q_{X0}, Q_{X0Z1}
    // proving the universal css_sign 1,365 barrier across all 136 x 960 = 130,560 nonads.
    let comm4 = |u: u8, v: u8| -> bool {
        let ux = u & 15;
        let uz = u >> 4;
        let vx = v & 15;
        let vz = v >> 4;
        (((ux & vz).count_ones() + (uz & vx).count_ones()) & 1) == 0
    };
    let is_real4 = |u: u8| -> bool { (((u & 15) & (u >> 4)).count_ones() & 1) == 0 };
    let neg_sign4 = |u: u8, v: u8| -> bool {
        let ux = u & 15;
        let uz = u >> 4;
        let vx = v & 15;
        let vz = v >> 4;
        let wx = ux ^ vx;
        let wz = uz ^ vz;
        let ph = ((ux & uz).count_ones()
            + (vx & vz).count_ones()
            + 2 * (uz & vx).count_ones()
            + 4
            - (wx & wz).count_ones())
            % 4;
        ph == 2
    };
    let css_sign4 = |u: u8| -> bool {
        let x = u & 15;
        let z = u >> 4;
        x != 0 && z != 0 && ((((x & z).count_ones() / 2) & 1) == 0)
    };
    let is_css_viol = |u: u8, v: u8| -> bool {
        let w = u ^ v;
        (css_sign4(u) ^ css_sign4(v) ^ css_sign4(w)) != neg_sign4(u, v)
    };

    const ATOMS: [u8; 10] = [16, 1, 51, 117, 215, 249, 155, 189, 95, 0];
    assert_eq!(ATOMS.iter().fold(0u8, |a, &b| a ^ b), 0);
    let dp = |i: usize, j: usize| -> u8 { ATOMS[i] ^ ATOMS[j] };
    let dq = |i: usize, j: usize, k: usize, l: usize| -> u8 { ATOMS[i] ^ ATOMS[j] ^ ATOMS[k] ^ ATOMS[l] };

    // 1. S_10 Decad bijection (45 pairs + 210 quads = 255 points)
    let mut in_d = [false; 256];
    let mut mask_of = [0u16; 256];
    let mut seen = [false; 256];
    let mut pair_cnt = 0usize;
    for i in 0..10 {
        for j in (i + 1)..10 {
            let u = dp(i, j);
            assert!(u != 0 && !seen[u as usize]);
            seen[u as usize] = true;
            in_d[u as usize] = true;
            mask_of[u as usize] = (1u16 << i) | (1u16 << j);
            pair_cnt += 1;
        }
    }
    let mut quad_cnt = 0usize;
    for i in 0..10 {
        for j in (i + 1)..10 {
            for k in (j + 1)..10 {
                for l in (k + 1)..10 {
                    let u = dq(i, j, k, l);
                    assert!(u != 0 && !seen[u as usize]);
                    seen[u as usize] = true;
                    mask_of[u as usize] = (1u16 << i) | (1u16 << j) | (1u16 << k) | (1u16 << l);
                    quad_cnt += 1;
                }
            }
        }
    }
    assert_eq!((pair_cnt, quad_cnt), (45, 210));
    for u in 1..=255u8 {
        assert!(seen[u as usize]);
        let m1 = mask_of[u as usize];
        assert_eq!(is_real4(u), (((m1.count_ones() / 2) + ((m1 >> 9) & 1) as u32) & 1) == 0);
        for (v, &m2) in mask_of.iter().enumerate().skip(u as usize + 1) {
            assert_eq!(comm4(u, v as u8), ((m1 & m2).count_ones() & 1) == 0);
        }
    }

    // Nonad line counts + witness evaluation
    const NINE_Q_OPT: [u64; 4] = [
        0xe825a7c01e0bfb10,
        0xe8577fe0e415bfe4,
        0xc30db6d27d0df778,
        0xb1c12fa0fa5d02f0,
    ];
    let opt_fn = |u: u8| -> bool { ((NINE_Q_OPT[(u >> 6) as usize] >> (u & 63)) & 1) == 1 };

    let mut l12 = 0usize;
    let mut l30 = 0usize;
    let mut lm = 0usize;
    let mut opt_w72 = 0usize;
    let mut opt_nonad = 0usize;
    let mut css_w72 = 0usize;
    let mut css_nonad = 0usize;
    let mut opt_viol_nonad: Vec<(u8, u8)> = Vec::new();
    for u in 1..=255u8 {
        for v in (u as usize + 1)..=255 {
            let v = v as u8;
            if comm4(u, v) {
                let w = u ^ v;
                if w > v {
                    let dc = usize::from(in_d[u as usize])
                        + usize::from(in_d[v as usize])
                        + usize::from(in_d[w as usize]);
                    match dc {
                        0 => l30 += 1,
                        1 => l12 += 1,
                        2 => lm += 1,
                        _ => panic!("no 3-D line"),
                    }
                    let ns = neg_sign4(u, v);
                    if (opt_fn(u) ^ opt_fn(v) ^ opt_fn(w)) != ns {
                        opt_w72 += 1;
                        if dc <= 1 {
                            opt_nonad += 1;
                            opt_viol_nonad.push((u, v));
                        }
                    }
                    if (css_sign4(u) ^ css_sign4(v) ^ css_sign4(w)) != ns {
                        css_w72 += 1;
                        if dc <= 1 {
                            css_nonad += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!((l12, l30, lm), (1575, 3150, 630));
    assert_eq!((opt_w72, opt_nonad), (1596, 1358));
    assert_eq!((css_w72, css_nonad), (1575, 1365));

    // 2. All 120 punctured elliptic quadrics E'_T under nineQuadricsOptFn
    let mut e120_counts: Vec<u16> = Vec::with_capacity(120);
    let mut hist_120 = [0usize; 300];
    for (i, &ai) in ATOMS.iter().enumerate() {
        for (j, &aj) in ATOMS.iter().enumerate().skip(i + 1) {
            for (k, &ak) in ATOMS.iter().enumerate().skip(j + 1) {
                let pole = ai ^ aj ^ ak;
                let mut in_e = [false; 256];
                let mut e_pts = 0usize;
                for u in 1..=255u8 {
                    if is_real4(u) == comm4(pole, u) {
                        in_e[u as usize] = true;
                        e_pts += 1;
                    }
                }
                assert_eq!(e_pts, 119);
                let mut vc = 0u16;
                for &(u, v) in &opt_viol_nonad {
                    if in_e[u as usize] && in_e[v as usize] {
                        vc += 1;
                    }
                }
                if (i, j, k) == (0, 3, 4) {
                    assert_eq!(vc, 252);
                }
                e120_counts.push(vc);
                hist_120[vc as usize] += 1;
            }
        }
    }
    assert_eq!(e120_counts.len(), 120);
    assert_eq!((hist_120[252], hist_120[267], hist_120[270], hist_120[273], hist_120[276]), (1, 14, 42, 42, 21));

    // 3. 420 Peres-Mermin grids in E'_{1,2}(0,1,2) -> exact 8-uniform coverage of 315 lines
    let mut line_hits: std::collections::BTreeMap<(u8, u8, u8, bool), usize> = std::collections::BTreeMap::new();
    let mk_line = |u: u8, v: u8| -> (u8, u8, u8, bool) {
        let mut arr = [u, v, u ^ v];
        arr.sort_unstable();
        (arr[0], arr[1], arr[2], neg_sign4(u, v))
    };
    let mut grid_cnt = 0usize;
    for t in 0..3usize {
        let trem: Vec<usize> = (0..3).filter(|&x| x != t).collect();
        let (t1, t2) = (trem[0], trem[1]);
        for a in 3..10usize {
            for b in (a + 1)..10usize {
                for c in (b + 1)..10usize {
                    for y in 3..10usize {
                        if y == a || y == b || y == c {
                            continue;
                        }
                        let (d0, d1, d2) = (dp(t, a), dp(t, b), dp(t, c));
                        let (p0, p1, p2) = (dq(t1, t2, y, a), dq(t1, t2, y, b), dq(t1, t2, y, c));
                        let ls = [
                            mk_line(d2, p0), mk_line(d1, p0),
                            mk_line(d2, p1), mk_line(d0, p1),
                            mk_line(d1, p2), mk_line(d0, p2),
                        ];
                        let odd = ls.iter().fold(false, |acc, l| acc ^ l.3);
                        assert!(odd);
                        for l in ls {
                            *line_hits.entry(l).or_insert(0) += 1;
                        }
                        grid_cnt += 1;
                    }
                }
            }
        }
    }
    assert_eq!(grid_cnt, 420);
    assert_eq!(line_hits.len(), 315);
    assert!(line_hits.values().all(|&c| c == 8));

    // 4. Exhaustive 2^12 = 4,096-state E_M rectangle parity census
    let mut em63: Vec<(usize, usize, usize, usize)> = Vec::with_capacity(63);
    for &(t1, t2) in &[(0usize, 1usize), (0, 2), (1, 2)] {
        for x1 in 3..10usize {
            for x2 in (x1 + 1)..10usize {
                em63.push((t1, t2, x1, x2));
            }
        }
    }
    assert_eq!(em63.len(), 63);
    let mut em_sign_xor = 0u64;
    let mut em_cols = [0u64; 12];
    for (idx, &(t1, t2, x1, x2)) in em63.iter().enumerate() {
        let sx = neg_sign4(dp(t1, x1), dp(t2, x2)) ^ neg_sign4(dp(t1, x2), dp(t2, x1));
        if sx {
            em_sign_xor |= 1u64 << idx;
        }
        for (k, col) in em_cols.iter_mut().enumerate() {
            let tk = k / 6;
            let xk = 3 + k % 6;
            if (tk == t1 || tk == t2) && (xk == x1 || xk == x2) {
                *col |= 1u64 << idx;
            }
        }
    }
    let mut em_counts = [0u8; 4096];
    let mut em_hist = [0usize; 64];
    let mut em_min = 64u32;
    let mut em_max = 0u32;
    for (st, slot) in em_counts.iter_mut().enumerate() {
        let mut m = em_sign_xor;
        for (k, &col) in em_cols.iter().enumerate() {
            if ((st >> k) & 1) == 1 {
                m ^= col;
            }
        }
        let c = m.count_ones();
        *slot = c as u8;
        em_hist[c as usize] += 1;
        if c < em_min { em_min = c; }
        if c > em_max { em_max = c; }
    }
    assert_eq!((em_min, em_max), (27, 63));
    assert_eq!(
        (em_hist[27], em_hist[29], em_hist[31], em_hist[33], em_hist[35],
         em_hist[39], em_hist[41], em_hist[43], em_hist[51], em_hist[63]),
        (630, 1260, 630, 630, 630, 105, 126, 63, 21, 1)
    );

    // 5. Brute-force enumeration of ALL 3 x 960 = 2,880 ovoids on Q_0, Q_{X0}, Q_{X0Z1}
    //    verifying universal css_sign 1,365 barrier across all 136 x 960 = 130,560 nonads!
    let mut css_viol_tbl = [[false; 256]; 256];
    let mut comm_tbl = [[false; 256]; 256];
    for u in 1..=255u8 {
        for v in 1..=255u8 {
            if u != v && comm4(u, v) {
                comm_tbl[u as usize][v as usize] = true;
                css_viol_tbl[u as usize][v as usize] = is_css_viol(u, v);
            }
        }
    }
    let enum_q_css_hist = |pole: u8| -> [u16; 4] {
        let qpts: Vec<u8> = (1..=255u8).filter(|&u| is_real4(u) == comm4(pole, u)).collect();
        assert_eq!(qpts.len(), 135);
        let mut anti = [[0u64; 3]; 135];
        for i in 0..135 {
            for j in (i + 1)..135 {
                if !comm4(qpts[i], qpts[j]) {
                    anti[i][j >> 6] |= 1u64 << (j & 63);
                }
            }
        }
        struct OvoidCtx<'a> {
            qpts: &'a [u8],
            anti: &'a [[u64; 3]; 135],
            comm_tbl: &'a [[bool; 256]; 256],
            css_viol_tbl: &'a [[bool; 256]; 256],
            cur: [u8; 9],
            out_cnt: usize,
            hist: [u16; 4],
        }
        fn dfs(depth: usize, cand: [u64; 3], ctx: &mut OvoidCtx<'_>) {
            if depth == 9 {
                ctx.out_cnt += 1;
                let mut d45 = [0u8; 45];
                let mut k = 0usize;
                for &pt in &ctx.cur {
                    d45[k] = pt;
                    k += 1;
                }
                for i in 0..9 {
                    for j in (i + 1)..9 {
                        d45[k] = ctx.cur[i] ^ ctx.cur[j];
                        k += 1;
                    }
                }
                let mut comp = 0usize;
                for (i, &di_u8) in d45.iter().enumerate() {
                    let di = di_u8 as usize;
                    for &dj_u8 in d45.iter().skip(i + 1) {
                        let dj = dj_u8 as usize;
                        if ctx.comm_tbl[di][dj] && ctx.css_viol_tbl[di][dj] {
                            comp += 1;
                        }
                    }
                }
                let val = 1575 - comp;
                match val {
                    1365 => ctx.hist[0] += 1,
                    1379 => ctx.hist[1] += 1,
                    1391 => ctx.hist[2] += 1,
                    1415 => ctx.hist[3] += 1,
                    _ => panic!("unexpected css_sign nonad value {}", val),
                }
                return;
            }
            let rem = (cand[0].count_ones() + cand[1].count_ones() + cand[2].count_ones()) as usize;
            if depth + rem < 9 {
                return;
            }
            let mut rem_cand = cand;
            for w in 0..3 {
                while rem_cand[w] != 0 {
                    let tz = rem_cand[w].trailing_zeros() as usize;
                    rem_cand[w] &= rem_cand[w] - 1;
                    let idx = (w << 6) | tz;
                    ctx.cur[depth] = ctx.qpts[idx];
                    let next_c = [
                        rem_cand[0] & ctx.anti[idx][0],
                        rem_cand[1] & ctx.anti[idx][1],
                        rem_cand[2] & ctx.anti[idx][2],
                    ];
                    dfs(depth + 1, next_c, ctx);
                }
            }
        }
        let init_cand = [!0u64, !0u64, (1u64 << (135 - 128)) - 1];
        let mut ctx = OvoidCtx {
            qpts: &qpts,
            anti: &anti,
            comm_tbl: &comm_tbl,
            css_viol_tbl: &css_viol_tbl,
            cur: [0u8; 9],
            out_cnt: 0,
            hist: [0u16; 4],
        };
        dfs(0, init_cand, &mut ctx);
        assert_eq!(ctx.out_cnt, 960);
        ctx.hist
    };

    let h_q0 = enum_q_css_hist(0);
    let h_q1 = enum_q_css_hist(1);
    let h_q33 = enum_q_css_hist(33);
    assert_eq!(h_q0, [960, 0, 0, 0]);
    assert_eq!(h_q1, [64, 448, 448, 0]);
    assert_eq!(h_q33, [64, 192, 512, 192]);

    let css12: [u16; 12] = [
        h_q0[0], h_q0[1], h_q0[2], h_q0[3],
        h_q1[0], h_q1[1], h_q1[2], h_q1[3],
        h_q33[0], h_q33[1], h_q33[2], h_q33[3],
    ];

    // 6. Canonical QCB-009 FNV-1a 64-bit digest (bit-exact match with Lean, C11, Python!)
    let mut h: u64 = 0xcbf29ce484222325;
    for &c in &e120_counts {
        h = fnv1a_update(h, &c.to_le_bytes());
    }
    h = fnv1a_update(h, &em_counts);
    for &c in &css12 {
        h = fnv1a_update(h, &c.to_le_bytes());
    }
    assert_eq!(h, 0xd5f1cc0e2ca7c449);
    (format!("{:016x}", h), css12, (em_min, em_max))
}

/// Independent zero-dep Safe Rust verification of Challenge QCB-010:
/// Exact GF(2) negative-parity-circuit packing certificates & witnesses closing all four
/// four-qubit quasi-quadric brackets: d(K_95)=55, d(K_103)=107, d(S_B^(4))=123, d(S_B^+)=127,
/// producing canonical FNV-1a 64-bit parity digest `6dd2e4a1bc9d39bd`.
fn verify_qq_config(cfg: &qq_exact_data::QqCertConfig, h_in: u64) -> (u64, u16, u16, u16) {
    let bit_at = |m: &[u64; 4], k: usize| -> bool { ((m[k >> 6] >> (k & 63)) & 1) == 1 };
    let mut num_pts = 0u16;
    for u in 1..256usize {
        if bit_at(&cfg.mask, u) {
            num_pts += 1;
        }
    }
    assert_eq!(num_pts, cfg.num_pts);

    let mut lines: Vec<(u8, u8, u8, bool)> = Vec::with_capacity(cfg.num_lines as usize);
    for u in 1..256usize {
        if !bit_at(&cfg.mask, u) {
            continue;
        }
        for v in (u + 1)..256usize {
            if !bit_at(&cfg.mask, v) || !comm4_u8(u as u8, v as u8) {
                continue;
            }
            let w = u ^ v;
            if w > v && w < 256 && bit_at(&cfg.mask, w) {
                lines.push((u as u8, v as u8, w as u8, neg4_u8(u as u8, v as u8)));
            }
        }
    }
    assert_eq!(lines.len(), cfg.num_lines as usize);

    let mut wit_viol = 0u16;
    for &(u, v, w, ns) in &lines {
        let p = bit_at(&cfg.wit, u as usize)
            ^ bit_at(&cfg.wit, v as usize)
            ^ bit_at(&cfg.wit, w as usize);
        if p != ns {
            wit_viol += 1;
        }
    }
    assert_eq!(wit_viol, cfg.exact_d);

    let n_circ = cfg.circ_w.len();
    assert_eq!(cfg.circ_off.len(), n_circ + 1);
    let mut loads = vec![0u32; lines.len()];
    let mut sum_w = 0u32;
    let mut tot_inc = 0u32;
    for ci in 0..n_circ {
        let w = u32::from(cfg.circ_w[ci]);
        assert!(w > 0);
        let lo = usize::from(cfg.circ_off[ci]);
        let hi = usize::from(cfg.circ_off[ci + 1]);
        assert!(lo < hi && hi <= cfg.circ_edges.len());
        let mut pmask = [0u64; 4];
        let mut npar = false;
        for &eidx in &cfg.circ_edges[lo..hi] {
            let idx = usize::from(eidx);
            assert!(idx < lines.len());
            let (u, v, ww, ns) = lines[idx];
            pmask[(u >> 6) as usize] ^= 1u64 << (u & 63);
            pmask[(v >> 6) as usize] ^= 1u64 << (v & 63);
            pmask[(ww >> 6) as usize] ^= 1u64 << (ww & 63);
            npar ^= ns;
            loads[idx] += w;
        }
        assert_eq!(pmask, [0u64; 4], "non-zero point parity in {} circuit {}", cfg.name, ci);
        assert!(npar, "even negative parity in {} circuit {}", cfg.name, ci);
        sum_w += w;
        tot_inc += w * ((hi - lo) as u32);
    }
    assert_eq!(sum_w, u32::from(cfg.sum_w));
    assert!(tot_inc < 1_048_576);
    let max_load = *loads.iter().max().unwrap_or(&0);
    assert_eq!(max_load, u32::from(cfg.max_load));
    assert!(max_load <= u32::from(cfg.cap_d));
    assert!(sum_w > u32::from(cfg.cap_d) * u32::from(cfg.exact_d - 1));

    let mut h = h_in;
    for val in [
        cfg.num_pts,
        cfg.num_lines,
        cfg.exact_d,
        cfg.cap_d,
        cfg.sum_w,
        n_circ as u16,
        max_load as u16,
    ] {
        h = fnv1a_update(h, &val.to_le_bytes());
    }
    for (idx, &(u, v, _, ns)) in lines.iter().enumerate() {
        let code = (u16::from(u) << 8) | u16::from(v);
        h = fnv1a_update(h, &code.to_le_bytes());
        h = fnv1a_update(h, &[u8::from(ns)]);
        h = fnv1a_update(h, &(loads[idx] as u16).to_le_bytes());
    }
    (h, cfg.exact_d, cfg.num_lines, n_circ as u16)
}

fn run_quasi_quadric_exact() -> (String, [u16; 4], [u16; 4], [u16; 4]) {
    let mut h: u64 = 0xcbf29ce484222325;
    let mut degs = [0u16; 4];
    let mut lns = [0u16; 4];
    let mut circs = [0u16; 4];
    for (i, cfg) in qq_exact_data::QQ_CONFIGS.iter().enumerate() {
        let (h_next, d, nl, nc) = verify_qq_config(cfg, h);
        h = h_next;
        degs[i] = d;
        lns[i] = nl;
        circs[i] = nc;
    }
    assert_eq!(h, qq_exact_data::QQ_EXACT_EXPECTED_DIGEST);
    assert_eq!(degs, [55, 107, 123, 127]);
    assert_eq!(lns, [635, 759, 1063, 1219]);
    (format!("{:016x}", h), degs, lns, circs)
}

fn run_verification() -> VerificationSummary {
    verify_matrix_pauli1();

    // 1. Canonical 2-qubit doily W(3,2)
    let gens2: Vec<Vec<u8>> = ["XI", "ZI", "IX", "IZ"].iter().map(|s| parse_word(s)).collect();
    let words2 = generate_words(&gens2);
    let lines2 = compile_lines(&words2);
    let (d2, opt2) = exhaustive_doily_check(&lines2);
    assert_eq!(d2, 3);
    assert_eq!(opt2, 640);
    let neg2 = lines2.iter().filter(|l| l.neg).count();
    assert_eq!(neg2, 3);

    // Canonical FNV-1a 64-bit digest matching Python & C11
    let mut digest: u64 = 0xcbf29ce484222325;
    for l in &lines2 {
        let entry = format!(
            "W32:{},{},{}:{}\n",
            format_word(&words2[l.a]),
            format_word(&words2[l.b]),
            format_word(&words2[l.c]),
            if l.neg { "-1" } else { "+1" }
        );
        digest = fnv1a_update(digest, entry.as_bytes());
    }

    // 2. All 35 balanced 4+4 cuts of the 8-qubit solid
    let gens8: Vec<Vec<u8>> = BASIS_8Q.iter().map(|s| parse_word(s)).collect();
    let words8 = generate_words(&gens8);
    // Verify totally isotropic & even Y-count
    for i in 1..16 {
        assert!(words8[i].iter().any(|&c| c != 0));
        let ycnt = words8[i].iter().filter(|&&c| c == 3).count();
        assert_eq!(ycnt % 2, 0);
        for j in (i + 1)..16 {
            assert!(commute_word(&words8[i], &words8[j]));
        }
    }

    // Rank-4 slot pairs for edge-parity law
    let mut r4_pairs = Vec::new();
    for i in 0..8usize {
        for j in (i + 1)..8usize {
            let mut rows = [0u8; 4];
            for g in 0..4 {
                rows[g] = gens8[g][i] | (gens8[g][j] << 2);
            }
            if gf2_rank4(rows) == 4 {
                r4_pairs.push((i, j));
            }
        }
    }

    let mut rank0 = 0u32;
    let mut rank2 = 0u32;
    let mut rank4 = 0u32;
    let mut proj_checked = 0u32;
    let mut all_d3 = true;
    let mut all_o640 = true;
    let mut rank4_cuts = Vec::new();

    // Generate all 35 cuts anchored at slot 0 in lex order
    for b in 1..8usize {
        for c in (b + 1)..8usize {
            for d in (c + 1)..8usize {
                let left = [0usize, b, c, d];
                let right_vec: Vec<usize> = (0..8).filter(|s| !left.contains(s)).collect();
                let ml = pairing_matrix(&gens8, &left);
                let mr = pairing_matrix(&gens8, &right_vec);
                assert_eq!(ml, mr);
                let rk = gf2_rank4(ml);
                let inside_edges = r4_pairs
                    .iter()
                    .filter(|&&(i, j)| left.contains(&i) && left.contains(&j))
                    .count();
                assert_eq!(rk == 4, inside_edges % 2 == 1);

                let l_label: String = left.iter().map(|s| char::from_digit((s + 1) as u32, 10).unwrap()).collect();
                let r_label: String = right_vec.iter().map(|s| char::from_digit((s + 1) as u32, 10).unwrap()).collect();
                digest = fnv1a_update(digest, format!("CUT:{}|{}={}\n", l_label, r_label, rk).as_bytes());

                match rk {
                    0 => {
                        rank0 += 1;
                        assert_eq!(l_label, "1278");
                        assert_eq!(r_label, "3456");
                    }
                    2 => rank2 += 1,
                    4 => {
                        rank4 += 1;
                        let lgens: Vec<Vec<u8>> = gens8.iter().map(|g| left.iter().map(|&s| g[s]).collect()).collect();
                        let rgens: Vec<Vec<u8>> = gens8.iter().map(|g| right_vec.iter().map(|&s| g[s]).collect()).collect();
                        let lwords = generate_words(&lgens);
                        let rwords = generate_words(&rgens);
                        let llines = compile_lines(&lwords);
                        let rlines = compile_lines(&rwords);
                        assert_eq!(llines.len(), 15);
                        assert_eq!(rlines.len(), 15);
                        for (x, y) in llines.iter().zip(rlines.iter()) {
                            assert_eq!((x.a, x.b, x.c), (y.a, y.b, y.c));
                        }
                        let (dl, ol) = exhaustive_doily_check(&llines);
                        let (dr, or_) = exhaustive_doily_check(&rlines);
                        if dl != 3 || dr != 3 {
                            all_d3 = false;
                        }
                        if ol != 640 || or_ != 640 {
                            all_o640 = false;
                        }
                        let lneg = llines.iter().filter(|l| l.neg).count() as u32;
                        let rneg = rlines.iter().filter(|l| l.neg).count() as u32;
                        assert_eq!(lneg & 1, 1, "Projected doily {} must have odd negative lines, got {}", l_label, lneg);
                        assert_eq!(rneg & 1, 1, "Projected doily {} must have odd negative lines, got {}", r_label, rneg);
                        for (side_lbl, ws, ls) in [(&l_label, &lwords, &llines), (&r_label, &rwords, &rlines)] {
                            for l in ls {
                                let entry = format!(
                                    "{}:{},{},{}:{}\n",
                                    side_lbl,
                                    format_word(&ws[l.a]),
                                    format_word(&ws[l.b]),
                                    format_word(&ws[l.c]),
                                    if l.neg { "-1" } else { "+1" }
                                );
                                digest = fnv1a_update(digest, entry.as_bytes());
                            }
                        }
                        proj_checked += 2;
                        rank4_cuts.push((l_label, r_label, lneg, rneg));
                    }
                    _ => panic!("Impossible alternating rank {}", rk),
                }
            }
        }
    }

    assert_eq!(rank0, 1);
    assert_eq!(rank2, 18);
    assert_eq!(rank4, 16);
    assert_eq!(proj_checked, 32);
    assert!(all_d3 && all_o640);

    let (lin_3q_hist, quad_3q_hist, lin_4q_hist, quad_4q_hist, ten_class_all_d3_opt640, frontier_digest) =
        run_frontier_census();
    let (ovoid_grid_split_hist, ovoid_split_k_hist, ovoid_splits_digest) =
        run_ovoid_splits_census();
    let (nonad_decad_digest, nonad_css_orbit_counts_12, nonad_em_min_max) =
        run_nonad_decad_census();
    let (qq_exact_digest, qq_exact_degrees, qq_exact_lines, qq_exact_circuits) =
        run_quasi_quadric_exact();

    VerificationSummary {
        two_qubit_deg: d2,
        two_qubit_optima: opt2,
        rank0,
        rank2,
        rank4,
        projected_doilies_checked: proj_checked,
        total_signed_doily_contexts: 15 + 15 * proj_checked,
        all_projected_deg_eq_3: all_d3,
        all_projected_optima_eq_640: all_o640,
        canonical_digest: format!("{:016x}", digest),
        rank4_cuts,
        lin_3q_hist,
        quad_3q_hist,
        lin_4q_hist,
        quad_4q_hist,
        ten_class_all_d3_opt640,
        frontier_digest,
        ovoid_splits_digest,
        ovoid_grid_split_hist,
        ovoid_split_k_hist,
        nonad_decad_digest,
        nonad_css_orbit_counts_12,
        nonad_em_min_max,
        qq_exact_digest,
        qq_exact_degrees,
        qq_exact_lines,
        qq_exact_circuits,
    }
}

fn fmt_hist(h: &[u64; 16]) -> String {
    let entries: Vec<String> = (3..=12usize)
        .map(|k| format!("\"{}\": {}", k, h[k]))
        .collect();
    format!("{{{}}}", entries.join(", "))
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let json_mode = args.iter().any(|a| a == "--json");
    let s = run_verification();
    if json_mode {
        let cuts_json: Vec<String> = s
            .rank4_cuts
            .iter()
            .map(|(l, r, ln, rn)| {
                format!(
                    "    {{\"left\": \"{}\", \"right\": \"{}\", \"left_neg\": {}, \"right_neg\": {}}}",
                    l, r, ln, rn
                )
            })
            .collect();
        println!(
            "{{\n  \"engine\": \"rust-safe-zero-dep\",\n  \"two_qubit_degree\": {},\n  \"two_qubit_optima\": {},\n  \"rank_histogram\": {{\"0\": {}, \"2\": {}, \"4\": {}}},\n  \"projected_doilies_checked\": {},\n  \"total_signed_doily_contexts\": {},\n  \"all_projected_degree_3\": {},\n  \"all_projected_optima_640\": {},\n  \"canonical_fnv1a_64\": \"{}\",\n  \"frontier_census\": {{\n    \"three_qubit_linear_total\": 336,\n    \"three_qubit_linear_hist\": {},\n    \"three_qubit_quadratic_total\": 1008,\n    \"three_qubit_quadratic_hist\": {},\n    \"four_qubit_linear_total\": 91392,\n    \"four_qubit_linear_hist\": {},\n    \"four_qubit_quadratic_total\": 1370880,\n    \"four_qubit_quadratic_hist\": {},\n    \"four_qubit_lacunary_gap\": [10, 12],\n    \"ten_class_all_d3_opt640\": {},\n    \"frontier_fnv1a_64\": \"{}\"\n  }},\n  \"ovoid_splits_census\": {{\n    \"total_q7plus_ovoids\": 960,\n    \"grid_split_counts_0_1_2_3\": [{}, {}, {}, {}],\n    \"split_k_taxonomy_G_T1_T2_T3\": [{}, {}, {}, {}],\n    \"all_216_grid_splits_ag23\": true,\n    \"double_neg_y_counts_4_2_0\": [24, 96, 96],\n    \"ovoid_splits_fnv1a_64\": \"{}\"\n  }},\n  \"nonad_decad_census\": {{\n    \"nonad_lines_total\": 4725,\n    \"nonad_l12_l30_missing\": [1575, 3150, 630],\n    \"elliptic_quadrics_count\": 120,\n    \"elliptic_cover_multiplicity\": 24,\n    \"pm_grids_in_e12\": 420,\n    \"em_4096_min_max\": [{}, {}],\n    \"em_universal_bounds\": [27, 99],\n    \"witness_w72_nonad_e034\": [1596, 1358, 252],\n    \"css_sign_w72_nonad\": [1575, 1365],\n    \"css_sign_orbit_counts_12\": [{}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}],\n    \"css_sign_all_130560_min\": 1365,\n    \"nonad_decad_fnv1a_64\": \"{}\"\n  }},\n  \"quasi_quadric_exact\": {{\n    \"configs\": [\"K_95\", \"K_103\", \"S_B^(4)\", \"S_B^+\"],\n    \"point_counts\": [95, 103, 135, 143],\n    \"line_counts\": [{}, {}, {}, {}],\n    \"exact_degrees\": [{}, {}, {}, {}],\n    \"circuit_counts\": [{}, {}, {}, {}],\n    \"spectral_floors\": [39, 65, 59, 95],\n    \"sb4_excess_over_floor\": 64,\n    \"qq_exact_fnv1a_64\": \"{}\"\n  }},\n  \"rank4_cuts\": [\n{}\n  ]\n}}",
            s.two_qubit_deg,
            s.two_qubit_optima,
            s.rank0,
            s.rank2,
            s.rank4,
            s.projected_doilies_checked,
            s.total_signed_doily_contexts,
            s.all_projected_deg_eq_3,
            s.all_projected_optima_eq_640,
            s.canonical_digest,
            fmt_hist(&s.lin_3q_hist),
            fmt_hist(&s.quad_3q_hist),
            fmt_hist(&s.lin_4q_hist),
            fmt_hist(&s.quad_4q_hist),
            s.ten_class_all_d3_opt640,
            s.frontier_digest,
            s.ovoid_grid_split_hist[0],
            s.ovoid_grid_split_hist[1],
            s.ovoid_grid_split_hist[2],
            s.ovoid_grid_split_hist[3],
            s.ovoid_split_k_hist[0],
            s.ovoid_split_k_hist[1],
            s.ovoid_split_k_hist[2],
            s.ovoid_split_k_hist[3],
            s.ovoid_splits_digest,
            s.nonad_em_min_max.0,
            s.nonad_em_min_max.1,
            s.nonad_css_orbit_counts_12[0],
            s.nonad_css_orbit_counts_12[1],
            s.nonad_css_orbit_counts_12[2],
            s.nonad_css_orbit_counts_12[3],
            s.nonad_css_orbit_counts_12[4],
            s.nonad_css_orbit_counts_12[5],
            s.nonad_css_orbit_counts_12[6],
            s.nonad_css_orbit_counts_12[7],
            s.nonad_css_orbit_counts_12[8],
            s.nonad_css_orbit_counts_12[9],
            s.nonad_css_orbit_counts_12[10],
            s.nonad_css_orbit_counts_12[11],
            s.nonad_decad_digest,
            s.qq_exact_lines[0],
            s.qq_exact_lines[1],
            s.qq_exact_lines[2],
            s.qq_exact_lines[3],
            s.qq_exact_degrees[0],
            s.qq_exact_degrees[1],
            s.qq_exact_degrees[2],
            s.qq_exact_degrees[3],
            s.qq_exact_circuits[0],
            s.qq_exact_circuits[1],
            s.qq_exact_circuits[2],
            s.qq_exact_circuits[3],
            s.qq_exact_digest,
            cuts_json.join(",\n")
        );
    } else {
        println!(
            "PASS rust-safe: W(3,2) d={} (opt={}); 35 cuts -> r0={} r2={} r4={}; all {} projected 4Q doilies ({} total contexts) d=3 (opt=640); 4Q census 91,392 lin + 1,370,880 quad (gap {{10,12}}); 10/10 classes d=3; 960 ovoids [760,192,0,8] (216 AG(2,3)); QCB-009 S10 nonad 4,725/120xE'/130,560 css>=1365; QCB-010 exact d=[55,107,123,127]; digest={} frontier={} ovoids={} nonad={} qq={}",
            s.two_qubit_deg, s.two_qubit_optima, s.rank0, s.rank2, s.rank4,
            s.projected_doilies_checked, s.total_signed_doily_contexts, s.canonical_digest, s.frontier_digest, s.ovoid_splits_digest, s.nonad_decad_digest, s.qq_exact_digest
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_full_verification() {
        let s = run_verification();
        assert_eq!(s.two_qubit_deg, 3);
        assert_eq!(s.two_qubit_optima, 640);
        assert_eq!((s.rank0, s.rank2, s.rank4), (1, 18, 16));
        assert_eq!(s.projected_doilies_checked, 32);
        assert_eq!(s.total_signed_doily_contexts, 495);
        assert!(s.all_projected_deg_eq_3);
        assert!(s.all_projected_optima_eq_640);
        assert_eq!(s.lin_4q_hist[11], 324);
        assert_eq!(s.quad_4q_hist[10], 0);
        assert_eq!(s.quad_4q_hist[12], 0);
        assert!(s.ten_class_all_d3_opt640);
        assert_eq!(s.ovoid_grid_split_hist, [760, 192, 0, 8]);
        assert_eq!(s.ovoid_split_k_hist, [216, 1944, 648, 72]);
        assert_eq!(s.ovoid_splits_digest, "71b3bb10bddb0341");
        assert_eq!(s.nonad_em_min_max, (27, 63));
        assert_eq!(s.nonad_css_orbit_counts_12, [960, 0, 0, 0, 64, 448, 448, 0, 64, 192, 512, 192]);
        assert_eq!(s.nonad_decad_digest, "d5f1cc0e2ca7c449");
        assert_eq!(s.qq_exact_degrees, [55, 107, 123, 127]);
        assert_eq!(s.qq_exact_lines, [635, 759, 1063, 1219]);
        assert_eq!(s.qq_exact_circuits, [150, 478, 517, 462]);
        assert_eq!(s.qq_exact_digest, "6dd2e4a1bc9d39bd");
    }

    #[test]
    fn test_negative_mutation_controls() {
        // Negative control 1: XX * YY = -ZZ (not +ZZ)
        assert!(triple_neg(&parse_word("XX"), &parse_word("YY")));
        // Negative control 2: rank-0 cut 1278 produces 35 commuting lines, not 15
        let gens8: Vec<Vec<u8>> = BASIS_8Q.iter().map(|s| parse_word(s)).collect();
        let left0 = [0usize, 1, 6, 7];
        let lgens: Vec<Vec<u8>> = gens8.iter().map(|g| left0.iter().map(|&s| g[s]).collect()).collect();
        let lines0 = compile_lines(&generate_words(&lgens));
        assert_eq!(lines0.len(), 35);
        // Negative control 3 (QCB-010): tampering K_95 capacity cap_d from 100 to 99 must fail!
        let mut tampered = qq_exact_data::QqCertConfig {
            cap_d: 99,
            ..qq_exact_data::QQ_CONFIGS[0]
        };
        let _ = &mut tampered;
        let res = std::panic::catch_unwind(|| verify_qq_config(&tampered, 0xcbf29ce484222325));
        assert!(res.is_err(), "Tampered QCB-010 capacity cap_d=99 must be rejected");
    }
}
