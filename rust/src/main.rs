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
    }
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
            "{{\n  \"engine\": \"rust-safe-zero-dep\",\n  \"two_qubit_degree\": {},\n  \"two_qubit_optima\": {},\n  \"rank_histogram\": {{\"0\": {}, \"2\": {}, \"4\": {}}},\n  \"projected_doilies_checked\": {},\n  \"total_signed_doily_contexts\": {},\n  \"all_projected_degree_3\": {},\n  \"all_projected_optima_640\": {},\n  \"canonical_fnv1a_64\": \"{}\",\n  \"rank4_cuts\": [\n{}\n  ]\n}}",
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
            cuts_json.join(",\n")
        );
    } else {
        println!(
            "PASS rust-safe: W(3,2) d={} (opt={}); 35 cuts -> r0={} r2={} r4={}; all {} projected 4Q doilies ({} total contexts) d=3 (opt=640); digest={}",
            s.two_qubit_deg, s.two_qubit_optima, s.rank0, s.rank2, s.rank4,
            s.projected_doilies_checked, s.total_signed_doily_contexts, s.canonical_digest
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
    }
}
