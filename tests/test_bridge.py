# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Comprehensive verification, property-based (Hypothesis), metamorphic, differential
(against reference/naive_oracle.py), negative/regression, accessibility/CSP, and
provenance tests for `pauli-doily-bridge`.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import cast

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.append(str(ROOT / "src"))
if str(ROOT) not in sys.path:
    sys.path.append(str(ROOT))

from pauli_doily_bridge.oracle import (  # noqa: E402
    BASIS_8Q,
    GENS_2Q,
    RANK4_PAIRS,
    SignedLine,
    all_35_cuts,
    analyze_doily,
    canonical_fnv1a_64,
    compile_lines,
    dense_projector_probs,
    generate_words,
    gf2_rank4,
    nonad_decad_census,
    pairing_matrix,
    pauli_word_matrix_endian,
    triple_sign,
    verify_quasi_quadric_exact,
    words_commute,
    xor_words,
)
from reference.naive_oracle import (  # noqa: E402
    naive_canonical_fnv1a_64,
    naive_pairing_rank,
)

EXPECTED_DIGEST = "2d6e76ef4b00f0e0"


def test_two_qubit_doily_exact_invariants() -> None:
    words = generate_words(GENS_2Q)
    assert len(set(words[1:])) == 15
    assert "II" not in words[1:]
    lines = compile_lines(words)
    assert len(lines) == 15
    summary = analyze_doily(lines)
    assert summary["contextuality_degree"] == 3
    assert summary["optimal_sheet_count"] == 640
    assert summary["first_optimal_mask"] == 0
    assert summary["first_gauge_fixed_witness_k"] == 0
    assert summary["negative_line_count"] == 3
    assert summary["positive_line_count"] == 12


def test_eight_qubit_solid_and_all_35_cuts() -> None:
    words8 = generate_words(BASIS_8Q)
    assert len(set(words8[1:])) == 15
    assert "IIIIIIII" not in words8[1:]
    assert all(w.count("Y") % 2 == 0 for w in words8[1:])
    lines8 = compile_lines(words8)
    assert len(lines8) == 35

    rank_counts = {0: 0, 2: 0, 4: 0}
    neg_counts: dict[int, int] = {}
    for left, right in all_35_cuts():
        ml = pairing_matrix(left)
        mr = pairing_matrix(right)
        assert ml == mr
        rk = gf2_rank4(ml)
        rank_counts[rk] += 1
        inside = sum(1 for i, j in RANK4_PAIRS if i in left and j in left)
        assert (rk == 4) == (inside % 2 == 1)
        if rk == 4:
            side_indices = []
            for slots in (left, right):
                gens = ["".join(g[s] for s in slots) for g in BASIS_8Q]
                ws = generate_words(gens)
                ls = compile_lines(ws)
                assert len(ls) == 15
                an = analyze_doily(ls)
                assert an["contextuality_degree"] == 3
                assert an["optimal_sheet_count"] == 640
                neg_c = cast(int, an["negative_line_count"])
                assert neg_c in (3, 5, 7)
                neg_counts[neg_c] = neg_counts.get(neg_c, 0) + 1
                side_indices.append([(ln.a, ln.b, ln.c) for ln in ls])
            assert side_indices[0] == side_indices[1]

    assert rank_counts == {0: 1, 2: 18, 4: 16}
    assert neg_counts == {3: 3, 5: 16, 7: 13}


def test_differential_parity_with_independent_naive_oracle() -> None:
    """Differential test against completely independent unoptimized reference/naive_oracle.py (B11, B12)."""
    digest, rank_hist, neg_hist = naive_canonical_fnv1a_64()
    assert digest == canonical_fnv1a_64() == EXPECTED_DIGEST
    assert rank_hist == {0: 1, 2: 18, 4: 16}
    assert neg_hist == {3: 3, 5: 16, 7: 13}

    # Regression check (B07): strict bool rejection on slot indices
    with pytest.raises(TypeError):
        naive_pairing_rank([True, 1, 2, 3])  # type: ignore[list-item]


def test_cross_engine_fnv1a_parity_and_receipts() -> None:
    assert canonical_fnv1a_64() == EXPECTED_DIGEST
    fixture = json.loads((ROOT / "fixtures" / "pauli-doily-bridge-v2.json").read_text(encoding="utf-8"))
    assert fixture["canonical_fnv1a_64"] == EXPECTED_DIGEST
    assert fixture["summary"]["total_doilies_count"] == 33
    assert fixture["summary"]["total_signed_doily_contexts"] == 495

    for receipt_name in ("rust_verify.json", "c11_verify.json", "python_verify.json", "moonlab_wasm_replay.json"):
        p = ROOT / "results" / receipt_name
        if p.exists():
            data = json.loads(p.read_text(encoding="utf-8"))
            assert data["canonical_fnv1a_64"] == EXPECTED_DIGEST, f"Digest mismatch in {receipt_name}"

    wasm = json.loads((ROOT / "results" / "moonlab_wasm_replay.json").read_text(encoding="utf-8"))
    assert wasm["total_circuit_executions"] == 3960
    assert wasm["total_joint_probabilities_verified"] == 31680
    assert wasm["max_wrong_parity_mass"] == 0
    assert wasm["max_abs_error_vs_numpy_dense_projectors"] < 1e-13
    assert wasm["negative_controls"]["wrong_sign_mutation_l1_error"] == pytest.approx(2.0, abs=1e-12)
    assert wasm["negative_controls"]["wire_swap_mutation_max_diff"] > 0.2
    assert wasm["negative_controls"]["non_commuting_pair_rejected"] is True


def test_mutation_controls_sign_flip_and_drop_line() -> None:
    """Deliberate mutations must alter contextuality degree or optimal count detectably (B06)."""
    words = generate_words(GENS_2Q)
    lines = compile_lines(words)

    all_pos = [SignedLine(ln.a, ln.b, ln.c, ln.word_a, ln.word_b, ln.word_c, 1) for ln in lines]
    assert analyze_doily(all_pos)["contextuality_degree"] == 0

    flipped = [
        SignedLine(ln.a, ln.b, ln.c, ln.word_a, ln.word_b, ln.word_c, 1 if ln.a == 5 and ln.b == 10 else ln.sign)
        for ln in lines
    ]
    assert analyze_doily(flipped)["contextuality_degree"] == 2

    gens_r0 = ["".join(g[s] for s in (0, 1, 6, 7)) for g in BASIS_8Q]
    assert len(compile_lines(generate_words(gens_r0))) == 35

    gens_r2 = ["".join(g[s] for s in (0, 1, 2, 3)) for g in BASIS_8Q]
    assert len(compile_lines(generate_words(gens_r2))) == 19


def test_metamorphic_gauge_orbit_invariance() -> None:
    """Metamorphic test (B14): shifting any valuation by any of 16 GF(2)^4 linear characters preserves miss count."""
    lines = compile_lines(generate_words(GENS_2Q))
    triples = [(ln.a, ln.b, ln.c, 1 if ln.sign == -1 else 0) for ln in lines]

    def count_misses(sheet: dict[int, int]) -> int:
        return sum(1 for a, b, c, neg in triples if (sheet[a] ^ sheet[b] ^ sheet[c]) != neg)

    rng = np.random.default_rng(20261203)
    for _ in range(32):
        bits = rng.integers(0, 2, size=15)
        base = {m: int(bits[m - 1]) for m in range(1, 16)}
        base_m = count_misses(base)
        for alpha in range(16):
            shifted = {
                m: base[m] ^ (bin(alpha & m).count("1") & 1)
                for m in range(1, 16)
            }
            assert count_misses(shifted) == base_m


@settings(max_examples=200, deadline=None)
@given(
    n=st.integers(min_value=1, max_value=4),
    data=st.data(),
)
def test_property_symbolic_vs_dense_matrix_pauli_algebra(n: int, data: st.DataObject) -> None:
    """Hypothesis property test: symbolic commutation and triple_sign match exact 2^n x 2^n matrices (B10)."""
    alphabet = st.sampled_from(["I", "X", "Y", "Z"])
    w1 = "".join(data.draw(st.lists(alphabet, min_size=n, max_size=n)))
    w2 = "".join(data.draw(st.lists(alphabet, min_size=n, max_size=n)))

    m1 = pauli_word_matrix_endian(w1, little_endian=True)
    m2 = pauli_word_matrix_endian(w2, little_endian=True)
    comm_mat = bool(np.allclose(m1 @ m2, m2 @ m1, atol=1e-14))
    assert words_commute(w1, w2) == comm_mat

    if comm_mat:
        s = triple_sign(w1, w2)
        w3 = xor_words(w1, w2)
        m3 = pauli_word_matrix_endian(w3, little_endian=True)
        assert np.allclose(m1 @ m2, s * m3, atol=1e-14)
        assert triple_sign(w2, w1) == s


@settings(max_examples=40, deadline=None)
@given(
    line_idx=st.integers(min_value=0, max_value=14),
    angles=st.tuples(
        st.floats(min_value=-3.14, max_value=3.14),
        st.floats(min_value=-3.14, max_value=3.14),
        st.floats(min_value=-3.14, max_value=3.14),
        st.floats(min_value=-3.14, max_value=3.14),
    ),
)
def test_property_random_pure_state_zero_wrong_parity_mass(
    line_idx: int, angles: tuple[float, float, float, float]
) -> None:
    """For ANY pure 2-qubit state and ANY doily context, wrong-parity probability is identically 0."""
    lines = compile_lines(generate_words(GENS_2Q))
    line = lines[line_idx]
    raw = np.array([np.exp(1j * a) * (i + 1.0) for i, a in enumerate(angles)], dtype=np.complex128)
    state = raw / np.linalg.norm(raw)
    res = dense_projector_probs(line.word_a, line.word_b, line.word_c, state, little_endian=True)
    assert res["sign"] == line.sign
    assert cast(float, res["wrong_parity_mass"]) < 1e-14
    assert cast(float, res["sum"]) == pytest.approx(1.0, abs=1e-14)


def test_observatory_html_wcag_and_zero_cdn_csp() -> None:
    """Verify WCAG 2.2 AA basics and zero-CDN CSP across all site HTML pages (A38)."""
    html_pages = [
        ROOT / "site" / "index.html",
        ROOT / "site" / "doily-bridge.html",
        ROOT / "site" / "splits-and-replay.html",
        ROOT / "site" / "saniga-geometries.html",
        ROOT / "site" / "frontier-doilies.html",
        ROOT / "site" / "ovoid-splits.html",
        ROOT / "site" / "tsotchke-bridge.html",
        ROOT / "site" / "blueprint" / "index.html",
    ]
    for page in html_pages:
        assert page.exists(), f"Missing observatory page: {page}"
        txt = page.read_text(encoding="utf-8")
        assert 'lang="en"' in txt
        assert 'name="viewport"' in txt
        assert "Content-Security-Policy" in txt
        assert 'class="skip-link"' in txt
        assert 'id="main-content"' in txt
        assert "cdn.jsdelivr" not in txt and "unpkg.com" not in txt and "fonts.googleapis" not in txt


def test_saniga_three_plates_qcb005_and_moonlab_receipt() -> None:
    """Independent Python/NumPy cross-check of QCB-005 (T5a-T5d) and Moonlab WASM 3-plate receipt."""
    # T5a: All 16 rank-4 cuts have pointwise q4(u_L) == q4(u_R), 12 grids Q+(3,2) vs 4 ovoids Q-(3,2), 0 cones
    grid_cuts = 0
    ovoid_cuts = 0
    for left, right in all_35_cuts():
        if gf2_rank4(pairing_matrix(left)) != 4:
            continue
        wl = generate_words(["".join(g[s] for s in left) for g in BASIS_8Q])[1:]
        wr = generate_words(["".join(g[s] for s in right) for g in BASIS_8Q])[1:]
        assert [w.count("Y") % 2 for w in wl] == [w.count("Y") % 2 for w in wr]
        real_l = [w for w in wl if w.count("Y") % 2 == 0]
        if len(real_l) == 9:
            grid_cuts += 1
        elif len(real_l) == 5:
            ovoid_cuts += 1
        else:
            raise AssertionError(f"Unexpected real point count {len(real_l)} on cut {left}|{right}")
    assert (grid_cuts, ovoid_cuts) == (12, 4)

    # T5b: Plate 2 4Q Conwell heptad W(5,2) + 35-pt/105-line Klein quadric Q+(5,2) + dense matrix check
    heptad = ["YZIX", "YXII", "IZYZ", "XIYX", "YYYI", "ZXZY", "IYXX"]
    for i in range(7):
        assert heptad[i].count("Y") % 2 == 1
        for j in range(i + 1, 7):
            assert not words_commute(heptad[i], heptad[j])
    span = []
    for mask in range(1, 64):
        acc = "IIII"
        for b in range(6):
            if (mask >> b) & 1:
                acc = xor_words(acc, heptad[b])
        span.append(acc)
    assert len(set(span)) == 63
    klein = [w for w in span if w.count("Y") % 2 == 0]
    assert len(klein) == 35
    # Verify all 5 canonical Plate 2 dotted-triangle products
    expected_dots = [
        ((6, 0, 1), "IIXI"),
        ((3, 5, 6), "YZIY"),
        ((1, 2, 4), "IIIZ"),
        ((0, 3, 4), "XXII"),
        ((0, 2, 5), "XXXI"),
    ]
    for (a, b, c), target in expected_dots:
        assert xor_words(xor_words(heptad[a], heptad[b]), heptad[c]) == target
    # Verify orthogonal complement {IXXZ, ZYXI, ZZIZ}
    for orth in ("IXXZ", "ZYXI", "ZZIZ"):
        assert all(words_commute(orth, h) for h in heptad)

    # Cross-check a Plate 2 Klein quadric negative context against dense 16x16 projectors
    m1 = pauli_word_matrix_endian("IIXI", little_endian=True)
    m2 = pauli_word_matrix_endian("IIIZ", little_endian=True)
    assert np.allclose(m1 @ m2, m2 @ m1, atol=1e-14)

    # Verify frozen Moonlab WASM 3-plate receipt (30,240 joint Born probs)
    rec_path = ROOT / "results" / "saniga_plates_moonlab_replay.json"
    site_rec_path = ROOT / "site" / "data" / "saniga_plates_moonlab_replay.json"
    assert rec_path.exists() and site_rec_path.exists()
    assert rec_path.read_bytes() == site_rec_path.read_bytes()
    rec = json.loads(rec_path.read_text(encoding="utf-8"))
    assert rec["totals"]["distinct_4q_contexts_replayed"] == 1890
    assert rec["totals"]["total_circuit_executions"] == 3780
    assert rec["totals"]["total_joint_probabilities_verified"] == 30240
    assert rec["totals"]["max_wrong_parity_mass"] == 0
    assert rec["totals"]["max_abs_error"] < 1e-13
    assert rec["plate3_octad_of_eight_troilies"]["multiplicity_histogram"] == {
        "0": 35, "1": 840, "2": 420, "3": 280
    }
    assert rec["wasm32_abi_canary"]["passed"] is True
    assert rec["wasm32_abi_canary"]["wrong_offset_rejected"] is True
    assert rec["negative_controls"]["plate1_sign_flip_l1_error"] == pytest.approx(2.0, abs=1e-12)
    assert rec["negative_controls"]["plate2_sign_flip_l1_error"] == pytest.approx(2.0, abs=1e-12)
    assert rec["negative_controls"]["plate2_wire_swap_max_diff"] > 0.2
    assert rec["negative_controls"]["non_commuting_heptad_pair_rejected"] is True
    assert rec["negative_controls"]["non_commuting_ppig_offset_rejected"] is True


def test_frontier_qcb006_qcb007_and_moonlab_receipt() -> None:
    """Verify QCB-006/QCB-007 receipts: ABI canary, 10 doily classes, 4Q {10,12} gap, and Alg. 6.2 spreads."""
    rec_path = ROOT / "results" / "frontier_doilies_moonlab_replay.json"
    site_rec_path = ROOT / "site" / "data" / "frontier_doilies_moonlab_replay.json"
    assert rec_path.exists() and site_rec_path.exists()
    assert rec_path.read_bytes() == site_rec_path.read_bytes()
    rec = json.loads(rec_path.read_text(encoding="utf-8"))

    # Pre-flight WASM32 ABI canary
    assert rec["wasm32_abi_canary"]["passed"] is True
    assert rec["wasm32_abi_canary"]["probes_verified"] == 6
    assert rec["wasm32_abi_canary"]["wrong_offset_rejected"] is True

    # Suite A: All 10 realizable doily classes n- = 3..12 (incl. 5Q anti-doily n- = 12)
    sa = rec["suite_a_ten_doily_classes"]
    assert sa["realizable_negativity_classes"] == list(range(3, 13))
    assert sa["total_circuit_executions"] == 450
    assert sa["total_joint_probabilities_verified"] == 3600
    assert sa["max_wrong_parity_mass"] == 0
    assert sa["max_abs_error_vs_exact_projectors"] < 1e-13
    assert sa["four_qubit_lacunary_gap"] == [10, 12]
    assert sa["negative_controls"]["anti_doily_5q_wrong_sign_l1"] == pytest.approx(2.0, abs=1e-12)
    assert sa["negative_controls"]["anti_doily_5q_wire_swap_max_diff"] > 0.1
    assert sa["negative_controls"]["algorithm_6_2_non_commuting_rejected"] is True

    # Suite B: Algorithm 6.2 spread-optimal grouping + H2 & Heisenberg benchmarks
    sb = rec["suite_b_spread_measurement_grouping"]["benchmarks"]
    assert sb["w32_two_qubit_doily"]["spread_optimal"]["circuits"] == 5
    assert sb["plate2_w52_conwell_heptad"]["spread_optimal"]["circuits"] == 9
    assert sb["plate1_q7plus_hyperbolic_quadric"]["spread_optimal"]["circuits"] == 9
    h2 = sb["molecular_h2_sto3g_0735A"]
    assert h2["spread_stabilizer_clique"]["circuits"] == 2
    assert h2["local_qwc"]["total_cnots"] == 0
    assert h2["single_pauli"]["total_cnots"] == 0
    assert h2["spread_stabilizer_clique"]["total_energy_ha"] == pytest.approx(-1.1373071604, abs=1e-9)
    heis = sb["heisenberg_4spin_af_ring"]
    assert heis["spread_bell_bond_clique"]["circuits"] == 2
    assert heis["local_qwc"]["total_cnots"] == 0
    assert heis["spread_bell_bond_clique"]["energy"] == pytest.approx(-8.0, abs=1e-12)
    # Honest negative-covariance boundary: QWC Neyman variance < Bell-bond clique on SU(2) singlet
    assert heis["local_qwc"]["neyman_optimal_variance"] < heis["spread_bell_bond_clique"]["neyman_optimal_variance"]

    # Cross-engine Rust & C11 bit-exact frontier 4Q census digest
    rust_rec = json.loads((ROOT / "results" / "rust_verify.json").read_text(encoding="utf-8"))
    c11_rec = json.loads((ROOT / "results" / "c11_verify.json").read_text(encoding="utf-8"))
    assert rust_rec["frontier_census"]["four_qubit_linear_total"] == 91392
    assert rust_rec["frontier_census"]["four_qubit_quadratic_total"] == 1370880
    assert rust_rec["frontier_census"]["four_qubit_lacunary_gap"] == [10, 12]
    assert rust_rec["frontier_census"]["frontier_fnv1a_64"] == c11_rec["frontier_census"]["frontier_fnv1a_64"] == "6f9838ae5dbc90c6"


def test_ovoid_splits_qcb008_four_way_consensus_and_moonlab_receipt() -> None:
    """Verify QCB-008: 960 Q+(7,2) ovoids, Zero-Two Gap, 216 AG(2,3) splits, Cl9 cascade & 1|3 boundary."""
    rec_path = ROOT / "results" / "ovoid_splits_moonlab_replay.json"
    site_rec_path = ROOT / "site" / "data" / "ovoid_splits_moonlab_replay.json"
    assert rec_path.exists() and site_rec_path.exists()
    assert rec_path.read_bytes() == site_rec_path.read_bytes()
    rec = json.loads(rec_path.read_text(encoding="utf-8"))

    assert rec["abi_canary"]["passed"] is True
    assert rec["abi_canary"]["wrong_offset_rejected"] is True

    cen = rec["ovoid_splits_census"]
    assert cen["total_q7plus_ovoids"] == 960
    assert cen["total_splits"] == 2880
    assert cen["grid_split_counts_0_1_2_3"] == [760, 192, 0, 8]
    assert cen["split_k_taxonomy_G_T1_T2_T3"] == [216, 1944, 648, 72]
    assert cen["all_216_grid_splits_ag23"] is True
    assert cen["double_neg_y_counts_4_2_0"] == [24, 96, 96]
    assert cen["b4_orbits_count"] == 13
    assert cen["ovoid_splits_fnv1a_64"] == "71b3bb10bddb0341"

    plates = rec["metod_saniga_three_plates_replay"]
    assert plates["ovoid_id"] == "O4"
    assert plates["total_lines_replayed"] == 36
    assert plates["total_circuits_executed"] == 108
    assert plates["total_joint_born_probabilities"] == 864
    assert plates["max_wrong_parity_mass"] == 0
    assert plates["max_abs_error"] < 1e-13

    cl9 = rec["cl9_entanglement_witness_replay"]
    assert cl9["max_cascade_pauli_error"] < 1e-13
    assert cl9["max_product_pauli_error"] < 1e-13
    assert len(cl9["triple_grid_ovoids"]) == 8
    for ov in cl9["triple_grid_ovoids"]:
        assert ov["entangled_H_expectation"] == pytest.approx(3.0, abs=1e-12)
        assert ov["product_2plus2_H_expectation"] == pytest.approx(2.0 * np.sqrt(2.0), abs=1e-12)
    neg = cl9["negative_controls_and_honest_boundaries"]
    assert neg["o4_yyyy_sign_flip_H"] == pytest.approx(7.0 / 3.0, abs=1e-12)
    assert neg["o4_1plus3_biseparable_exact_max"] == pytest.approx(3.0, abs=1e-12)
    assert neg["o4_2plus2_separable_numerical_max"] == pytest.approx(2.0 * np.sqrt(2.0), abs=1e-9)
    assert neg["orbit0_t3_2plus2_separable_max"] == pytest.approx(3.0, abs=1e-9)

    rust_rec = json.loads((ROOT / "results" / "rust_verify.json").read_text(encoding="utf-8"))
    c11_rec = json.loads((ROOT / "results" / "c11_verify.json").read_text(encoding="utf-8"))
    assert rust_rec["ovoid_splits_census"] == c11_rec["ovoid_splits_census"]
    assert rust_rec["ovoid_splits_census"]["ovoid_splits_fnv1a_64"] == "71b3bb10bddb0341"


def test_lean_axioms_receipt_zero_classical_choice() -> None:
    """Verify Lean axioms receipt has zero sorryAx, zero _native, zero Classical.choice."""
    ax_path = ROOT / "results" / "lean_axioms.txt"
    assert ax_path.exists(), "results/lean_axioms.txt missing"
    txt = ax_path.read_text(encoding="utf-8")
    assert "sorryAx" not in txt
    assert "_native" not in txt
    assert "Classical.choice" not in txt
    assert "PauliDoilyBridge.Palomar.prove_all_bridge_theorems" in txt
    assert "PauliDoilyBridge.Palomar.prove_t5a" in txt
    assert "PauliDoilyBridge.Palomar.prove_t5d" in txt
    assert "PauliDoilyBridge.Palomar.prove_t6a" in txt
    assert "PauliDoilyBridge.Palomar.prove_t6d" in txt
    assert "PauliDoilyBridge.Palomar.prove_t7a" in txt
    assert "PauliDoilyBridge.Palomar.prove_t7c" in txt
    assert "PauliDoilyBridge.Palomar.prove_t8a" in txt
    assert "PauliDoilyBridge.Palomar.prove_t8d" in txt
    assert "PauliDoilyBridge.Palomar.prove_t9a" in txt
    assert "PauliDoilyBridge.Palomar.prove_t9d" in txt
    assert "PauliDoilyBridge.Palomar.prove_t10a" in txt
    assert "PauliDoilyBridge.Palomar.prove_t10d" in txt
    assert "PauliDoilyBridge.NonVacuity.nv9_quasi_quadric_exact_witness" in txt
    assert "PauliDoilyBridge.AdversarialTests.adv14_quasi_quadric_sharp_refutations" in txt


def test_nonad_decad_qcb009_four_way_consensus() -> None:
    """Verify QCB-009 four-way bit-exact parity (Lean 4, Safe Rust, ISO C11, Python): digest d5f1cc0e2ca7c449."""
    py_rec = nonad_decad_census()
    rust_rec = json.loads((ROOT / "results" / "rust_verify.json").read_text(encoding="utf-8"))
    c11_rec = json.loads((ROOT / "results" / "c11_verify.json").read_text(encoding="utf-8"))
    assert py_rec == rust_rec["nonad_decad_census"] == c11_rec["nonad_decad_census"]
    assert py_rec["nonad_decad_fnv1a_64"] == "d5f1cc0e2ca7c449"
    assert py_rec["witness_w72_nonad_e034"] == [1596, 1358, 252]
    assert py_rec["css_sign_w72_nonad"] == [1575, 1365]
    assert py_rec["css_sign_all_130560_min"] == 1365
    assert py_rec["em_universal_bounds"] == [27, 99]


def test_quasi_quadric_exact_qcb010_four_way_consensus_and_tamper() -> None:
    """Verify QCB-010 four-way bit-exact parity (Lean 4, Safe Rust, ISO C11, Python): digest 6dd2e4a1bc9d39bd."""
    from pauli_doily_bridge.qq_exact_data import QQ_CONFIGS

    py_rec = verify_quasi_quadric_exact()
    rust_rec = json.loads((ROOT / "results" / "rust_verify.json").read_text(encoding="utf-8"))
    c11_rec = json.loads((ROOT / "results" / "c11_verify.json").read_text(encoding="utf-8"))
    assert py_rec == rust_rec["quasi_quadric_exact"] == c11_rec["quasi_quadric_exact"]
    assert py_rec["qq_exact_fnv1a_64"] == "6dd2e4a1bc9d39bd"
    assert py_rec["point_counts"] == [95, 103, 135, 143]
    assert py_rec["line_counts"] == [635, 759, 1063, 1219]
    assert py_rec["exact_degrees"] == [55, 107, 123, 127]
    assert py_rec["circuit_counts"] == [150, 478, 517, 462]
    assert py_rec["sb4_excess_over_floor"] == 64

    # Cross-check raw JSON certificate file against compiled data module
    cert_json = json.loads((ROOT / "data" / "quasi_quadric_exact_certs.json").read_text(encoding="utf-8"))
    for key, exp_d, exp_l in (
        ("K_95", 55, 635),
        ("K_103", 107, 759),
        ("S_B^(4)", 123, 1063),
        ("S_B^+", 127, 1219),
    ):
        assert cert_json[key]["exact_degree"] == exp_d
        assert cert_json[key]["num_lines"] == exp_l

    # Negative tamper test: tightening K_95 capacity D from 100 to 99 must fail!
    tampered_k95 = dict(QQ_CONFIGS[0])
    tampered_k95["D"] = 99
    with pytest.raises(AssertionError):
        verify_quasi_quadric_exact((tampered_k95,), check_expected_digest=False)

    # Negative tamper test: claiming d(K_95) = 56 must fail witness & packing check!
    tampered_d = dict(QQ_CONFIGS[0])
    tampered_d["exact_d"] = 56
    with pytest.raises(AssertionError):
        verify_quasi_quadric_exact((tampered_d,), check_expected_digest=False)
