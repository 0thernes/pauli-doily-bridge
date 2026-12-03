# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Comprehensive verification, property-based (Hypothesis), cross-engine parity,
and real source-code mutation tests for `pauli-doily-bridge`.
"""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

from hypothesis import given, settings, strategies as st
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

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
    pairing_matrix,
    pauli_word_matrix_endian,
    standard_test_states,
    triple_sign,
    words_commute,
    xor_words,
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
                assert an["negative_line_count"] in (3, 5, 7)
                neg_counts[an["negative_line_count"]] = neg_counts.get(an["negative_line_count"], 0) + 1
                side_indices.append([(l.a, l.b, l.c) for l in ls])
            assert side_indices[0] == side_indices[1]

    assert rank_counts == {0: 1, 2: 18, 4: 16}
    assert neg_counts == {3: 3, 5: 16, 7: 13}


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
    """Deliberate mutations must alter contextuality degree or optimal count detectably."""
    words = generate_words(GENS_2Q)
    lines = compile_lines(words)

    # Mutation 1: Make all 15 lines positive (+1) -> non-contextual (d = 0)
    all_pos = [SignedLine(l.a, l.b, l.c, l.word_a, l.word_b, l.word_c, 1) for l in lines]
    assert analyze_doily(all_pos)["contextuality_degree"] == 0

    # Mutation 2: Flip one negative line (XX,ZZ,YY) to +1 -> parity becomes even (2 neg lines -> d = 2)
    flipped = [
        SignedLine(l.a, l.b, l.c, l.word_a, l.word_b, l.word_c, 1 if l.a == 5 and l.b == 10 else l.sign)
        for l in lines
    ]
    assert analyze_doily(flipped)["contextuality_degree"] == 2

    # Mutation 3: Rank-0 cut 1278|3456 is NOT a doily (35 commuting lines, not 15)
    gens_r0 = ["".join(g[s] for s in (0, 1, 6, 7)) for g in BASIS_8Q]
    assert len(compile_lines(generate_words(gens_r0))) == 35

    # Mutation 4: Rank-2 cut 1234|5678 is NOT a doily (19 commuting lines, not 15)
    gens_r2 = ["".join(g[s] for s in (0, 1, 2, 3)) for g in BASIS_8Q]
    assert len(compile_lines(generate_words(gens_r2))) == 19


@settings(max_examples=200, deadline=None)
@given(
    n=st.integers(min_value=1, max_value=4),
    data=st.data(),
)
def test_property_symbolic_vs_dense_matrix_pauli_algebra(n: int, data: st.DataObject) -> None:
    """Hypothesis property test: symbolic commutation and triple_sign match exact 2^n x 2^n matrices."""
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
    assert res["wrong_parity_mass"] < 1e-14
    assert res["sum"] == pytest.approx(1.0, abs=1e-14)


def test_lean_axioms_receipt_zero_classical_choice() -> None:
    """If Lean axioms receipt is present, verify zero sorryAx, zero _native, zero Classical.choice."""
    ax_path = ROOT / "results" / "lean_axioms.txt"
    if not ax_path.exists():
        pytest.skip("lean_axioms.txt not generated yet")
    txt = ax_path.read_text(encoding="utf-8")
    assert "sorryAx" not in txt
    assert "_native" not in txt
    assert "Classical.choice" not in txt
    assert "PauliDoilyBridge.Palomar.prove_all_bridge_theorems" in txt
