# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact multi-qubit Pauli contextuality, eight-qubit solid factorization, and dense projector oracle."""

from .oracle import (
    BASIS_8Q,
    GENS_2Q,
    RANK4_PAIRS,
    SignedLine,
    all_35_cuts,
    analyze_doily,
    build_bridge_dataset,
    canonical_fnv1a_64,
    compile_lines,
    dense_projector_probs,
    generate_words,
    gf2_rank4,
    pairing_matrix,
    pauli_word_matrix,
    triple_sign,
)

__all__ = [
    "BASIS_8Q",
    "GENS_2Q",
    "RANK4_PAIRS",
    "SignedLine",
    "all_35_cuts",
    "analyze_doily",
    "build_bridge_dataset",
    "canonical_fnv1a_64",
    "compile_lines",
    "dense_projector_probs",
    "generate_words",
    "gf2_rank4",
    "pairing_matrix",
    "pauli_word_matrix",
    "triple_sign",
]
