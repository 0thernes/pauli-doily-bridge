#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Minimal 5-second quickstart demonstration for pauli-doily-bridge (Build Standard A43)."""

from __future__ import annotations

from pauli_doily_bridge.oracle import (
    BASIS_8Q,
    GENS_2Q,
    all_35_cuts,
    analyze_doily,
    canonical_fnv1a_64,
    compile_lines,
    generate_words,
    gf2_rank4,
    pairing_matrix,
)


def main() -> int:
    # 1. Two-qubit doily W(3,2) ~= GQ(2,2)
    l2 = compile_lines(generate_words(GENS_2Q))
    s2 = analyze_doily(l2)
    print(
        f"2-qubit doily W(3,2): {len(l2)} lines, "
        f"{s2['negative_line_count']} negative, "
        f"d = {s2['contextuality_degree']}, "
        f"optima = {s2['optimal_sheet_count']} / 32,768"
    )

    # 2. All 35 balanced 4+4 cuts of the 8-qubit solid on Q+(15,2)
    rank_hist = {0: 0, 2: 0, 4: 0}
    for left, right in all_35_cuts():
        ml = pairing_matrix(left)
        assert ml == pairing_matrix(right)
        rank_hist[gf2_rank4(ml)] += 1
    print(f"8-qubit solid ({len(BASIS_8Q)} generators) 35-cut rank histogram: {rank_hist}")

    # 3. Bit-identical canonical 64-bit FNV-1a digest across all 5 engines
    digest = canonical_fnv1a_64()
    assert digest == "2d6e76ef4b00f0e0"
    print(f"Canonical FNV-1a 64-bit digest: {digest} (matches Lean, Rust, C11, Naive Oracle, Moonlab WASM)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
