#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Completely independent, unoptimized brute-force reference oracle (Build Standard B12).

Zero imports from `pauli_doily_bridge` or NumPy: multiplies explicit exact Gaussian-integer
2x2 matrices over Z[i] via pure Python arithmetic, enumerates all 2^15 deterministic
valuations in a plain loop, verifies all 35 balanced 4+4 cuts of the eight-qubit solid,
and independently reproduces the canonical 64-bit FNV-1a digest `2d6e76ef4b00f0e0`.
"""

from __future__ import annotations

import itertools
import sys
from collections.abc import Sequence

GENS_2Q: tuple[str, ...] = ("XI", "ZI", "IX", "IZ")
BASIS_8Q: tuple[str, ...] = (
    "ZZZIXZIX",
    "IXIXXIXZ",
    "IXYIXYIZ",
    "XZXZYIIY",
)

# Exact 2x2 Pauli matrices over Gaussian integers Z[i], stored as (re, im) pairs.
_G_MAT: dict[str, tuple[tuple[tuple[int, int], tuple[int, int]], tuple[tuple[int, int], tuple[int, int]]]] = {
    "I": (((1, 0), (0, 0)), ((0, 0), (1, 0))),
    "X": (((0, 0), (1, 0)), ((1, 0), (0, 0))),
    "Y": (((0, 0), (0, -1)), ((0, 1), (0, 0))),
    "Z": (((1, 0), (0, 0)), ((0, 0), (-1, 0))),
}


def _check_not_bool_int(val: int, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} must be a strict int (bool rejected), got {type(val).__name__}")
    return val


def _gmul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _gadd(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def _mat2_mul(
    a: tuple[tuple[tuple[int, int], tuple[int, int]], tuple[tuple[int, int], tuple[int, int]]],
    b: tuple[tuple[tuple[int, int], tuple[int, int]], tuple[tuple[int, int], tuple[int, int]]],
) -> tuple[tuple[tuple[int, int], tuple[int, int]], tuple[tuple[int, int], tuple[int, int]]]:
    c00 = _gadd(_gmul(a[0][0], b[0][0]), _gmul(a[0][1], b[1][0]))
    c01 = _gadd(_gmul(a[0][0], b[0][1]), _gmul(a[0][1], b[1][1]))
    c10 = _gadd(_gmul(a[1][0], b[0][0]), _gmul(a[1][1], b[1][0]))
    c11 = _gadd(_gmul(a[1][0], b[0][1]), _gmul(a[1][1], b[1][1]))
    return ((c00, c01), (c10, c11))


def naive_mul_single(p: str, q: str) -> tuple[tuple[int, int], str]:
    """Compute (phase_in_Z[i], product_char) directly by 2x2 matrix multiplication."""
    prod = _mat2_mul(_G_MAT[p], _G_MAT[q])
    for ch, base in _G_MAT.items():
        for phase in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            scaled = (
                (_gmul(phase, base[0][0]), _gmul(phase, base[0][1])),
                (_gmul(phase, base[1][0]), _gmul(phase, base[1][1])),
            )
            if prod == scaled:
                return phase, ch
    raise ValueError(f"Invalid Pauli characters: {p!r}, {q!r}")


def naive_mul_words(w1: str, w2: str) -> tuple[tuple[int, int], str]:
    """Multiply two equal-length Pauli words directly via tensor-factor Gaussian integers."""
    if len(w1) != len(w2):
        raise ValueError("Word lengths must match")
    phase = (1, 0)
    chars: list[str] = []
    for a, b in zip(w1, w2, strict=True):
        ph, ch = naive_mul_single(a, b)
        phase = _gmul(phase, ph)
        chars.append(ch)
    return phase, "".join(chars)


def naive_commutes_and_sign(w1: str, w2: str) -> tuple[bool, int | None, str]:
    ph_ab, prod_ab = naive_mul_words(w1, w2)
    ph_ba, prod_ba = naive_mul_words(w2, w1)
    assert prod_ab == prod_ba
    if ph_ab == ph_ba:
        if ph_ab == (1, 0):
            return True, 1, prod_ab
        if ph_ab == (-1, 0):
            return True, -1, prod_ab
        raise AssertionError(f"Commuting product had non-real phase {ph_ab}")
    return False, None, prod_ab


def naive_generate_words(gens: Sequence[str]) -> list[str]:
    if len(gens) != 4:
        raise ValueError("Expected 4 generators")
    n = len(gens[0])
    out = ["I" * n]
    for mask in range(1, 16):
        cur = "I" * n
        for bit in range(4):
            if (mask >> bit) & 1:
                _, cur = naive_mul_words(cur, gens[bit])
        out.append(cur)
    return out


def naive_compile_lines(words: Sequence[str]) -> list[tuple[int, int, int, str, str, str, int]]:
    out: list[tuple[int, int, int, str, str, str, int]] = []
    for a in range(1, 16):
        for b in range(a + 1, 16):
            c = a ^ b
            if c <= b:
                continue
            comm, sign, prod = naive_commutes_and_sign(words[a], words[b])
            if comm:
                assert sign is not None and prod == words[c]
                out.append((a, b, c, words[a], words[b], words[c], sign))
    return out


def naive_doily_degree_and_optima(
    lines: Sequence[tuple[int, int, int, str, str, str, int]],
) -> tuple[int, int]:
    """Brute-force loop over all 2^15 = 32,768 deterministic sheets (pure Python)."""
    if len(lines) != 15:
        raise ValueError(f"Expected 15 lines, got {len(lines)}")
    compact = [(a - 1, b - 1, c - 1, 1 if sign == -1 else 0) for a, b, c, _, _, _, sign in lines]
    best = 16
    count = 0
    for assign in range(32768):
        misses = 0
        for ia, ib, ic, neg in compact:
            if (((assign >> ia) ^ (assign >> ib) ^ (assign >> ic)) & 1) != neg:
                misses += 1
        if misses < best:
            best = misses
            count = 1
        elif misses == best:
            count += 1
    return best, count


def naive_pairing_rank(slots: Sequence[int]) -> tuple[list[list[int]], int]:
    checked = [_check_not_bool_int(s, "slot") for s in slots]
    mat: list[list[int]] = []
    for i in range(4):
        row: list[int] = []
        wi = "".join(BASIS_8Q[i][s] for s in checked)
        for j in range(4):
            wj = "".join(BASIS_8Q[j][s] for s in checked)
            comm, _, _ = naive_commutes_and_sign(wi, wj)
            row.append(0 if comm else 1)
        mat.append(row)
    # Brute-force GF(2) rank by counting distinct linear combinations of the 4 rows
    span: set[tuple[int, int, int, int]] = {(0, 0, 0, 0)}
    for r in mat:
        span = span | {
            (u[0] ^ r[0], u[1] ^ r[1], u[2] ^ r[2], u[3] ^ r[3]) for u in span
        }
    rank = len(span).bit_length() - 1
    return mat, rank


def naive_canonical_fnv1a_64() -> tuple[str, dict[int, int], dict[int, int]]:
    """Compute canonical FNV-1a digest and exact histograms from first principles."""
    h = 0xCBF29CE484222325

    def feed(s: str) -> None:
        nonlocal h
        for b in s.encode("ascii"):
            h ^= b
            h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF

    l2 = naive_compile_lines(naive_generate_words(GENS_2Q))
    d2, opt2 = naive_doily_degree_and_optima(l2)
    assert (d2, opt2) == (3, 640), f"Unexpected 2Q doily result {(d2, opt2)}"
    for _, _, _, wa, wb, wc, sign in l2:
        feed(f"W32:{wa},{wb},{wc}:{'-1' if sign == -1 else '+1'}\n")

    rank_hist: dict[int, int] = {0: 0, 2: 0, 4: 0}
    neg_hist: dict[int, int] = {}
    for b, c, d in itertools.combinations(range(1, 8), 3):
        left = (0, b, c, d)
        right = tuple(s for s in range(8) if s not in left)
        ml, rl = naive_pairing_rank(left)
        mr, rr = naive_pairing_rank(right)
        assert ml == mr and rl == rr
        rank_hist[rl] += 1
        llbl = "".join(str(s + 1) for s in left)
        rlbl = "".join(str(s + 1) for s in right)
        feed(f"CUT:{llbl}|{rlbl}={rl}\n")
        if rl == 4:
            for lbl, slots in ((llbl, left), (rlbl, right)):
                gens = ["".join(g[s] for s in slots) for g in BASIS_8Q]
                ls = naive_compile_lines(naive_generate_words(gens))
                deg, opt = naive_doily_degree_and_optima(ls)
                assert (deg, opt) == (3, 640)
                neg = sum(1 for ln in ls if ln[6] == -1)
                neg_hist[neg] = neg_hist.get(neg, 0) + 1
                for _, _, _, wa, wb, wc, sign in ls:
                    feed(f"{lbl}:{wa},{wb},{wc}:{'-1' if sign == -1 else '+1'}\n")

    return f"{h:016x}", rank_hist, neg_hist


def main() -> int:
    digest, rank_hist, neg_hist = naive_canonical_fnv1a_64()
    assert digest == "2d6e76ef4b00f0e0", f"Digest mismatch: {digest}"
    assert rank_hist == {0: 1, 2: 18, 4: 16}, f"Rank histogram mismatch: {rank_hist}"
    assert neg_hist == {3: 3, 5: 16, 7: 13}, f"Neg histogram mismatch: {neg_hist}"
    print(
        f"Naive reference oracle PASS: digest={digest} ranks={rank_hist} neg_lines={neg_hist}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
