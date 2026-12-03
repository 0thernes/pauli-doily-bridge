# Glossary (`docs/glossary.md`)

- **Alternating Pairing Matrix (`Ω_S`):** The `4 x 4` matrix over `GF(2)` whose `(i,j)` entry is the sum mod 2 of single-qubit anticommutation indicators `clash((g_i)_s, (g_j)_s)` over qubit subset `S`. Always has even rank `{0, 2, 4}`.
- **Balanced `4+4` Cut (`C_35`):** One of the `1/2 * C(8,4) = 35` unordered partitions `L ⊔ R = {1..8}` into two 4-qubit subsets, canonically anchored by `1 ∈ L`.
- **Contextuality Degree (`d(L)`):** The minimum number of signed commuting lines violated by any deterministic noncontextual valuation `f : {1..15} -> GF(2)`. Equals `1` for a Peres–Mermin `3 x 3` grid and `3` for every linear doily (`W(3,2)` and all 32 projected four-qubit doilies).
- **Doily (`W(3,2) ≅ GQ(2,2)`):** The unique generalized quadrangle of order `(2,2)`: 15 points, 15 lines, 3 points per line, 3 lines per point, and no triangles. Realized concretely by the 15 non-identity two-qubit Pauli observables and their 15 maximal commuting triples.
- **FNV-1a 64-bit Canonical Digest:** Deterministic Fowler–Noll–Vo 1a hash (`2d6e76ef4b00f0e0`) locking exact bit-for-bit parity across Rust, ISO C11, Python/NumPy, `reference/naive_oracle.py`, and Moonlab WASM.
- **Hyperbolic Quadric (`Q⁺(2N-1, 2)`):** The subset of real symmetric `N`-qubit Pauli observables (`P^T = P`), characterized by having an even number of `Y` factors.
- **Palomar Comparator (`comparator.json`):** Multi-kernel Lean 4 verification harness (`lake comparator --paranoid`) that checks `PalomarSolution` against frozen challenge statements in `PalomarChallenge` using six independent proof checkers inside a `bubblewrap` sandbox.
- **Peres–Mermin Grid:** An embedded `3 x 3` grid (6 lines, 9 points, every point on 1 row and 1 column) with an odd number of negative lines (`ν_sum = 1`), forcing at least `1` violated line under every classical valuation.
- **Quantum Geometric Tensor (QGT) / Metric (`g`):** The real symmetric part of the quantum geometric tensor, expressible spectrally as `g = Σ w_n / Δ_n^2` and bounded below by the Lean-proved Cauchy–Schwarz inequality `M_{-1}^2 / M_0 <= g`.
- **Slot-Pair Parity Graph (`E_4`):** The 8-vertex, 8-edge graph on qubit positions `{1..8}` (`{2,4}, {2,6}, {3,4}, {3,5}, {4,6}, {4,8}, {5,6}, {6,8}`) whose internal edge count inside `L` is odd if and only if `rank(Ω_L) = 4`.
- **Symplectic Gauge Quotient:** The free action of `GF(2)^4` on deterministic valuation sheets `f |-> f ⊕ χ_α` that leaves every line's violation indicator invariant, partitioning `2^15 = 32,768` sheets into `2,048` orbits of size `16` (`16 * 40 = 640` optimal sheets).
- **Totally Isotropic `PG(3,2)` Solid:** A 15-point, 35-line projective 3-space over `GF(2)` whose observables all pairwise commute (`ω_8 = 0`).
