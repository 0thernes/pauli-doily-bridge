# Gap Map: Closed Verification Gaps & Negative Controls (`GAP-MAP.md`)

Maps every P0/P1 verification gap identified across classical quantum-simulation repositories
to the formal Lean 4.35.0 theorem and executable negative control that closes it.

| Gap ID | Severity | Failure Class Audited | Formal Lean 4.35.0 Closure | Executable Negative Control |
|---|---|---|---|---|
| **G1** | P0 | Omitted triple-product minus sign (e.g., `XX·YY·ZZ = −II` treated as `+II`) | `T1e`, `T1f`, `T4b`, `adv3_wrong_sign_mutation_rejected` | Moonlab WASM sign-flip yields `L1 = 2.0` (`100%` wrong-parity mass); Rust & Python drop `d = 3 → 2` |
| **G2** | P0 | Qubit-endianness / wire-order reversal (`LSB` vs `MSB` mismatch) | `T1a`–`T1f` explicit positional index semantics | Moonlab WASM wire-swap diverges on `346/480` four-qubit contexts (`max ΔP = 0.6036`) |
| **G3** | P0 | Grouping non-commuting observables into a single readout basis | `T1c`, `T1d` (`commuteWord` iff even clash count) | Clifford diagonalizer & XXZ pilot reject `(XI, ZI)` and local `{XX, YY}` grouping |
| **G4** | P0 | Relying on unverified external SAT/bitvector solvers (`bv_check`/`LRAT`) for `d = 3` | `T2c` pure-kernel 10-grid 4-uniform cover (`[propext, Quot.sound]`, zero `bv_decide`) | `adv1_doily_not_ge_4` & `adv2_pm_square_not_ge_2` certify exact sharpness |
| **G5** | P1 | Unclassified balanced `4+4` factorizations of the 8Q totally isotropic solid | `T3a`–`T3e` (all 35 cuts, `{0:1, 2:18, 4:16}`, 8-edge parity, all 32 4Q doilies `{3:3, 5:16, 7:13}`) | `adv4` (rank-0 `1278|3456`, 35 lines) & `adv5` (rank-2 `1234|5678`, 19 lines) rejected as non-doilies |
| **G6** | P1 | CHSH Bell-test angle `2×` defect & correlator variance bound | `T4d` (`p < 2q` and `Σ(1 − e_j^2) ≤ 4`) | Audited directly in Lean 4 kernel without `Classical.choice` |
| **G7** | P1 | Disconnected spectral susceptibility vs Fubini–Study QGT metric | `T4c` (`M_{-1}^2 ≤ M_0 g`), `adv7` (single-gap tightness) | Verified across 28 finite-spin models (`3.02e-10` vs native QGTL C) + copper nitrate `nQFI = 2.3 ± 0.5` |
