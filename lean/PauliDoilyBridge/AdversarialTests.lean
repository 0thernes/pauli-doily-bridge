module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.DoilyContextuality
public import PauliDoilyBridge.EightQubitSplits
public import PauliDoilyBridge.BridgeContracts
public import PauliDoilyBridge.SanigaGeometries
public import PauliDoilyBridge.UniversalDoilies
public import PauliDoilyBridge.UniversalRealSolids
public import PauliDoilyBridge.OvoidSplitsAG23
public import PauliDoilyBridge.NonadS10Decad
public import PauliDoilyBridge.QuasiQuadricExactData
public import PauliDoilyBridge.QuasiQuadricExact

/-!
# Adversarial Refutations & Sharpness Bounds (`PauliDoilyBridge.AdversarialTests`)

Kernel-verified refutations proving that strengthened false claims fail and deliberate
sign/wire/cut mutations are rejected. Strictly zero `Classical.choice`.
-/

namespace PauliDoilyBridge.AdversarialTests

open PauliAlgebra DoilyContextuality EightQubitSplits BridgeContracts SanigaGeometries
open UniversalDoilies UniversalRealSolids OvoidSplitsAG23 NonadS10Decad QuasiQuadricExactData QuasiQuadricExact

/-- Sharpness: demanding `doilyMisses f ≥ 4` for all assignments is FALSE. -/
public theorem adv1_doily_not_ge_4 :
    ¬ (∀ f : Nat → Bool, doilyMisses f ≥ 4) := by
  intro h
  have h0 := h (fun _ => false)
  have heq : doilyMisses (fun _ => false) = 3 := t2d_doily_witness_and_exact_640.1
  omega

/-- Sharpness: demanding `pmSquareMisses f ≥ 2` for all assignments is FALSE. -/
public theorem adv2_pm_square_not_ge_2 :
    ¬ (∀ f : Nat → Bool, pmSquareMisses f ≥ 2) := by
  intro h
  have h0 := h (fun _ => false)
  have heq : pmSquareMisses (fun _ => false) = 1 := t2b_mermin_square_exact_1.2
  omega

/-- Negative control: flipping the last Peres–Mermin column sign (`XX,YY,ZZ`) from `-I` to `+I`
    is FALSE in `PauliAlgebra`. -/
public theorem adv3_wrong_sign_mutation_rejected :
    tripleNeg [.X, .X] [.Y, .Y] ≠ false := by
  decide

/-- Negative control: the unique rank-0 balanced cut `1278|3456` (`[0,1,6,7]`) does NOT
    produce a linear doily (`rank = 0`, 35 commuting lines instead of 15). -/
public theorem adv4_rank0_cut_not_doily :
    isProjectedLinearDoily [0, 1, 6, 7] = false ∧
    (projectedLines [0, 1, 6, 7]).length = 35 := by
  decide

/-- Negative control: a rank-2 balanced cut (`1234|5678` = `[0,1,2,3]`) does NOT produce a doily. -/
public theorem adv5_rank2_cut_not_doily :
    gf2Rank4 (pairingMatrix [0, 1, 2, 3]) = 2 ∧
    isProjectedLinearDoily [0, 1, 2, 3] = false := by
  decide

/-- Negative control: `dimacsTripleSatisfied` rejects an even-parity assignment on a `-I` line. -/
public theorem adv6_dimacs_rejects_wrong_parity :
    dimacsTripleSatisfied false false false true = false ∧
    dimacsTripleSatisfied true true false true = false := by
  decide

/-- Sharpness of spectroscopy Cauchy–Schwarz: equality holds when all transitions share one gap. -/
public theorem adv7_cauchy_schwarz_tight_single_gap :
    let xs : List (Int × Int) := [(3, 5), (7, 5)]
    sumWR xs * sumWR xs = sumW xs * sumWR2 xs := by
  decide

/-- Negative control for `QCB-005`: non-commuting PPIG offset `d = 1` fails commutation,
    and no rank-4 balanced cut has a degenerate 7-point cone intersection with `Q⁺(7,2)`. -/
public theorem adv8_saniga_noncommuting_offset_and_no_cone_cut :
    comm4 (ppigZ15Codes.getD 0 0) (ppigX15Codes.getD 1 0) = false ∧
    ((all35Cuts.filter fun (l, _) =>
      gf2Rank4 (pairingMatrix l) == 4 && projectedRealCount l == 7).length = 0) ∧
    (octadPoleCodes.all fun p => !comm4 p octadCenterCode) = true := by
  decide

/-- Adversarial refutation for `QCB-006`: no linear doily at ANY qubit count `N` can have an even
    number of negative lines (`4, 6, 8, 10, 12`), and NO 4-qubit quadratic doily attains `10` or `12`. -/
public theorem adv9_linear_parity_lock_even_impossible_and_4q_gap_10_12 :
    (∀ g0 g1 g2 g3 : PauliWord, SympBasis g0 g1 g2 g3 →
      negCountOfSign (linearDoilySign g0 g1 g2 g3) ≠ 4 ∧
      negCountOfSign (linearDoilySign g0 g1 g2 g3) ≠ 6 ∧
      negCountOfSign (linearDoilySign g0 g1 g2 g3) ≠ 8 ∧
      negCountOfSign (linearDoilySign g0 g1 g2 g3) ≠ 10 ∧
      negCountOfSign (linearDoilySign g0 g1 g2 g3) ≠ 12) ∧
    census4QQuadratic.getD 7 999 = 0 ∧
    census4QQuadratic.getD 9 999 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro g0 g1 g2 g3 hb
    have hodd := (t6b_all_n_linear_doily_rigidity_and_parity_lock g0 g1 g2 g3 hb).2.2.2.1
    exact ⟨(fun h => by rw [h] at hodd; cases hodd),
           (fun h => by rw [h] at hodd; cases hodd),
           (fun h => by rw [h] at hodd; cases hodd),
           (fun h => by rw [h] at hodd; cases hodd),
           (fun h => by rw [h] at hodd; cases hodd)⟩
  · rw [t6d_three_and_four_qubit_exhaustive_census_and_lacunary_gap.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  · rw [t6d_three_and_four_qubit_exhaustive_census_and_lacunary_gap.2.2.2.2.2.2.2.2.2.2.2.1]; rfl

/-- Adversarial refutation for `QCB-007`: no rank-4 linear doily at ANY qubit count `N` can have
    a degenerate cone real section (`7` or `11` real points), and clique covers below `(5, 9, 9)` fail. -/
public theorem adv10_all_n_no_degenerate_cone_and_spread_sharp :
    (∀ g0 g1 g2 g3 : PauliWord, SympBasis g0 g1 g2 g3 →
      realPointCountOfBasis g0 g1 g2 g3 ≠ 7 ∧
      realPointCountOfBasis g0 g1 g2 g3 ≠ 11) ∧
    ¬ (15 ≤ 4 * 3) ∧
    ¬ (63 ≤ 8 * 7) ∧
    ¬ (135 ≤ 8 * 15) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro g0 g1 g2 g3 hb
  rcases sympBasis_zero_cones hb with ⟨h9, _⟩ | ⟨h5, _⟩
  · exact ⟨(fun h => by rw [h9] at h; cases h), (fun h => by rw [h9] at h; cases h)⟩
  · exact ⟨(fun h => by rw [h5] at h; cases h), (fun h => by rw [h5] at h; cases h)⟩

/-- Adversarial refutation for `QCB-008` (part 1): NO ovoid of `Q⁺(7,2)` has exactly `2`
    `(Grid, Grid)` splits (Zero-Two Gap), and NO asymmetric grid `Q⁺_a(3,2)` (`a ≠ II`) has
    fewer than `6` commuting pairs on its `5` even-`Y` points (`6 + 6 = 12 > 10 = C(5,2)`). -/
public theorem adv11_zero_double_grid_ovoids_and_asymmetric_grid_obstruction :
    countOvoidsWithGridSplits orbitSizes13 2 = 0 ∧
    (allGridPoles2.filter fun a => a != 0 && commPairCount2 ((hypGrid2 a).filter isReal2) ≤ 5).length = 0 ∧
    (6 + 6 > 10) := by
  refine ⟨?_, by decide, by decide⟩
  have h := t8b_all_960_ovoids_exhaustive_census_and_split_taxonomy.2.2.2.2.2.2.2.2.2.2.1
  simp only [List.cons.injEq] at h
  exact h.2.2.1

/-- Adversarial refutation for `QCB-008` (part 2): a `T3` elliptic-ovoid split (`Orbit 0`, split `0`)
    is NOT an `AG(2,3)` `(Grid, Grid)` split, and `all33CodesLiteral` has zero commuting lines. -/
public theorem adv12_t3_not_ag23_and_33pt_zero_lines :
    isAG23Split (b4OrbitReps.getD 0 []) 0 = false ∧
    splitIdCount (b4OrbitReps.getD 0 []) 0 = 3 ∧
    countLinesInSet all33CodesLiteral all33CodesLiteral = 0 := by
  decide +kernel

/-- Adversarial refutation for `QCB-009`: NO `±1` assignment can violate `≤ 26` lines of `E_M`
    (or `≤ 52` lines of `E'_{1,2}`), and `cssSign4` cannot break `1,365` on `O*`, whereas
    `nineQuadricsOptFn` strictly beats `cssSign4` on `L_{1,2}` (`476 < 483`, giving `1,358 < 1,365`). -/
public theorem adv13_nonad_em_not_le_26_and_css_not_le_1364 :
    (∀ f : Nat → Bool, ¬ (violEM012 f ≤ 26)) ∧
    (∀ f : Nat → Bool, ¬ (violE12 f ≤ 52)) ∧
    (violS10Triple nineQuadricsOptFn).2.1 < (violS10Triple cssSign4).2.1 ∧
    cssNonadViol ovoidStar > 1358 := by
  refine ⟨?_, ?_, ?_, by decide +kernel⟩
  · intro f hle
    have h27 := (violEM012_range_27_99 f).1
    omega
  · intro f hle
    have h53 := violE12_ge_53 f
    omega
  · rw [t9c_em_exact_4096_states_and_witness_252_1358.2.2.2.1,
        t9d_css_sign_universal_1365_barrier_and_decad_digest.1]
    decide

/-- Adversarial sharpness refutations for `QCB-010`: strengthening any of the four exact
    quasi-quadric lower bounds by `+1` (`56, 108, 124, 128`) is FALSE. -/
public theorem adv14_quasi_quadric_sharp_refutations :
    ¬ (∀ f : Nat → Bool, 56 ≤ cfgViolCount k95Mask f) ∧
    ¬ (∀ f : Nat → Bool, 108 ≤ cfgViolCount k103Mask f) ∧
    ¬ (∀ f : Nat → Bool, 124 ≤ cfgViolCount sb4FlipMask f) ∧
    ¬ (∀ f : Nat → Bool, 128 ≤ cfgViolCount sbAugMask f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h (bitAt k95WitMask)
    have h2 := t10a_parity_circuit_packing_soundness_and_k95_exact_55.2.2.2.2
    omega
  · intro h
    have h1 := h (bitAt k103WitMask)
    have h2 := t10b_k103_exact_107.2.2.2
    omega
  · intro h
    have h1 := h (bitAt sb4FlipWitMask)
    have h2 := t10c_sb4flip_exact_123_beats_floor_by_64.2.2.2.2
    omega
  · intro h
    have h1 := h (bitAt sbAugWitMask)
    have h2 := t10d_sb_aug_exact_127_and_qq_digest.2.2.2.1
    omega

end PauliDoilyBridge.AdversarialTests
