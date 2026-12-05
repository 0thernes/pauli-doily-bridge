module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.DoilyContextuality
public import PauliDoilyBridge.EightQubitSplits
public import PauliDoilyBridge.BridgeContracts
public import PauliDoilyBridge.SanigaGeometries

/-!
# Adversarial Refutations & Sharpness Bounds (`PauliDoilyBridge.AdversarialTests`)

Kernel-verified refutations proving that strengthened false claims fail and deliberate
sign/wire/cut mutations are rejected. Strictly zero `Classical.choice`.
-/

namespace PauliDoilyBridge.AdversarialTests

open PauliAlgebra DoilyContextuality EightQubitSplits BridgeContracts SanigaGeometries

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

end PauliDoilyBridge.AdversarialTests
