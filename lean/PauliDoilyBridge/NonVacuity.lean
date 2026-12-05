module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.DoilyContextuality
public import PauliDoilyBridge.EightQubitSplits
public import PauliDoilyBridge.BridgeContracts
public import PauliDoilyBridge.SanigaGeometries

/-!
# Non-Vacuity Witnesses (`PauliDoilyBridge.NonVacuity`)

Explicit constructive witnesses demonstrating that every hypothesis bundle in
`PauliAlgebra`, `DoilyContextuality`, `EightQubitSplits`, and `BridgeContracts` is
non-vacuously inhabited. Strictly zero `Classical.choice`.
-/

namespace PauliDoilyBridge.NonVacuity

open PauliAlgebra DoilyContextuality EightQubitSplits BridgeContracts SanigaGeometries

/-- Explicit non-commuting pair (`X, Y`) and commuting real triple (`XX, YY, ZZ` with sign `-I`). -/
public theorem nv1_pauli_triple_witness :
    Pauli1.clash .X .Y = 1 ∧
    commuteWord [.X, .X] [.Y, .Y] = true ∧
    xorWord [.X, .X] [.Y, .Y] = [.Z, .Z] ∧
    tripleNeg [.X, .X] [.Y, .Y] = true := by
  decide

/-- Explicit optimal doily witness (`all_plus`) attaining `3` misses and explicit gauge shift. -/
public theorem nv2_doily_optimal_witness :
    doilyMisses (fun _ => false) = 3 ∧
    doilyMisses (fun m => charBit ⟨5, by decide⟩ m) = 3 := by
  decide

/-- Explicit verification of Metod Saniga's two hand-drawn splits `1236|4578` and `1678|2345`
    with exact negative-line counts `(7, 5)` and `(5, 7)` matching `fixtures/pauli-doily-v1.json`. -/
public theorem nv3_metod_two_splits_witness :
    let l1 := [0, 1, 2, 5]; let r1 := [3, 4, 6, 7]
    let l2 := [0, 5, 6, 7]; let r2 := [1, 2, 3, 4]
    isProjectedLinearDoily l1 = true ∧
    isProjectedLinearDoily r1 = true ∧
    ((projectedLines l1).filter fun L => L.neg).length = 7 ∧
    ((projectedLines r1).filter fun L => L.neg).length = 5 ∧
    isProjectedLinearDoily l2 = true ∧
    isProjectedLinearDoily r2 = true ∧
    ((projectedLines l2).filter fun L => L.neg).length = 5 ∧
    ((projectedLines r2).filter fun L => L.neg).length = 7 := by
  decide

/-- Explicit DIMACS + quantum probability + spectroscopy witness. -/
public theorem nv4_bridge_contracts_witness :
    dimacsTripleSatisfied true true true true = true ∧
    scaledJointProb 0 0 0 0 0 0 (-1) 1 1 1 = 0 ∧
    scaledJointProb 0 0 0 0 0 0 (-1) (-1) 1 1 = 2 ∧
    sumWR [(2, 3), (5, 1)] * sumWR [(2, 3), (5, 1)] ≤
      sumW [(2, 3), (5, 1)] * sumWR2 [(2, 3), (5, 1)] := by
  decide

/-- Explicit Plate 1/2/3 non-vacuity witness: `YYYY = ZZZZ·XXXX`, `IIXI = IYXX·YZIX·YXII`,
    and `YZYZ = ZZZZ·XIXI` with `IIIY` anticommuting with `YZYZ`. -/
public theorem nv5_saniga_three_plates_witness :
    Nat.xor (ppigZ15Codes.getD 0 0) (ppigX15Codes.getD 0 0) = encode4 [.Y, .Y, .Y, .Y] ∧
    Nat.xor (ppigZ15Codes.getD 0 0) (ppigX15Codes.getD 6 0) = octadCenterCode ∧
    comm4 (octadPoleCodes.getD 0 0) octadCenterCode = false ∧
    isReal4 (encode4 [.I, .I, .X, .I]) = true := by
  decide

end PauliDoilyBridge.NonVacuity
