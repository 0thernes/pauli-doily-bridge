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
# Non-Vacuity Witnesses (`PauliDoilyBridge.NonVacuity`)

Explicit constructive witnesses demonstrating that every hypothesis bundle in
`PauliAlgebra`, `DoilyContextuality`, `EightQubitSplits`, `BridgeContracts`,
`SanigaGeometries`, `UniversalDoilies`, `UniversalRealSolids`, `OvoidSplitsAG23`,
`NonadS10Decad`, and `QuasiQuadricExact` is non-vacuously inhabited. Strictly zero `Classical.choice`.
-/

namespace PauliDoilyBridge.NonVacuity

open PauliAlgebra DoilyContextuality EightQubitSplits BridgeContracts SanigaGeometries UniversalDoilies UniversalRealSolids OvoidSplitsAG23 NonadS10Decad QuasiQuadricExactData QuasiQuadricExact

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

/-- Explicit `QCB-006` / `QCB-007` non-vacuity witness: 5-qubit anti-doily (`n⁻ = 12`, `d = 3`),
    4-qubit linear maximal odd doily (`n⁻ = 11`), and 8-qubit real-solid basis satisfying `RealSolidBasis`. -/
public theorem nv6_universal_doilies_and_real_solids_witness :
    SympBasis w5_g0 w5_g1 w5_g2 w5_g3 ∧
    negCountOfSign (quadDoilySign w5_g0 w5_g1 w5_g2 w5_g3 w5_pole 12) = 12 ∧
    missesOfSign (quadDoilySign w5_g0 w5_g1 w5_g2 w5_g3 w5_pole 12)
      (pointSwitchOfSign (quadDoilySign w5_g0 w5_g1 w5_g2 w5_g3 w5_pole 12)) = 3 ∧
    RealSolidBasis (solidWord 1) (solidWord 2) (solidWord 4) (solidWord 8) := by
  refine ⟨⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    by decide, by decide,
    ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide⟩⟩

/-- Explicit `QCB-008` non-vacuity witness: Metod Saniga's Dec 5 PDF ovoid `O₄` is a valid
    triple-grid `AG(2,3)` ovoid on all 3 splits, and Orbit 0 exhibits an exact `T3` elliptic-ovoid
    `Q⁻(3,2)` × grid-complement split. -/
public theorem nv7_saniga_ovoid_ag23_and_t3_witness :
    isValidOvoid4 metodPdfOvoid = true ∧
    isAG23Split metodPdfOvoid 0 = true ∧
    isAG23Split metodPdfOvoid 1 = true ∧
    isAG23Split metodPdfOvoid 2 = true ∧
    doubleNegPoints metodPdfOvoid 0 = [255] ∧
    isT3EllipticComplementSplit (b4OrbitReps.getD 0 []) 0 = true := by
  decide +kernel

/-- Explicit `QCB-009` non-vacuity witness: canonical ovoid `O*` (`ovoidStar`) is a valid
    `Q⁺(7,2)` ovoid whose `S₁₀` Decad bijection satisfies `E'_{0,3,4} = 252` and whose attaining
    witness `nineQuadricsOptFn` yields `(M, L₁₂, L₃₀) = (238, 476, 882)` (`1,358` nonad misses). -/
public theorem nv8_nonad_decad_and_witness :
    isValidOvoidOnQ 0 ovoidStar = true ∧
    violS10Triple nineQuadricsOptFn = (238, 476, 882) ∧
    sumViol nineQuadricsOptFn (ellipticNonadLines 0 3 4) = 252 ∧
    cssNonadViol ovoidStar = 1365 :=
  ⟨by decide +kernel,
   t9c_em_exact_4096_states_and_witness_252_1358.2.2.2.1,
   t9c_em_exact_4096_states_and_witness_252_1358.2.2.2.2.1,
   by decide +kernel⟩

/-- Explicit `QCB-010` non-vacuity witness: all four quasi-quadric masks and witnesses attain
    their exact contextuality degrees `(55, 107, 123, 127)` and match the four-way parity digest
    `0x6dd2e4a1bc9d39bd`. -/
public theorem nv9_quasi_quadric_exact_witness :
    cfgViolCount k95Mask (bitAt k95WitMask) = 55 ∧
    cfgViolCount k103Mask (bitAt k103WitMask) = 107 ∧
    cfgViolCount sb4FlipMask (bitAt sb4FlipWitMask) = 123 ∧
    cfgViolCount sbAugMask (bitAt sbAugWitMask) = 127 ∧
    qqExactFnv1a64 = qqExactExpectedDigest :=
  ⟨t10a_parity_circuit_packing_soundness_and_k95_exact_55.2.2.2.2,
   t10b_k103_exact_107.2.2.2,
   t10c_sb4flip_exact_123_beats_floor_by_64.2.2.2.2,
   t10d_sb_aug_exact_127_and_qq_digest.2.2.2.1,
   t10d_sb_aug_exact_127_and_qq_digest.2.2.2.2⟩

end PauliDoilyBridge.NonVacuity
