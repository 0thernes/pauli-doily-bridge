module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PauliDoilyBridge.PauliAlgebra
public import PauliDoilyBridge.DoilyContextuality
public import PauliDoilyBridge.EightQubitSplits
public import PauliDoilyBridge.BridgeContracts

/-!
# Formal Challenge Statements (`Challenge.lean`)

Exports the 19 canonical statement abbreviations covering all four open bridge challenges
(`QCB-001` through `QCB-004`), the full 35-cut eight-qubit doily factorization theorem,
the quantum probability bridge, spectroscopy Cauchy–Schwarz, and Tsotchke Bell-test audit.
-/

namespace Challenge

open PauliDoilyBridge.PauliAlgebra
open PauliDoilyBridge.DoilyContextuality
open PauliDoilyBridge.EightQubitSplits
open PauliDoilyBridge.BridgeContracts

public abbrev T1aStmt : Prop :=
  ∀ p q : Pauli1, p.mat * q.mat = Mat2.smul (GInt.iPow (Pauli1.phase p q)) (Pauli1.xor p q).mat

public abbrev T1bStmt : Prop :=
  ∀ p : Pauli1, p.mat * p.mat = Pauli1.I.mat

public abbrev T1cStmt : Prop :=
  ∀ p q : Pauli1, (p.mat * q.mat = q.mat * p.mat) ↔ Pauli1.clash p q = 0

public abbrev T1dStmt : Prop :=
  ∀ u v : PauliWord, commuteWord u v = commuteWord v u

public abbrev T1eStmt : Prop :=
  ∀ u v : PauliWord, commuteWord u v = true → phaseSum u v % 2 = 0

public abbrev T1fStmt : Prop :=
  ∀ u v : PauliWord, commuteWord u v = true → tripleNeg u v = tripleNeg v u

public abbrev T2aStmt : Prop :=
  checkGQ22 = true ∧
  doilyLines.length = 15 ∧
  (doilyLines.filter (fun L => L.neg)).length = 3 ∧
  doilyLines =
    [ ⟨1, 4, 5, false⟩, ⟨1, 8, 9, false⟩, ⟨1, 12, 13, false⟩,
      ⟨2, 4, 6, false⟩, ⟨2, 8, 10, false⟩, ⟨2, 12, 14, false⟩,
      ⟨3, 4, 7, false⟩, ⟨3, 8, 11, false⟩, ⟨3, 12, 15, false⟩,
      ⟨5, 10, 15, true⟩, ⟨5, 11, 14, false⟩, ⟨6, 9, 15, false⟩,
      ⟨6, 11, 13, true⟩, ⟨7, 9, 14, true⟩, ⟨7, 10, 13, false⟩ ]

public abbrev T2bStmt : Prop :=
  (∀ f : Nat → Bool, pmSquareMisses f ≥ 1) ∧ pmSquareMisses (fun _ => false) = 1

public abbrev T2cStmt : Prop :=
  ∀ f : Nat → Bool, doilyMisses f ≥ 3

public abbrev T2dStmt : Prop :=
  doilyMisses (fun _ => false) = 3 ∧ gaugeFixedOptCount = 40 ∧ 16 * gaugeFixedOptCount = 640

public abbrev T3aStmt : Prop :=
  let pts := (List.range 15).map (· + 1)
  let ws := pts.map solidWord
  (!ws.contains (idWord 8)) ∧
  ws.eraseDups.length = 15 ∧
  (pts.all fun a => pts.all fun b => commuteWord (solidWord a) (solidWord b)) = true ∧
  (ws.all fun w => yCount w % 2 == 0) = true

public abbrev T3bStmt : Prop :=
  all35Cuts.length = 35 ∧
  (all35Cuts.all fun (l, r) => pairingMatrix l == pairingMatrix r) = true

public abbrev T3cStmt : Prop :=
  (all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 0).length = 1 ∧
  (all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 2).length = 18 ∧
  (all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 4).length = 16 ∧
  gf2Rank4 (pairingMatrix [0, 1, 6, 7]) = 0 ∧
  gf2Rank4 (pairingMatrix [0, 1, 2, 5]) = 4 ∧
  gf2Rank4 (pairingMatrix [0, 5, 6, 7]) = 4

public abbrev T3dStmt : Prop :=
  (all35Cuts.all fun (l, _) =>
    let inside := (rank4Pairs.filter fun (i, j) => l.contains i && l.contains j).length
    (gf2Rank4 (pairingMatrix l) == 4) == (inside % 2 == 1)) = true

public abbrev T3eStmt : Prop :=
  let r4 := all35Cuts.filter fun (l, _) => gf2Rank4 (pairingMatrix l) == 4
  let halves := r4.flatMap fun (l, r) => [l, r]
  let negCnt (s : List Nat) := ((projectedLines s).filter fun L => L.neg).length
  r4.length = 16 ∧
  (rank4WitnessMasks.map fun (l, r, _, _) => (l, r)) = r4 ∧
  (halves.filter fun s => negCnt s == 3).length = 3 ∧
  (halves.filter fun s => negCnt s == 5).length = 16 ∧
  (halves.filter fun s => negCnt s == 7).length = 13 ∧
  (rank4WitnessMasks.all fun (l, r, kl, kr) => certifyCutPair l r kl kr) = true

public abbrev T4aStmt : Prop :=
  ∀ a b c neg : Bool,
    dimacsTripleSatisfied a b c neg = true ↔ xor (xor a b) c = neg

public abbrev T4bStmt : Prop :=
  ∀ (s : Int), (s = 1 ∨ s = -1) →
  ∀ (ma mb mc : Int),
    (∀ oa ob oc : Int, (oa = 1 ∨ oa = -1) → (ob = 1 ∨ ob = -1) → (oc = 1 ∨ oc = -1) →
      oa * ob * oc = -s →
      scaledJointProb ma mb mc (s * mc) (s * mb) (s * ma) s oa ob oc = 0) ∧
    (all8Outcomes.foldl
      (fun acc (o : Int × Int × Int) =>
        acc + scaledJointProb ma mb mc (s * mc) (s * mb) (s * ma) s o.1 o.2.1 o.2.2) 0 = 8)

public abbrev T4cStmt : Prop :=
  ∀ xs : List (Int × Int), (∀ p ∈ xs, 0 ≤ p.1) →
    sumWR xs * sumWR xs ≤ sumW xs * sumWR2 xs

public abbrev T4dStmt : Prop :=
  (∀ p q : Int, q > 0 → 2 * (p - q) * (p - q) = q * q → p < 2 * q) ∧
  (∀ e1 e2 e3 e4 : Int, -1 ≤ e1 → e1 ≤ 1 → -1 ≤ e2 → e2 ≤ 1 →
    -1 ≤ e3 → e3 ≤ 1 → -1 ≤ e4 → e4 ≤ 1 →
    (1 - e1 * e1) + (1 - e2 * e2) + (1 - e3 * e3) + (1 - e4 * e4) ≤ 4)

public abbrev AllBridgeTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧ T1eStmt ∧ T1fStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧ T2dStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧ T3dStmt ∧ T3eStmt ∧
  T4aStmt ∧ T4bStmt ∧ T4cStmt ∧ T4dStmt

end Challenge
