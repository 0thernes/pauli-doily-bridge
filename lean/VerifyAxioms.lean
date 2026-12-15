module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import PalomarSolution

/-!
# Axiom Audit (`VerifyAxioms.lean`)

Audits `#print axioms` on all 43 Palomar Comparator targets, 2 bridge/symmetry soundness theorems,
9 non-vacuity witnesses, and 14 adversarial/sharpness refutations (68 audited declarations total).
Strictly within `[propext, Quot.sound]` — ZERO `Classical.choice`, zero `sorryAx`,
zero `_native`, zero custom axioms.
-/

#print axioms PauliDoilyBridge.Palomar.prove_t1a
#print axioms PauliDoilyBridge.Palomar.prove_t1b
#print axioms PauliDoilyBridge.Palomar.prove_t1c
#print axioms PauliDoilyBridge.Palomar.prove_t1d
#print axioms PauliDoilyBridge.Palomar.prove_t1e
#print axioms PauliDoilyBridge.Palomar.prove_t1f
#print axioms PauliDoilyBridge.Palomar.prove_t2a
#print axioms PauliDoilyBridge.Palomar.prove_t2b
#print axioms PauliDoilyBridge.Palomar.prove_t2c
#print axioms PauliDoilyBridge.Palomar.prove_t2d
#print axioms PauliDoilyBridge.Palomar.prove_t3a
#print axioms PauliDoilyBridge.Palomar.prove_t3b
#print axioms PauliDoilyBridge.Palomar.prove_t3c
#print axioms PauliDoilyBridge.Palomar.prove_t3d
#print axioms PauliDoilyBridge.Palomar.prove_t3e
#print axioms PauliDoilyBridge.Palomar.prove_t4a
#print axioms PauliDoilyBridge.Palomar.prove_t4b
#print axioms PauliDoilyBridge.Palomar.prove_t4c
#print axioms PauliDoilyBridge.Palomar.prove_t4d
#print axioms PauliDoilyBridge.Palomar.prove_t5a
#print axioms PauliDoilyBridge.Palomar.prove_t5b
#print axioms PauliDoilyBridge.Palomar.prove_t5c
#print axioms PauliDoilyBridge.Palomar.prove_t5d
#print axioms PauliDoilyBridge.Palomar.prove_t6a
#print axioms PauliDoilyBridge.Palomar.prove_t6b
#print axioms PauliDoilyBridge.Palomar.prove_t6c
#print axioms PauliDoilyBridge.Palomar.prove_t6d
#print axioms PauliDoilyBridge.Palomar.prove_t7a
#print axioms PauliDoilyBridge.Palomar.prove_t7b
#print axioms PauliDoilyBridge.Palomar.prove_t7c
#print axioms PauliDoilyBridge.Palomar.prove_t8a
#print axioms PauliDoilyBridge.Palomar.prove_t8b
#print axioms PauliDoilyBridge.Palomar.prove_t8c
#print axioms PauliDoilyBridge.Palomar.prove_t8d
#print axioms PauliDoilyBridge.Palomar.prove_t9a
#print axioms PauliDoilyBridge.Palomar.prove_t9b
#print axioms PauliDoilyBridge.Palomar.prove_t9c
#print axioms PauliDoilyBridge.Palomar.prove_t9d
#print axioms PauliDoilyBridge.Palomar.prove_t10a
#print axioms PauliDoilyBridge.Palomar.prove_t10b
#print axioms PauliDoilyBridge.Palomar.prove_t10c
#print axioms PauliDoilyBridge.Palomar.prove_t10d
#print axioms PauliDoilyBridge.Palomar.prove_all_bridge_theorems

#print axioms PauliDoilyBridge.SanigaGeometries.encode4_bridge_sound
#print axioms PauliDoilyBridge.UniversalDoilies.sym4_preserves_comm_and_sign
#print axioms PauliDoilyBridge.NonVacuity.nv1_pauli_triple_witness
#print axioms PauliDoilyBridge.NonVacuity.nv2_doily_optimal_witness
#print axioms PauliDoilyBridge.NonVacuity.nv3_metod_two_splits_witness
#print axioms PauliDoilyBridge.NonVacuity.nv4_bridge_contracts_witness
#print axioms PauliDoilyBridge.NonVacuity.nv5_saniga_three_plates_witness
#print axioms PauliDoilyBridge.NonVacuity.nv6_universal_doilies_and_real_solids_witness
#print axioms PauliDoilyBridge.NonVacuity.nv7_saniga_ovoid_ag23_and_t3_witness
#print axioms PauliDoilyBridge.NonVacuity.nv8_nonad_decad_and_witness
#print axioms PauliDoilyBridge.NonVacuity.nv9_quasi_quadric_exact_witness

#print axioms PauliDoilyBridge.AdversarialTests.adv1_doily_not_ge_4
#print axioms PauliDoilyBridge.AdversarialTests.adv2_pm_square_not_ge_2
#print axioms PauliDoilyBridge.AdversarialTests.adv3_wrong_sign_mutation_rejected
#print axioms PauliDoilyBridge.AdversarialTests.adv4_rank0_cut_not_doily
#print axioms PauliDoilyBridge.AdversarialTests.adv5_rank2_cut_not_doily
#print axioms PauliDoilyBridge.AdversarialTests.adv6_dimacs_rejects_wrong_parity
#print axioms PauliDoilyBridge.AdversarialTests.adv7_cauchy_schwarz_tight_single_gap
#print axioms PauliDoilyBridge.AdversarialTests.adv8_saniga_noncommuting_offset_and_no_cone_cut
#print axioms PauliDoilyBridge.AdversarialTests.adv9_linear_parity_lock_even_impossible_and_4q_gap_10_12
#print axioms PauliDoilyBridge.AdversarialTests.adv10_all_n_no_degenerate_cone_and_spread_sharp
#print axioms PauliDoilyBridge.AdversarialTests.adv11_zero_double_grid_ovoids_and_asymmetric_grid_obstruction
#print axioms PauliDoilyBridge.AdversarialTests.adv12_t3_not_ag23_and_33pt_zero_lines
#print axioms PauliDoilyBridge.AdversarialTests.adv13_nonad_em_not_le_26_and_css_not_le_1364
#print axioms PauliDoilyBridge.AdversarialTests.adv14_quasi_quadric_sharp_refutations
