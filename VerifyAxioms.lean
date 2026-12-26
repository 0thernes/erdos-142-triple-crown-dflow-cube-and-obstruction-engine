/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Transitive Axiom Audit across ALL 6 Modules and Palomar Solutions C1..C6.
All declarations MUST depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
-/

import Solution

-- Module 1: All-k D-Flow, Exact Atlas, Orbit/Alteration Gates & Erdos #3 Bridge
#print axioms TripleCrown.DFlowAllK.dflow_periodic_implies_rk_lower
#print axioms TripleCrown.DFlowAllK.dflow_zero_padding_all_k
#print axioms TripleCrown.DFlowAllK.dflow_sandwich_factor_all_k
#print axioms TripleCrown.DFlowAllK.dflow_potential_dual_sound
#print axioms TripleCrown.DFlowAllK.dflow_exact_atlas_k3_D1_to_8_and_k4_D1_to_3
#print axioms TripleCrown.DFlowAllK.orbit_direction_gate_all_k
#print axioms TripleCrown.DFlowAllK.alteration_gate_exact_cubic_bound
#print axioms TripleCrown.DFlowAllK.geometric_grid_loss_transfer
#print axioms TripleCrown.DFlowAllK.erdos3_dflow_dyadic_summability_bridge

-- Module 2: 4c Matrix Observability, Rank-1-Even Obstruction, Budgets & Carry Separations
#print axioms TripleCrown.FourCMatrix.fourc_sub2_exact_integer_criterion
#print axioms TripleCrown.FourCMatrix.fourc_atlas_v5_exact_threshold_brackets
#print axioms TripleCrown.FourCMatrix.multidim_digit_loss_amgm_bound
#print axioms TripleCrown.FourCMatrix.binary_observability_rank_nullity_budget
#print axioms TripleCrown.FourCMatrix.finite_grid_coarea_bound
#print axioms TripleCrown.FourCMatrix.rank1_even_spectral_obstruction_all_machines
#print axioms TripleCrown.FourCMatrix.carry_rectangle_counterexample_and_guard
#print axioms TripleCrown.FourCMatrix.carry_guard_product_3ap_free
#print axioms TripleCrown.FourCMatrix.nonrectangular_correlated_cap_beats_product

-- Module 3: 4a Cap-Set Outer Assembly, Multinomial Entropy, Affine Dichotomy & F_3^{1..4}
#print axioms TripleCrown.FourACapSet.tag_fibered_capset_product_3ap_free
#print axioms TripleCrown.FourACapSet.multinomial_weight_entropy_all_N
#print axioms TripleCrown.FourACapSet.affine_label_dichotomy_general
#print axioms TripleCrown.FourACapSet.exact_r3_f3_dim1_to_4_and_capset_powering

-- Module 4: 4b Locality Obstruction, Coprime CRT Lift & Pure-Kernel Exact r_sq(1..50)
#print axioms TripleCrown.FourBSarkozy.sarkozy_locality_obstruction_all_B_k_w
#print axioms TripleCrown.FourBSarkozy.sarkozy_general_crt_product
#print axioms TripleCrown.FourBSarkozy.sarkozy_modular_witnesses_and_powering
#print axioms TripleCrown.FourBSarkozy.exact_sarkozy_extremals_1_to_50

-- Module 5: End-to-End F_5^2=11, F_7^2=22, Universal 3D Plane-Deficit & Cube Crowns
#print axioms TripleCrown.FiniteCubeAndPlaneCrowns.f5_line_4ap_free_iff_le_3
#print axioms TripleCrown.FiniteCubeAndPlaneCrowns.f7_line_5ap_free_iff_le_4
#print axioms TripleCrown.FiniteCubeAndPlaneCrowns.exact_r5_f7_sq_eq_22
#print axioms TripleCrown.FiniteCubeAndPlaneCrowns.exact_r4_f5_sq_eq_11
#print axioms TripleCrown.FiniteCubeAndPlaneCrowns.universal_fp3_plane_deficit_bound
#print axioms TripleCrown.FiniteCubeAndPlaneCrowns.universal_fp3_three_cube_ceilings
#print axioms TripleCrown.FiniteCubeAndPlaneCrowns.exact_f5_cube_42_and_f7_cube_104_and_supersat

-- Module 6: Chromatic-Density Duality, Erdos #160 Anti-Substitution & Controls
#print axioms TripleCrown.Erdos160AndControls.chromatic_density_duality_all_k
#print axioms TripleCrown.Erdos160AndControls.erdos160_exact_transfers
#print axioms TripleCrown.Erdos160AndControls.erdos160_anti_substitution_separation
#print axioms TripleCrown.Erdos160AndControls.nonvacuity_and_adversarial_controls

-- Palomar Solution Packaging
#print axioms Solution.solve_C1
#print axioms Solution.solve_C2
#print axioms Solution.solve_C3
#print axioms Solution.solve_C4
#print axioms Solution.solve_C5
#print axioms Solution.solve_C6
