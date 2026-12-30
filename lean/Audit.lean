module

public import Section33Fortress
public import PhaseMapAndLambertW
public import JammedAndFractionalCore
public import BoundaryAndSteinCore

/-!
# Complete 100% Axiom and Signature Audit for Paper II Companion Library

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Verifies exact type signatures and axiom footprints for **100% of all 114 public theorem
declarations** across all four modules:
- `ChiGnp.Section33Fortress` (38 / 38 public theorems)
- `ChiGnp.PhaseMapAndLambertW` (25 / 25 public theorems)
- `Paper2.JammedAndFractionalCore` (25 / 25 public theorems)
- `Paper2.BoundaryAndSteinCore` (26 / 26 public theorems)

Every declaration must depend strictly on `[propext, Classical.choice, Quot.sound]` with zero
`sorry`, zero `admit`, zero `native_decide`, zero `unsafe`, zero custom axioms, and zero
warnings under `lake build --wfail`.
-/

-- ============================================================================
-- Module 1A: ChiGnp.Section33Fortress (38 / 38 public theorems audited)
-- ============================================================================

#check @ChiGnp.Section33Fortress.mem_edgePairs_iff
#print axioms ChiGnp.Section33Fortress.mem_edgePairs_iff
#check @ChiGnp.Section33Fortress.edgeFinset_subset_edgePairs
#print axioms ChiGnp.Section33Fortress.edgeFinset_subset_edgePairs
#check @ChiGnp.Section33Fortress.card_edgePairs
#print axioms ChiGnp.Section33Fortress.card_edgePairs
#check @ChiGnp.Section33Fortress.card_edgeFinset_le_choose_two
#print axioms ChiGnp.Section33Fortress.card_edgeFinset_le_choose_two
#check @ChiGnp.Section33Fortress.edgeFinset_graphOfFinset
#print axioms ChiGnp.Section33Fortress.edgeFinset_graphOfFinset
#check @ChiGnp.Section33Fortress.graphOfFinset_edgeFinset
#print axioms ChiGnp.Section33Fortress.graphOfFinset_edgeFinset
#check @ChiGnp.Section33Fortress.graphOfFinset_mono
#print axioms ChiGnp.Section33Fortress.graphOfFinset_mono
#check @ChiGnp.Section33Fortress.sum_simpleGraph_eq_sum_powerset
#print axioms ChiGnp.Section33Fortress.sum_simpleGraph_eq_sum_powerset
#check @ChiGnp.Section33Fortress.gnpWeight_nonneg
#print axioms ChiGnp.Section33Fortress.gnpWeight_nonneg
#check @ChiGnp.Section33Fortress.gnpProb_eq_exp_ind
#print axioms ChiGnp.Section33Fortress.gnpProb_eq_exp_ind
#check @ChiGnp.Section33Fortress.bernoulliWeight_nonneg
#print axioms ChiGnp.Section33Fortress.bernoulliWeight_nonneg
#check @ChiGnp.Section33Fortress.powersetExp_mono
#print axioms ChiGnp.Section33Fortress.powersetExp_mono
#check @ChiGnp.Section33Fortress.powersetExp_insert
#print axioms ChiGnp.Section33Fortress.powersetExp_insert
#check @ChiGnp.Section33Fortress.powersetExp_const_one
#print axioms ChiGnp.Section33Fortress.powersetExp_const_one
#check @ChiGnp.Section33Fortress.powerset_fkg_increasing
#print axioms ChiGnp.Section33Fortress.powerset_fkg_increasing
#check @ChiGnp.Section33Fortress.gnpExp_eq_powersetExp
#print axioms ChiGnp.Section33Fortress.gnpExp_eq_powersetExp
#check @ChiGnp.Section33Fortress.gnpProb_univ
#print axioms ChiGnp.Section33Fortress.gnpProb_univ
#check @ChiGnp.Section33Fortress.sum_avoidsPairs_eq_powerset
#print axioms ChiGnp.Section33Fortress.sum_avoidsPairs_eq_powerset
#check @ChiGnp.Section33Fortress.gnpProb_avoidsPairs_eq
#print axioms ChiGnp.Section33Fortress.gnpProb_avoidsPairs_eq
#check @ChiGnp.Section33Fortress.condAbsentExp_eq_powersetExp
#print axioms ChiGnp.Section33Fortress.condAbsentExp_eq_powersetExp
#check @ChiGnp.Section33Fortress.binomial_insertion_identity
#print axioms ChiGnp.Section33Fortress.binomial_insertion_identity
#check @ChiGnp.Section33Fortress.elementary_saddle_ratio_bounds
#print axioms ChiGnp.Section33Fortress.elementary_saddle_ratio_bounds
#check @ChiGnp.Section33Fortress.harris_weighted_exception_le
#print axioms ChiGnp.Section33Fortress.harris_weighted_exception_le
#check @ChiGnp.Section33Fortress.conditional_harris_factoring
#print axioms ChiGnp.Section33Fortress.conditional_harris_factoring
#check @ChiGnp.Section33Fortress.harris_denominator_recovery
#print axioms ChiGnp.Section33Fortress.harris_denominator_recovery
#check @ChiGnp.Section33Fortress.decreasing_interval_conditioning
#print axioms ChiGnp.Section33Fortress.decreasing_interval_conditioning
#check @ChiGnp.Section33Fortress.antitone_interval_conditioning_le
#print axioms ChiGnp.Section33Fortress.antitone_interval_conditioning_le
#check @ChiGnp.Section33Fortress.two_denom_differentiation_bridge
#print axioms ChiGnp.Section33Fortress.two_denom_differentiation_bridge
#check @ChiGnp.Section33Fortress.normalized_moment_to_chromatic_upper
#print axioms ChiGnp.Section33Fortress.normalized_moment_to_chromatic_upper
#check @ChiGnp.Section33Fortress.finite_planting_cardinality_inclusion
#print axioms ChiGnp.Section33Fortress.finite_planting_cardinality_inclusion
#check @ChiGnp.Section33Fortress.finite_planting_cardinality_inclusion_matchings
#print axioms ChiGnp.Section33Fortress.finite_planting_cardinality_inclusion_matchings
#check @ChiGnp.Section33Fortress.card_graphsWithEdges
#print axioms ChiGnp.Section33Fortress.card_graphsWithEdges
#check @ChiGnp.Section33Fortress.gnpProb_slice_eq
#print axioms ChiGnp.Section33Fortress.gnpProb_slice_eq
#check @ChiGnp.Section33Fortress.gnpProb_slice_pos
#print axioms ChiGnp.Section33Fortress.gnpProb_slice_pos
#check @ChiGnp.Section33Fortress.gnp_to_gnm_slice_transfer
#print axioms ChiGnp.Section33Fortress.gnp_to_gnm_slice_transfer
#check @ChiGnp.Section33Fortress.gnp_to_gnm_slice_transfer_div
#print axioms ChiGnp.Section33Fortress.gnp_to_gnm_slice_transfer_div
#check @ChiGnp.Section33Fortress.gnpProb_disjoint_winners_conditioning
#print axioms ChiGnp.Section33Fortress.gnpProb_disjoint_winners_conditioning
#check @ChiGnp.Section33Fortress.winner_conditioned_slice_chromatic_bridge
#print axioms ChiGnp.Section33Fortress.winner_conditioned_slice_chromatic_bridge

-- ============================================================================
-- Module 1B: ChiGnp.PhaseMapAndLambertW (25 / 25 public theorems audited)
-- ============================================================================

#check @ChiGnp.PhaseMapAndLambertW.phaseH_pos_strictAnti_bijection
#print axioms ChiGnp.PhaseMapAndLambertW.phaseH_pos_strictAnti_bijection
#check @ChiGnp.PhaseMapAndLambertW.phaseA_critical_dichotomy
#print axioms ChiGnp.PhaseMapAndLambertW.phaseA_critical_dichotomy
#check @ChiGnp.PhaseMapAndLambertW.phaseA_landmarks_half_and_third
#print axioms ChiGnp.PhaseMapAndLambertW.phaseA_landmarks_half_and_third
#check @ChiGnp.PhaseMapAndLambertW.saturated_width_exponent_drop
#print axioms ChiGnp.PhaseMapAndLambertW.saturated_width_exponent_drop
#check @ChiGnp.PhaseMapAndLambertW.phaseI_pos_and_phaseJ_strictMono
#print axioms ChiGnp.PhaseMapAndLambertW.phaseI_pos_and_phaseJ_strictMono
#check @ChiGnp.PhaseMapAndLambertW.phaseK_div_strictMono_and_gt_two_J
#print axioms ChiGnp.PhaseMapAndLambertW.phaseK_div_strictMono_and_gt_two_J
#check @ChiGnp.PhaseMapAndLambertW.phaseI_composition_identity
#print axioms ChiGnp.PhaseMapAndLambertW.phaseI_composition_identity
#check @ChiGnp.PhaseMapAndLambertW.jensen_packing_half_bound
#print axioms ChiGnp.PhaseMapAndLambertW.jensen_packing_half_bound
#check @ChiGnp.PhaseMapAndLambertW.allH_nearPairRatio_lt_one
#print axioms ChiGnp.PhaseMapAndLambertW.allH_nearPairRatio_lt_one
#check @ChiGnp.PhaseMapAndLambertW.existsUnique_jammedRoot
#print axioms ChiGnp.PhaseMapAndLambertW.existsUnique_jammedRoot
#check @ChiGnp.PhaseMapAndLambertW.xMinus_boundary_identities
#print axioms ChiGnp.PhaseMapAndLambertW.xMinus_boundary_identities
#check @ChiGnp.PhaseMapAndLambertW.xMinus_lt_three_tenths
#print axioms ChiGnp.PhaseMapAndLambertW.xMinus_lt_three_tenths
#check @ChiGnp.PhaseMapAndLambertW.jammed_phase_analytic_inequalities
#print axioms ChiGnp.PhaseMapAndLambertW.jammed_phase_analytic_inequalities
#check @ChiGnp.PhaseMapAndLambertW.jammed_score_slope_pos
#print axioms ChiGnp.PhaseMapAndLambertW.jammed_score_slope_pos
#check @ChiGnp.PhaseMapAndLambertW.mul_exp_strictMono_bijection_nonneg
#print axioms ChiGnp.PhaseMapAndLambertW.mul_exp_strictMono_bijection_nonneg
#check @ChiGnp.PhaseMapAndLambertW.existsUnique_lambertFixedPoint
#print axioms ChiGnp.PhaseMapAndLambertW.existsUnique_lambertFixedPoint
#check @ChiGnp.PhaseMapAndLambertW.lambertWRoot_mono_and_threshold
#print axioms ChiGnp.PhaseMapAndLambertW.lambertWRoot_mono_and_threshold
#check @ChiGnp.PhaseMapAndLambertW.twoCycle_iff_gt_exp
#print axioms ChiGnp.PhaseMapAndLambertW.twoCycle_iff_gt_exp
#check @ChiGnp.PhaseMapAndLambertW.coupled_fixed_point_existsUnique
#print axioms ChiGnp.PhaseMapAndLambertW.coupled_fixed_point_existsUnique
#check @ChiGnp.PhaseMapAndLambertW.integral_invCoupled_eq_treeVar
#print axioms ChiGnp.PhaseMapAndLambertW.integral_invCoupled_eq_treeVar
#check @ChiGnp.PhaseMapAndLambertW.treeVar_endpoints_and_sandwich
#print axioms ChiGnp.PhaseMapAndLambertW.treeVar_endpoints_and_sandwich
#check @ChiGnp.PhaseMapAndLambertW.treeVar_sign_threshold
#print axioms ChiGnp.PhaseMapAndLambertW.treeVar_sign_threshold
#check @ChiGnp.PhaseMapAndLambertW.lambertWRoot_and_treeVar_hasDerivAt
#print axioms ChiGnp.PhaseMapAndLambertW.lambertWRoot_and_treeVar_hasDerivAt
#check @ChiGnp.PhaseMapAndLambertW.treeVar_strictAnti_strictConvex_and_bounds
#print axioms ChiGnp.PhaseMapAndLambertW.treeVar_strictAnti_strictConvex_and_bounds
#check @ChiGnp.PhaseMapAndLambertW.integral_lambertWRoot_eq
#print axioms ChiGnp.PhaseMapAndLambertW.integral_lambertWRoot_eq

-- ============================================================================
-- Module 2: Paper2.JammedAndFractionalCore (25 / 25 public theorems audited)
-- ============================================================================

#check @Paper2.JammedAndFractionalCore.proper_coloring_gives_fracColoring
#print axioms Paper2.JammedAndFractionalCore.proper_coloring_gives_fracColoring
#check @Paper2.JammedAndFractionalCore.weak_lp_duality_fracColoring
#print axioms Paper2.JammedAndFractionalCore.weak_lp_duality_fracColoring
#check @Paper2.JammedAndFractionalCore.dualPrice_le_fracChromaticNumber
#print axioms Paper2.JammedAndFractionalCore.dualPrice_le_fracChromaticNumber
#check @Paper2.JammedAndFractionalCore.fracChromaticNumber_le_chromaticNumber
#print axioms Paper2.JammedAndFractionalCore.fracChromaticNumber_le_chromaticNumber
#check @Paper2.JammedAndFractionalCore.ceil_dualPrice_le_chromaticNumber
#print axioms Paper2.JammedAndFractionalCore.ceil_dualPrice_le_chromaticNumber
#check @Paper2.JammedAndFractionalCore.uniform_dualPrice_alpha_bound
#print axioms Paper2.JammedAndFractionalCore.uniform_dualPrice_alpha_bound
#check @Paper2.JammedAndFractionalCore.fracColoring_trim_tight
#print axioms Paper2.JammedAndFractionalCore.fracColoring_trim_tight
#check @Paper2.JammedAndFractionalCore.fracChromatic_saturated_lp_lower_bound
#print axioms Paper2.JammedAndFractionalCore.fracChromatic_saturated_lp_lower_bound
#check @Paper2.JammedAndFractionalCore.berge_acyclic_fracPack_eq_pack
#print axioms Paper2.JammedAndFractionalCore.berge_acyclic_fracPack_eq_pack
#check @Paper2.JammedAndFractionalCore.saturated_chromatic_lower_bound
#print axioms Paper2.JammedAndFractionalCore.saturated_chromatic_lower_bound
#check @Paper2.JammedAndFractionalCore.saturated_packing_cover_exact
#print axioms Paper2.JammedAndFractionalCore.saturated_packing_cover_exact
#check @Paper2.JammedAndFractionalCore.saturated_exact_roundup_from_fracPack
#print axioms Paper2.JammedAndFractionalCore.saturated_exact_roundup_from_fracPack
#check @Paper2.JammedAndFractionalCore.saturated_exact_roundup_from_dualPrice
#print axioms Paper2.JammedAndFractionalCore.saturated_exact_roundup_from_dualPrice
#check @Paper2.JammedAndFractionalCore.jammed_chromatic_lower_bound
#print axioms Paper2.JammedAndFractionalCore.jammed_chromatic_lower_bound
#check @Paper2.JammedAndFractionalCore.jammed_packing_cover_exact
#print axioms Paper2.JammedAndFractionalCore.jammed_packing_cover_exact
#check @Paper2.JammedAndFractionalCore.weightedTopTwo_sandwiched_by_packNum_and_Na
#print axioms Paper2.JammedAndFractionalCore.weightedTopTwo_sandwiched_by_packNum_and_Na
#check @Paper2.JammedAndFractionalCore.jammed_lp_weak_duality
#print axioms Paper2.JammedAndFractionalCore.jammed_lp_weak_duality
#check @Paper2.JammedAndFractionalCore.jammed_lp_exact_value_and_no_cheap_b_set
#print axioms Paper2.JammedAndFractionalCore.jammed_lp_exact_value_and_no_cheap_b_set
#check @Paper2.JammedAndFractionalCore.top_layer_deletion_chromatic_and_pack_bounds
#print axioms Paper2.JammedAndFractionalCore.top_layer_deletion_chromatic_and_pack_bounds
#check @Paper2.JammedAndFractionalCore.edge_inclusion_packNum_lip_bound
#print axioms Paper2.JammedAndFractionalCore.edge_inclusion_packNum_lip_bound
#check @Paper2.JammedAndFractionalCore.top_layer_deficit_obstruction_ineq
#print axioms Paper2.JammedAndFractionalCore.top_layer_deficit_obstruction_ineq
#check @Paper2.JammedAndFractionalCore.internalPairs_card_and_gnpProb_disjoint_family
#print axioms Paper2.JammedAndFractionalCore.internalPairs_card_and_gnpProb_disjoint_family
#check @Paper2.JammedAndFractionalCore.gnp_cond_slice_eq_gnm
#print axioms Paper2.JammedAndFractionalCore.gnp_cond_slice_eq_gnm
#check @Paper2.JammedAndFractionalCore.gnm_cond_disjoint_packing_exact
#print axioms Paper2.JammedAndFractionalCore.gnm_cond_disjoint_packing_exact
#check @Paper2.JammedAndFractionalCore.gnm_top_layer_total_probability_and_slice_transfer
#print axioms Paper2.JammedAndFractionalCore.gnm_top_layer_total_probability_and_slice_transfer

-- ============================================================================
-- Module 3: Paper2.BoundaryAndSteinCore (26 / 26 public theorems audited)
-- ============================================================================

#check @Paper2.BoundaryAndSteinCore.finProb_cauchy_schwarz
#print axioms Paper2.BoundaryAndSteinCore.finProb_cauchy_schwarz
#check @Paper2.BoundaryAndSteinCore.finProb_L1_le_L2
#print axioms Paper2.BoundaryAndSteinCore.finProb_L1_le_L2
#check @Paper2.BoundaryAndSteinCore.finProb_L2_triangle
#print axioms Paper2.BoundaryAndSteinCore.finProb_L2_triangle
#check @Paper2.BoundaryAndSteinCore.law_of_total_expectation
#print axioms Paper2.BoundaryAndSteinCore.law_of_total_expectation
#check @Paper2.BoundaryAndSteinCore.law_of_total_variance
#print axioms Paper2.BoundaryAndSteinCore.law_of_total_variance
#check @Paper2.BoundaryAndSteinCore.L2_lipschitz_expectation_bound
#print axioms Paper2.BoundaryAndSteinCore.L2_lipschitz_expectation_bound
#check @Paper2.BoundaryAndSteinCore.variance_sqrt_sandwich
#print axioms Paper2.BoundaryAndSteinCore.variance_sqrt_sandwich
#check @Paper2.BoundaryAndSteinCore.raw_variance_transfer_bound
#print axioms Paper2.BoundaryAndSteinCore.raw_variance_transfer_bound
#check @Paper2.BoundaryAndSteinCore.elemSymm_mean_le_pow_mean
#print axioms Paper2.BoundaryAndSteinCore.elemSymm_mean_le_pow_mean
#check @Paper2.BoundaryAndSteinCore.cm_degFactor_eq_elemSymm
#print axioms Paper2.BoundaryAndSteinCore.cm_degFactor_eq_elemSymm
#check @Paper2.BoundaryAndSteinCore.cm_T_hat_maclaurin_le
#print axioms Paper2.BoundaryAndSteinCore.cm_T_hat_maclaurin_le
#check @Paper2.BoundaryAndSteinCore.cm_near_diagonal_regular_ratio
#print axioms Paper2.BoundaryAndSteinCore.cm_near_diagonal_regular_ratio
#check @Paper2.BoundaryAndSteinCore.cm_inv_degree_fourth_order_expansion
#print axioms Paper2.BoundaryAndSteinCore.cm_inv_degree_fourth_order_expansion
#check @Paper2.BoundaryAndSteinCore.cm_cubic_cancellation_at_Nd
#print axioms Paper2.BoundaryAndSteinCore.cm_cubic_cancellation_at_Nd
#check @Paper2.BoundaryAndSteinCore.typical_degree_linear_quad_cancellation
#print axioms Paper2.BoundaryAndSteinCore.typical_degree_linear_quad_cancellation
#check @Paper2.BoundaryAndSteinCore.falling_factorial_log_ratio_sandwich
#print axioms Paper2.BoundaryAndSteinCore.falling_factorial_log_ratio_sandwich
#check @Paper2.BoundaryAndSteinCore.loop_switch_empirical_variance_shift
#print axioms Paper2.BoundaryAndSteinCore.loop_switch_empirical_variance_shift
#check @Paper2.BoundaryAndSteinCore.two_count_covariance_local_decomp
#print axioms Paper2.BoundaryAndSteinCore.two_count_covariance_local_decomp
#check @Paper2.BoundaryAndSteinCore.bernoulli_product_stein_discrepancy
#print axioms Paper2.BoundaryAndSteinCore.bernoulli_product_stein_discrepancy
#check @Paper2.BoundaryAndSteinCore.bivariate_stein_local_neighborhood_identity
#print axioms Paper2.BoundaryAndSteinCore.bivariate_stein_local_neighborhood_identity
#check @Paper2.BoundaryAndSteinCore.bivariate_stein_second_diff_bound
#print axioms Paper2.BoundaryAndSteinCore.bivariate_stein_second_diff_bound
#check @Paper2.BoundaryAndSteinCore.gbplus_linearized_max_root_identity
#print axioms Paper2.BoundaryAndSteinCore.gbplus_linearized_max_root_identity
#check @Paper2.BoundaryAndSteinCore.chromatic_top_packing_ceiling_lower
#print axioms Paper2.BoundaryAndSteinCore.chromatic_top_packing_ceiling_lower
#check @Paper2.BoundaryAndSteinCore.gbplus_saturation_ceiling_pin
#print axioms Paper2.BoundaryAndSteinCore.gbplus_saturation_ceiling_pin
#check @Paper2.BoundaryAndSteinCore.unfolding_score_variance_covariance
#print axioms Paper2.BoundaryAndSteinCore.unfolding_score_variance_covariance
#check @Paper2.BoundaryAndSteinCore.unfolding_hinge_and_fixed_density_consistency
#print axioms Paper2.BoundaryAndSteinCore.unfolding_hinge_and_fixed_density_consistency
