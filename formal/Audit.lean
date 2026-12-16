import PSCCUniformProof
import PSCCUniformModels
import PSCCUniformPieces
import PSCCUniformGlobal
import PSCCUniformShortModel
import PSCCUniformGraph
import PSCCUniformRepeat
import PSCCUniformSetup
import PSCCUniformGrid
import PSCCUniformTree
import PSCCUniformPlacementCost
import PSCCUniformAssembly
import PSCCFixedProof
import PSCCUniformSparse
import PSCCFixedRootPlacement
import PSCCActualOutputMiss
import PSCCSetupLaws
import PSCCOuterTrial
import PSCCUniformLocalization
import PSCCUniformRadius
import PSCCActualMiss
import PSCCRootInsert
import PSCCCandidateVolume
import PSCCLocalInputs
import PSCCPlacementMixture
import PSCCActualCost
import PSCCRunMeas
import PSCCPlacementCost
import PSCCRootSeedLaw
import PSCCPlacementBudget
import PSCCActualRun
import PSCCWindowSequence
import PSCCActualAlignment
import PSCCTreeRootLaw
import PSCCActualCount
import PSCCActualPlacement
import PSCCAlignmentBudget
import PSCCBlockIndependence
import PSCCJointRoot
import PSCCTreeSpecialized
import PSCCAxesFactor
import PSCCAxesLaw
import PSCCGridBlocks
import PSCCGridParameters
import PSCCFirstCost
import PSCCSecondMean
import PSCCLocalTrial
import PSCCTreeAsymptotic
import PSCCRootMissIntegral
import PSCCFixedAssembly
import PSCCRootCount
import PSCCSecondList
import PSCCTreeBudget
import PSCCPieceParameters
import PSCCSection4Budget
import PSCCSection4Cleanup
import PSCCTreeBuild
import PSCCPivotLift
import PSCCPairRepair
import PSCCBernoulli
import PSCCPivotGrowthOriginal
import PSCCModelLift
import PSCCAxesConcrete
import PSCCPivotGrowth
import PSCCGrid
import PSCCSparseSection4
import PSCCActiveGrouping
import PSCCPieceGrowth
import PSCCSection5
import PSCCGraphAsymptotic
import PSCCGraphCost
import PSCCFirstList
import PSCCRootSeed
import PSCCShortLocalization
import PSCCBSGWalks
import PSCCIntegerLocalization
import PSCCBohrEntropy
import PSCCGraphRound
import PSCCManyHits
import PSCCUnwrap
import PSCCCyclicLocalization
import PSCCFiniteHitting
import PSCCSpectrumSpan
import PSCCExceptionAnchors
import PSCCExceptionGraph
import PSCCBohrSurvivors
import PSCCBohrRadii
import PSCCLocalization
import PSCCDiscreteFourier
import PSCCBohrPhase
import PSCCBohrPigeon
import PSCCBohrAverage
import PSCCBohrMultiplier
import PSCCGraphTest
import PSCCCharacterMoment
import PSCCBohr
import PSCCShortHaar
import PSCCSpectralPeel
import PSCCDissociation
import PSCCRiesz
import PSCCEnergy
import PSCCPivots
import PSCCBias
import PSCCRepair
import PSCCWindows
import PSCCAxes
import PSCCTent
import PSCCResonance
import PSCCFourierCoefficient
import PSCCAlignment
import PSCCPlacement
import PSCCFourierTail
import PSCCAffine
import PSCCCoordinate
import PSCCPatterns
import PSCCShort
import PSCCSpectral
import PSCCMerge
#print axioms PSCC.uniform_implies_fixed
#print axioms PSCC.ordered_count
#print axioms PSCC.transport
#print axioms PSCC.frequent
#print axioms PSCC.failure_mass
#print axioms PSCC.child
#print axioms PSCC.next_bound
#print axioms PSCC.choose_partners
#print axioms PSCC.recover
#print axioms PSCC.two_links
#print axioms PSCC.endpoint_loss
#print axioms PSCC.bucket_le
#print axioms PSCC.threshold_eighth
#print axioms PSCC.pullback
#print axioms PSCC.tested_localization
#print axioms PSCC.small_threshold_budget
#print axioms PSCC.floor_pair
#print axioms PSCC.four_images
#print axioms PSCC.model_transfer
#print axioms PSCC.prune_mass
#print axioms PSCC.select_fibre
#print axioms PSCC.bad_difference_bound
#print axioms PSCC.fibre_total
#print axioms PSCC.bad_tuple_count
#print axioms PSCC.posterior_count
#print axioms PSCC.select_pattern
#print axioms PSCC.prune_centres
#print axioms PSCC.thick_representations
#print axioms PSCC.failed_incidence_le_cost
#print axioms PSCC.pruned_failure_bound
#print axioms PSCC.select_pruned_pattern
#print axioms PSCC.sum_reps_le
#print axioms PSCC.missing_add_reps
#print axioms PSCC.missing_pow_le
#print axioms PSCC.paper_pattern_lemma
#print axioms PSCC.model_no_false_sums
#print axioms PSCC.model_injOn_of_separation
#print axioms PSCC.model_pullback_card
#print axioms PSCC.model_mem_range
#print axioms PSCC.exists_avoiding_finset_family
#print axioms PSCC.spectral_independent_bound
#print axioms PSCC.merge_sum_eq_energy
#print axioms PSCC.merger_cauchy
#print axioms PSCC.treeCentre_root
#print axioms PSCC.treeCentre_step
#print axioms PSCC.treeCentre_mem
#print axioms PSCC.treeCentre_mem_pruned
#print axioms PSCC.levelCentres_card
#print axioms PSCC.treeCentre_mem_levelCentres
#print axioms PSCC.merger_forbidden_pair_count
#print axioms PSCC.merger_nonforbidden_pair
#print axioms PSCC.select_merger_offset
#print axioms PSCC.finite_forbidden_offsets
#print axioms PSCC.merge_independent_step
#print axioms PSCC.binary_weighted_sum
#print axioms PSCC.binary_budget
#print axioms PSCC.fExp_add
#print axioms PSCC.fExp_sub
#print axioms PSCC.fExp_scale
#print axioms PSCC.fExp_const
#print axioms PSCC.fExp_sum
#print axioms PSCC.placement_count_variance
#print axioms PSCC.placement_one_sided
#print axioms PSCC.conditional_failure_bound
#print axioms PSCC.fresh_coordinate_bound
#print axioms PSCC.placement_count_after_axes
#print axioms PSCC.placement_root_miss
#print axioms PSCC.placement_expected_list_bound
#print axioms PSCC.geometric_prefix_bound
#print axioms PSCC.shared_second_list_budget
#print axioms PSCC.root_pattern_conditioned_failure
#print axioms PSCC.fourier_tail_union
#print axioms PSCC.finite_resonant_lower
#print axioms PSCC.resonant_has_large_coefficient
#print axioms PSCC.inverse_square_Ico_tail
#print axioms PSCC.signed_fourier_tail_bound
#print axioms PSCC.alignment_product_le_indicator
#print axioms PSCC.alignment_measure_ge_integral
#print axioms PSCC.affine_pair_surjective_of_zsmul
#print axioms PSCC.affinePairHom_continuous
#print axioms PSCC.torus_affine_pair_surjective
#print axioms PSCC.unitTorusPairVolume_univ
#print axioms PSCC.torus_affine_pair_measurePreserving
#print axioms PSCC.torus_affine_pair_prob
#print axioms PSCC.torus_position_marginal
#print axioms PSCC.torus_position_joint
#print axioms PSCC.unitTorusArc_measurable
#print axioms PSCC.unitTorusArc_volume
#print axioms PSCC.torus_arc_joint_prob
#print axioms PSCC.torus_arc_marginal_prob
#print axioms PSCC.acceptedInArc_measurable
#print axioms PSCC.arcIndicator_integrable
#print axioms PSCC.arcIndicator_mul_integrable
#print axioms PSCC.arcIndicator_integral
#print axioms PSCC.arcIndicator_mul_integral
#print axioms PSCC.torus_coordinate_moments
#print axioms PSCC.torus_coordinate_failure
#print axioms PSCC.torus_coordinate_conditioned_failure
#print axioms PSCC.nextWindow_mem
#print axioms PSCC.shifted_g_membership
#print axioms PSCC.shared_window_cover
#print axioms PSCC.placement_base_window
#print axioms PSCC.nextWindow_measure_le
#print axioms PSCC.window_measure_growth
#print axioms PSCC.unitTorus_small_rep
#print axioms PSCC.torus_placement_base_window
#print axioms PSCC.unitTorusImageIcc_eq
#print axioms PSCC.unitTorusImageIcc_measurable
#print axioms PSCC.unitTorusImageIcc_volume
#print axioms PSCC.torusBaseBox_volume
#print axioms PSCC.torusBaseBox_volume_bound
#print axioms PSCC.axes_first_failure_bound
#print axioms PSCC.axes_first_failure_bound_uniform
#print axioms PSCC.axes_product_failure_bound
#print axioms PSCC.axes_normalized_restrict_bound
#print axioms PSCC.axes_normalized_restrict_univ
#print axioms PSCC.realTent_continuous
#print axioms PSCC.realTent_outer
#print axioms PSCC.realTent_inner
#print axioms PSCC.realTent_integral
#print axioms PSCC.torusTent_continuous
#print axioms PSCC.torusTent_bounds
#print axioms PSCC.torusTent_support
#print axioms PSCC.torusTent_coe
#print axioms PSCC.torusTent_integral
#print axioms PSCC.torus_character_integral
#print axioms PSCC.torus_character_mul_index
#print axioms PSCC.torus_character_translate_term
#print axioms PSCC.torus_character_sum
#print axioms PSCC.torus_finite_product_resonance
#print axioms PSCC.torus_product_integral_tendsto
#print axioms PSCC.torus_partial_alignment_integral_bound
#print axioms PSCC.torus_alignment_integral_bound
#print axioms PSCC.inverse_square_coefficient_summable
#print axioms PSCC.torus_coeff_partial_mass
#print axioms PSCC.finite_inverse_square_coefficient_tail
#print axioms PSCC.realTent_cos_integral
#print axioms PSCC.realTent_sin_integral
#print axioms PSCC.realTent_cos_integral_abs_le
#print axioms PSCC.realTent_exp_integral
#print axioms PSCC.torusTent_fourierCoeff
#print axioms PSCC.torusTent_fourierCoeff_zero
#print axioms PSCC.torusTent_fourierCoeff_real_nonneg
#print axioms PSCC.torusTent_fourierCoeff_norm_le
#print axioms PSCC.torus_alignment_measure
#print axioms PSCC.torus_alignment_half
#print axioms PSCC.fourier_tail_union_le

#print axioms PSCC.placement_next_mean_lower
#print axioms PSCC.torus_alignment_from_exponents
#print axioms PSCC.haar_bias_block_independence
#print axioms PSCC.haar_bias_expected_count
#print axioms PSCC.coversSum_of_subset
#print axioms PSCC.repair_uncovered
#print axioms PSCC.uncovered_expectation
#print axioms PSCC.weighted_cost_choose
#print axioms PSCC.randomized_cover_with_repair
#print axioms PSCC.independent_product_expect
#print axioms PSCC.independent_single_expect
#print axioms PSCC.repeat_cover_and_repair
#print axioms PSCC.repeat_measured_cover_and_repair
#print axioms PSCC.repeat_pushforward_cover_and_repair
#print axioms PSCC.repeat_cover_log_budget
#print axioms PSCC.unitTorus_zsmul_preserving
#print axioms PSCC.unitTorus_bad_distance_measure
#print axioms PSCC.exists_torus_separation_point
#print axioms PSCC.exists_torus_separation
#print axioms PSCC.short_model_exists
#print axioms PSCC.short_group_lift
#print axioms PSCC.spectral_removed_mass
#print axioms PSCC.spectral_step
#print axioms PSCC.spectral_peel
#print axioms PSCC.spectral_exception_step
#print axioms PSCC.spectral_decomposition_small_exceptions
#print axioms PSCC.spectral_filter_closed_under
#print axioms PSCC.spectral_difference_closed_under
#print axioms PSCC.spectral_peel_invariant
#print axioms PSCC.spectral_decomposition_symmetric
#print axioms PSCC.dissociated_signed_span
#print axioms PSCC.riesz_product_sum
#print axioms PSCC.spectral_log_mean
#print axioms PSCC.spectral_log_one_add_lower
#print axioms PSCC.spectral_dissociated_card_bound
#print axioms PSCC.residual_partner_intersection
#print axioms PSCC.energy_large_difference_bound
#print axioms PSCC.usable_anchor_intersection
#print axioms PSCC.common_partner_second_moment
#print axioms PSCC.sum_le_threshold_add_high
#print axioms PSCC.sparse_repair_dense_rows
#print axioms PSCC.weighted_pivot_packing
#print axioms PSCC.zmod_dissociated_character_moment
#print axioms PSCC.zmod_dissociated_spectrum_bound
#print axioms PSCC.phase_large_coefficient
#print axioms PSCC.zmod_large_spectrum_span
#print axioms PSCC.nested_card_ratio
#print axioms PSCC.bohr_symmetric_difference
#print axioms PSCC.mem_phaseBohr
#print axioms PSCC.phaseBohr_mono
#print axioms PSCC.phaseBohr_add
#print axioms PSCC.phaseBohr_neg
#print axioms PSCC.phaseBohr_zero
#print axioms PSCC.phaseBohr_find_slow_growth
#print axioms PSCC.signed_span_phase_norm
#print axioms PSCC.large_finite_fibre
#print axioms PSCC.phase_grid_difference_witnesses
#print axioms PSCC.same_floor_phase_close
#print axioms PSCC.bohr_phase_box_lower
#print axioms PSCC.bohr_torus_box_lower
#print axioms PSCC.phaseBohr_card_lower
#print axioms PSCC.bohrAverage_bounds
#print axioms PSCC.bohrAverage_shift
#print axioms PSCC.bohrAverage_shift_bound
#print axioms PSCC.finite_level_card_le
#print axioms PSCC.smoothed_difference_card
#print axioms PSCC.finiteCorrelation_mass
#print axioms PSCC.target_correlation_card
#print axioms PSCC.bohrAverage_reflect
#print axioms PSCC.bohrAverage_selfAdjoint
#print axioms PSCC.bohrAverage_mass
#print axioms PSCC.bohrAverage_l2_contraction
#print axioms PSCC.bohrAverage_monotone
#print axioms PSCC.discarded_smoothed_indicator
#print axioms PSCC.bohrAverage_shift_l2
#print axioms PSCC.bohr_character_eigen
#print axioms PSCC.bohr_multiplier_close
#print axioms PSCC.graph_signed_sum_bound
#print axioms PSCC.graph_reflected_corr
#print axioms PSCC.graph_dot_sq_le
#print axioms PSCC.graph_exceptional_independent_bound
#print axioms PSCC.cyclicWave_add
#print axioms PSCC.cyclicWave_conj
#print axioms PSCC.cyclicWave_norm
#print axioms PSCC.cyclicWave_orthogonal
#print axioms PSCC.cyclicSynthesis_correlation
#print axioms PSCC.cyclicCoeff_inversion
#print axioms PSCC.cyclicSynthesis_normSq
#print axioms PSCC.cyclicCoeffs_normSq
#print axioms PSCC.cyclicSynthesis_add
#print axioms PSCC.cyclic_projection_split
#print axioms PSCC.cyclicCoeffs_real_conj
#print axioms PSCC.cyclicSynthesis_real
#print axioms PSCC.cyclicBohrMultiplier_le_one
#print axioms PSCC.cyclicSynthesis_bohrAverage
#print axioms PSCC.cyclicSynthesis_sub
#print axioms PSCC.cyclicBohrAverage_spectral_error
#print axioms PSCC.unit_circle_chord_le_arc
#print axioms PSCC.cyclicWave_chord
#print axioms PSCC.cyclicPhase_span
#print axioms PSCC.cyclicBohr_span_multiplier
#print axioms PSCC.cyclicSynthesis_real_correlation
#print axioms PSCC.cyclicMasked_even
#print axioms PSCC.cyclicMasked_real_correlation
#print axioms PSCC.cyclic_spectral_residual
#print axioms PSCC.cyclicBohrAverage_twice_error
#print axioms PSCC.cyclicMasked_energy_le
#print axioms PSCC.bohrAverage_add_input
#print axioms PSCC.bohrPower_add_input
#print axioms PSCC.bohrPower_reflect
#print axioms PSCC.bohrPower_selfAdjoint
#print axioms PSCC.bohrPower_norm_le
#print axioms PSCC.bohrReject_norm_le
#print axioms PSCC.bohrReject_add_input
#print axioms PSCC.bohrReject_dot_add
#print axioms PSCC.bohr_test_independence
#print axioms PSCC.graphDot_reflect_energy
#print axioms PSCC.smooth_test_from_norm
#print axioms PSCC.finite_test_localization
#print axioms PSCC.complexBohrAverage_real
#print axioms PSCC.cyclicSynthesis_real_coe
#print axioms PSCC.real_bohrReject_spectral_norm
#print axioms PSCC.cyclic_bohr_test_independence
#print axioms PSCC.phaseBohr_find_slow_growth_log
#print axioms PSCC.phaseBohr_three_radii
#print axioms PSCC.bohr_test_survivor_localization
#print axioms PSCC.graph_high_degree_of_independent_bound
#print axioms PSCC.graphAnchors_card
#print axioms PSCC.graph_cover_from_anchor_hits
#print axioms PSCC.graph_anchor_universe_card

#print axioms PSCC.cyclic_spectral_span

#print axioms PSCC.finite_hitting_set_log
#print axioms PSCC.finite_cyclic_localization
#print axioms PSCC.short_diff_card_cast
#print axioms PSCC.short_partner_card_cast
#print axioms PSCC.centered_period_add_card
#print axioms PSCC.finite_many_hits_log

#print axioms PSCC.finite_neighbor_differences_hit
#print axioms PSCC.graph_exceptional_cover_round
#print axioms PSCC.graph_iterate_fraction_cover_all
#print axioms PSCC.bohr_all_radius_budgets
#print axioms PSCC.bohr_radius_card_power
#print axioms PSCC.finite_integer_localization
#print axioms PSCC.graph_exceptional_cover_finite
#print axioms PSCC.short_radius_budget_eventually

#print axioms PSCC.short_interval_localization
#print axioms PSCC.energy_extract_heavy
#print axioms PSCC.energy_bsg_dense_extraction

#print axioms PSCC.energy_extract_bsg_piece
#print axioms PSCC.rootWeight_sum
#print axioms PSCC.rootWeight_choose_bad
#print axioms PSCC.rootChoice_measurable
#print axioms PSCC.firstList_card
#print axioms PSCC.blockFirstList_subset
#print axioms PSCC.energy_extract_small_doubling_piece
#print axioms PSCC.energy_greedy_partition
#print axioms PSCC.residual_popular_difference_pool
#print axioms PSCC.short_exceptional_graph_cover
#print axioms PSCC.short_interval_cover_of_local
#print axioms PSCC.piece_fourfold_model_bound
#print axioms PSCC.active_group_inside_support
#print axioms PSCC.active_group_pivots
#print axioms PSCC.sparse_repair_cover_asymptotic
#print axioms PSCC.torusCell_block_remainder
#print axioms PSCC.blockGrid_card
#print axioms PSCC.piece_survivor_groups_with_growth
#print axioms PSCC.torus_candidate_axis_failure
#print axioms PSCC.torus_candidate_prefix_mean
#print axioms PSCC.bounded_growth_model_cover
#print axioms PSCC.piece_survivor_groups_with_growth_original
#print axioms PSCC.bernoulli_cover_with_repair
#print axioms PSCC.bernoulli_small_threshold
#print axioms PSCC.remove_small_active_pairs
#print axioms PSCC.pivot_models_cover
#print axioms PSCC.paper_tree_construct
#print axioms PSCC.section4_cleanup
#print axioms PSCC.section4_group_model_log_power
#print axioms PSCC.section4_absorb_model_constant
#print axioms PSCC.section4_piece_parameters
#print axioms PSCC.dyadic_loss_budget
#print axioms PSCC.dyadic_pruned_loss_budget
#print axioms PSCC.concrete_shared_window_cover
#print axioms PSCC.finite_filter_measurable
#print axioms PSCC.torus_candidate_count_failure
#print axioms PSCC.rootMiss_conditional_bound
#print axioms PSCC.section4_piece_parameters_400
#print axioms PSCC.fixed_threshold_of_local_cover
#print axioms PSCC.rootMiss_average_bound
#print axioms PSCC.tree_forbidden_budget_eventually_n
#print axioms PSCC.fixed_threshold_of_placement_trial
#print axioms PSCC.placement_law_of_measurable_list
#print axioms PSCC.sharedPartnerList_mean_bound
#print axioms PSCC.firstList_binary_budget
#print axioms PSCC.balanced_grid_eventually
#print axioms PSCC.torusBlockIndex_measurable
#print axioms PSCC.torusBlock_position
#print axioms PSCC.axisTupleEquiv_preserving
#print axioms PSCC.axisCandidates_tuple
#print axioms PSCC.aligned_vectors_independent
#print axioms PSCC.paper_tree_construct_fixed_eventually
#print axioms PSCC.haar_joint_root_miss_bound
#print axioms PSCC.haar_bias_block_payoff_le
#print axioms PSCC.alignment_eventual_budget
#print axioms PSCC.actual_leaf_in_partner_window
#print axioms PSCC.torus_candidate_vector_count_failure
#print axioms PSCC.paper_root_pattern_law
#print axioms PSCC.grid_alignment_eventually
#print axioms PSCC.paperPartner_mean_budget
#print axioms PSCC.paperPlacementList_cover
#print axioms PSCC.placement_candidate_probability_eventually
#print axioms PSCC.placement_axis_failure_sum_eventually
#print axioms PSCC.placement_root_and_axis_failure_eventually
#print axioms PSCC.rootSeedLaw_probability
#print axioms PSCC.rootSeedLaw_integral
#print axioms PSCC.paperPlacementList_subset
#print axioms PSCC.paperPlacementList_measurable
#print axioms PSCC.paper_placement_two_list_size
#print axioms PSCC.paperPlacementList_mean_size
#print axioms PSCC.placement_law_mix
#print axioms PSCC.paper_trial_setup_eventually
#print axioms PSCC.paper_candidate_box_volume
#print axioms PSCC.insert_conditioned_root
#print axioms PSCC.root_pattern_bad_card
#print axioms PSCC.paper_actual_selected_block_axis_miss
#print axioms PSCC.uniform_short_interval_localization
#print axioms PSCC.paper_average_root_trial
#print axioms PSCC.PaperTrialSetup.law_alignment
#print axioms PSCC.paper_placement_output_miss
#print axioms PSCC.paper_fixed_root_placement_law
#print axioms PSCC.sparse_repair_uniform_payment
#print axioms PSCC.sparse_repair_uniform_pair_payment
#print axioms PSCC.paper_local_placement_trial
#print axioms PSCC.pscc_fixed_threshold_proved
#print axioms PSCC.uniform_bound_of_large_threshold
#print axioms PSCC.paper_tree_construct_uniform_eventually
#print axioms PSCC.paper_trial_setup_uniform_eventually
#print axioms PSCC.paper_local_uniform_placement_trial
#print axioms PSCC.paper_uniform_repeat_cover
#print axioms PSCC.paper_uniform_models_payment
#print axioms PSCC.uniform_short_exceptional_graph_cover
#print axioms PSCC.paper_uniform_short_interval_cover
#print axioms PSCC.uniform_bound_of_models
#print axioms PSCC.section4_uniform_model_groups
#print axioms PSCC.section4_piece_parameters_400_uniform
#print axioms PSCC.section4_uniform_cleanup

/-- info: 'PSCC.pscc_fixed_threshold_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PSCC.pscc_fixed_threshold_proved

/-- info: 'PSCC.pscc_uniform_large_threshold_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PSCC.pscc_uniform_large_threshold_proved

/-- info: 'PSCC.pscc_uniform_bound_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PSCC.pscc_uniform_bound_proved

#check PSCC.pscc_fixed_threshold_proved
#check PSCC.pscc_uniform_bound_proved
