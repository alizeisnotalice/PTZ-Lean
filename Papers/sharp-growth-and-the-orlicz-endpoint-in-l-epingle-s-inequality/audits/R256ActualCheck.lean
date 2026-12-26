import R256
open MeasureTheory ProbabilityTheory R256 R256.Actual Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory
-- Expanded source-gauge, actual Gaussian product, and conditional path statements.
example (α b : ℝ) (hα : 0 ≤ α) (hα1 : α < 1) (hb : 0 < b) :
    ∃ N : ℕ, 0 < N ∧
    (1/2:ℝ≥0∞) ≤ (Measure.pi (fun _ : Fin N => gaussianReal 0 1))
      {x : Fin N → ℝ |
        ENNReal.ofReal (b * Real.sqrt (N:ℝ)) ≤
        ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℕ,
          if StrictMono π then
            sInf {v | ∃ c : ℝ, 0<c ∧
              (∑ i : Fin n, ∫ t in (0:ℝ)..(
                ‖(gMeasure N 1)[gPartial N N|gFiltration N (π i.succ)] x -
                  (gMeasure N 1)[gPartial N N|gFiltration N (π i.castSucc)] x‖/c),
                2*t/(Real.log (Real.log (Real.exp (Real.exp 1)+1/t)))^α) ≤ 1 ∧
              v = ENNReal.ofReal c} else 0} := by
  exact actual_gaussian_orlicz_failure α b hα hα1 hb

example (r : ℝ) (hr : 2 < r) (hnear : Real.exp 16 + 201 ≤ 1/(r-2)) :
    let J := Nat.floor (1/(r-2))
    let N := 2^J
    (1/2:ℝ≥0∞) ≤ (Measure.pi (fun _ : Fin N=>gaussianReal 0 1))
      {x : Fin N→ℝ | ENNReal.ofReal (Real.sqrt (N:ℝ) * Real.sqrt
         (Real.log (2+1/(r-2)))/16) ≤
        ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℕ, if StrictMono π then
          ENNReal.ofReal ((∑ i : Fin n,
             ‖(gMeasure N 1)[gPartial N N|gFiltration N (π i.succ)] x -
               (gMeasure N 1)[gPartial N N|gFiltration N (π i.castSucc)] x‖ ^ r)^(1/r))
          else 0} := by
  exact actual_gaussian_lower_growth r hr hnear

#print axioms actual_gaussian_lower_growth
#print axioms gaussian_terminal_eLpNorm
#print axioms actual_gaussian_orlicz_failure
#print axioms actual_gaussian_orlicz_norm_failure
#print axioms g_partial_condExp
#print axioms g_coordinates_independent
#print axioms g_sum_law
#print axioms gauss_tree_bad
#print axioms lower_variation_from_goodCount
#print axioms length_all_partitions
#print axioms luxPartition_eq_rat
#print axioms measurable_variationLux_PsiAlpha
#print axioms actual_endpoint_controls_all_variation
#print axioms positiveCondExp_setLIntegral
#print axioms actualAp_one
#print axioms lengthPhi_all_partitions
#print axioms actual_orlicz_envelope
#print axioms actual_continuousLux_unit
#print axioms windowSq_joint_measurable
#print axioms lintegral_le_tsum_integer_tails
#print axioms low_tail_bound
#print axioms high_tail_bound
#print axioms actual_window_second_moment
#print axioms actualWindowSecondMomentBound_finite
#print axioms psi_convex
#print axioms psi_modular_triangle
#check R256.Actual.intervalLux_mono
#print axioms R256.Actual.intervalLux_mono
#check R256.Actual.psi_modular_nonstrict_of_intervalLux_lt
#print axioms R256.Actual.psi_modular_nonstrict_of_intervalLux_lt
#check R256.Actual.clamped_increment_split
#print axioms R256.Actual.clamped_increment_split
#check R256.Actual.intervalLux_subadditive
#print axioms R256.Actual.intervalLux_subadditive
#check R256.Actual.psi_all_scale
#print axioms R256.Actual.psi_all_scale
#check R256.Actual.actual_lintegral_small_set
#print axioms R256.Actual.actual_lintegral_small_set
#check R256.Actual.actual_short_intervalLux
#print axioms R256.Actual.actual_short_intervalLux
#check R256.Actual.actual_accumulated_intervalLux_continuous
#print axioms R256.Actual.actual_accumulated_intervalLux_continuous
#check R256.Actual.intervalLux_eq_rational
#print axioms R256.Actual.intervalLux_eq_rational
#check R256.Actual.measurable_intervalLux_psi
#print axioms R256.Actual.measurable_intervalLux_psi
#check R256.Actual.firstCrossing_le_iff
#print axioms R256.Actual.firstCrossing_le_iff
#check R256.Actual.firstCrossing_eq_level
#print axioms R256.Actual.firstCrossing_eq_level
#check R256.Actual.isStoppingTime_firstCrossing
#print axioms R256.Actual.isStoppingTime_firstCrossing
#check R256.Actual.actual_lux_crossing_tail
#print axioms R256.Actual.actual_lux_crossing_tail
#check R256.Actual.actual_lux_firstCrossing_isStoppingTime
#print axioms R256.Actual.actual_lux_firstCrossing_isStoppingTime
#check R256.Actual.actual_goodLambda_integrated
#print axioms R256.Actual.actual_goodLambda_integrated
#check R256.Actual.actual_goodLambda_moment
#print axioms R256.Actual.actual_goodLambda_moment
#check R256.Actual.measurable_intervalLux_random
#print axioms R256.Actual.measurable_intervalLux_random
#check R256.Actual.measurable_stopped_accumulatedLux
#print axioms R256.Actual.measurable_stopped_accumulatedLux
#check R256.Actual.actual_stoppedLux_goodLambda
#print axioms R256.Actual.actual_stoppedLux_goodLambda
#check R256.Actual.actual_stoppedLux_moment_from_conditional_windows
#print axioms R256.Actual.actual_stoppedLux_moment_from_conditional_windows
#check R256.Actual.monotone_partition_remove_repetitions
#print axioms R256.Actual.monotone_partition_remove_repetitions
#check R256.Actual.discreteIntervalLux_mono
#print axioms R256.Actual.discreteIntervalLux_mono
#check R256.Actual.discreteIntervalLux_mono_modular
#print axioms R256.Actual.discreteIntervalLux_mono_modular
#check R256.Actual.discreteIntervalLux_le_of_modular
#print axioms R256.Actual.discreteIntervalLux_le_of_modular
#check R256.Actual.discreteIntervalLux_subadditive
#print axioms R256.Actual.discreteIntervalLux_subadditive
#check R256.Actual.discreteIntervalLux_same
#print axioms R256.Actual.discreteIntervalLux_same
#check R256.Actual.psi_one_le
#print axioms R256.Actual.psi_one_le
#check R256.Actual.discreteIntervalLux_adjacent_le
#print axioms R256.Actual.discreteIntervalLux_adjacent_le
#check R256.Actual.discreteIntervalLux_sum_blocks
#print axioms R256.Actual.discreteIntervalLux_sum_blocks
#check R256.Actual.actual_sparse_path_bound
#print axioms R256.Actual.actual_sparse_path_bound
#check R256.Actual.sparseNext_le_sentinel
#print axioms R256.Actual.sparseNext_le_sentinel
#check R256.Actual.sparseNext_gt_of_active
#print axioms R256.Actual.sparseNext_gt_of_active
#check R256.Actual.sparseNext_sentinel_fixed
#print axioms R256.Actual.sparseNext_sentinel_fixed
#check R256.Actual.sparseNext_le_iff
#print axioms R256.Actual.sparseNext_le_iff
#check R256.Actual.sparseStop_le_sentinel
#print axioms R256.Actual.sparseStop_le_sentinel
#check R256.Actual.sparseStop_succ_gt_of_active
#print axioms R256.Actual.sparseStop_succ_gt_of_active
#check R256.Actual.sparseStop_ge_index
#print axioms R256.Actual.sparseStop_ge_index
#check R256.Actual.sparseStop_sentinel
#print axioms R256.Actual.sparseStop_sentinel
#check R256.Actual.discreteIntervalLux_zero_path
#print axioms R256.Actual.discreteIntervalLux_zero_path
#check R256.Actual.sparse_next_prebound
#print axioms R256.Actual.sparse_next_prebound
#check R256.Actual.discreteIntervalLux_measurable_at
#print axioms R256.Actual.discreteIntervalLux_measurable_at
#check R256.Actual.sparseCrossing_measurable_at
#print axioms R256.Actual.sparseCrossing_measurable_at
#check R256.Actual.sparseNext_isStoppingTime
#print axioms R256.Actual.sparseNext_isStoppingTime
#check R256.Actual.sparseStop_isStoppingTime
#print axioms R256.Actual.sparseStop_isStoppingTime
#check R256.Actual.actual_sparseDomination_path
#print axioms R256.Actual.actual_sparseDomination_path
#check R256.Actual.actual_variationLux_eq_iSup_interval
#print axioms R256.Actual.actual_variationLux_eq_iSup_interval
#check R256.Actual.sparseActive_succ_subset
#print axioms R256.Actual.sparseActive_succ_subset
#check R256.Actual.sparseActive_antitone
#print axioms R256.Actual.sparseActive_antitone
#check R256.Actual.sparseGood_pairwiseDisjoint
#print axioms R256.Actual.sparseGood_pairwiseDisjoint
#check R256.Actual.sparse_random_conditional_budget
#print axioms R256.Actual.sparse_random_conditional_budget
#check R256.Actual.sparse_good_conditional_budget
#print axioms R256.Actual.sparse_good_conditional_budget
#check R256.Actual.actual_doob_condExp_weak
#print axioms R256.Actual.actual_doob_condExp_weak
#check R256.Actual.discreteIntervalLux_congr_on
#print axioms R256.Actual.discreteIntervalLux_congr_on
#check R256.Actual.discreteIntervalLux_le_all
#print axioms R256.Actual.discreteIntervalLux_le_all
#check R256.Actual.actual_sparse_local_bin
#print axioms R256.Actual.actual_sparse_local_bin
#check R256.Actual.actual_sparse_local_weak
#print axioms R256.Actual.actual_sparse_local_weak
#check R256.Actual.actual_condExp_clm
#print axioms R256.Actual.actual_condExp_clm
#check R256.Actual.actual_hilbert_condExp_norm_le
#print axioms R256.Actual.actual_hilbert_condExp_norm_le
#check R256.Actual.actual_condExp_norm_zero_future
#print axioms R256.Actual.actual_condExp_norm_zero_future
#check R256.Actual.actual_sparseDomination_condExp
#print axioms R256.Actual.actual_sparseDomination_condExp
#check R256.Actual.actual_sparseGood_condExp
#print axioms R256.Actual.actual_sparseGood_condExp
#check R256.Actual.actual_condExp_density_prod
#print axioms R256.Actual.actual_condExp_density_prod
#check R256.Actual.actual_convexOn_negative_rpow
#print axioms R256.Actual.actual_convexOn_negative_rpow
#check R256.Actual.actual_negative_rpow_tangent
#print axioms R256.Actual.actual_negative_rpow_tangent
#check R256.Actual.actual_condExp_masked_negpow
#print axioms R256.Actual.actual_condExp_masked_negpow
#check R256.Actual.actual_condExp_masked_pos
#print axioms R256.Actual.actual_condExp_masked_pos
#check R256.Actual.actual_sparse_negpow_half
#print axioms R256.Actual.actual_sparse_negpow_half
#check R256.Actual.actual_condExp_half_of_budget
#print axioms R256.Actual.actual_condExp_half_of_budget
#check R256.Actual.actual_weighted_condExp_bdd
#print axioms R256.Actual.actual_weighted_condExp_bdd
#check R256.Actual.actual_sparse_weighted_node
#print axioms R256.Actual.actual_sparse_weighted_node
#check R256.Actual.actualDoobMax_nonneg
#print axioms R256.Actual.actualDoobMax_nonneg
#check R256.Actual.actualDoobMax_measurable
#print axioms R256.Actual.actualDoobMax_measurable
#check R256.Actual.actualDoobMax_ge
#print axioms R256.Actual.actualDoobMax_ge
#check R256.Actual.actualDoobMax_tail
#print axioms R256.Actual.actualDoobMax_tail
#check R256.Actual.actualDoobMax_trunc_weak
#print axioms R256.Actual.actualDoobMax_trunc_weak
#check R256.Actual.actual_power_layercake
#print axioms R256.Actual.actual_power_layercake
#check R256.Actual.actual_doob_strong_rpow
#print axioms R256.Actual.actual_doob_strong_rpow
#check R256.Actual.actual_weighted_doob_holder
#print axioms R256.Actual.actual_weighted_doob_holder
#check R256.Actual.actual_condExp_nonneg_pullout
#print axioms R256.Actual.actual_condExp_nonneg_pullout
#check R256.Actual.actual_sparse_node_pairing
#print axioms R256.Actual.actual_sparse_node_pairing
#check R256.Actual.actual_sparse_weighted_family_pge2
#print axioms R256.Actual.actual_sparse_weighted_family_pge2
#check R256.Actual.actual_positive_Lp_from_pairing
#print axioms R256.Actual.actual_positive_Lp_from_pairing
#check R256.Actual.actual_sigma_negative_power_integrable
#print axioms R256.Actual.actual_sigma_negative_power_integrable
#check R256.Actual.actualSparseAveraging_measurable
#print axioms R256.Actual.actualSparseAveraging_measurable
#check R256.Actual.actualSparseAveraging_nonneg_ae
#print axioms R256.Actual.actualSparseAveraging_nonneg_ae
#check R256.Actual.actual_nonneg_weighted_pair
#print axioms R256.Actual.actual_nonneg_weighted_pair
#check R256.Actual.actual_sparse_weighted_norm_pge2_bounded
#print axioms R256.Actual.actual_sparse_weighted_norm_pge2_bounded
#check R256.Actual.actual_sparse_pairing_sum
#print axioms R256.Actual.actual_sparse_pairing_sum
#check R256.Actual.actual_sparse_pairing_symm
#print axioms R256.Actual.actual_sparse_pairing_symm
#check R256.Actual.actual_dual_power_weight
#print axioms R256.Actual.actual_dual_power_weight
#check R256.Actual.actual_Ap_dual_receiver
#print axioms R256.Actual.actual_Ap_dual_receiver
#check R256.Actual.actual_sparse_weighted_norm_plt2_bounded
#print axioms R256.Actual.actual_sparse_weighted_norm_plt2_bounded
#check R256.Actual.actual_condExp_pos_mono_limit
#print axioms R256.Actual.actual_condExp_pos_mono_limit
#check R256.Actual.actual_sparseAveraging_mono_limit
#print axioms R256.Actual.actual_sparseAveraging_mono_limit
#check R256.Actual.actual_ennreal_rpow_iSup_pos
#print axioms R256.Actual.actual_ennreal_rpow_iSup_pos
#check R256.Actual.actual_sparseAveraging_moment_limit
#print axioms R256.Actual.actual_sparseAveraging_moment_limit
#check R256.Actual.actual_sparse_relative_trunc_extend
#print axioms R256.Actual.actual_sparse_relative_trunc_extend
#check R256.Actual.actual_sparse_weighted_norm_finite
#print axioms R256.Actual.actual_sparse_weighted_norm_finite
#check R256.Actual.actual_positiveCondExp_finite_eq
#print axioms R256.Actual.actual_positiveCondExp_finite_eq
#check R256.Actual.actual_dualWeight_finite_eq
#print axioms R256.Actual.actual_dualWeight_finite_eq
#check R256.Actual.actual_Ap_finite_conditional
#print axioms R256.Actual.actual_Ap_finite_conditional
#check R256.Actual.actual_relative_weight_moment
#print axioms R256.Actual.actual_relative_weight_moment
#check R256.Actual.actual_nonneg_integrable_of_moment
#print axioms R256.Actual.actual_nonneg_integrable_of_moment
#check R256.Actual.actual_sparse_weighted_norm_physical
#print axioms R256.Actual.actual_sparse_weighted_norm_physical
#check R256.Actual.sparseLabelA_subset_active
#print axioms R256.Actual.sparseLabelA_subset_active
#check R256.Actual.sparseLabelE_pairwiseDisjoint
#print axioms R256.Actual.sparseLabelE_pairwiseDisjoint
#check R256.Actual.sparseLabelA_measurable
#print axioms R256.Actual.sparseLabelA_measurable
#check R256.Actual.sparseLabelE_measurable
#print axioms R256.Actual.sparseLabelE_measurable
#check R256.Actual.sparseLabel_half_budget
#print axioms R256.Actual.sparseLabel_half_budget
#check R256.Actual.actual_sparse_label_sum
#print axioms R256.Actual.actual_sparse_label_sum
#check R256.Actual.actual_weightedCritical_finite
#print axioms R256.Actual.actual_weightedCritical_finite
#check R256.Actual.actual_weightedCritical_all_horizons
#print axioms R256.Actual.actual_weightedCritical_all_horizons
#check R256.Actual.actual_positiveCondExp_strict_pos
#print axioms R256.Actual.actual_positiveCondExp_strict_pos
#check R256.Actual.actual_Ap_finite_means
#print axioms R256.Actual.actual_Ap_finite_means
#check R256.Actual.actualWeightGate_measurable
#print axioms R256.Actual.actualWeightGate_measurable
#check R256.Actual.actualWeightGate_mono
#print axioms R256.Actual.actualWeightGate_mono
#check R256.Actual.actualWeightGate_ae_cover
#print axioms R256.Actual.actualWeightGate_ae_cover
#check R256.Actual.actual_integrable_weight_on_gate
#print axioms R256.Actual.actual_integrable_weight_on_gate
#check R256.Actual.actual_positiveCondExp_restrict
#print axioms R256.Actual.actual_positiveCondExp_restrict
#check R256.Actual.actual_Ap_restrict_le
#print axioms R256.Actual.actual_Ap_restrict_le
#check R256.Actual.actualWeightGateIndex_le
#print axioms R256.Actual.actualWeightGateIndex_le
#check R256.Actual.actualWeightGateIndex_mem
#print axioms R256.Actual.actualWeightGateIndex_mem
#check R256.Actual.actualWeightGateIndex_measurable
#print axioms R256.Actual.actualWeightGateIndex_measurable
#check R256.Actual.measurable_select_nat_value
#print axioms R256.Actual.measurable_select_nat_value
#check R256.Actual.actualLocalCondExp_measurable
#print axioms R256.Actual.actualLocalCondExp_measurable
#check R256.Actual.actualLocalCondExp_agrees_gate
#print axioms R256.Actual.actualLocalCondExp_agrees_gate
#check R256.Actual.actual_hilbert_integrable_of_weightMoment
#print axioms R256.Actual.actual_hilbert_integrable_of_weightMoment
#check R256.Actual.actual_weightedCritical_generalWeights
#print axioms R256.Actual.actual_weightedCritical_generalWeights
#check R256.Actual.actual_weightedR_generalWeights
#print axioms R256.Actual.actual_weightedR_generalWeights
#check R256.Actual.actualLocalCondExp_agrees_global
#print axioms R256.Actual.actualLocalCondExp_agrees_global
#check R256.Actual.discreteIntervalLux_add_paths
#print axioms R256.Actual.discreteIntervalLux_add_paths
#check R256.Actual.discreteIntervalLux_translate
#print axioms R256.Actual.discreteIntervalLux_translate
#check R256.Actual.discreteIntervalLux_le_totalVariation
#print axioms R256.Actual.discreteIntervalLux_le_totalVariation
#check R256.Actual.gundyGood_measurable
#print axioms R256.Actual.gundyGood_measurable
#check R256.Actual.gundyGood_antitone
#print axioms R256.Actual.gundyGood_antitone
#check R256.Actual.gundyCross_measurable
#print axioms R256.Actual.gundyCross_measurable
#check R256.Actual.gundyCross_pairwiseDisjoint
#print axioms R256.Actual.gundyCross_pairwiseDisjoint
#check R256.Actual.gundyCross_subset_bad
#print axioms R256.Actual.gundyCross_subset_bad
#check R256.Actual.gundyBad_weak
#print axioms R256.Actual.gundyBad_weak
#check R256.Actual.gundyBad_real_measure
#print axioms R256.Actual.gundyBad_real_measure
#check R256.Actual.gundyCross_jump_budget
#print axioms R256.Actual.gundyCross_jump_budget
#check R256.Actual.actual_inner_integrable_bdd
#print axioms R256.Actual.actual_inner_integrable_bdd
#check R256.Actual.actual_condExp_integral_inner_simple
#print axioms R256.Actual.actual_condExp_integral_inner_simple
#check R256.Actual.actual_condExp_integral_inner_bdd
#print axioms R256.Actual.actual_condExp_integral_inner_bdd
#check R256.Actual.gundyDiff_integrable
#print axioms R256.Actual.gundyDiff_integrable
#check R256.Actual.gundyDiff_condExp_zero
#print axioms R256.Actual.gundyDiff_condExp_zero
#check R256.Actual.gundyClipped_integrable
#print axioms R256.Actual.gundyClipped_integrable
#check R256.Actual.gundyClipped_stronglyMeasurable
#print axioms R256.Actual.gundyClipped_stronglyMeasurable
#check R256.Actual.gundyClipped_ae_bdd
#print axioms R256.Actual.gundyClipped_ae_bdd
#check R256.Actual.gundyComp_ae_bdd
#print axioms R256.Actual.gundyComp_ae_bdd
#check R256.Actual.gundyGoodInc_condExp_zero
#print axioms R256.Actual.gundyGoodInc_condExp_zero
#check R256.Actual.gundyGoodInc_integrable
#print axioms R256.Actual.gundyGoodInc_integrable
#check R256.Actual.gundyGoodInc_stronglyMeasurable
#print axioms R256.Actual.gundyGoodInc_stronglyMeasurable
#check R256.Actual.gundyGoodInc_ae_bdd
#print axioms R256.Actual.gundyGoodInc_ae_bdd
#check R256.Actual.gundyComp_eq_neg_cross
#print axioms R256.Actual.gundyComp_eq_neg_cross
#check R256.Actual.gundyComp_L1_budget
#print axioms R256.Actual.gundyComp_L1_budget
#check R256.Actual.actual_sq_integrable_bdd
#print axioms R256.Actual.actual_sq_integrable_bdd
#check R256.Actual.gundyBoundedValue_stronglyMeasurable
#print axioms R256.Actual.gundyBoundedValue_stronglyMeasurable
#check R256.Actual.gundyBoundedValue_ae_bdd
#print axioms R256.Actual.gundyBoundedValue_ae_bdd
#check R256.Actual.gundyClipped_energy_step
#print axioms R256.Actual.gundyClipped_energy_step
#check R256.Actual.gundyComp_corrected_energy
#print axioms R256.Actual.gundyComp_corrected_energy
#check R256.Actual.actual_gundy_good_energy
#print axioms R256.Actual.actual_gundy_good_energy
#check R256.Actual.gundyGoodPath_integrable
#print axioms R256.Actual.gundyGoodPath_integrable
#check R256.Actual.gundyGoodPath_stronglyMeasurable
#print axioms R256.Actual.gundyGoodPath_stronglyMeasurable
#check R256.Actual.gundyGoodPath_ae_bdd
#print axioms R256.Actual.gundyGoodPath_ae_bdd
#check R256.Actual.gundyGoodPath_energy_identity
#print axioms R256.Actual.gundyGoodPath_energy_identity
#check R256.Actual.gundyGoodPath_condExp_terminal
#print axioms R256.Actual.gundyGoodPath_condExp_terminal
#check R256.Actual.gundyPath_identity_good
#print axioms R256.Actual.gundyPath_identity_good
#check R256.Actual.gundyPath_variation_good
#print axioms R256.Actual.gundyPath_variation_good
#check R256.Actual.actual_gundy_weak_finite
#print axioms R256.Actual.actual_gundy_weak_finite
#check R256.Actual.actual_gundy_weak_all
#print axioms R256.Actual.actual_gundy_weak_all
#check R256.Actual.actual_weightedCritical_generalWeights_from_strong2
#print axioms R256.Actual.actual_weightedCritical_generalWeights_from_strong2
#check R256.Actual.actual_weightedR_generalWeights_from_strong2
#print axioms R256.Actual.actual_weightedR_generalWeights_from_strong2
#check R256.Actual.actual_cosh_sqrt_convex
#print axioms R256.Actual.actual_cosh_sqrt_convex
#check R256.Actual.actual_hilbert_cosh_binary_one
#print axioms R256.Actual.actual_hilbert_cosh_binary_one
#check R256.Actual.actual_hilbert_cosh_binary
#print axioms R256.Actual.actual_hilbert_cosh_binary
#check R256.Actual.binaryAverage_const
#print axioms R256.Actual.binaryAverage_const
#check R256.Actual.binaryAverage_congr
#print axioms R256.Actual.binaryAverage_congr
#check R256.Actual.binaryAverage_mono
#print axioms R256.Actual.binaryAverage_mono
#check R256.Actual.binaryProbability_nonneg
#print axioms R256.Actual.binaryProbability_nonneg
#check R256.Actual.binaryProbability_le_one
#print axioms R256.Actual.binaryProbability_le_one
#check R256.Actual.binaryProbability_congr
#print axioms R256.Actual.binaryProbability_congr
#check R256.Actual.binaryProbability_const
#print axioms R256.Actual.binaryProbability_const
#check R256.Actual.binaryProbability_succ
#print axioms R256.Actual.binaryProbability_succ
#check R256.Actual.binaryEnergy_nonneg
#print axioms R256.Actual.binaryEnergy_nonneg
#check R256.Actual.binaryHits_iff
#print axioms R256.Actual.binaryHits_iff
#check R256.Actual.binaryHitsProbability_of_hit
#print axioms R256.Actual.binaryHitsProbability_of_hit
#check R256.Actual.binaryHitsProbability_zero
#print axioms R256.Actual.binaryHitsProbability_zero
#check R256.Actual.binaryHitsProbability_succ_of_budget
#print axioms R256.Actual.binaryHitsProbability_succ_of_budget
#check R256.Actual.binaryHitsProbability_succ_over_budget
#print axioms R256.Actual.binaryHitsProbability_succ_over_budget
#check R256.Actual.actual_binary_cosh_hitting
#print axioms R256.Actual.actual_binary_cosh_hitting
#check R256.Actual.actual_binary_clock_tail
#print axioms R256.Actual.actual_binary_clock_tail
#check R256.Actual.binaryStep_norm
#print axioms R256.Actual.binaryStep_norm
#check R256.Actual.binaryWalk_translate
#print axioms R256.Actual.binaryWalk_translate
#check R256.Actual.binaryClockClip_nonpos
#print axioms R256.Actual.binaryClockClip_nonpos
#check R256.Actual.binaryClockClip_before
#print axioms R256.Actual.binaryClockClip_before
#check R256.Actual.binaryClockClip_after
#print axioms R256.Actual.binaryClockClip_after
#check R256.Actual.binaryInterp_continuous
#print axioms R256.Actual.binaryInterp_continuous
#check R256.Actual.binaryInterp_nonpos
#print axioms R256.Actual.binaryInterp_nonpos
#check R256.Actual.binaryInterp_before
#print axioms R256.Actual.binaryInterp_before
#check R256.Actual.binaryInterp_after
#print axioms R256.Actual.binaryInterp_after
#check R256.Actual.binaryInterp_endpoint
#print axioms R256.Actual.binaryInterp_endpoint
#check R256.Actual.binaryInterp_short_first_dist
#print axioms R256.Actual.binaryInterp_short_first_dist
#check R256.Actual.binaryInterp_prefix_approx
#print axioms R256.Actual.binaryInterp_prefix_approx
#check R256.Actual.binaryProbability_mono
#print axioms R256.Actual.binaryProbability_mono
#check R256.Actual.binaryWindowEvent_shift
#print axioms R256.Actual.binaryWindowEvent_shift
#check R256.Actual.binaryWindowEvent_boundary_to_hit
#print axioms R256.Actual.binaryWindowEvent_boundary_to_hit
#check R256.Actual.actual_binary_window_tail_large
#print axioms R256.Actual.actual_binary_window_tail_large
#check R256.Actual.actual_binary_window_tail
#print axioms R256.Actual.actual_binary_window_tail
#check R256.Actual.binaryAverage_eq_sum
#print axioms R256.Actual.binaryAverage_eq_sum
#check R256.Actual.binaryLeafMeasure_event
#print axioms R256.Actual.binaryLeafMeasure_event
#check R256.Actual.actual_binary_windowSq_tail
#print axioms R256.Actual.actual_binary_windowSq_tail
#check R256.Actual.actual_binary_unit_window_L2
#print axioms R256.Actual.actual_binary_unit_window_L2
#check R256.Actual.binaryWalk_append
#print axioms R256.Actual.binaryWalk_append
#check R256.Actual.binaryEnergy_append
#print axioms R256.Actual.binaryEnergy_append
#check R256.Actual.binaryEnergy_take_mono
#print axioms R256.Actual.binaryEnergy_take_mono
#check R256.Actual.binaryEnergy_take_le
#print axioms R256.Actual.binaryEnergy_take_le
#check R256.Actual.binaryPath_interp
#print axioms R256.Actual.binaryPath_interp
#check R256.Actual.binaryPath_prefix
#print axioms R256.Actual.binaryPath_prefix
#check R256.Actual.binaryPath_suffix
#print axioms R256.Actual.binaryPath_suffix
#check R256.Actual.binaryVariation_empty
#print axioms R256.Actual.binaryVariation_empty
#check R256.Actual.binaryVariation_prefix_mono
#print axioms R256.Actual.binaryVariation_prefix_mono
#check R256.Actual.discreteIntervalLux_shift_le
#print axioms R256.Actual.discreteIntervalLux_shift_le
#check R256.Actual.binaryVariation_append_le
#print axioms R256.Actual.binaryVariation_append_le
#check R256.Actual.binaryVariation_single_le
#print axioms R256.Actual.binaryVariation_single_le
#check R256.Actual.binaryVariation_lt_top
#print axioms R256.Actual.binaryVariation_lt_top
#check R256.Actual.binaryVariation_le_continuous_unit
#print axioms R256.Actual.binaryVariation_le_continuous_unit
#check R256.Actual.binaryStep_smul
#print axioms R256.Actual.binaryStep_smul
#check R256.Actual.binaryWalk_smul
#print axioms R256.Actual.binaryWalk_smul
#check R256.Actual.binaryEnergy_smul
#print axioms R256.Actual.binaryEnergy_smul
#check R256.Actual.binaryPath_smul
#print axioms R256.Actual.binaryPath_smul
#check R256.Actual.actual_discreteLux_smul_le
#print axioms R256.Actual.actual_discreteLux_smul_le
#check R256.Actual.binaryVariation_smul_le
#print axioms R256.Actual.binaryVariation_smul_le
#check R256.Actual.binaryWindowD_nonneg
#print axioms R256.Actual.binaryWindowD_nonneg
#check R256.Actual.binaryWindowD_eq
#print axioms R256.Actual.binaryWindowD_eq
#check R256.Actual.actual_binary_energy_variation_tail
#print axioms R256.Actual.actual_binary_energy_variation_tail
#check R256.Actual.binaryProbability_first_crossing
#print axioms R256.Actual.binaryProbability_first_crossing
#check R256.Actual.binaryVariation_crossing_local
#print axioms R256.Actual.binaryVariation_crossing_local
#check R256.Actual.actual_binary_goodLambda_probability
#print axioms R256.Actual.actual_binary_goodLambda_probability
#check R256.Actual.actual_binary_goodLambda_distribution
#print axioms R256.Actual.actual_binary_goodLambda_distribution
#check R256.Actual.binaryAverage_add
#print axioms R256.Actual.binaryAverage_add
#check R256.Actual.binaryAverage_const_add
#print axioms R256.Actual.binaryAverage_const_add
#check R256.Actual.binaryLeafMeasure_singleton
#print axioms R256.Actual.binaryLeafMeasure_singleton
#check R256.Actual.actual_binaryAverage_lintegral
#print axioms R256.Actual.actual_binaryAverage_lintegral
#check R256.Actual.binaryAverage_energy_identity
#print axioms R256.Actual.binaryAverage_energy_identity
#check R256.Actual.actual_binary_energy_lintegral
#print axioms R256.Actual.actual_binary_energy_lintegral
#check R256.Actual.binaryGoodDelta_pos
#print axioms R256.Actual.binaryGoodDelta_pos
#check R256.Actual.binaryGoodDelta_le
#print axioms R256.Actual.binaryGoodDelta_le
#check R256.Actual.binaryGoodA_nonneg
#print axioms R256.Actual.binaryGoodA_nonneg
#check R256.Actual.binaryGoodA_small
#print axioms R256.Actual.binaryGoodA_small
#check R256.Actual.binaryCriticalD_nonneg
#print axioms R256.Actual.binaryCriticalD_nonneg
#check R256.Actual.actual_binary_critical_strong2
#print axioms R256.Actual.actual_binary_critical_strong2

#check R256.Actual.binaryNodeMean_terminal
#print axioms R256.Actual.binaryNodeMean_terminal

#check R256.Actual.binaryNodeMean_children
#print axioms R256.Actual.binaryNodeMean_children

#check R256.Actual.binaryNodeMean_step
#print axioms R256.Actual.binaryNodeMean_step

#check R256.Actual.binaryWalk_mean
#print axioms R256.Actual.binaryWalk_mean

#check R256.Actual.binaryPath_mean
#print axioms R256.Actual.binaryPath_mean

#check R256.Actual.binaryTerminalVariation_eq
#print axioms R256.Actual.binaryTerminalVariation_eq

#check R256.Actual.actual_binary_terminal_energy
#print axioms R256.Actual.actual_binary_terminal_energy

#check R256.Actual.actual_binary_terminal_strong2
#print axioms R256.Actual.actual_binary_terminal_strong2

#check R256.Actual.binaryVectorAverage_congr
#print axioms R256.Actual.binaryVectorAverage_congr

#check R256.Actual.binaryVectorAverage_add
#print axioms R256.Actual.binaryVectorAverage_add

#check R256.Actual.binaryVectorAverage_zero
#print axioms R256.Actual.binaryVectorAverage_zero

#check R256.Actual.binaryVectorAverage_sum
#print axioms R256.Actual.binaryVectorAverage_sum

#check R256.Actual.binaryVectorAverage_indicator
#print axioms R256.Actual.binaryVectorAverage_indicator

#check R256.Actual.binaryVectorAverage_real
#print axioms R256.Actual.binaryVectorAverage_real

#check R256.Actual.binaryVectorAverage_block
#print axioms R256.Actual.binaryVectorAverage_block

#check R256.Actual.binaryVectorAverage_decode
#print axioms R256.Actual.binaryVectorAverage_decode

#check R256.Actual.decodeBlocks_append
#print axioms R256.Actual.decodeBlocks_append

#check R256.Actual.decodeBlocks_length
#print axioms R256.Actual.decodeBlocks_length

#check R256.Actual.decodeBlocks_concat
#print axioms R256.Actual.decodeBlocks_concat

#check R256.Actual.kernelAverage_binary_blocks
#print axioms R256.Actual.kernelAverage_binary_blocks

#check R256.Actual.kernelTerminalVariation_lt_top
#print axioms R256.Actual.kernelTerminalVariation_lt_top

#check R256.Actual.binaryTerminalVariation_lt_top
#print axioms R256.Actual.binaryTerminalVariation_lt_top

#check R256.Actual.decodeBlocks_prefix
#print axioms R256.Actual.decodeBlocks_prefix

#check R256.Actual.binaryNodeMean_block
#print axioms R256.Actual.binaryNodeMean_block

#check R256.Actual.actual_discreteLux_subsequence_le
#print axioms R256.Actual.actual_discreteLux_subsequence_le

#check R256.Actual.kernelVariation_binary_block_le
#print axioms R256.Actual.kernelVariation_binary_block_le

#check R256.Actual.actual_kernel_dyadic_strong2
#print axioms R256.Actual.actual_kernel_dyadic_strong2

#check R256.Actual.finiteLuxReal_nonneg
#print axioms R256.Actual.finiteLuxReal_nonneg

#check R256.Actual.finiteLux_ne_top
#print axioms R256.Actual.finiteLux_ne_top

#check R256.Actual.finiteLuxReal_diff_one
#print axioms R256.Actual.finiteLuxReal_diff_one

#check R256.Actual.finiteLuxReal_tendsto
#print axioms R256.Actual.finiteLuxReal_tendsto

#check R256.Actual.actual_integer_probability_counts
#print axioms R256.Actual.actual_integer_probability_counts

#check R256.Actual.actual_binary_decoder_counts
#print axioms R256.Actual.actual_binary_decoder_counts

#check R256.Actual.actual_binary_kernel_approx
#print axioms R256.Actual.actual_binary_kernel_approx

#check R256.Actual.kernelAverage_tendsto
#print axioms R256.Actual.kernelAverage_tendsto

#check R256.Actual.kernelNodeMean_tendsto
#print axioms R256.Actual.kernelNodeMean_tendsto

#check R256.Actual.kernelTerminalVariation_tendsto
#print axioms R256.Actual.kernelTerminalVariation_tendsto

#check R256.Actual.actual_kernel_strong2
#print axioms R256.Actual.actual_kernel_strong2

#check R256.Actual.actualAtom_empty
#print axioms R256.Actual.actualAtom_empty

#check R256.Actual.actualAtom_child_subset
#print axioms R256.Actual.actualAtom_child_subset

#check R256.Actual.actualAtom_children_disjoint
#print axioms R256.Actual.actualAtom_children_disjoint

#check R256.Actual.actualAtom_children_union
#print axioms R256.Actual.actualAtom_children_union

#check R256.Actual.actualAtomMass_nonneg
#print axioms R256.Actual.actualAtomMass_nonneg

#check R256.Actual.actualAtomMass_children_sum
#print axioms R256.Actual.actualAtomMass_children_sum

#check R256.Actual.actualAtomIntegral_children_sum
#print axioms R256.Actual.actualAtomIntegral_children_sum

#check R256.Actual.actualAtomKernel_nonneg
#print axioms R256.Actual.actualAtomKernel_nonneg

#check R256.Actual.actualAtomKernel_sum
#print axioms R256.Actual.actualAtomKernel_sum

#check R256.Actual.actualAtomMass_zero_measure
#print axioms R256.Actual.actualAtomMass_zero_measure

#check R256.Actual.actualAtomMean_mass
#print axioms R256.Actual.actualAtomMean_mass

#check R256.Actual.actualAtomKernel_weighted_average_eq_integral
#print axioms R256.Actual.actualAtomKernel_weighted_average_eq_integral

#check R256.Actual.actualAtomKernel_mean
#print axioms R256.Actual.actualAtomKernel_mean

#check R256.Actual.actualAtom_prefix_partition
#print axioms R256.Actual.actualAtom_prefix_partition

#check R256.Actual.actualAtom_prefix_disjoint
#print axioms R256.Actual.actualAtom_prefix_disjoint

#check R256.Actual.actualAtom_prefix_eq_sum
#print axioms R256.Actual.actualAtom_prefix_eq_sum

#check R256.Actual.actualAtom_prefix_integrable
#print axioms R256.Actual.actualAtom_prefix_integrable

#check R256.Actual.actualAtom_prefix_integral
#print axioms R256.Actual.actualAtom_prefix_integral

#check R256.Actual.actualAtom_prefix_mass_pos_ae
#print axioms R256.Actual.actualAtom_prefix_mass_pos_ae

#check R256.Actual.actualAtomKernel_integral_label
#print axioms R256.Actual.actualAtomKernel_integral_label

#check R256.Actual.actualAtomMean_sq_weight_le
#print axioms R256.Actual.actualAtomMean_sq_weight_le

#check R256.Actual.actualAtomMean_sq_integral_le
#print axioms R256.Actual.actualAtomMean_sq_integral_le

#check R256.Actual.actual_atom_strong2
#print axioms R256.Actual.actual_atom_strong2

#check R256.Actual.simpleLabelPath_length
#print axioms R256.Actual.simpleLabelPath_length

#check R256.Actual.simpleLabelAt_value
#print axioms R256.Actual.simpleLabelAt_value

#check R256.Actual.simpleLabelAt_measurable_eq
#print axioms R256.Actual.simpleLabelAt_measurable_eq

#check R256.Actual.simpleLabelAtom_eq_iInter
#print axioms R256.Actual.simpleLabelAtom_eq_iInter

#check R256.Actual.simpleLabelAtom_measurable
#print axioms R256.Actual.simpleLabelAtom_measurable

#check R256.Actual.simpleLabelAt_constant_on_prefix
#print axioms R256.Actual.simpleLabelAt_constant_on_prefix

#check R256.Actual.actual_L2_lintegral
#print axioms R256.Actual.actual_L2_lintegral

#check R256.Actual.actual_L2_square_integral
#print axioms R256.Actual.actual_L2_square_integral

#check R256.Actual.actual_condExp_simple_L2_approx
#print axioms R256.Actual.actual_condExp_simple_L2_approx

#check R256.Actual.actualAtomMean_memLp
#print axioms R256.Actual.actualAtomMean_memLp

#check R256.Actual.actualAtomMean_sub
#print axioms R256.Actual.actualAtomMean_sub

#check R256.Actual.actualAtomMean_of_constant
#print axioms R256.Actual.actualAtomMean_of_constant

#check R256.Actual.actual_atom_projection_error
#print axioms R256.Actual.actual_atom_projection_error

#check R256.Actual.finiteLuxReal_measurable
#print axioms R256.Actual.finiteLuxReal_measurable

#check R256.Actual.finiteLuxReal_le_total
#print axioms R256.Actual.finiteLuxReal_le_total

#check R256.Actual.finiteLuxReal_memLp
#print axioms R256.Actual.finiteLuxReal_memLp

#check R256.Actual.finiteLuxReal_diff_sq_integral
#print axioms R256.Actual.finiteLuxReal_diff_sq_integral

#check R256.Actual.actual_square_with_error
#print axioms R256.Actual.actual_square_with_error

#check R256.Actual.actual_remove_two_error_parameters
#print axioms R256.Actual.actual_remove_two_error_parameters

#check R256.Actual.actualAtom_prefix_measurable
#print axioms R256.Actual.actualAtom_prefix_measurable

#check R256.Actual.actual_condExp_finite_simple_receiver
#print axioms R256.Actual.actual_condExp_finite_simple_receiver

#check R256.Actual.actual_critical_strong2_finite_real
#print axioms R256.Actual.actual_critical_strong2_finite_real

#check R256.Actual.actual_critical_strong2_all
#print axioms R256.Actual.actual_critical_strong2_all

#check R256.Actual.actual_critical_weak
#print axioms R256.Actual.actual_critical_weak

#check R256.Actual.actual_r_weak
#print axioms R256.Actual.actual_r_weak

#check R256.Actual.actual_weighted_critical_integrable
#print axioms R256.Actual.actual_weighted_critical_integrable

#check R256.Actual.actual_weighted_r_integrable
#print axioms R256.Actual.actual_weighted_r_integrable

#check R256.Actual.positiveCondExp_congr_ae
#print axioms R256.Actual.positiveCondExp_congr_ae

#check R256.Actual.actualAp_congr_ae
#print axioms R256.Actual.actualAp_congr_ae

#check R256.Actual.actual_weight_representative
#print axioms R256.Actual.actual_weight_representative

#check R256.Actual.actualSparseFactor_power
#print axioms R256.Actual.actualSparseFactor_power

#check R256.Actual.actualCriticalStrongFactor_power
#print axioms R256.Actual.actualCriticalStrongFactor_power

#check R256.Actual.actual_weighted_critical_ae
#print axioms R256.Actual.actual_weighted_critical_ae

#check R256.Actual.actual_weighted_r_ae
#print axioms R256.Actual.actual_weighted_r_ae

#check R256.Actual.actual_critical_weakNorm
#print axioms R256.Actual.actual_critical_weakNorm

#check R256.Actual.actual_r_weakNorm
#print axioms R256.Actual.actual_r_weakNorm

#check R256.Actual.gaussianGrowthLowerC_pos
#print axioms R256.Actual.gaussianGrowthLowerC_pos

#check R256.Actual.actual_gaussian_growth_scaled_input
#print axioms R256.Actual.actual_gaussian_growth_scaled_input

#check R256.Actual.actual_gaussian_growth_norm_lower
#print axioms R256.Actual.actual_gaussian_growth_norm_lower

#check R256.Actual.actualCriticalStrongFactor_finite
#print axioms R256.Actual.actualCriticalStrongFactor_finite

#check R256.Actual.actualR256Cp_eq
#print axioms R256.Actual.actualR256Cp_eq

#check R256.Actual.actual_R256_input_LpNorm_eq
#print axioms R256.Actual.actual_R256_input_LpNorm_eq

#check R256.Actual.actual_R256_endpoint_weighted
#print axioms R256.Actual.actual_R256_endpoint_weighted

#check R256.Actual.actual_R256_growth_weighted
#print axioms R256.Actual.actual_R256_growth_weighted

#check R256.Actual.actual_R256_L1_norm_eq
#print axioms R256.Actual.actual_R256_L1_norm_eq

#check R256.Actual.actual_R256_endpoint_weak
#print axioms R256.Actual.actual_R256_endpoint_weak

#check R256.Actual.actual_R256_growth_weak
#print axioms R256.Actual.actual_R256_growth_weak

#check R256.Actual.actual_R256_complex_endpoint_weighted
#print axioms R256.Actual.actual_R256_complex_endpoint_weighted

#check R256.Actual.actual_R256_complex_growth_weighted
#print axioms R256.Actual.actual_R256_complex_growth_weighted

#check R256.Actual.actual_R256_complex_endpoint_weak
#print axioms R256.Actual.actual_R256_complex_endpoint_weak

#check R256.Actual.actual_R256_complex_growth_weak
#print axioms R256.Actual.actual_R256_complex_growth_weak
