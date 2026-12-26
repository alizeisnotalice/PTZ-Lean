import R193

open MeasureTheory Set Real
open R193 R193.Actual
open scoped ENNReal
universe v

-- Independent expected theorem on actual finite-dimensional Banach-polynomial class.
-- The explicit Fradelizi comparison is an unproved input, not a standard axiom.
example (hF : FradeliziExpBridge.{v})
    (n : ℕ) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    (P : (Fin n →₀ ℕ) →₀ E) (k : ℕ) (hk : 1 ≤ k)
    (hP : ∀ m ∈ P.support, (∑ i : Fin n, m i) ≤ k)
    (r u : ℝ) (hr : 0<r) (hu : 0<u)
    (hI : Integrable (fun x => ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r) μ)
    (hN : 0 < (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r)) :
    μ.real {x | ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ≤ u} ≤
      (if 2 ≤ k then C_high k r (Real.Gamma (1+(k:ℝ)*r)) else C_affine r (Real.Gamma (1+(k:ℝ)*r))) *
      (u / (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r))^(1/(k:ℝ)) := by
  simpa only [C_kr, expMoment, vpSize, vpEval, momentNorm] using
    actual_polynomial_logconcave_upper hF μ hμ P hk hP hr hu hI hN

#check actual_polynomial_logconcave_upper
#print axioms actual_polynomial_logconcave_upper
#check actual_polynomial_body_upper
#print axioms actual_polynomial_body_upper
#check actual_fixed_dimension_isLeast
#print axioms actual_fixed_dimension_isLeast
#check actual_fixed_dimension_least_constant
#print axioms actual_fixed_dimension_least_constant
#check actual_exponential_least_constant
#print axioms actual_exponential_least_constant
#check actual_simplex_marginal
#print axioms actual_simplex_marginal
#check actual_higherDegree_simplex
#print axioms actual_higherDegree_simplex
#check actual_affine_simplex
#print axioms actual_affine_simplex
#check actual_higherDegree_exponential
#print axioms actual_higherDegree_exponential
#check actual_affine_exponential
#print axioms actual_affine_exponential

#check exponentialLaw_logConcave_compacts
#print axioms exponentialLaw_logConcave_compacts
#check exponentialCoordLaw_logConcave
#print axioms exponentialCoordLaw_logConcave
#check actual_logconcave_least_constant
#print axioms actual_logconcave_least_constant
#check actual_logconcave_isLeast
#print axioms actual_logconcave_isLeast
#check actual_Remez_endpoint
#print axioms actual_Remez_endpoint
#check actual_Remez_interval
#print axioms actual_Remez_interval
#check actual_Remez_vector_line
#print axioms actual_Remez_vector_line
#check actual_Remez_vector_sublevel_line
#print axioms actual_Remez_vector_sublevel_line
#check actualDilation_subset
#print axioms actualDilation_subset
#check expBridge_of_closedDilation
#print axioms expBridge_of_closedDilation
#check bodyBridge_of_closedDilation
#print axioms bodyBridge_of_closedDilation

example (hD : LogConcaveClosedDilation) : FradeliziExpBridge.{v} :=
  expBridge_of_closedDilation hD

example (hD : BodyClosedDilation) : FradeliziBodyBridge.{v} :=
  bodyBridge_of_closedDilation hD

#check actual_uniform_volume_dilation
#print axioms actual_uniform_volume_dilation
#check actual_body_one_tail
#print axioms actual_body_one_tail
#check actual_body_one_simplex_bridge
#print axioms actual_body_one_simplex_bridge
#check actual_polynomial_body_one_upper
#print axioms actual_polynomial_body_one_upper
#check actual_body_one_isLeast
#print axioms actual_body_one_isLeast

#check realDilation_prefix_volume
#print axioms realDilation_prefix_volume
#check exponentialLaw_prefix_formula
#print axioms exponentialLaw_prefix_formula
#check actual_exponential_dilation_closed
#print axioms actual_exponential_dilation_closed
#check actual_exponential_coord_bridge
#print axioms actual_exponential_coord_bridge
#check actual_exponential_coord_upper
#print axioms actual_exponential_coord_upper

#check logConcave_measurable_mix
#print axioms logConcave_measurable_mix
#check actual_scalar_affine_tail
#print axioms actual_scalar_affine_tail
#check vpEval_real_affine
#print axioms vpEval_real_affine
#check actual_scalar_affine_polynomial_bridge
#print axioms actual_scalar_affine_polynomial_bridge
#check actual_logconcave_scalar_affine_upper
#print axioms actual_logconcave_scalar_affine_upper
#check actual_logconcave_scalar_affine_isLeast
#print axioms actual_logconcave_scalar_affine_isLeast

#check actual_PL_real
#print axioms actual_PL_real
#check actual_PL_pi
#print axioms actual_PL_pi
#check actual_BM_mul
#print axioms actual_BM_mul
#check actual_BM_compact
#print axioms actual_BM_compact
#check actual_BM_compact_mix
#print axioms actual_BM_compact_mix
#check actual_body_compact_power_mix
#print axioms actual_body_compact_power_mix
#check actual_body_measurable_power_mix
#print axioms actual_body_measurable_power_mix
#check actual_body_scalar_affine_tail
#print axioms actual_body_scalar_affine_tail
#check actual_body_scalar_affine_bridge
#print axioms actual_body_scalar_affine_bridge
#check actual_body_scalar_affine_upper
#print axioms actual_body_scalar_affine_upper
#check actual_body_scalar_affine_isLeast
#print axioms actual_body_scalar_affine_isLeast

#check logMassProfile_integral
#print axioms logMassProfile_integral
#check actual_logconcave_PL_finite
#print axioms actual_logconcave_PL_finite
#check actual_logConcave_withDensity
#print axioms actual_logConcave_withDensity
#check actual_affine_weighted_logConcave
#print axioms actual_affine_weighted_logConcave

#check CompactProbability.law_ofProbability
#print axioms CompactProbability.law_ofProbability
#check CompactProbability.mass_closed_superlevel
#print axioms CompactProbability.mass_closed_superlevel
#check CompactProbability.actual_logConcave_states_compact
#print axioms CompactProbability.actual_logConcave_states_compact
#check CompactProbability.actual_localization_maximizer
#print axioms CompactProbability.actual_localization_maximizer
#check CompactProbability.shiftedState_logConcave
#print axioms CompactProbability.shiftedState_logConcave
#check CompactProbability.extremizer_no_affine_covariance
#print axioms CompactProbability.extremizer_no_affine_covariance
#check CompactProbability.extremizer_probe_zero
#print axioms CompactProbability.extremizer_probe_zero
#check CompactProbability.extremizer_supported_line
#print axioms CompactProbability.extremizer_supported_line
#check CompactProbability.actual_compact_logConcave_line_localization
#print axioms CompactProbability.actual_compact_logConcave_line_localization

#check vpAffine_two_point_bound
#print axioms vpAffine_two_point_bound
#check CompactProbability.actual_compact_Banach_affine_closed_mass
#print axioms CompactProbability.actual_compact_Banach_affine_closed_mass
#check normalizedRestriction_logConcave
#print axioms normalizedRestriction_logConcave
#check CompactProbability.restrictionState_ambientLaw
#print axioms CompactProbability.restrictionState_ambientLaw
#check actual_Banach_affine_compact_events
#print axioms actual_Banach_affine_compact_events
#check actual_Banach_affine_tail
#print axioms actual_Banach_affine_tail
#check actual_Banach_affine_polynomial_bridge
#print axioms actual_Banach_affine_polynomial_bridge
#check actual_logconcave_Banach_affine_upper
#print axioms actual_logconcave_Banach_affine_upper

#check actual_weighted_prefix_right
#print axioms actual_weighted_prefix_right
#check actual_weighted_suffix_left
#print axioms actual_weighted_suffix_left
#check decreasingRearrangement_level
#print axioms decreasingRearrangement_level
#check decreasingRearrangement_total
#print axioms decreasingRearrangement_total
#check decreasingRearrangement_logConcave
#print axioms decreasingRearrangement_logConcave
#check logConcaveDensity_superlevel_bathtub
#print axioms logConcaveDensity_superlevel_bathtub

#check decreasingRearrangement_top_mass
#print axioms decreasingRearrangement_top_mass
#check actual_central_density_budget
#print axioms actual_central_density_budget
#check central_interval_right
#print axioms central_interval_right
#check central_interval_left
#print axioms central_interval_left
#check actual_logConcave_density_dilation_compact
#print axioms actual_logConcave_density_dilation_compact

#check normalizedTent_lintegral
#print axioms normalizedTent_lintegral
#check smoothedCoordinateDensity_probability
#print axioms smoothedCoordinateDensity_probability
#check smoothedCoordinateDensity_logConcave
#print axioms smoothedCoordinateDensity_logConcave
#check smoothedCoordinateDensity_preserves_mass
#print axioms smoothedCoordinateDensity_preserves_mass
#check CompactProbability.polynomial_line_supported_closed_mass
#print axioms CompactProbability.polynomial_line_supported_closed_mass
#check CompactProbability.actual_compact_logConcave_polynomial_closed_mass
#print axioms CompactProbability.actual_compact_logConcave_polynomial_closed_mass
#check actual_logConcave_polynomial_tail
#print axioms actual_logConcave_polynomial_tail
#check actual_FradeliziExpBridge
#print axioms actual_FradeliziExpBridge
#check actual_logConcave_polynomial_upper_unconditional
#print axioms actual_logConcave_polynomial_upper_unconditional
#check actual_logConcave_polynomial_isLeast
#print axioms actual_logConcave_polynomial_isLeast

#check normalizedVolume_powerConcave
#print axioms normalizedVolume_powerConcave
#check normalizedRestriction_powerConcave
#print axioms normalizedRestriction_powerConcave
#check CompactProbability.actual_powerConcave_states_closed
#print axioms CompactProbability.actual_powerConcave_states_closed
#check affine_projection_no_atom
#print axioms affine_projection_no_atom
#check affine_cdf_exists_unique_median
#print axioms affine_cdf_exists_unique_median
#check affine_two_mass_bisection
#print axioms affine_two_mass_bisection
#check CompactProbability.cutState_powerConcave
#print axioms CompactProbability.cutState_powerConcave
#check CompactProbability.actual_compact_powerConcave_line_localization
#print axioms CompactProbability.actual_compact_powerConcave_line_localization

-- Final exact independently expanded original theorem, with no geometric premise.
example (n : ℕ) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    (P : (Fin n →₀ ℕ) →₀ E) (k : ℕ) (hk : 1 ≤ k)
    (hP : ∀ m ∈ P.support, (∑ i : Fin n, m i) ≤ k)
    (r u : ℝ) (hr : 0<r) (hu : 0<u)
    (hI : Integrable (fun x => ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r) μ)
    (hN : 0 < (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r)) :
    μ.real {x | ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ≤ u} ≤
      (2:ℝ)^(2-1/(k:ℝ))*Real.Gamma (1+(k:ℝ)*r)^(1/((k:ℝ)*r)) *
      (u / (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂μ)^(1/r))^(1/(k:ℝ)) := by
  have H := actual_logConcave_polynomial_upper_unconditional μ hμ P hk hP hr hu hI hN
  rw [actual_logConcave_constant_formula hk hr] at H
  exact H

example (n : ℕ) (hn : 1≤n) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : Set (Fin n → ℝ)) (hK : IsConvexBody K)
    (P : (Fin n →₀ ℕ) →₀ E) (k : ℕ) (hk : 1 ≤ k)
    (hP : ∀ m ∈ P.support, (∑ i : Fin n, m i) ≤ k)
    (r u : ℝ) (hr : 0<r) (hu : 0<u)
    (hI : Integrable (fun x => ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r) (normalizedVolume K))
    (hN : 0 < (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂(normalizedVolume K))^(1/r)) :
    (normalizedVolume K).real {x | ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ≤ u} ≤
      (if 2≤k then
        (2:ℝ)^(2-1/(k:ℝ))*((n:ℝ)^((k:ℝ)*r)*Real.Gamma (1+(k:ℝ)*r)*Real.Gamma (1+(n:ℝ))
          / Real.Gamma (1+(n:ℝ)+(k:ℝ)*r))^(1/((k:ℝ)*r))
       else max 1 (2*((n:ℝ)^((k:ℝ)*r)*Real.Gamma (1+(k:ℝ)*r)*Real.Gamma (1+(n:ℝ))
          / Real.Gamma (1+(n:ℝ)+(k:ℝ)*r))^(1/r))) *
      (u / (∫ x, ‖∑ m ∈ P.support, (∏ i : Fin n, x i ^ m i) • P m‖ ^ r ∂(normalizedVolume K))^(1/r))^(1/(k:ℝ)) := by
  simpa only [C_kr,C_high,C_affine,simplexMoment,vpSize,vpEval,momentNorm] using
    actual_polynomial_body_upper_unconditional hn hK P hk hP hr hu hI hN

#check needleCDF_power_concave
#print axioms needleCDF_power_concave
#check needleDensity_power_concave
#print axioms needleDensity_power_concave
#check needleCutDensity_restricted_measure
#print axioms needleCutDensity_restricted_measure
#check decreasingRearrangement_powerConcave
#print axioms decreasingRearrangement_powerConcave
#check actual_BBL_real
#print axioms actual_BBL_real
#check actual_central_density_budget_clock
#print axioms actual_central_density_budget_clock
#check top_mass_positive_clock
#print axioms top_mass_positive_clock
#check positiveMassClock_slope
#print axioms positiveMassClock_slope
#check actual_power_density_dilation_compact
#print axioms actual_power_density_dilation_compact
#check actual_power_cut_dilation
#print axioms actual_power_cut_dilation
#check actual_power_affine_dilation
#print axioms actual_power_affine_dilation
#check CompactProbability.power_polynomial_line_supported_closed_mass
#print axioms CompactProbability.power_polynomial_line_supported_closed_mass
#check CompactProbability.actual_compact_powerConcave_polynomial_closed_mass
#print axioms CompactProbability.actual_compact_powerConcave_polynomial_closed_mass
#check actual_powerConcave_polynomial_tail
#print axioms actual_powerConcave_polynomial_tail
#check actual_FradeliziBodyBridge
#print axioms actual_FradeliziBodyBridge
#check actual_polynomial_body_upper_unconditional
#print axioms actual_polynomial_body_upper_unconditional
#check actual_fixed_dimension_isLeast_unconditional
#print axioms actual_fixed_dimension_isLeast_unconditional
#check actual_logConcave_Banach_isLeast
#print axioms actual_logConcave_Banach_isLeast
#check actual_body_Banach_isLeast
#print axioms actual_body_Banach_isLeast
#check actual_logConcave_constant_formula
#print axioms actual_logConcave_constant_formula
#check actual_theorem_1_1
#print axioms actual_theorem_1_1
