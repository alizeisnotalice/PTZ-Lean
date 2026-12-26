import R274
open R274 MeasureTheory Filter Topology
open scoped BigOperators
example (n d:ℕ) :
    actualN n d = sSup {a:ℝ|∃ f:(Fin n→Bool)→ℂ,
      (∃ P:MvPolynomial (Fin n) ℂ,P.totalDegree≤d ∧
        ∀ x,f x=MvPolynomial.eval (fun i=>if x i then 1 else 0) P) ∧
      f≠0 ∧ a=‖f‖/∫ x,‖f x‖ ∂cubeProbability n} := by
  unfold actualN cubeL1
  congr 1
  ext a
  constructor
  · rintro ⟨f,hf,hne,hq⟩
    exact ⟨f,(degree_iff_polynomial_restriction f).mp hf,hne,hq⟩
  · rintro ⟨f,hf,hne,hq⟩
    exact ⟨f,(degree_iff_polynomial_restriction f).mpr hf,hne,hq⟩
example (n:ℕ) : IsProbabilityMeasure (cubeProbability n) := inferInstance
#check actual_equation_1
#check actual_entropy_log_bound
#check actual_PS_limit
#check actual_PS_fixed_delta
#check actual_equation_2
#check actual_equation_3
#check actual_equation_4
#check actual_equation_5
#check actual_equation_6
#check endpoint_dist_le_two_bound
#check actual_equation_8
#check weighted_sq_le_L1
#check actualN_eq_mvPolynomialSup
#print axioms actual_equation_1
#print axioms actual_entropy_log_bound
#print axioms actual_PS_limit
#print axioms actual_uniform_counting_bound
#print axioms actual_PS_fixed_delta
#print axioms actual_equation_2
#print axioms actual_equation_3
#print axioms actual_equation_4
#print axioms actual_equation_5
#print axioms actual_equation_6
#print axioms endpoint_dist_le_two_bound
#print axioms every_even_root_bounded_by_nonroot
#print axioms actual_equation_8
#print axioms weighted_sq_le_L1
#print axioms actualN_eq_mvPolynomialSup
#print axioms cubeProbability_isProbability
#print axioms cubeL1_eq_average
#print axioms cubeSupNorm_attained
#print axioms actualN_eq_N
#print axioms degree_iff_polynomial_restriction
#print axioms polynomial_restriction_degree
#print axioms totalDegree_walshPolynomial
#print axioms eval_walshPolynomial
#print axioms symmetrize_complex
#print axioms exists_L1_minimizer
#print axioms augment_minimizer_step
#print axioms exists_minimizer_with_d_roots
#print axioms exists_root_minimizer_le
#print axioms outside_root_bound
#print axioms outside_root_sq_bound
#print axioms interior_P1_ratio_bound
#print axioms interior_weighted_strict_log_convex
#print axioms root_block_transport
#print axioms terminal_block_bound
#print axioms terminal_inside_prod_le
#print axioms prod_odd_factor
#print axioms prod_odd_sq_le_choose
#print axioms prod_one_add_div_eq_choose
#print axioms walsh_cauchy_schwarz
#print axioms lower_bound_witness
#print axioms exp_binEntropy_div_le_D
#print axioms D_le_mul_exp_binEntropy
#print axioms log_D_floor_lower
#print axioms log_D_ceil_upper
#print axioms binEntropy_eq_negMulLog
#print axioms eq1_bounds
#print axioms polyanskiy_samorodnitsky_log_bound
#print axioms polyanskiy_samorodnitsky_conjecture
