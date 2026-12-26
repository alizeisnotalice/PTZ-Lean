import R256
open R256 R256.Actual MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal

-- Expanded exact model identities for the public v3 theorem statements.
example (r:ℝ) : growthA r = Real.sqrt (Real.log (2+1/(r-2))) := rfl
example (p:ℝ) : gammaP p = max 1 (1/(p-1)) := rfl
example (u α:ℝ) : orliczPsiAlpha α u = ∫ t in (0:ℝ)..u, 2*t/(Real.log (Real.log (Real.exp (Real.exp 1)+1/t)))^α := rfl
example {H:Type*} [NormedAddCommGroup H] (m:ℕ→H) (r:ℝ) :
    variationR r m =
      ⨆ n:ℕ, ⨆ π:Fin (n+1)→ℕ,
        if StrictMono π then ENNReal.ofReal ((∑ i:Fin n, ‖m (π i.succ)-m (π i.castSucc)‖^r)^(1/r)) else 0 := by
  classical
  rfl
example {H:Type*} [NormedAddCommGroup H] (m:ℕ→H) (Φ:ℝ→ℝ) :
    variationLux Φ m =
      ⨆ n:ℕ, ⨆ π:Fin (n+1)→ℕ,
        if StrictMono π then sInf {v:ℝ≥0∞|∃ b:ℝ,0<b ∧
          (∑ i:Fin n,Φ (‖m (π i.succ)-m (π i.castSucc)‖/b))≤1 ∧ v=ENNReal.ofReal b} else 0 := by
  classical
  rfl
#check actual_R256_growth_weighted
#check actual_R256_growth_weak
#check actual_R256_complex_growth_weighted
#check actual_R256_complex_growth_weak
#check actual_R256_endpoint_weighted
#check actual_R256_endpoint_weak
#check actual_R256_complex_endpoint_weighted
#check actual_R256_complex_endpoint_weak
#check actual_public_growth_lower
#check actual_gaussian_orlicz_norm_failure
#print axioms actual_R256_growth_weighted
#print axioms actual_R256_growth_weak
#print axioms actual_R256_complex_growth_weighted
#print axioms actual_R256_complex_growth_weak
#print axioms actual_R256_endpoint_weighted
#print axioms actual_R256_endpoint_weak
#print axioms actual_R256_complex_endpoint_weighted
#print axioms actual_R256_complex_endpoint_weak
#print axioms actual_public_growth_lower
#print axioms actual_R256_endpoint_unweighted
#print axioms actual_R256_growth_unweighted
#print axioms standardGaussian_eLpNorm_pos
#print axioms gaussian_terminal_eLpNorm_nonzero
#print axioms gaussian_terminal_eLpNorm_finite
#print axioms actual_gaussian_growth_norm_lower
#print axioms actual_gaussian_orlicz_norm_failure
#print axioms actual_R256_input_LpNorm_eq
#print axioms actual_R256_L1_norm_eq
#print axioms g_coordinates_independent
#print axioms g_coordinate_law
#print axioms g_partial_condExp
#print axioms actualAp_one
#print axioms orliczPsi_ge
#print axioms orliczPsi_le
#print axioms psiAlpha_one_eq
#print axioms actual_critical_strong2_finite_real
#print axioms actual_critical_weak
#print axioms actual_weighted_critical_ae
#print axioms actual_weighted_r_ae
