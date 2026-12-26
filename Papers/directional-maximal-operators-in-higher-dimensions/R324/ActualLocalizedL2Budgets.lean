import R324.ActualLocalizedAnnulusOperators
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1700000

theorem actual_localized_total_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,ENNReal.ofReal (‖localizedTotalOperator K S h f x‖^2))≤
      (64*A*offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  rw [fourierFunction_parseval (hf.localizedTotal hmK hK S h),fourierFunction_parseval hf]
  simp_rw [actual_localizedTotal_fourier hmK hK S h hf,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_const_mul _ hmF]
  apply lintegral_mono
  intro ξ
  rw [←mul_pow,←mul_pow]
  change ENNReal.ofReal (‖localizedTotalSymbol K S h ξ‖^2)*F ξ≤(64*A*offsetFactor m h)^2*F ξ
  apply mul_le_mul_right'
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  exact pow_le_pow_left' (actual_localized_total_symbol_bound hmK hK hZero m A hLA hAtom S h ξ) 2

theorem actual_localized_boundary_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:annularL1 K≤A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A)(S L:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):
    ∑l∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h l f x‖^2)≤
      (320*A*offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hP:∀l,(∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h l f x‖^2))=
      ∫⁻ξ,ENNReal.ofReal (‖𝓕 (localizedBoundaryOperator K S h l f) ξ‖^2):=
    fun l=>fourierFunction_parseval (hf.localizedBoundary hmK hK S h l)
  simp_rw [hP]
  have hm:∀l,Measurable (fun ξ=>ENNReal.ofReal (‖𝓕 (localizedBoundaryOperator K S h l f) ξ‖^2)):=fun l=>
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner (hf.localizedBoundary hmK hK S h l).integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_finset_sum L (fun l _=>hm l),fourierFunction_parseval hf]
  simp_rw [actual_localizedBoundary_fourier hmK hK S h _ hf,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 f ξ‖^2)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_const_mul _ hmF]
  apply lintegral_mono
  intro ξ
  change (∑l∈L,ENNReal.ofReal (‖localizedBoundarySymbol K S h l ξ‖^2)*F ξ)≤_
  rw [←Finset.sum_mul]
  rw [←mul_pow,←mul_pow]
  exact mul_le_mul_right' (actual_localized_boundary_squared_sum hmK hK hZero m A hLA hAtom S L h ξ) _
end
end R324
