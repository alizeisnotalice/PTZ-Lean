import R324.ActualFiniteAnnuliL2
import R324.ActualAnnularAtomCost
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance

theorem actual_finite_annuli_L2_of_symbol_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ)(Budget:ℝ≥0∞)(hFin:Budget≠⊤)
    (hBudget:∀ξ:Plane,∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤Budget):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤Budget.toReal^2*(∫x,‖f x‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hBound:∀x,‖f x‖≤M:=fun x=>by simpa using hM x
  let B:ℝ:=Budget.toReal
  have hB:∀ξ,‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤B:=by
    intro ξ
    have h:=hBudget ξ
    have h1:ENNReal.ofReal ‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤Budget:=by
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>norm_nonneg _)]
      exact h
    have hh:=ENNReal.toReal_mono hFin h1
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    exact hh
  have hI:∀j:ℤ,Integrable (dyadicAnnulusOperator K j (f:Plane→ℂ)):=fun j=>
    shiftConvolution_integrable _ (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) f.continuous.measurable f.integrable
  have hC:∀j:ℤ,Continuous (dyadicAnnulusOperator K j (f:Plane→ℂ)):=fun j=>
    shiftConvolution_continuous _ (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) f.continuous hBound
  have hi:Integrable (dyadicAnnuliSum S K (f:Plane→ℂ)):=integrable_finset_sum S (fun j _=>hI j)
  have hc:Continuous (dyadicAnnuliSum S K (f:Plane→ℂ)):=continuous_finset_sum S (fun j _=>hC j)
  have hBd:∃A:ℝ,∀x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖≤A:=by
    refine ⟨S.card*(M*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)),fun x=>?_⟩
    refine (norm_sum_le _ _).trans ?_
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    exact shiftConvolution_bound _ _ _ _ (annulusWeight_integrable hmK hK) (annulusShift_measurable _) f.continuous.measurable hBound x
  have hF:∀ξ,𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ)) ξ=
      (∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 (f:Plane→ℂ) ξ:=
    dyadicAnnuliSum_fourier hmK hK S f.continuous.measurable f.integrable
  have hSm:Measurable (fun ξ:Plane=>∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ):=
    S.measurable_sum (fun j _=>shiftMultiplier_measurable _ (annulusWeight_measurable hmK) (annulusShift_measurable _))
  have hFi:Integrable (𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ))):=by
    change Integrable (fun ξ=>𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ)) ξ)
    simp_rw [hF]
    exact (schwartz_fourier_integrable f).bdd_mul hSm.aestronglyMeasurable ⟨B,hB⟩
  have hp:=(actual_fourier_parseval_L2 hi hFi hc hBd).symm
  simp_rw [hF,norm_mul,mul_pow] at hp
  rw [hp,←actual_schwartz_parseval f,←integral_const_mul]
  have hf2:Integrable (fun x=>‖𝓕 (f:Plane→ℂ) x‖^2):=by
    have hI2:Integrable (fun x=>‖𝓕 (f:Plane→ℂ) x‖):=(schwartz_fourier_integrable f).norm
    simpa only [pow_two] using hI2.bdd_mul hI2.aestronglyMeasurable ⟨∫x,‖f x‖,fun x=>by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun x=>by positivity
  · exact hf2.const_mul _
  · exact Eventually.of_forall fun x=>mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (sq_nonneg _)
end
end R324
