import R324.ActualAnnularSymbolEstimates
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance

def dyadicAnnulusOperator (K:Circle→ℂ)(j:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  shiftConvolution annulusParamMeasure (annulusWeight K) (annulusShift ((2:ℝ)^j)) f

def dyadicAnnuliSum (S:Finset ℤ)(K:Circle→ℂ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,dyadicAnnulusOperator K j f x

def annularSumBudget (K:Circle→ℂ):ℝ≥0∞:=2*annularL1 K+annularL2 K*(1-annularHighRatio)⁻¹

lemma dyadicAnnuliSum_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f)(ξ:Plane):
    𝓕 (dyadicAnnuliSum S K f) ξ=(∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 f ξ:=by
  have hI:∀j:ℤ,Integrable (dyadicAnnulusOperator K j f):=fun j=>
    shiftConvolution_integrable _ (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) hmf hf
  have hEq:∀j:ℤ,𝓕 (dyadicAnnulusOperator K j f) ξ=actualAnnularSymbol K ((2:ℝ)^j) ξ*𝓕 f ξ:=fun j=>
    actual_shiftConvolution_fourier _ (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) hmf hf ξ
  have hSum:𝓕 (dyadicAnnuliSum S K f) ξ=∑j∈S,𝓕 (dyadicAnnulusOperator K j f) ξ:=by
    simp only [Real.fourierIntegral_eq,dyadicAnnuliSum,smul_sum]
    rw [integral_finset_sum]
    intro j hj
    exact (Real.fourierIntegral_convergent_iff ξ).2 (hI j)
  rw [hSum,Finset.sum_congr rfl (fun j hj=>hEq j),Finset.sum_mul]

lemma annularSumBudget_finite {K:Circle→ℂ}(hK2:∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb <⊤):
    annularSumBudget K≠⊤:=by
  unfold annularSumBudget annularL1 annularL2
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top,?_⟩
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK2.ne) ENNReal.ofReal_ne_top
  · exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt annularHighRatio_lt_one))

/-- Actual uniform L² bound for arbitrarily many signed dyadic annuli
with L² angular kernel. The operator and symbol both use the literal
normalized circle and dr/r. This is a scoped analytic component, not a
jump or LlogL theorem. -/
theorem actual_finite_annuli_L2_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(hK2:∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb <⊤)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤(annularSumBudget K).toReal^2*(∫x,‖f x‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hBound:∀x,‖f x‖≤M:=fun x=>by simpa using hM x
  let B:ℝ:=(annularSumBudget K).toReal
  have hB:∀ξ,‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤B:=by
    intro ξ
    have h:=actual_annular_dyadic_symbol_sum hmK hK hZero S ξ
    have h1:ENNReal.ofReal ‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤annularSumBudget K:=by
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>norm_nonneg _)]
      exact h
    have hh:=ENNReal.toReal_mono (annularSumBudget_finite hK2) h1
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
