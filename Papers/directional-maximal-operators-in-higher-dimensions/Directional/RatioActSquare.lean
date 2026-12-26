import Directional.RatioDyadicExhaustion
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000
variable {n:ℕ}
def actualRatioC (Γ:Finset (CoordinatePair (n+1)))(p:ℝ):ℝ≥0∞:=
  ((rectFamilyC Γ p)^(1/p)*((smoothLPC bufferAnnularSymbol (p/(p-1)))^(n+1))^(1/(p/(p-1))))^p
lemma actualRatioC_finite (Γ:Finset (CoordinatePair (n+1))){p:ℝ}(hp:1<p):
    actualRatioC Γ p≠⊤:=by
  have hq:1<p/(p-1):=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<p/(p-1):=by linarith
  have hR:rectFamilyC Γ p≠⊤:=by
    unfold rectFamilyC
    apply ENNReal.mul_ne_top
    · apply ENNReal.mul_ne_top
      · apply ENNReal.mul_ne_top
        · exact ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
        · exact ENNReal.pow_ne_top (axisVectorC_finite hp)
      · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
    · exact ENNReal.pow_ne_top (smoothLPC_finite _ hp)
  unfold actualRatioC
  exact ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hR)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top (smoothLPC_finite _ hq))))

/-- Genuine square inequality for arbitrary finite sets of actual ratio
multipliers, without a product-Marcinkiewicz theorem premise. All
rectangular truncations are removed by true inverse Fourier convergence. -/
theorem actual_ratio_square (Γ:Finset (CoordinatePair (n+1)))(J:Finset (Γ→ℤ))
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f)){M:ℝ}(hM:∀x,‖f x‖≤M)
    {p:ℝ}(hp:1<p):
    (∫⁻x,(∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))^(p/2))≤
      actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hp0:0<p:=by linarith
  let F:ℕ→DSpace n→ℝ≥0∞:=fun N x=>(∑l:J,ENNReal.ofReal (‖ratioRectSum Γ (dyadicBox N) l f x‖^2))^(p/2)
  have hm:∀N,Measurable (F N):=fun N=>(Finset.univ.measurable_sum (fun (l:J) _=>
    ((Finset.univ.measurable_sum (fun (j:Fin (n+1)→dyadicBox N) _=>ratioRect_measurable Γ (fun i=>(j i).val) l hf.measurable)).norm.pow_const 2).ennreal_ofReal)).pow_const _
  have hP:∀x:DSpace n,(∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))^(p/2)≤liminf (fun N=>F N x) atTop:=by
    intro x
    have hT:Tendsto (fun N=>∑l:J,ENNReal.ofReal (‖ratioRectSum Γ (dyadicBox N) l f x‖^2)) atTop
      (𝓝 (∑l:J,ENNReal.ofReal (‖ratioAct Γ l f x‖^2))):=by
      apply tendsto_finset_sum
      intro l hl
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ratioRectSum_limit Γ l hf hfi hF hM x).norm.pow 2)
    exact ((ENNReal.continuous_rpow_const (y:=p/2)).continuousAt.tendsto.comp hT).liminf_eq.ge
  refine (lintegral_mono hP).trans ((lintegral_liminf_le hm).trans ?_)
  have hBd:∀N,(∫⁻x,F N x)≤actualRatioC Γ p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
    intro N
    refine (ratioRectSum_square Γ J (dyadicBox N) hf hfi hF hM hp).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [hp0.ne'],ENNReal.rpow_one]
    rfl
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)

end
end Directional
