import R324.ActualProjectedPhase
import R324.ActualRadialIntegralSwap
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 2200000
/-- Exact real squared radial phase energy is the real part of the actual
two-angle correlation against the annular radial Fourier integral.
All three integrations are genuinely absolutely convergent. -/
theorem actual_angular_radial_correlation (K:Circle→ℂ)(hmK:Measurable K)(hK:Integrable K circleProb)
    (s:ℝ)(w:ℂ):
    (∫t in Ioc (1:ℝ) 2,t⁻¹*‖projectedPhaseAverage K s w t‖^2)=
      (∫p:Circle×Circle,K p.1*conj (K p.2)*radialOscillation (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)) ∂circleProb.prod circleProb).re:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let P:ℝ→ℂ:=projectedPhaseAverage K s w
  let b:Circle×Circle→ℂ:=fun p=>K p.1*conj (K p.2)
  let a:Circle×Circle→ℝ:=fun p=>s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)
  have hP:Measurable P:=projectedPhaseAverage_measurable hK s w
  have hb:Integrable b (circleProb.prod circleProb):=
    hK.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hK)
  have h1:Measurable (fun p:Circle×Circle=>((p.1:ℂ)*w).re):=(angularProjection_measurable w).comp measurable_fst
  have h2:Measurable (fun p:Circle×Circle=>((p.2:ℂ)*w).re):=(angularProjection_measurable w).comp measurable_snd
  have ha:Measurable a:=measurable_const.mul (h1.sub h2)
  have hbm:Measurable b:=(hmK.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hmK.comp measurable_snd))
  have hSq:∀t,P t*conj (P t)=∫p,b p*oscPhase (a p) t ∂circleProb.prod circleProb:=
      projectedPhaseAverage_square K hmK hK s w
  have hEq:(∫t,(t:ℂ)⁻¹*(P t*conj (P t)) ∂η)=
      ∫p,b p*radialOscillation (a p) ∂circleProb.prod circleProb:=by
    simp_rw [hSq]
    exact actual_radial_integral_swap (circleProb.prod circleProb) ha hbm hb
  have hIf:Integrable (fun t:ℝ=>(t:ℂ)⁻¹*(P t*conj (P t))) η:=by
    have hM:∀t,‖P t‖≤∫z,‖K z‖ ∂circleProb:=projectedPhaseAverage_bound s w
    apply (integrable_const ((∫z,‖K z‖ ∂circleProb)^2)).mono'
      ((Complex.continuous_ofReal.measurable.inv.mul (hP.mul (Complex.continuous_conj.measurable.comp hP))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change ‖(t:ℂ)⁻¹*(P t*conj (P t))‖≤_
    rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1]),Complex.norm_conj,←pow_two]
    exact (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2)
  have hRe:=congrArg Complex.re hEq
  change RCLike.re (∫t,(t:ℂ)⁻¹*(P t*conj (P t)) ∂η)=_ at hRe
  rw [←integral_re hIf] at hRe
  have hEqRe:∀t:ℝ,RCLike.re ((t:ℂ)⁻¹*(P t*conj (P t)))=t⁻¹*‖P t‖^2:=by
    intro t
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_inv,←Complex.ofReal_mul]
    rfl
  simp_rw [hEqRe] at hRe
  exact hRe
end
end R324
