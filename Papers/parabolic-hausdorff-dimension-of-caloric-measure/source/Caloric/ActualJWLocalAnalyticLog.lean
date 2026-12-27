import Caloric.ActualJWExteriorHarmonic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Local analytic logarithm of actual measurable bounded coefficients,
with the integrals over the actual finite measure. The chosen branch
stays in the open right half-plane and has a uniform integral derivative
bound. This is used to resolve the removable singularity at infinity
of the equilibrium-vs-point potential difference. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

variable {X:Type*} [MeasurableSpace X]
def jwLocalAnalyticLog (μ:Measure X)(b:X→ℂ)(w:ℂ):ℂ:=
  ∫ a,Complex.log (1-b a*w)∂μ

theorem jw_localLog_product_le {M:ℝ}(hM:0≤M)
    {b w:ℂ}(hb:‖b‖≤M)(hw:‖w‖<1/(2*(M+1))):
    ‖b*w‖≤1/2:=by
  have hD:0<2*(M+1):=by positivity
  have h:= (lt_div_iff₀ hD).mp hw
  rw [norm_mul]
  have hP:=mul_le_mul_of_nonneg_right hb (norm_nonneg w)
  nlinarith [norm_nonneg w]

theorem jw_localLog_denominator {b w:ℂ}(h:‖b*w‖≤1/2):
    1-b*w∈Complex.slitPlane ∧ (1/2:ℝ)≤‖1-b*w‖:=by
  have hT:=norm_add_le (1-b*w) (b*w)
  rw [sub_add_cancel,norm_one] at hT
  have hRe:(b*w).re≤‖b*w‖:=Complex.re_le_norm _
  have hP:0<(1-b*w).re:=by simp only [Complex.sub_re,Complex.one_re];linarith
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hP),by linarith⟩

theorem jw_localLog_integrable (μ:Measure X)[IsFiniteMeasure μ]
    (b:X→ℂ)(hb:Measurable b){M:ℝ}(hM:0≤M)
    (hB:∀ᵐa∂μ,‖b a‖≤M){w:ℂ}(hw:‖w‖<1/(2*(M+1))):
    Integrable (fun a=>Complex.log (1-b a*w)) μ:=by
  have hm:Measurable (fun a=>Complex.log (1-b a*w)):=
    Complex.measurable_log.comp (measurable_const.sub (hb.mul_const w))
  apply Integrable.of_bound hm.aestronglyMeasurable (3/4:ℝ)
  filter_upwards [hB] with a ha
  have h:=jw_localLog_product_le hM ha hw
  have hh:=Complex.norm_log_one_add_half_le_self (z:= -(b a*w)) (by simpa using h)
  rw [←sub_eq_add_neg,norm_neg] at hh
  exact hh.trans (by linarith)

theorem jw_localLog_hasDerivAt (μ:Measure X)[IsFiniteMeasure μ]
    (b:X→ℂ)(hb:Measurable b){M:ℝ}(hM:0≤M)
    (hB:∀ᵐa∂μ,‖b a‖≤M){w:ℂ}(hw:‖w‖<1/(2*(M+1))):
    HasDerivAt (jwLocalAnalyticLog μ b) (∫a,(-(b a))/(1-b a*w)∂μ) w:=by
  let s:=ball (0:ℂ) (1/(2*(M+1)))
  have hW:w∈s:=mem_ball.mpr (by simpa [dist_zero_right] using hw)
  have hN:s∈𝓝 w:=isOpen_ball.mem_nhds hW
  have hBd (v:ℂ)(hv:v∈s)(a:X)(ha:‖b a‖≤M):‖b a*v‖≤1/2:=
    jw_localLog_product_le hM ha (by simpa [s,dist_zero_right] using mem_ball.mp hv)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (s:=s) (F:=fun v a=>Complex.log (1-b a*v))
    (F':=fun v a=>-(b a)/(1-b a*v)) (bound:=fun _=>2*M) hN
    ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact Eventually.of_forall fun v=>(Complex.measurable_log.comp
        (measurable_const.sub (hb.mul_const v))).aestronglyMeasurable
  · exact jw_localLog_integrable μ b hb hM hB hw
  · exact (hb.neg.div (measurable_const.sub (hb.mul_const w))).aestronglyMeasurable
  · filter_upwards [hB] with a ha v hv
    have hDen:1/2≤‖1-b a*v‖:=(jw_localLog_denominator (hBd v hv a ha)).2
    rw [norm_div,norm_neg]
    apply (div_le_iff₀ (by linarith : 0<‖1-b a*v‖)).2
    nlinarith [mul_le_mul_of_nonneg_left hDen (show 0≤2*M by positivity)]
  · filter_upwards [hB] with a ha v hv
    have hSlit:1-b a*v∈Complex.slitPlane:=(jw_localLog_denominator (hBd v hv a ha)).1
    have hAff:HasDerivAt (fun x:ℂ=>1-b a*x) (-b a) v:=by
      have h:HasDerivAt (fun x:ℂ=>1-b a*x) (0-b a*1) v:=
        (hasDerivAt_const v (1:ℂ)).sub ((hasDerivAt_id v).const_mul (b a))
      simpa only [mul_one,zero_sub] using h
    have hD:HasDerivAt (Complex.log ∘ (fun x:ℂ=>1-b a*x)) ((1-b a*v)⁻¹*(-b a)) v:=
      (Complex.hasDerivAt_log hSlit).comp v hAff
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using hD

theorem jw_localLog_analyticAt_zero (μ:Measure X)[IsFiniteMeasure μ]
    (b:X→ℂ)(hb:Measurable b){M:ℝ}(hM:0≤M)(hB:∀ᵐa∂μ,‖b a‖≤M):
    AnalyticAt ℂ (jwLocalAnalyticLog μ b) 0:=by
  let s:=ball (0:ℂ) (1/(2*(M+1)))
  have hD:0<1/(2*(M+1)):=by positivity
  have hDiff:DifferentiableOn ℂ (jwLocalAnalyticLog μ b) s:=by
    intro w hw
    exact (jw_localLog_hasDerivAt μ b hb hM hB
      (by simpa [s,dist_zero_right] using mem_ball.mp hw)).differentiableAt.differentiableWithinAt
  exact hDiff.analyticAt (ball_mem_nhds _ hD)

end Caloric.Actual
