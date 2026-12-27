import Caloric.ActualJWPoissonMaximum
import Caloric.ActualJWUnitDiscGreen

/-! True unit-disk equilibrium Green average. Its harmonicity is
proved by the actual exterior potential and the actual holomorphic
log correction, with uniform branch on a larger neighborhood.
The mean/absorption comparison is kept separate from this
deterministic analytic construction. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

def jwUnitLogCorrection (μ:Measure ℂ)(K:Set ℂ)(z:ℂ):ℝ:=
  ∫a in K,Real.log ‖1-conj a*z‖∂μ

def jwUnitPotential (μ:Measure ℂ)(K:Set ℂ)(z:ℂ):ℝ:=
  jwUnitLogCorrection μ K z-jwExteriorPotential μ K z

theorem jw_unitCorrection_harmonicAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hB:∀a∈K,‖a‖≤τ){z:ℂ}(hz:‖z‖≤1):
    HarmonicAt (jwUnitLogCorrection μ K) z:=by
  let ν:=μ.restrict K
  let b:ℂ→ℂ:=fun a=>4*conj a
  let M:=4*τ
  have hM:0≤M:=by positivity
  have hb:Measurable b:=measurable_const.mul Complex.continuous_conj.measurable
  have hBAE:∀ᵐa∂ν,‖b a‖≤M:=by
    filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
    unfold b M
    rw [norm_mul,Complex.norm_conj]
    norm_num
    linarith [hB a ha]
  let s:=ball (0:ℂ) (1/(2*(M+1)))
  have hD:DifferentiableOn ℂ (jwLocalAnalyticLog ν b) s:=by
    intro w hw
    exact (jw_localLog_hasDerivAt ν b hb hM hBAE
      (by simpa [s,dist_zero_right] using mem_ball.mp hw)).differentiableAt.differentiableWithinAt
  have hzSmall:‖z/(4:ℂ)‖<1/(2*(M+1)):=by
    rw [norm_div,show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
    apply (lt_div_iff₀ (by positivity:0<2*(M+1))).2
    unfold M
    nlinarith [mul_le_mul_of_nonneg_right hz (show 0≤τ by positivity)]
  have hZa:z/(4:ℂ)∈s:=mem_ball.mpr (by simpa [dist_zero_right] using hzSmall)
  have hAn:AnalyticAt ℂ (jwLocalAnalyticLog ν b) (z/4):=hD.analyticAt (isOpen_ball.mem_nhds hZa)
  have hA:AnalyticAt ℂ (fun w:ℂ=>w/4) z:=by fun_prop
  have hF:AnalyticAt ℂ (fun w=>jwLocalAnalyticLog ν b (w/4)) z:=AnalyticAt.comp (f:=fun w:ℂ=>w/4) hAn hA
  have hEq:jwUnitLogCorrection μ K=ᶠ[𝓝 z](fun w=>(jwLocalAnalyticLog ν b (w/4)).re):=by
    filter_upwards [hA.continuousAt.tendsto (isOpen_ball.mem_nhds hZa)] with w hw
    have hwS:w/(4:ℂ)∈s:=hw
    have hI:=jw_localLog_integrable ν b hb hM hBAE (w:=w/4)
      (by simpa [s,dist_zero_right] using mem_ball.mp hwS)
    have hRe:(∫a:ℂ,(Complex.log (1-b a*(w/4))).re∂ν)=(jwLocalAnalyticLog ν b (w/4)).re:=integral_re hI
    change (∫a,Real.log ‖1-conj a*w‖∂ν)=(jwLocalAnalyticLog ν b (w/4)).re
    rw [←hRe]
    apply integral_congr_ae
    exact ae_of_all _ fun a=>by
      change Real.log ‖1-conj a*w‖= (Complex.log (1-b a*(w/4))).re
      rw [Complex.log_re]
      have hEq:b a*(w/4)=conj a*w:=by unfold b;ring
      rw [hEq]
  exact (harmonicAt_congr_nhds hEq).mpr hF.harmonicAt_re

theorem jw_unitPotential_harmonicAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hB:∀a∈K,‖a‖≤τ){z:ℂ}(hz:‖z‖≤1)(hzK:z∉K):
    HarmonicAt (jwUnitPotential μ K) z:=
  (jw_unitCorrection_harmonicAt μ hK hτ hτU hB hz).sub
    (jwExteriorPotential_harmonicAt μ hK hzK)

theorem jw_unitCorrection_integrable (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hB:∀a∈K,‖a‖≤τ){z:ℂ}(hz:‖z‖≤1):
    IntegrableOn (fun a=>Real.log ‖1-conj a*z‖) K μ:=by
  apply Integrable.of_bound
    (Real.measurable_log.comp
      (measurable_const.sub (Complex.continuous_conj.measurable.mul_const z)).norm).aestronglyMeasurable
    (2*τ)
  filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
  have h:‖conj a*z‖≤τ:=by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg a)).trans (by simpa using hB a ha)
  rw [Real.norm_eq_abs]
  exact (jw_log_one_sub_small _ (h.trans (by linarith))).trans (by linarith)

theorem jw_unitPotential_eq_greenIntegral (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hB:∀a∈K,‖a‖≤τ){z:ℂ}(hz:‖z‖≤1)(hzK:z∉K):
    jwUnitPotential μ K z=∫a in K,jwUnitDiscGreen z a∂μ:=by
  unfold jwUnitPotential jwUnitLogCorrection jwExteriorPotential
  rw [←integral_sub (jw_unitCorrection_integrable μ hK hτ hτU hB hz)
    (jwExteriorLog_integrableOn μ hK hzK)]
  rfl

theorem jw_unitPotential_outer_zero (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hB:∀a∈K,‖a‖≤τ){z:ℂ}(hz:‖z‖=1):
    jwUnitPotential μ K z=0:=by
  have hOut:z∉K:=fun h=>by linarith [hB z h]
  rw [jw_unitPotential_eq_greenIntegral μ hK hτ hτU hB hz.le hOut]
  calc
    _=(∫a:ℂ in K,(0:ℝ)∂μ):=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      exact jwUnitDiscGreen_boundary hz (by linarith [hB a ha])
    _=0:=by simp

end Caloric.Actual
