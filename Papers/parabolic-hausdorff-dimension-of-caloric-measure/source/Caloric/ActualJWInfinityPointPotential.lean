import Caloric.ActualJWLocalAnalyticLog
import Caloric.ActualJWGreenBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A genuine point-minus-equilibrium potential in the chart at
infinity, including the true removable singularity at chart zero.
The logarithmic growth terms cancel because the actual carrier
measure is a normalized probability. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

def jwInfinityPointPotential (μ:Measure ℂ)(K:Set ℂ)(y w:ℂ):ℝ:=
  if w=0 then 0 else Real.log ‖w⁻¹-y‖-jwExteriorPotential μ K w⁻¹

theorem jw_inverse_log_factor {w a:ℂ}(hw:w≠0)(ha:‖a*w‖≤1/2):
    Real.log ‖w⁻¹-a‖=Real.log ‖w⁻¹‖+Real.log ‖1-a*w‖:=by
  have h:=jw_localLog_denominator ha
  have hNe:1-a*w≠0:=Complex.slitPlane_ne_zero h.1
  have hFac:w⁻¹-a=w⁻¹*(1-a*w):=by
    field_simp [hw] <;> ring
  rw [hFac,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (inv_ne_zero hw))
    (norm_ne_zero_iff.mpr hNe)]

theorem jw_inverse_log_integral_factor (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    {M:ℝ}(hM:0≤M)(hB:∀a∈K,‖a‖≤M)
    {w:ℂ}(hw:w≠0)(hW:‖w‖<1/(2*(M+1))):
    jwExteriorPotential μ K w⁻¹=Real.log ‖w⁻¹‖+
      (jwLocalAnalyticLog (μ.restrict K) id w).re:=by
  let ν:=μ.restrict K
  have hν:ν=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  have hBAE:∀ᵐa∂ν,‖(id:ℂ→ℂ) a‖≤M:=
    (ae_restrict_mem (μ:=μ) hK.measurableSet).mono hB
  have hI:=jw_localLog_integrable ν id measurable_id hM hBAE hW
  have hRe:Integrable (fun a=>Real.log ‖1-a*w‖) ν:=by
    have H:Integrable (fun a:ℂ=>(Complex.log (1-a*w)).re) ν:=Complex.reCLM.integrable_comp hI
    simpa only [Complex.log_re] using H
  unfold jwExteriorPotential
  change (∫a,jwExteriorLog w⁻¹ a∂ν)=_
  calc
    _=∫a,Real.log ‖w⁻¹‖+Real.log ‖1-a*w‖∂ν:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      exact jw_inverse_log_factor hw (jw_localLog_product_le hM (hB a ha) hW)
    _=(∫a,Real.log ‖w⁻¹‖∂ν)+(∫a,Real.log ‖1-a*w‖∂ν):=
      integral_add (integrable_const _) hRe
    _=_:=by
      have hEq:(∫a,Real.log ‖1-a*w‖∂ν)=(jwLocalAnalyticLog ν id w).re:=by
        have H:(∫a,(Complex.log (1-a*w)).re∂ν)=(jwLocalAnalyticLog ν id w).re:=integral_re hI
        simpa only [Complex.log_re] using H
      have hConst:(∫a:ℂ,Real.log ‖w⁻¹‖∂ν)=Real.log ‖w⁻¹‖:=by
        rw [hν,integral_const]
        simp
      rw [hEq,hConst]

theorem jw_infinity_point_harmonic_zero (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)(y:ℂ):
    HarmonicAt (jwInfinityPointPotential μ K y) 0:=by
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:ℂ)
  let M:=max (max R ‖y‖) 0
  have hM:0≤M:=le_max_right _ _
  have hB:∀a∈K,‖a‖≤M:=by
    intro a ha
    have h:‖a‖≤R:=by simpa [dist_zero_right] using mem_closedBall.mp (hR ha)
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hyM:‖y‖≤M:=(le_max_right _ _).trans (le_max_left _ _)
  have hBAE:∀ᵐa∂μ.restrict K,‖(id:ℂ→ℂ) a‖≤M:=
    (ae_restrict_mem (μ:=μ) hK.measurableSet).mono hB
  have hL:=jw_localLog_analyticAt_zero (μ.restrict K) id measurable_id hM hBAE
  have hY:AnalyticAt ℂ (fun w:ℂ=>1-y*w) 0:=by fun_prop
  have hSlit:1-y*(0:ℂ)∈Complex.slitPlane:=by simp
  have hAn:AnalyticAt ℂ (fun w:ℂ=>Complex.log (1-y*w)-jwLocalAnalyticLog (μ.restrict K) id w) 0:=
    (hY.clog hSlit).sub hL
  have hEq:(jwInfinityPointPotential μ K y)=ᶠ[𝓝 (0:ℂ)]
      (fun w=>(Complex.log (1-y*w)-jwLocalAnalyticLog (μ.restrict K) id w).re):=by
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0<1/(2*(M+1)) by positivity)] with w hw
    have hW:‖w‖<1/(2*(M+1)):=by simpa [dist_zero_right] using mem_ball.mp hw
    by_cases he:w=0
    · subst w
      simp [jwInfinityPointPotential,jwLocalAnalyticLog]
    · rw [jwInfinityPointPotential,if_neg he,
        jw_inverse_log_factor he (jw_localLog_product_le hM hyM hW),
        jw_inverse_log_integral_factor μ hK hμ hM hB he hW,
        Complex.sub_re,Complex.log_re]
      ring
  exact (harmonicAt_congr_nhds hEq).mpr hAn.harmonicAt_re

/-- At every genuine nonzero point of the inversion chart, use the
local holomorphic primitive of the actual exterior potential itself
and of log|z-y|. Composition is analytic without any global branch or
simply connectedness premise. -/
theorem jw_infinity_point_harmonic_nonzero (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){y:ℂ}(hy:y∈K){w:ℂ}(hw:w≠0)(hOut:w⁻¹∉K):
    HarmonicAt (jwInfinityPointPotential μ K y) w:=by
  have hInv:AnalyticAt ℂ (fun v:ℂ=>v⁻¹) w:=analyticAt_inv hw
  obtain ⟨F,hF,hEq⟩:=jwExteriorPotential_local_primitive μ hK hOut
  have hAn:AnalyticAt ℂ (fun v:ℂ=>F v⁻¹) w:=hF.comp hInv
  have hEq':(fun v:ℂ=>jwExteriorPotential μ K v⁻¹)=ᶠ[𝓝 w](fun v=>(F v⁻¹).re):=
    hInv.continuousAt.tendsto hEq
  have hPH:HarmonicAt (fun v:ℂ=>jwExteriorPotential μ K v⁻¹) w:=
    (harmonicAt_congr_nhds hEq').mpr hAn.harmonicAt_re
  have hY:AnalyticAt ℂ (fun v:ℂ=>v⁻¹-y) w:=hInv.sub analyticAt_const
  have hNe:w⁻¹-y≠0:=sub_ne_zero.mpr (fun he=>hOut (he.symm ▸ hy))
  have hLog:=hY.harmonicAt_log_norm hNe
  have hEqH:jwInfinityPointPotential μ K y=ᶠ[𝓝 w]
    (fun v=>Real.log ‖v⁻¹-y‖-jwExteriorPotential μ K v⁻¹):=by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
    have hNe:v≠0:=hv
    simp [jwInfinityPointPotential,hNe]
  exact (harmonicAt_congr_nhds hEqH).mpr (hLog.sub hPH)

end Caloric.Actual
