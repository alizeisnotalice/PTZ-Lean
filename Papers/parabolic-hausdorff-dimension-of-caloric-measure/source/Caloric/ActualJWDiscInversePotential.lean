import Caloric.ActualJWBoundaryMeanBounds
import Caloric.ActualJWLocalAnalyticLog

/-! The mass-subtracted actual interior-piece log potential is
harmonic in the inversion disk including the removable center.
The logarithmic growth cancellation uses the genuine finite mass,
not an implicitly normalized probability. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

def jwDiscInversion (c:ℂ)(r:ℝ)(w:ℂ):ℂ:=c+((r:ℂ)^2)/w

theorem jwDiscInversion_norm (c:ℂ)(r:ℝ)(w:ℂ):
    ‖jwDiscInversion c r w-c‖=r^2/‖w‖:=by
  unfold jwDiscInversion
  rw [add_sub_cancel_left,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem jwDiscInversion_analyticAt (c:ℂ)(r:ℝ){w:ℂ}(hw:w≠0):
    AnalyticAt ℂ (jwDiscInversion c r) w:=analyticAt_const.add
      (analyticAt_const.div analyticAt_id hw)

theorem jwDiscInversion_circle (c:ℂ){r:ℝ}(hr:0<r){w:ℂ}(hw:‖w‖=r):
    jwDiscInversion c r w=c+conj w:=by
  have hNe:w≠0:=norm_ne_zero_iff.mp (by rw [hw];exact hr.ne')
  unfold jwDiscInversion
  have hN:((r:ℂ)^2)=conj w*w:=by
    rw [Complex.conj_mul',hw]
  rw [hN,mul_div_cancel_right₀ _ hNe]

def jwDiscInversePotential (μ:Measure ℂ)(A:Set ℂ)(c:ℂ)(r:ℝ)(w:ℂ):ℝ:=
  if w=0 then 0 else jwExteriorPotential μ A (jwDiscInversion c r w)-
    (μ A).toReal*Real.log ‖jwDiscInversion c r w-c‖

theorem jwDiscInverse_log_factor (c a:ℂ){r:ℝ}(hr:0<r){w:ℂ}
    (hw:w≠0)(hSmall:‖((a-c)/(r:ℂ)^2)*w‖≤1/2):
    jwExteriorLog (jwDiscInversion c r w) a=
      Real.log ‖jwDiscInversion c r w-c‖+Real.log ‖1-((a-c)/(r:ℂ)^2)*w‖:=by
  have hNe:((r:ℂ)^2)/w≠0:=div_ne_zero (pow_ne_zero _ (by exact_mod_cast hr.ne')) hw
  have hNe':1-((a-c)/(r:ℂ)^2)*w≠0:=
    slitPlane_ne_zero (jw_localLog_denominator hSmall).1
  have hFac:jwDiscInversion c r w-a=
      (((r:ℂ)^2)/w)*(1-((a-c)/(r:ℂ)^2)*w):=by
    unfold jwDiscInversion
    field_simp [hw,show (r:ℂ)≠0 by exact_mod_cast hr.ne'] <;> ring
  unfold jwExteriorLog
  rw [hFac,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hNe) (norm_ne_zero_iff.mpr hNe')]
  unfold jwDiscInversion
  rw [add_sub_cancel_left]

theorem jwDiscInversePotential_harmonic_zero (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A:Set ℂ}(hA:IsCompact A)(c:ℂ){r:ℝ}(hr:0<r)
    (hInside:∀a∈A,‖a-c‖≤r):
    HarmonicAt (jwDiscInversePotential μ A c r) 0:=by
  let b:ℂ→ℂ:=fun a=>(a-c)/(r:ℂ)^2
  let M:ℝ:=r⁻¹
  let ν:=μ.restrict A
  have hM:0≤M:=inv_nonneg.mpr hr.le
  have hb:Measurable b:=(measurable_id.sub_const c).div_const _
  have hBAE:∀ᵐa∂ν,‖b a‖≤M:=by
    filter_upwards [ae_restrict_mem hA.measurableSet] with a ha
    unfold b M
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    have he:r⁻¹*r^2=r:=by field_simp [hr.ne']
    rw [he]
    exact hInside a ha
  have hL:=jw_localLog_analyticAt_zero ν b hb hM hBAE
  have hEq:jwDiscInversePotential μ A c r=ᶠ[𝓝 (0:ℂ)]
      (fun w=>(jwLocalAnalyticLog ν b w).re):=by
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0<1/(2*(M+1)) by positivity)] with w hw
    have hW:‖w‖<1/(2*(M+1)):=by simpa [dist_zero_right] using hw
    by_cases hZ:w=0
    · subst w; simp [jwDiscInversePotential,jwLocalAnalyticLog]
    · have hI:=jw_localLog_integrable ν b hb hM hBAE hW
      have hRe:Integrable (fun a=>Real.log ‖1-b a*w‖) ν:=by
        have H:=Complex.reCLM.integrable_comp hI
        change Integrable (fun a=>(Complex.log (1-b a*w)).re) ν at H
        simpa only [Complex.log_re] using H
      have hSmall:∀ᵐa∂ν,‖b a*w‖≤1/2:=hBAE.mono (fun a ha=>jw_localLog_product_le hM ha hW)
      have hFac:(∫a in A,jwExteriorLog (jwDiscInversion c r w) a∂μ)=
          ∫a in A,Real.log ‖jwDiscInversion c r w-c‖+Real.log ‖1-b a*w‖∂μ:=by
        apply integral_congr_ae
        filter_upwards [hSmall] with a ha
        exact jwDiscInverse_log_factor c a hr hZ ha
      rw [jwDiscInversePotential,if_neg hZ,jwExteriorPotential,hFac,
        integral_add (integrable_const _) hRe,setIntegral_const,smul_eq_mul,Measure.real]
      have hEq:(∫a,Real.log ‖1-b a*w‖∂ν)=(jwLocalAnalyticLog ν b w).re:=by
        have he:=integral_re hI
        change (∫a,(Complex.log (1-b a*w)).re∂ν)=(jwLocalAnalyticLog ν b w).re at he
        simpa only [Complex.log_re] using he
      change (μ A).toReal*Real.log ‖jwDiscInversion c r w-c‖+
        (∫a,Real.log ‖1-b a*w‖∂ν)-(μ A).toReal*Real.log ‖jwDiscInversion c r w-c‖=_
      rw [hEq]
      ring
  exact (harmonicAt_congr_nhds hEq).mpr hL.harmonicAt_re

theorem jwDiscInversePotential_harmonic_interior (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A:Set ℂ}(hA:IsCompact A)(c:ℂ){r:ℝ}(hr:0<r)
    (hInside:∀a∈A,‖a-c‖≤r):
    HarmonicOnNhd (jwDiscInversePotential μ A c r) (ball 0 r):=by
  intro w hw
  by_cases hW:w=0
  · subst w
    exact jwDiscInversePotential_harmonic_zero μ hA c hr hInside
  have hwR:‖w‖<r:=by simpa [mem_ball,dist_zero_right] using hw
  have hwPos:0<‖w‖:=norm_pos_iff.mpr hW
  have hDist:r<‖jwDiscInversion c r w-c‖:=by
    rw [jwDiscInversion_norm]
    apply (lt_div_iff₀ hwPos).2
    nlinarith [mul_pos hr (sub_pos.mpr hwR)]
  have hOff:jwDiscInversion c r w∉A:=fun h=>hDist.not_ge (hInside _ h)
  have hT:=jwDiscInversion_analyticAt c r hW
  obtain ⟨F,hF,hEq⟩:=jwExteriorPotential_local_primitive μ hA hOff
  have hFC:AnalyticAt ℂ (F∘jwDiscInversion c r) w:=hF.comp hT
  have hP:HarmonicAt (jwExteriorPotential μ A∘jwDiscInversion c r) w:=
    (harmonicAt_congr_nhds (hT.continuousAt.tendsto hEq)).mpr hFC.harmonicAt_re
  have hLog:= (hT.sub analyticAt_const).harmonicAt_log_norm
    (norm_ne_zero_iff.mp (ne_of_gt (hr.trans hDist)))
  have hDiff:HarmonicAt (fun u=>jwExteriorPotential μ A (jwDiscInversion c r u)-
    (μ A).toReal*Real.log ‖jwDiscInversion c r u-c‖) w:=
    hP.sub (hLog.const_smul (c:=(μ A).toReal))
  have hE:jwDiscInversePotential μ A c r=ᶠ[𝓝 w]
      (fun u=>jwExteriorPotential μ A (jwDiscInversion c r u)-
        (μ A).toReal*Real.log ‖jwDiscInversion c r u-c‖):=by
    filter_upwards [isOpen_compl_singleton.mem_nhds hW] with u hu
    simp [jwDiscInversePotential,show u≠0 from hu]
  exact (harmonicAt_congr_nhds hE).mpr hDiff

end Caloric.Actual
