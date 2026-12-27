import Caloric.ActualJWRadialFlux

/-! On an actual smooth radial Green level, the signed Cauchy
flux equals the positive normal-gradient flux. The equality is
local algebra from real directional stationarity and positivity of
the radial derivative. It is not a target-equivalent orientation
premise. The actual angular log derivative then yields exactly the
level-height correction in JW's Green one-form. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_radial_level_cauchy_flux_pointwise
    (G:ℂ→ℝ)(C:ℂ→ℂ)(c:ℂ)(ρ:ℝ→ℝ)(hρ:ContDiff ℝ 2 ρ)
    (hPos:∀θ,0<ρ θ)(h:ℝ)
    (hLevel:∀θ,G (jwRadialGraph c ρ θ)=h)
    (hG:∀θ,HasFDerivAt G (jwReForm (C (jwRadialGraph c ρ θ))) (jwRadialGraph c ρ θ))
    (hRad:∀θ,0<(C (jwRadialGraph c ρ θ)*circleMap 0 1 θ).re)
    (θ:ℝ):
    (C (jwRadialGraph c ρ θ)*deriv (jwRadialGraph c ρ) θ).im=
      ‖C (jwRadialGraph c ρ θ)‖*‖deriv (jwRadialGraph c ρ) θ‖:=by
  let P:=jwRadialGraph c ρ
  let e:=circleMap 0 1 θ
  let q:=C (P θ)*e
  let v:=C (P θ)*deriv P θ
  have hPD:HasDerivAt P (deriv P θ) θ:=
    ((jwRadialGraph_contDiff (c:=c) hρ).differentiable (by norm_num) θ).hasDerivAt
  have hGD:= (hG θ).comp_hasDerivAt θ hPD
  have hZero:HasDerivAt (G∘P) 0 θ:=by
    have hEq:G∘P=(fun _:ℝ=>h):=funext hLevel
    rw [hEq]
    exact hasDerivAt_const θ h
  have hRe:v.re=0:=by
    have hh:=hGD.unique hZero
    rw [jwReForm_apply,mul_comm] at hh
    exact hh
  have hE:v=q*(((deriv ρ θ:ℝ):ℂ)+((ρ θ:ℝ):ℂ)*I):=by
    have he:e≠0:=jwAngleUnit_ne θ
    have hh:=jwRadialGraph_radial_quotient c ρ θ
    rw [←(jwRadialGraph_hasDerivAt (c:=c) hρ θ).deriv] at hh
    change deriv P θ/e=((deriv ρ θ:ℝ):ℂ)+(ρ θ:ℂ)*I at hh
    rw [←hh]
    dsimp [v,q]
    field_simp
  have hQr:0<q.re:=hRad θ
  have hRe':q.re*deriv ρ θ-q.im*ρ θ=0:=by
    rw [hE] at hRe
    simpa only [Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add] using hRe
  have hIm:v.im=q.re*ρ θ+q.im*deriv ρ θ:=by
    rw [hE]
    simp only [Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add]
  have hImProd:q.re*v.im=ρ θ*(q.re^2+q.im^2):=by
    rw [hIm]
    nlinarith [congrArg (fun t:ℝ=>t*q.im) hRe']
  have hProdPos:0<q.re*v.im:=by
    rw [hImProd]
    exact mul_pos (hPos θ) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hQr) (sq_nonneg _))
  have hvIm:0<v.im:=pos_of_mul_pos_right hProdPos hQr.le
  have hv:v=v.im*I:=by
    apply Complex.ext
    · simp [hRe]
    · simp
  calc
    v.im=‖v‖:=by
      conv_rhs => rw [hv,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hvIm.le]
    _=_:=norm_mul _ _

def jwRadialEntropy (C:ℂ→ℂ)(P:ℝ→ℂ):ℝ:=
  ∫ θ in (0:ℝ)..2*π,Real.log ‖C (P θ)‖*(C (P θ)*deriv P θ).im

def jwRadialGreenIntegral (G:ℂ→ℝ)(C H:ℂ→ℂ)(P:ℝ→ℂ):ℝ:=
  ∫ θ in (0:ℝ)..2*π,
    jwGreenOneForm G (fun z=>Real.log ‖C z‖) C H (P θ) (deriv P θ)

/-- Exact entropy plus level-height contour identity, on an actual
periodic regular radial level. The source Green form is the
actual one-form already proved closed off critical points. -/
theorem jw_actual_radial_green_entropy (G:ℂ→ℝ)(C C₁:ℂ→ℂ)(P:ℝ→ℂ)
    (hP:ContDiff ℝ 2 P)(hPer:Function.Periodic P (2*π))(h:ℝ)
    (hLevel:∀θ,G (P θ)=h)
    (hC:∀θ,HasDerivAt C (C₁ (P θ)) (P θ))(hC₁:Continuous (C₁∘P))
    (hRad:∀θ,0<(C (P θ)*circleMap 0 1 θ).re):
    jwRadialGreenIntegral G C (fun z=>C₁ z/C z) P=
      jwRadialEntropy C P+2*π*h:=by
  have hCC:Continuous (C∘P):=continuous_iff_continuousAt.mpr (fun θ=>
    (hC θ).continuousAt.comp (hP.continuous.continuousAt))
  have hNe (θ:ℝ):C (P θ)≠0:=by
    intro hz
    have hh:=hRad θ
    rw [hz,zero_mul,Complex.zero_re] at hh
    exact lt_irrefl _ hh
  have hLog:Continuous (fun θ=>Real.log ‖C (P θ)‖):=
    hCC.norm.log (fun θ=>norm_ne_zero_iff.mpr (hNe θ))
  have hEnt:Continuous (fun θ=>Real.log ‖C (P θ)‖*(C (P θ)*deriv P θ).im):=
    hLog.mul (Complex.continuous_im.comp (hCC.mul (hP.continuous_deriv (by norm_num))))
  have hInt:Continuous (fun θ=>(C₁ (P θ)/C (P θ)*deriv P θ).im):=
    Complex.continuous_im.comp ((hC₁.div hCC hNe).mul (hP.continuous_deriv (by norm_num)))
  unfold jwRadialGreenIntegral jwRadialEntropy
  simp_rw [jwGreenOneForm_apply,hLevel]
  have hTerm:IntervalIntegrable (fun θ=>h*(C₁ (P θ)/C (P θ)*deriv P θ).im)
      volume 0 (2*π):=(continuous_const.mul hInt).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hEnt.intervalIntegrable _ _) hTerm,
    intervalIntegral.integral_const_mul,
    jw_actual_radial_cauchy_logDeriv_integral C C₁ P hP hPer hC hC₁ hRad]
  ring

theorem jw_actual_radial_entropy_upper (C:ℂ→ℂ)(P:ℝ→ℂ)
    (hP:ContDiff ℝ 2 P)(hC:Continuous (C∘P))
    (hN:∀θ,C (P θ)≠0)(hFlux:∀θ,0≤(C (P θ)*deriv P θ).im)
    {B:ℝ}(hB:0<B)(hBound:∀θ,‖C (P θ)‖≤B):
    jwRadialEntropy C P≤Real.log B*jwRadialFlux C P:=by
  have hLog:Continuous (fun θ=>Real.log ‖C (P θ)‖):=
    hC.norm.log (fun θ=>norm_ne_zero_iff.mpr (hN θ))
  have hF:Continuous (fun θ=>(C (P θ)*deriv P θ).im):=
    Complex.continuous_im.comp (hC.mul (hP.continuous_deriv (by norm_num)))
  unfold jwRadialEntropy jwRadialFlux
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hLog.mul hF).intervalIntegrable _ _) ((continuous_const.mul hF).intervalIntegrable _ _)
  intro θ _
  exact mul_le_mul_of_nonneg_right (Real.log_le_log (norm_pos_iff.mpr (hN θ)) (hBound θ)) (hFlux θ)

end Caloric.Actual
