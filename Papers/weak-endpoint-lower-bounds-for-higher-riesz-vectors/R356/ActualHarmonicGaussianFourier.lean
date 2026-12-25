import R356.ActualHarmonicGaussianTilt
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 3000000

def tiltedFormula {d:ℕ} (k:ℕ) (f:Space d→ℝ) (t:ℝ) (w:Space d) (z:ℂ):ℂ:=
  ((Real.pi/t)^((d:ℝ)/2):ℝ) * (z/(2*(t:ℂ)))^k * (f w:ℂ) *
    Complex.exp (z^2*(‖w‖:ℂ)^2/(4*(t:ℂ)))

lemma tilted_real_positive {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {t:ℝ} (ht:0<t) (w:Space d) {s:ℝ} (hs:0<s):
    tiltedGaussian f t w (s:ℂ)=tiltedFormula k f t w (s:ℂ):=by
  let a:Space d:=(s/(2*t)) • w
  have ha:0<s/(2*t):=by positivity
  have hSquare (x:Space d):-t*‖x‖^2+s*⟪w,x⟫_ℝ=
      s^2*‖w‖^2/(4*t)-t*‖x-a‖^2:=by
    rw [norm_sub_sq_real]
    unfold a
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha,real_inner_comm x w]
    field_simp [ht.ne']
    ring
  have hReal:(∫ x:Space d,f x*Real.exp (-t*‖x‖^2+s*⟪w,x⟫_ℝ))=
      (Real.pi/t)^((d:ℝ)/2)*(s/(2*t))^k*f w*Real.exp (s^2*‖w‖^2/(4*t)):=by
    simp_rw [hSquare,Real.exp_sub]
    have he:(fun x:Space d=>f x*(Real.exp (s^2*‖w‖^2/(4*t))/Real.exp (t*‖x-a‖^2)))=
      fun x=>Real.exp (s^2*‖w‖^2/(4*t))*(Real.exp (-t*‖x-a‖^2)*f x):=by
      funext x
      rw [show -t*‖x-a‖^2=-(t*‖x-a‖^2) by ring,Real.exp_neg]
      ring
    rw [he,integral_const_mul]
    have hShift:(∫ x:Space d,Real.exp (-t*‖x-a‖^2)*f x)=
        ∫ x:Space d,Real.exp (-t*‖x‖^2)*f (a+x):=by
      have H:=integral_add_left_eq_self (μ:=volume) (f:=fun x:Space d=>Real.exp (-t*‖x-a‖^2)*f x) a
      simpa using H.symm
    rw [hShift,harmonic_gaussian_mean hd hf a ht]
    unfold a
    rw [hf.1.scale _ ha]
    ring
  unfold tiltedGaussian tiltedFormula
  have hEq:(fun x=>tiltedIntegrand f t w (s:ℂ) x)=
      (fun x:Space d=>((f x*Real.exp (-t*‖x‖^2+s*⟪w,x⟫_ℝ):ℝ):ℂ)):=by
    funext x
    unfold tiltedIntegrand
    push_cast
    rfl
  rw [hEq,integral_complex_ofReal,hReal]
  push_cast
  rfl

/-- The true polynomial-weighted Gaussian Fourier transform, via a real
translation/mean-value identity and the complex analytic identity theorem. -/
theorem tilted_harmonic_formula {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {t:ℝ} (ht:0<t) (w:Space d):
    tiltedGaussian f t w=tiltedFormula k f t w:=by
  have hD:=tilted_differentiable hd hf.1 ht w
  have hA:AnalyticOnNhd ℂ (tiltedGaussian f t w) univ:=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hD
  have hB:AnalyticOnNhd ℂ (tiltedFormula k f t w) univ:=by
    apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
    unfold tiltedFormula
    fun_prop
  have hT:Tendsto (fun n:ℕ=>(fluxEps n:ℂ)) atTop (𝓝[≠] (0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n=>by simp [(fluxEps_pos n).ne'])⟩
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp fluxEps_tendsto
  have hF:∃ᶠ z in 𝓝[≠] (0:ℂ),tiltedGaussian f t w z=tiltedFormula k f t w z:=
    hT.frequently (Frequently.of_forall (fun n=>tilted_real_positive hd hf ht w (fluxEps_pos n)))
  exact hA.eq_of_frequently_eq hB hF

theorem harmonic_gaussian_fourier {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {t:ℝ} (ht:0<t) (w:Space d):
    𝓕 (fun x:Space d=>(f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2)) w=
      ((Real.pi/t)^((d:ℝ)/2):ℝ)*(-Complex.I*Real.pi/(t:ℂ))^k*(f w:ℂ)*
      Complex.exp (-(Real.pi:ℂ)^2*(‖w‖:ℂ)^2/(t:ℂ)):=by
  have h:=congrFun (tilted_harmonic_formula hd hf ht w) (-2*(Real.pi:ℂ)*Complex.I)
  have hF:𝓕 (fun x:Space d=>(f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2)) w=
      tiltedGaussian f t w (-2*(Real.pi:ℂ)*Complex.I):=by
    rw [Real.fourierIntegral_eq']
    unfold tiltedGaussian tiltedIntegrand
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change Complex.exp (↑(-2*Real.pi*⟪x,w⟫_ℝ)*Complex.I)*((f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2))=_
    rw [←mul_assoc,mul_comm _ (f x:ℂ),mul_assoc,←Complex.exp_add]
    congr 2
    rw [real_inner_comm x w]
    push_cast
    ring
  rw [hF,h,tiltedFormula]
  have htC:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  have he:((-2:ℂ)*(Real.pi:ℂ)*Complex.I)^2*(‖w‖:ℂ)^2/(4*(t:ℂ))=
      -(Real.pi:ℂ)^2*(‖w‖:ℂ)^2/(t:ℂ):=by
    rw [mul_pow,mul_pow,Complex.I_sq]
    field_simp [htC]
    ring
  rw [he]
  rw [show (-2*(Real.pi:ℂ)*Complex.I)/(2*(t:ℂ))=-Complex.I*Real.pi/(t:ℂ) by field_simp [htC];ring]

#print axioms harmonic_gaussian_fourier
end
end R356.Actual
