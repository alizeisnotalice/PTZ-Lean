import R411.LineConvolution
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma cosine_laplace (ε b : ℝ) (he : 0<ε) :
    (∫ t in Ioi (0:ℝ), Real.exp (-ε*t)*Real.cos (b*t)) = ε/(ε^2+b^2) := by
  let a : ℂ := -ε+Complex.I*b
  have ha : a.re<0 := by simp [a]; linarith
  have H := integral_re (integrableOn_exp_mul_complex_Ioi ha 0)
  have HF := integral_exp_mul_complex_Ioi ha 0
  rw [HF] at H
  have h1 : (fun t : ℝ => RCLike.re (Complex.exp (a*t))) =
      fun t=>Real.exp (-ε*t)*Real.cos (b*t) := by
    funext t
    change (Complex.exp (a*t)).re=_
    simp [Complex.exp_re,a,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]
  rw [h1] at H
  rw [H]
  change (-Complex.exp (a*(0:ℝ))/a).re=_
  simp [a,Complex.div_re,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

lemma integral_cos_frequency (b t : ℝ) (hb : 0≤b) (ht : t≠0) :
    (∫ s in Icc (0:ℝ) b, Real.cos (s*t))=Real.sin (b*t)/t := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb]
  simp_rw [mul_comm _ t]
  rw [intervalIntegral.integral_comp_mul_left Real.cos ht,integral_cos]
  simp [div_eq_mul_inv,mul_comm]

lemma integral_arctan_scaled (ε b : ℝ) (he : 0<ε) (hb : 0≤b) :
    (∫ s in Icc (0:ℝ) b, ε/(ε^2+s^2))=Real.arctan (b/ε) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb]
  have H : (fun s : ℝ=> deriv (fun y : ℝ=>Real.arctan (y/ε)) s)=
      fun s=> ε/(ε^2+s^2) := by
    funext s
    have hd := (Real.hasDerivAt_arctan (s/ε)).comp s
      ((hasDerivAt_id s).div_const ε)
    change HasDerivAt (fun y : ℝ=>Real.arctan (y/ε)) _ s at hd
    rw [hd.deriv]
    field_simp [he.ne', show ε^2+s^2≠0 by positivity]
    ring
  rw [← H]
  rw [intervalIntegral.integral_deriv_eq_sub' (fun y : ℝ=>Real.arctan (y/ε)) rfl]
  · simp
  · intro s _
    exact ((Real.hasDerivAt_arctan (s/ε)).comp s ((hasDerivAt_id s).div_const ε)).differentiableAt
  · change ContinuousOn (fun s => deriv (fun y : ℝ=>Real.arctan (y/ε)) s) _
    rw [H]
    apply Continuous.continuousOn
    exact continuous_const.div (by fun_prop) (fun x=>by positivity)

def abelSin (ε b : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), Real.exp (-ε*t)*Real.sin (b*t)/t

lemma abelSin_integrable (ε b : ℝ) (he : 0<ε) :
    IntegrableOn (fun t=>Real.exp (-ε*t)*Real.sin (b*t)/t) (Ioi (0:ℝ)) := by
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).mul_const |b|).mono'
    (by exact ((by fun_prop : Measurable (fun t : ℝ=>Real.exp (-ε*t)*Real.sin (b*t))).div measurable_id).aestronglyMeasurable)
  have H : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), 0<t :=
    ae_restrict_mem measurableSet_Ioi
  filter_upwards [H] with t ht
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos ht]
  apply (div_le_iff₀ ht).2
  calc
    Real.exp (-ε*t)*|Real.sin (b*t)| ≤ Real.exp (-ε*t)*|b*t| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_pos _).le
    _ = _ := by rw [abs_mul,abs_of_pos ht]; ring

lemma abelSin_nonneg (ε b : ℝ) (he : 0<ε) (hb : 0≤b) : abelSin ε b=Real.arctan (b/ε) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let ν := (volume:Measure ℝ).restrict (Icc 0 b)
  have hi : Integrable (fun z : ℝ×ℝ=>Real.exp (-ε*z.1)*Real.cos (z.2*z.1)) (μ.prod ν) := by
    have H : Integrable (fun z : ℝ×ℝ=>Real.exp (-ε*z.1)*(1:ℝ)) (μ.prod ν) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).mul_prod (integrable_const 1)
    apply H.mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_one]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le).trans_eq (mul_one _)
  have h1 : abelSin ε b = ∫ t, ∫ s, Real.exp (-ε*t)*Real.cos (s*t) ∂ν ∂μ := by
    unfold abelSin
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [integral_const_mul]
    change Real.exp (-ε*t)*Real.sin (b*t)/t=Real.exp (-ε*t)*(∫ s in Icc (0:ℝ) b, Real.cos (s*t))
    rw [integral_cos_frequency b t hb (ne_of_gt ht)]
    ring
  rw [h1,integral_integral_swap hi]
  have H : (fun s : ℝ=> ∫ t, Real.exp (-ε*t)*Real.cos (s*t) ∂μ) =
      fun s => ε/(ε^2+s^2) := by
    funext s
    exact cosine_laplace ε s he
  rw [H]
  exact integral_arctan_scaled ε b he hb

/-- Elementary Abel sine evaluation proved by true Laplace Fubini. -/
theorem abelSin_eq_arctan (ε b : ℝ) (he : 0<ε) : abelSin ε b=Real.arctan (b/ε) := by
  by_cases hb : 0≤b
  · exact abelSin_nonneg ε b he hb
  · have H : abelSin ε (-b)= -abelSin ε b := by
      unfold abelSin
      rw [← integral_neg]
      congr 1
      funext t
      rw [show (-b)*t=-(b*t) by ring,Real.sin_neg,mul_neg,neg_div]
    rw [abelSin_nonneg ε (-b) he (by linarith),neg_div,Real.arctan_neg] at H
    linarith

end
end R411
