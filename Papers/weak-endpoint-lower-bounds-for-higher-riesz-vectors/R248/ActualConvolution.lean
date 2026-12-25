import R248.ActualFourierCompat

/-! Actual Euclidean convolution for integrable physical inputs and
bounded integrable kernels: genuine Fubini Fourier multiplication, followed
by the verified L¹/L² compatibility without an external transform premise. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def convolution {d:ℕ} (k f:Space d → ℂ) (x:Space d):ℂ:=
  ∫ t,k t*f (x-t)

theorem convolution_prod_integrable {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f):
    Integrable (fun z:Space d×Space d=>k z.1*f (z.2-z.1)) ((volume:Measure (Space d)).prod volume):=by
  apply (integrable_prod_iff (by exact (show Measurable (fun z:Space d×Space d=>k z.1*f (z.2-z.1)) by
    exact (hkM.comp measurable_fst).mul (hfM.comp (by fun_prop))).aestronglyMeasurable)).2
  constructor
  · exact Eventually.of_forall (fun t=>(hf.comp_sub_right t).const_mul (k t))
  · have H:(fun t:Space d=>∫ x:Space d,‖k t*f (x-t)‖)=fun t=>‖k t‖*(∫ x:Space d,‖f x‖):=by
      funext t
      simp_rw [norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x:Space d=>‖f x‖) t]
    rw [H]
    exact hk.norm.mul_const _

theorem convolution_integrable {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f):
    Integrable (convolution k f):=(convolution_prod_integrable hk hkM hf hfM).integral_prod_right

theorem convolution_bound_of_kernel {d:ℕ} {k f:Space d → ℂ} {C:ℝ}
    (hC:∀ t,‖k t‖ ≤ C) (hf:Integrable f) (x:Space d):
    ‖convolution k f x‖ ≤ C*∫ y,‖f y‖:=by
  unfold convolution
  calc
    _ ≤ ∫ t,C*‖f (x-t)‖:=by
      apply norm_integral_le_of_norm_le ((hf.norm.comp_sub_left x).const_mul _)
      filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
    _=_:=by rw [integral_const_mul];congr 1;exact integral_sub_left_eq_self (fun y:Space d=>‖f y‖) volume x

theorem convolution_memLp_two {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f)
    {C:ℝ} (hC:∀ t,‖k t‖ ≤ C):
    MemLp (convolution k f) 2 volume :=by
  have hi:=convolution_integrable hk hkM hf hfM
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (C*∫ y,‖f y‖)).mono' (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (convolution_bound_of_kernel hC hf x) (norm_nonneg _)

theorem fourier_translate_integral {d:ℕ} (f:Space d → ℂ) (a ξ:Space d):
    𝓕 (fun x=>f (x-a)) ξ=Complex.exp ((-2*Real.pi*inner ℝ a ξ:ℝ)*Complex.I)*𝓕 f ξ:=by
  have H:=congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume:Measure (Space d)) (innerₗ (Space d)) f (-a)) ξ
  simp only [Real.fourierChar_apply,Circle.smul_def,smul_eq_mul,Real.fourierIntegral,
    innerₗ_apply,inner_neg_left,Function.comp_apply,sub_eq_add_neg] at H ⊢
  convert H using 2
  push_cast
  ring

theorem convolution_fourier {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f) (ξ:Space d):
    𝓕 (convolution k f) ξ=𝓕 k ξ*𝓕 f ξ:=by
  let w:Space d → ℂ:=fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hw:Continuous w:=by unfold w;fun_prop
  have hnorm:∀ x,‖w x‖=1:=by intro x;unfold w;rw [Complex.norm_exp];simp
  have hi:=convolution_prod_integrable hk hkM hf hfM
  have hip:Integrable (fun z:Space d×Space d=>w z.2*(k z.1*f (z.2-z.1))) (volume.prod volume):=
    hi.bdd_mul (hw.measurable.comp measurable_snd).aestronglyMeasurable ⟨1,fun z=>le_of_eq (hnorm _)⟩
  rw [Real.fourierIntegral_eq']
  simp only [smul_eq_mul,convolution]
  change (∫ x,w x*(∫ t,k t*f (x-t)))=_
  simp_rw [←integral_const_mul]
  rw [←integral_integral_swap hip]
  have H:(fun t:Space d=>∫ x,w x*(k t*f (x-t)))=
      fun t=>k t*(w t*𝓕 f ξ):=by
    funext t
    have H1:(fun x:Space d=>w x*(k t*f (x-t)))=fun x=>k t*(w x*f (x-t)):=by
      funext x;ring
    rw [H1,integral_const_mul]
    congr 1
    rw [←fourier_translate_integral f t ξ,Real.fourierIntegral_eq']
    rfl
  rw [H]
  simp_rw [←mul_assoc,integral_mul_const]
  congr 1
  rw [Real.fourierIntegral_eq']
  apply integral_congr_ae
  exact Eventually.of_forall fun t=>by change k t*w t=w t*k t;ring

theorem actual_convolution_eq_multiplier {d:ℕ} {k f:Space d → ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f)
    (hf2:MemLp f 2 volume) {C:ℝ} (hC:∀ t,‖k t‖ ≤ C)
    (hbd:∀ ξ,‖𝓕 k ξ‖ ≤ 1):
    ∃ hconv:MemLp (convolution k f) 2 volume,
      hconv.toLp (convolution k f)=(R493.actualFourierL2 d).symm
        (frequencyMultiply (𝓕 k)
          ((show Continuous (𝓕 k) from VectorFourier.fourierIntegral_continuous (L:=innerₗ (Space d)) Real.continuous_fourierChar continuous_inner hk).measurable)
          hbd (R493.actualFourierL2 d (hf2.toLp f))) :=by
  let hconv:=convolution_memLp_two hk hkM hf hfM hC
  refine ⟨hconv,?_⟩
  apply (R493.actualFourierL2 d).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [actualFourier_forward_ae (convolution_integrable hk hkM hf hfM) hconv,
    actualFourier_forward_ae hf hf2,frequencyMultiply_ae (𝓕 k) _ hbd (R493.actualFourierL2 d (hf2.toLp f))] with ξ h1 h2 h3
  rw [←h1,h3,←h2,convolution_fourier hk hkM hf hfM]

end
end R248.Actual
