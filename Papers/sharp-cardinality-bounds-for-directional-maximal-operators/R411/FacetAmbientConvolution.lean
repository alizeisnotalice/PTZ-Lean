import R411.FacetRadialCutoff
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def facetAmbientConv {n : ℕ} (k : DVec n→ℂ) (f : DInput n) (x : DVec n) : ℂ :=
  ∫ t, k t * f (x-t)

lemma facetAmbientConv_prod_integrable {n : ℕ}     {k : DVec n→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (fun z : DVec n×DVec n=>k z.1*f (z.2-z.1))
      ((volume:Measure (DVec n)).prod volume) := by
  apply (integrable_prod_iff (by exact (show Measurable (fun z : DVec n×DVec n=>k z.1*f (z.2-z.1)) by
    exact (hkM.comp measurable_fst).mul (f.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable)).2
  constructor
  · filter_upwards with t
    have H0 : Integrable (translateSchwartz (-(t)) f : DVec n→ℂ) volume := (translateSchwartz (-(t)) f).integrable
    have H := H0.const_mul (k t)
    simpa only [translateSchwartz_apply,sub_eq_add_neg] using H
  · have H : (fun t : DVec n=>∫ x : DVec n, ‖k t*f (x-t)‖) =
      fun t=>‖k t‖*(∫ x : DVec n, ‖f x‖) := by
      funext t
      simp_rw [norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x : DVec n=>‖f x‖) (t)]
    rw [H]
    exact hk.norm.mul_const _

lemma facetAmbientConv_integrable {n : ℕ}     {k : DVec n→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (facetAmbientConv k f) :=
  (facetAmbientConv_prod_integrable hk hkM f).integral_prod_right

lemma facetAmbientConv_bound {n : ℕ} {k : DVec n→ℂ}
    (hk : Integrable k) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    ‖facetAmbientConv k f x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖ := by
  unfold facetAmbientConv
  calc
    _ ≤ ∫ t, SchwartzMap.seminorm ℝ 0 0 f * ‖k t‖ := by
      apply norm_integral_le_of_norm_le (hk.norm.const_mul _)
      filter_upwards with t
      rw [norm_mul,mul_comm (SchwartzMap.seminorm ℝ 0 0 f)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

lemma facetAmbientConv_memLp {n : ℕ}     {k : DVec n→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    MemLp (facetAmbientConv k f) 2 volume := by
  have hi := facetAmbientConv_integrable hk hkM f
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖)).mono'
    (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (facetAmbientConv_bound hk f x) (norm_nonneg _)

def facetAmbientSymbol {n : ℕ} (k : DVec n→ℂ) (hk : Integrable k) : ActualSymbol n where
  m ξ := 𝓕 k ξ
  C := ∫ t, ‖k t‖
  measurable := (show Continuous (𝓕 k) from VectorFourier.fourierIntegral_continuous
    (L:=innerₗ (DVec n)) Real.continuous_fourierChar continuous_inner hk).measurable
  bound ξ := by
    rw [Real.fourierIntegral_eq']
    apply norm_integral_le_of_norm_le hk.norm
    filter_upwards with t
    rw [norm_smul,Complex.norm_exp]
    simp

lemma facetAmbientConv_fourier {n : ℕ} {k : DVec n→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) (ξ : DVec n) :
    𝓕 (facetAmbientConv k f) ξ=(facetAmbientSymbol k hk).m ξ * 𝓕 (⇑f) ξ := by
  let w : DVec n→ℂ := fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hw : Continuous w := by unfold w; fun_prop
  have hnorm : ∀ x, ‖w x‖=1 := by intro x; unfold w; rw [Complex.norm_exp]; simp
  have hi := facetAmbientConv_prod_integrable hk hkM f
  have hip : Integrable (fun z : DVec n×DVec n=>w z.2*(k z.1*f (z.2-z.1))) (volume.prod volume) :=
    hi.bdd_mul (hw.measurable.comp measurable_snd).aestronglyMeasurable ⟨1,fun z=>le_of_eq (hnorm _)⟩
  rw [Real.fourierIntegral_eq']
  simp only [smul_eq_mul, facetAmbientConv]
  change (∫ x, w x * (∫ t, k t * f (x-t)))=_
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap hip]
  have H : (fun t : DVec n=>∫ x, w x * (k t*f (x-t))) =
      fun t=> k t * ((translationPhase (-(t))).m ξ * 𝓕 (⇑f) ξ) := by
    funext t
    have H1 : (fun x : DVec n=>w x*(k t*f (x-t))) =
        fun x=>k t*(w x*f (x-t)) := by funext x; ring
    rw [H1,integral_const_mul]
    congr 1
    rw [← translateFourier_integral (-(t)) f ξ,Real.fourierIntegral_eq']
    simp [w,sub_eq_add_neg,smul_eq_mul]
  rw [H]
  simp_rw [← mul_assoc,integral_mul_const]
  congr 1
  change (∫ t, k t*(translationPhase (-(t))).m ξ)=𝓕 k ξ
  rw [Real.fourierIntegral_eq']
  congr 1
  funext t
  simp only [translationPhase,inner_neg_left,RCLike.inner_apply,smul_eq_mul]
  rw [mul_comm (k t)]
  congr 2
  push_cast
  ring

/-- Genuine physical ambient convolution equals the actual L² multiplier
for every measurable integrable kernel (not only finite formal sums). -/
theorem facetAmbientConv_eq_multiplier {n : ℕ} {k : DVec n→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    (facetAmbientConv_memLp hk hkM f).toLp (facetAmbientConv k f)=
      actualFourierMultiplier (facetAmbientSymbol k hk) (schwartzEmbed n f) := by
  let F := SchwartzMap.fourierTransformCLM ℂ f
  have hF : MemLp (𝓕 (⇑f)) 2 volume := F.memLp 2 volume
  have hT : MemLp (𝓕 (facetAmbientConv k f)) 2 volume := by
    apply (hF.norm.const_mul (facetAmbientSymbol k hk).C).of_le
    · rw [show 𝓕 (facetAmbientConv k f) =
        fun ξ=>(facetAmbientSymbol k hk).m ξ*𝓕 (⇑f) ξ from funext (facetAmbientConv_fourier hk hkM f)]
      exact ((facetAmbientSymbol k hk).measurable.mul F.continuous.measurable).aestronglyMeasurable
    · filter_upwards with ξ
      rw [facetAmbientConv_fourier hk hkM f ξ,norm_mul]
      refine (mul_le_mul_of_nonneg_right ((facetAmbientSymbol k hk).bound ξ) (norm_nonneg _)).trans ?_
      exact le_abs_self _
  apply (actualFourierL2 n).injective
  rw [actualFourierL2_eq_integral (facetAmbientConv_integrable hk hkM f)
    (facetAmbientConv_memLp hk hkM f) hT]
  apply Lp.ext
  filter_upwards [hT.coeFn_toLp, actualFourierMultiplier_freq_ae (facetAmbientSymbol k hk)
    (schwartzEmbed n f), show (actualFourierL2 n (schwartzEmbed n f) : DVec n→ℂ)=ᵐ[volume] F by
      rw [actualFourierL2_on_schwartz]; exact F.coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1,h2,h3]
  exact facetAmbientConv_fourier hk hkM f ξ

end
end R411
