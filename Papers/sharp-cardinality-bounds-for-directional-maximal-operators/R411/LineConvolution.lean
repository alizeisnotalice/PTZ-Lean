import R411.FourierIntegralBridge
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def actualLineConv {n : ℕ} (v : DVec n) (k : ℝ→ℂ) (f : DInput n) (x : DVec n) : ℂ :=
  ∫ t, k t * f (x-t•v)

lemma actualLineConv_prod_integrable {n : ℕ} (v : DVec n)
    {k : ℝ→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (fun z : ℝ×DVec n=>k z.1*f (z.2-z.1•v))
      ((volume:Measure ℝ).prod volume) := by
  apply (integrable_prod_iff (by exact (show Measurable (fun z : ℝ×DVec n=>k z.1*f (z.2-z.1•v)) by
    exact (hkM.comp measurable_fst).mul (f.continuous.measurable.comp (by fun_prop))).aestronglyMeasurable)).2
  constructor
  · filter_upwards with t
    have H0 : Integrable (translateSchwartz (-(t•v)) f : DVec n→ℂ) volume := (translateSchwartz (-(t•v)) f).integrable
    have H := H0.const_mul (k t)
    simpa only [translateSchwartz_apply,sub_eq_add_neg] using H
  · have H : (fun t : ℝ=>∫ x : DVec n, ‖k t*f (x-t•v)‖) =
      fun t=>‖k t‖*(∫ x : DVec n, ‖f x‖) := by
      funext t
      simp_rw [norm_mul,integral_const_mul]
      rw [integral_sub_right_eq_self (fun x : DVec n=>‖f x‖) (t•v)]
    rw [H]
    exact hk.norm.mul_const _

lemma actualLineConv_integrable {n : ℕ} (v : DVec n)
    {k : ℝ→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    Integrable (actualLineConv v k f) :=
  (actualLineConv_prod_integrable v hk hkM f).integral_prod_right

lemma actualLineConv_bound {n : ℕ} (v : DVec n) {k : ℝ→ℂ}
    (hk : Integrable k) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    ‖actualLineConv v k f x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖ := by
  unfold actualLineConv
  calc
    _ ≤ ∫ t, SchwartzMap.seminorm ℝ 0 0 f * ‖k t‖ := by
      apply norm_integral_le_of_norm_le (hk.norm.const_mul _)
      filter_upwards with t
      rw [norm_mul,mul_comm (SchwartzMap.seminorm ℝ 0 0 f)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ f _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

lemma actualLineConv_memLp {n : ℕ} (v : DVec n)
    {k : ℝ→ℂ} (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    MemLp (actualLineConv v k f) 2 volume := by
  have hi := actualLineConv_integrable v hk hkM f
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 f * ∫ t, ‖k t‖)).mono'
    (hi.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (actualLineConv_bound v hk f x) (norm_nonneg _)

def lineConvSymbol {n : ℕ} (v : DVec n) (k : ℝ→ℂ) (hk : Integrable k) : ActualSymbol n where
  m ξ := 𝓕 k (inner ℝ v ξ)
  C := ∫ t, ‖k t‖
  measurable := (VectorFourier.fourierIntegral_continuous
    (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hk).measurable.comp
      (continuous_const.inner continuous_id).measurable
  bound ξ := by
    rw [Real.fourierIntegral_eq']
    apply norm_integral_le_of_norm_le hk.norm
    filter_upwards with t
    rw [norm_smul,Complex.norm_exp]
    simp

lemma actualLineConv_fourier {n : ℕ} (v : DVec n) {k : ℝ→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) (ξ : DVec n) :
    𝓕 (actualLineConv v k f) ξ=(lineConvSymbol v k hk).m ξ * 𝓕 (⇑f) ξ := by
  let w : DVec n→ℂ := fun x=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)
  have hw : Continuous w := by unfold w; fun_prop
  have hnorm : ∀ x, ‖w x‖=1 := by intro x; unfold w; rw [Complex.norm_exp]; simp
  have hi := actualLineConv_prod_integrable v hk hkM f
  have hip : Integrable (fun z : ℝ×DVec n=>w z.2*(k z.1*f (z.2-z.1•v))) (volume.prod volume) :=
    hi.bdd_mul (hw.measurable.comp measurable_snd).aestronglyMeasurable ⟨1,fun z=>le_of_eq (hnorm _)⟩
  rw [Real.fourierIntegral_eq']
  simp only [smul_eq_mul, actualLineConv]
  change (∫ x, w x * (∫ t, k t * f (x-t•v)))=_
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap hip]
  have H : (fun t : ℝ=>∫ x, w x * (k t*f (x-t•v))) =
      fun t=> k t * ((translationPhase (-(t•v))).m ξ * 𝓕 (⇑f) ξ) := by
    funext t
    have H1 : (fun x : DVec n=>w x*(k t*f (x-t•v))) =
        fun x=>k t*(w x*f (x-t•v)) := by funext x; ring
    rw [H1,integral_const_mul]
    congr 1
    rw [← translateFourier_integral (-(t•v)) f ξ,Real.fourierIntegral_eq']
    simp [w,sub_eq_add_neg,smul_eq_mul]
  rw [H]
  simp_rw [← mul_assoc,integral_mul_const]
  congr 1
  change (∫ t, k t*(translationPhase (-(t•v))).m ξ)=𝓕 k (inner ℝ v ξ)
  rw [Real.fourierIntegral_eq']
  congr 1
  funext t
  simp only [translationPhase,inner_neg_left,real_inner_smul_left,RCLike.inner_apply,smul_eq_mul]
  rw [mul_comm (k t)]
  congr 2
  push_cast
  simp only [starRingEnd_apply,star_trivial]
  ring

/-- Genuine physical Schwartz-line convolution equals the actual L² multiplier
for every measurable integrable kernel (not only finite formal sums). -/
theorem actualLineConv_eq_multiplier {n : ℕ} (v : DVec n) {k : ℝ→ℂ}
    (hk : Integrable k) (hkM : Measurable k) (f : 𝓢(DVec n,ℂ)) :
    (actualLineConv_memLp v hk hkM f).toLp (actualLineConv v k f)=
      actualFourierMultiplier (lineConvSymbol v k hk) (schwartzEmbed n f) := by
  let F := SchwartzMap.fourierTransformCLM ℂ f
  have hF : MemLp (𝓕 (⇑f)) 2 volume := F.memLp 2 volume
  have hT : MemLp (𝓕 (actualLineConv v k f)) 2 volume := by
    apply (hF.norm.const_mul (lineConvSymbol v k hk).C).of_le
    · rw [show 𝓕 (actualLineConv v k f) =
        fun ξ=>(lineConvSymbol v k hk).m ξ*𝓕 (⇑f) ξ from funext (actualLineConv_fourier v hk hkM f)]
      exact ((lineConvSymbol v k hk).measurable.mul F.continuous.measurable).aestronglyMeasurable
    · filter_upwards with ξ
      rw [actualLineConv_fourier v hk hkM f ξ,norm_mul]
      refine (mul_le_mul_of_nonneg_right ((lineConvSymbol v k hk).bound ξ) (norm_nonneg _)).trans ?_
      exact le_abs_self _
  apply (actualFourierL2 n).injective
  rw [actualFourierL2_eq_integral (actualLineConv_integrable v hk hkM f)
    (actualLineConv_memLp v hk hkM f) hT]
  apply Lp.ext
  filter_upwards [hT.coeFn_toLp, actualFourierMultiplier_freq_ae (lineConvSymbol v k hk)
    (schwartzEmbed n f), show (actualFourierL2 n (schwartzEmbed n f) : DVec n→ℂ)=ᵐ[volume] F by
      rw [actualFourierL2_on_schwartz]; exact F.coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1,h2,h3]
  exact actualLineConv_fourier v hk hkM f ξ

end
end R411
