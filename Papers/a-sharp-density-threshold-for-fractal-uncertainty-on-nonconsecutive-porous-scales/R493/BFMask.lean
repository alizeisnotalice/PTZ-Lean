import R493.BFMoments
import R493.BFGeometry
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical FourierTransform
noncomputable section
set_option maxHeartbeats 2000000

def MaskFunction {d : ℕ} (U : Set (DVec d)) (hU : MeasurableSet U) : BoundedFunction d where
  fn := U.indicator (fun _=>1)
  meas := measurable_const.indicator hU
  C := 1
  bd x := by by_cases hx : x ∈ U <;> simp [Set.indicator_apply,hx]

def maskL2 {d : ℕ} (U : Set (DVec d)) (hU : MeasurableSet U) (f : ActualL2 d) :=
  boundedMul (MaskFunction U hU) f

lemma maskL2_ae {d : ℕ} (U : Set (DVec d)) (hU : MeasurableSet U) (f : ActualL2 d) :
    (maskL2 U hU f:DVec d→ℂ)=ᵐ[volume] U.indicator (⇑f) := by
  apply (boundedMul_ae (MaskFunction U hU) f).trans
  filter_upwards with x
  by_cases hx : x ∈ U <;> simp [MaskFunction,Set.indicator_apply,hx]

lemma maskL2_decomp {d : ℕ} (U : Set (DVec d)) (hU : MeasurableSet U) (f : ActualL2 d) :
    maskL2 U hU f+maskL2 Uᶜ hU.compl f=f := by
  apply Lp.ext
  filter_upwards [maskL2_ae U hU f,maskL2_ae Uᶜ hU.compl f,Lp.coeFn_add (maskL2 U hU f) (maskL2 Uᶜ hU.compl f)] with x h1 h2 h3
  rw [h3,Pi.add_apply,h1,h2]
  by_cases hx : x ∈ U <;> simp [hx,Set.indicator_apply]

lemma maskL2_norm {d : ℕ} (U : Set (DVec d)) (hU : MeasurableSet U) (f : ActualL2 d) :
    ‖maskL2 U hU f‖=regionNorm U f := by
  have heq : ‖maskL2 U hU f‖^2=(regionNorm U f)^2 := by
    rw [←normSq_integral_eq,regionNorm_sq_integral,←integral_indicator hU]
    apply integral_congr_ae
    filter_upwards [maskL2_ae U hU f] with x hx
    rw [hx]
    by_cases h : x ∈ U <;> simp [Set.indicator_apply,h]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp heq

lemma maskL2_integrable {d : ℕ} (U : Set (DVec d)) (hU : MeasurableSet U)
    (hfin : volume U≠⊤) (f : ActualL2 d) :
    Integrable (maskL2 U hU f:DVec d→ℂ) volume := by
  haveI : IsFiniteMeasure ((volume:Measure (DVec d)).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hInt : IntegrableOn (⇑f:DVec d→ℂ) U volume :=
    ((Lp.memLp f).restrict U).integrable (by norm_num)
  rw [←integrable_indicator_iff hU] at hInt
  exact hInt.congr (maskL2_ae U hU f).symm

lemma regionNorm_eq_ae_neg {d : ℕ} (U : Set (DVec d)) (f g : ActualL2 d)
    (h : ∀ᵐ x ∂volume.restrict U,f x= -g x) : regionNorm U f=regionNorm U g := by
  unfold regionNorm
  congr 2
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [hx,enorm_neg]

/-- If v vanishes in frequency on Ω, the two actual complementary
physical masks are negatives in frequency there. -/
lemma mask_fourier_complement {d : ℕ} (U Ω : Set (DVec d)) (hU : MeasurableSet U) (hΩ : MeasurableSet Ω)
    (v : ActualL2 d) (hzero : ∀ᵐ ξ : DVec d ∂volume, ξ ∈ Ω→actualFourierL2 d v ξ=0) :
    regionNorm Ω (actualFourierL2 d (maskL2 U hU v)) ≤ regionNorm Uᶜ v := by
  have heq : actualFourierL2 d (maskL2 U hU v)+actualFourierL2 d (maskL2 Uᶜ hU.compl v)=actualFourierL2 d v := by
    rw [←map_add,maskL2_decomp]
  have hAE : ∀ᵐ ξ : DVec d ∂volume.restrict Ω,
      actualFourierL2 d (maskL2 U hU v) ξ= -actualFourierL2 d (maskL2 Uᶜ hU.compl v) ξ := by
    have hh := Lp.coeFn_add (actualFourierL2 d (maskL2 U hU v)) (actualFourierL2 d (maskL2 Uᶜ hU.compl v))
    rw [heq] at hh
    filter_upwards [ae_restrict_of_ae hh,ae_restrict_of_ae hzero,ae_restrict_mem hΩ] with ξ h1 h2 h3
    have h := h2 h3
    rw [Pi.add_apply,h] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  rw [regionNorm_eq_ae_neg Ω _ _ hAE]
  exact (regionNorm_le_norm _ _).trans_eq (by rw [(actualFourierL2 d).norm_map,maskL2_norm])

/-- True pointwise bounded multiplier estimates on any physical region. -/
lemma boundedMul_region_upper {d : ℕ} (w : BoundedFunction d) (f : ActualL2 d)
    (U : Set (DVec d)) (hU : MeasurableSet U) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ x ∈ U,‖w.fn x‖ ≤ B) :
    regionNorm U (boundedMul w f) ≤ B*regionNorm U f := by
  have hs : (regionNorm U (boundedMul w f))^2≤B^2*(regionNorm U f)^2 := by
    rw [regionNorm_sq_integral,regionNorm_sq_integral,←integral_const_mul]
    apply integral_mono_ae (normSq_integrable (boundedMul w f)).restrict ((normSq_integrable f).const_mul _).restrict
    filter_upwards [ae_restrict_of_ae (boundedMul_ae w f),ae_restrict_mem hU] with x hx hmem
    rw [hx,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hB).2 (hw x hmem)) (sq_nonneg _)
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (show 0 ≤ regionNorm U (boundedMul w f) from Real.sqrt_nonneg _),
    Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB,Real.sqrt_sq (show 0 ≤ regionNorm U f from Real.sqrt_nonneg _)] at hh
  exact hh

lemma boundedMul_region_lower {d : ℕ} (w : BoundedFunction d) (f : ActualL2 d)
    (U : Set (DVec d)) (hU : MeasurableSet U) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ x ∈ U,B ≤ ‖w.fn x‖) :
    B*regionNorm U f≤regionNorm U (boundedMul w f) := by
  have hs : B^2*(regionNorm U f)^2≤(regionNorm U (boundedMul w f))^2 := by
    rw [regionNorm_sq_integral,regionNorm_sq_integral,←integral_const_mul]
    apply integral_mono_ae ((normSq_integrable f).const_mul _).restrict (normSq_integrable (boundedMul w f)).restrict
    filter_upwards [ae_restrict_of_ae (boundedMul_ae w f),ae_restrict_mem hU] with x hx hmem
    rw [hx,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hB (norm_nonneg _)).2 (hw x hmem)) (sq_nonneg _)
  have hh := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (show 0 ≤ regionNorm U (boundedMul w f) from Real.sqrt_nonneg _),
    Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB,Real.sqrt_sq (show 0 ≤ regionNorm U f from Real.sqrt_nonneg _)] at hh
  exact hh

lemma regionNorm_union_le {d : ℕ} (U V : Set (DVec d)) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (f : ActualL2 d) : regionNorm (U∪V) f≤regionNorm U f+regionNorm V f := by
  have hsq : (regionNorm (U∪V) f)^2≤(regionNorm U f)^2+(regionNorm V f)^2 := by
    simp_rw [regionNorm_sq_integral]
    rw [←integral_indicator (hU.union hV),←integral_indicator hU,←integral_indicator hV,
      ←integral_add ((normSq_integrable f).indicator hU) ((normSq_integrable f).indicator hV)]
    apply integral_mono ((normSq_integrable f).indicator (hU.union hV)) (((normSq_integrable f).indicator hU).add ((normSq_integrable f).indicator hV))
    intro x
    by_cases hx : x ∈ U <;> by_cases hy : x ∈ V <;> simp [hx,hy,Set.indicator_apply,sq_nonneg]
  have hn1 : 0 ≤ regionNorm U f := Real.sqrt_nonneg _
  have hn2 : 0 ≤ regionNorm V f := Real.sqrt_nonneg _
  have hsqu : (regionNorm (U∪V) f)^2≤(regionNorm U f+regionNorm V f)^2 :=
    hsq.trans (by nlinarith [mul_nonneg hn1 hn2])
  exact (sq_le_sq₀ (show 0 ≤ regionNorm (U∪V) f from Real.sqrt_nonneg _) (add_nonneg hn1 hn2)).1 hsqu

/-- Cap complement: bound by the core-ball mass plus full ambient mass,
using genuine pointwise amplifier bounds and region norms. -/
theorem capComplement_upper {d : ℕ} (y e : DVec d) (r delta : ℝ) (w : BoundedFunction d)
    (f : ActualL2 d) (B : ℝ) (hB : 0 ≤ B)
    (hOutside : ∀ x ∉ Metric.ball (capCenter y e r) ((1/2+2*delta)*r),‖w.fn x‖ ≤ 1)
    (hGlobal : ∀ x,‖w.fn x‖ ≤ B) :
    regionNorm (capOuter y e r delta)ᶜ (boundedMul w f) ≤
      B*regionNorm (Metric.ball y r) f+‖f‖ := by
  let E := Metric.ball (capCenter y e r) ((1/2+2*delta)*r)
  have heq : (capOuter y e r delta)ᶜ=Metric.ball y r∪Eᶜ := by
    ext x
    change ¬(x∈E ∧ x∉Metric.ball y r) ↔ x∈Metric.ball y r ∨ x∉E
    tauto
  rw [heq]
  have h1 := regionNorm_union_le (Metric.ball y r) Eᶜ Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet.compl (boundedMul w f)
  have h2 := boundedMul_region_upper w f (Metric.ball y r) Metric.isOpen_ball.measurableSet B hB
    (fun x _=>hGlobal x)
  have h3 := boundedMul_region_upper w f Eᶜ Metric.isOpen_ball.measurableSet.compl 1 (by norm_num)
    (fun x hx=>hOutside x hx)
  exact h1.trans (add_le_add h2 (h3.trans (by simpa using regionNorm_le_norm Eᶜ f)))

end
end R493
