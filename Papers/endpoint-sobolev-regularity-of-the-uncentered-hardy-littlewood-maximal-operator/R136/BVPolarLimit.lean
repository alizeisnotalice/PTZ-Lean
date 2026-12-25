import R136.TruncationSequence
import R136.BVCompactness
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma test_local_L1_tendsto {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hu:IntegrableOn u D volume)
    (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (v:BVSpace d):
    Tendsto (fun n=>∫ x,us n x*fderiv ℝ φ x v) atTop (𝓝 (∫ x,u x*fderiv ℝ φ x v)):=by
  let f:=D.indicator u
  let fs:=fun n=>D.indicator (us n)
  have hI:Integrable f volume:=(integrable_indicator_iff hD).mpr hu
  have hIs(n:ℕ):Integrable (fs n) volume:=(integrable_indicator_iff hD).mpr (hus n)
  have hEq(n:ℕ):(∫ x,‖fs n x-f x‖)=(∫ x in D,‖us n x-u x‖):=by
    rw [←integral_indicator hD]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈D <;> simp [fs,f,hx]
  have hT':Tendsto (fun n=>∫ x,‖fs n x-f x‖) atTop (𝓝 0):=by simpa only [hEq] using hT
  have H:=distribution_test_continuous_L1 hI hIs hT' φ hφ hK v
  simp only [f,fs,test_action_indicator_same _ _ _ hs] at H
  exact H

lemma polar_error_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (e:BVSpace d)
    (D:Set (BVSpace d)):Integrable (fun x=>‖G.polar x-e‖) (G.mass.restrict D):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  exact ((polarGradient_integrable G).sub (integrable_const e)).norm.integrableOn

lemma polar_test_restrict {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) {D:Set (BVSpace d)}
    (hD:MeasurableSet D) (φ:BVSpace d→ℝ) (hs:tsupport φ⊆D) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)=(∫ x in D,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass):=by
  rw [←integral_indicator hD]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx:x∈D
  · simp [hx]
  · have H:φ x=0:=image_eq_zero_of_notMem_tsupport (fun ht=>hx (hs ht))
    simp [hx,H]

lemma polar_test_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>φ x*@inner ℝ _ _ (G.polar x) v) G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun x=>B*‖v‖) G.mass:=integrable_const _
  apply hI.mono' (hφ.aestronglyMeasurable.mul (G.polar_measurable.aestronglyMeasurable.inner aestronglyMeasurable_const))
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*@inner ℝ _ _ (G.polar x) v‖ ≤ B*‖v‖
  rw [norm_mul,Real.norm_eq_abs (@inner ℝ _ _ (G.polar x) v)]
  have H:=abs_real_inner_le_norm (G.polar x) v
  rw [hx,one_mul] at H
  exact mul_le_mul (hB x) H (abs_nonneg _) ((norm_nonneg _).trans (hB x))

/-- Error between the actual distributional action and a scalar positive
measure with a fixed constant normal, tested on any supported smooth test. -/
lemma polar_test_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) {D:Set (BVSpace d)} (hD:MeasurableSet D)
    (e v:BVSpace d) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,‖φ x‖ ≤ B):
    |-(∫ x,u x*fderiv ℝ φ x v)-(@inner ℝ _ _ e v)*(∫ x in D,φ x ∂G.mass)|  ≤ 
      B*‖v‖*(∫ x in D,‖G.polar x-e‖ ∂G.mass) :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [G.ibp φ hφ hK (subset_univ _) v,polar_test_restrict G hD φ hs v]
  have hI:Integrable (fun x=>φ x*@inner ℝ _ _ (G.polar x) v) (G.mass.restrict D):=
    (polar_test_integrable G φ hφ.continuous hK v).integrableOn
  have hφI:Integrable φ (G.mass.restrict D):=by
    apply (integrable_const B).mono' hφ.continuous.aestronglyMeasurable
    exact Eventually.of_forall hb
  rw [←integral_const_mul,←integral_sub hI (hφI.const_mul _)]
  have HE:(fun x:BVSpace d=>φ x*@inner ℝ _ _ (G.polar x) v-@inner ℝ _ _ e v*φ x)=
      fun x=>φ x*@inner ℝ _ _ (G.polar x-e) v:=by
    funext x;rw [inner_sub_left];ring
  rw [HE,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((polar_error_integrable G e D).const_mul _)
  apply Eventually.of_forall
  intro x
  change ‖φ x*@inner ℝ _ _ (G.polar x-e) v‖ ≤ B*‖v‖*‖G.polar x-e‖
  rw [norm_mul,Real.norm_eq_abs (@inner ℝ _ _ (G.polar x-e) v)]
  calc
    _ ≤ B*(‖G.polar x-e‖*‖v‖):=mul_le_mul (hb x) (abs_real_inner_le_norm _ _) (abs_nonneg _) ((norm_nonneg _).trans (hb x))
    _=_:=by ring

end
end R136
