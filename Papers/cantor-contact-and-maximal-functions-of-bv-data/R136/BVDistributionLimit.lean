import R136.BVZeroDistribution
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

lemma test_derivative_bounded {d:ℕ} (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    ∃ B:ℝ,0≤B ∧ ∀ x,‖fderiv ℝ φ x v‖≤B := by
  have hc:Continuous (fun x=>fderiv ℝ φ x v):=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨B,hB⟩:=(hK.fderiv_apply ℝ v).exists_bound_of_continuous hc
  exact ⟨max 0 B,le_max_left _ _,fun x=>(hB x).trans (le_max_right _ _)⟩

lemma distribution_test_product_integrable {d:ℕ} {f:BVSpace d→ℝ}
    (hf:Integrable f volume) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>f x*fderiv ℝ φ x v) volume := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  have hc:Continuous (fun x=>fderiv ℝ φ x v):=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply (hf.norm.mul_const B).mono' (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖f x*fderiv ℝ φ x v‖ ≤ ‖f x‖*B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

theorem distribution_test_continuous_L1 {d:ℕ} {f:BVSpace d→ℝ} {fseq:ℕ→BVSpace d→ℝ}
    (hf:Integrable f volume) (hseq:∀ n,Integrable (fseq n) volume)
    (hL1:Tendsto (fun n=>∫ x,‖fseq n x-f x‖ ∂volume) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (v:BVSpace d):
    Tendsto (fun n=>∫ x,fseq n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫ x,f x*fderiv ℝ φ x v ∂volume)) := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>B*(∫ x,‖fseq n x-f x‖ ∂volume))
  · intro n
    rw [←integral_sub (distribution_test_product_integrable (hseq n) φ hφ hK v)
      (distribution_test_product_integrable hf φ hφ hK v)]
    simp_rw [←sub_mul]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [←integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
        (((hseq n).sub hf).norm.const_mul B)
      apply Eventually.of_forall
      intro x
      change ‖(fseq n x-f x)*fderiv ℝ φ x v‖≤B*‖fseq n x-f x‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · simpa using (tendsto_const_nhds (x:=B)).mul hL1

/-- If the distributional test actions of a true L1-convergent sequence are
bounded in magnitude by a vanishing scalar times a test-dependent constant,
the limiting function has exactly zero distributional gradient on D. -/
theorem distribution_zero_of_vanishing_test_actions {d:ℕ} {D:Set (BVSpace d)}
    {f:BVSpace d→ℝ} {fseq:ℕ→BVSpace d→ℝ}
    (hf:Integrable f volume) (hseq:∀ n,Integrable (fseq n) volume)
    (hL1:Tendsto (fun n=>∫ x,‖fseq n x-f x‖ ∂volume) atTop (𝓝 0))
    (ε:ℕ→ℝ) (hε:Tendsto ε atTop (𝓝 0))
    (hbound:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
      ∀ v:BVSpace d,∃ B:ℝ,0≤B ∧ ∀ n,‖∫ x,fseq n x*fderiv ℝ φ x v ∂volume‖≤B*ε n):
    zeroDistributionOn D f := by
  intro φ hφ hK hD v
  obtain ⟨B,hB,hb⟩:=hbound φ hφ hK hD v
  have H:=distribution_test_continuous_L1 hf hseq hL1 φ hφ hK v
  have H0:Tendsto (fun n=>∫ x,fseq n x*fderiv ℝ φ x v ∂volume) atTop (𝓝 0):=
    squeeze_zero_norm hb (by simpa using (tendsto_const_nhds (x:=B)).mul hε)
  exact tendsto_nhds_unique H H0

end
end R136
