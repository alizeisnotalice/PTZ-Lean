import R136.BVDistributionLimit
import R136.BVApproximation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1000000

lemma mollification_contDiff {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (mollification u n) :=
  (shrinkingBump d n).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu
    ((shrinkingBump d n).contDiff_normed (μ:=volume))

lemma continuous_mul_compact_integrable {d:ℕ} {f g:BVSpace d→ℝ}
    (hf:Continuous f) (hg:Continuous g) (hK:HasCompactSupport g):
    Integrable (fun x=>f x*g x) volume := by
  apply (hf.mul hg).integrable_of_hasCompactSupport
  exact hK.mul_left

lemma smooth_test_ibp {d:ℕ} {f φ:BVSpace d→ℝ} (hf:ContDiff ℝ 1 f)
    (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,f x*fderiv ℝ φ x v) = -(∫ x,fderiv ℝ f x v*φ x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume)
  · exact continuous_mul_compact_integrable ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) hφ.continuous hK
  · exact continuous_mul_compact_integrable hf.continuous ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hK.fderiv_apply ℝ v)
  · exact continuous_mul_compact_integrable hf.continuous hφ.continuous hK
  · exact hf.differentiable (by norm_num)
  · exact hφ.differentiable (by norm_num)

lemma local_test_product_integrable {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>f x*fderiv ℝ φ x v) volume := by
  simpa only [smul_eq_mul,mul_comm] using hf.integrable_smul_left_of_hasCompactSupport
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const) (hK.fderiv_apply ℝ v)

lemma local_test_continuous_L1 {d:ℕ} {f:BVSpace d→ℝ} {fs:ℕ→BVSpace d→ℝ}
    (hf:LocallyIntegrable f volume) (hfs:∀ n,LocallyIntegrable (fs n) volume)
    (hL1:∀ n,Integrable (fun x=>fs n x-f x) volume)
    (hT:Tendsto (fun n=>∫ x,‖fs n x-f x‖ ∂volume) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,fs n x*fderiv ℝ φ x v) atTop (𝓝 (∫ x,f x*fderiv ℝ φ x v)) := by
  obtain ⟨B,hB,hb⟩:=test_derivative_bounded φ hφ hK v
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>B*(∫ x,‖fs n x-f x‖ ∂volume))
  · intro n
    rw [←integral_sub (local_test_product_integrable (hfs n) φ (hφ.of_le (by norm_num)) hK v)
      (local_test_product_integrable hf φ (hφ.of_le (by norm_num)) hK v)]
    simp_rw [←sub_mul]
    exact (norm_integral_le_integral_norm _).trans (by
      rw [←integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
        ((hL1 n).norm.const_mul B)
      apply Eventually.of_forall
      intro x
      change ‖(fs n x-f x)*fderiv ℝ φ x v‖≤B*‖fs n x-f x‖
      rw [norm_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · simpa using (tendsto_const_nhds (x:=B)).mul hT
end
end R136
