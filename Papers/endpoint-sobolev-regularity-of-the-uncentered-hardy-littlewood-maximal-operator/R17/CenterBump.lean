import R17.KernelTranslation
import R17.ConeDirections

namespace R17
open MeasureTheory Metric Set Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

/-- Actual radial tent perturbation density. Its normalization is proved
below; no smoothness or probability is postulated. It is sufficient for
the L¹ translation method because it is compactly supported Lipschitz. -/
def rawBump (ρ:ℝ) (z:X d):ℝ:=max 0 (ρ-‖z‖)

def normalizedBump (ρ:ℝ) (z:X d):ℝ :=
  (∫ w:X d,rawBump ρ w ∂volume)⁻¹*rawBump ρ z

lemma rawBump_lipschitz (ρ:ℝ) :
    LipschitzWith 1 (rawBump (d:=d) ρ) := by
  have h : LipschitzWith 1 (fun z:X d=>ρ-‖z‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show ρ-‖x‖-(ρ-‖y‖)=-(‖x‖-‖y‖) by ring,abs_neg]
    simpa [NNReal.coe_one,one_mul] using abs_norm_sub_norm_le x y
  exact h.const_max 0

lemma rawBump_support {ρ:ℝ} :
    Function.support (rawBump (d:=d) ρ)=ball (0:X d) ρ := by
  ext x
  rw [Function.mem_support,mem_ball,dist_zero_right]
  constructor
  · intro h
    by_contra! hp
    exact h (max_eq_left (by linarith))
  · intro h
    exact ne_of_gt ((sub_pos.mpr h).trans_le (le_max_right _ _))

lemma rawBump_compact (ρ:ℝ) : HasCompactSupport (rawBump (d:=d) ρ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) ρ)
  rw [rawBump_support]
  exact ball_subset_closedBall

lemma rawBump_integrable (ρ:ℝ):
    Integrable (rawBump (d:=d) ρ) volume :=
  (rawBump_lipschitz ρ).continuous.integrable_of_hasCompactSupport (rawBump_compact ρ)

lemma rawBump_integral_pos {ρ:ℝ} (hρ:0<ρ):
    0<(∫ z,rawBump (d:=d) ρ z ∂volume) := by
  have hnon : 0≤rawBump (d:=d) ρ:=fun z=>le_max_left _ _
  rw [integral_pos_iff_support_of_nonneg hnon (rawBump_integrable ρ),rawBump_support]
  exact measure_ball_pos volume 0 hρ

theorem normalizedBump_properties {ρ:ℝ} (hρ:0<ρ) :
    (∀z:X d,0≤normalizedBump ρ z) ∧
    Integrable (normalizedBump (d:=d) ρ) volume ∧
    (∫ z,normalizedBump (d:=d) ρ z ∂volume)=1 ∧
    HasCompactSupport (normalizedBump (d:=d) ρ) ∧
    (Function.support (normalizedBump (d:=d) ρ)⊆ball 0 ρ) ∧
    ∃K:ℝ≥0,LipschitzWith K (normalizedBump (d:=d) ρ) := by
  let c:ℝ:=(∫ z,rawBump (d:=d) ρ z ∂volume)⁻¹
  have hc:0<c:=inv_pos.mpr (rawBump_integral_pos hρ)
  have hEq : normalizedBump (d:=d) ρ=(fun z=>c*rawBump ρ z):=rfl
  rw [hEq]
  refine ⟨fun z=>mul_nonneg hc.le (le_max_left _ _),
    (rawBump_integrable ρ).const_mul c,?_,?_,?_,?_⟩
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ (rawBump_integral_pos (d:=d) hρ).ne'
  · exact (rawBump_compact ρ).mul_left
  · rw [←rawBump_support]
    intro z hz
    simp only [Function.mem_support,mul_ne_zero_iff] at hz
    exact hz.2
  · refine ⟨⟨c,hc.le⟩,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hc]
    have H:|rawBump ρ x-rawBump ρ y|≤dist x y:=by
      simpa [Real.dist_eq] using (rawBump_lipschitz ρ).dist_le_mul x y
    exact mul_le_mul_of_nonneg_left H hc.le

end
end R17
