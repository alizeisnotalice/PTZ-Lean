import R17.Foundations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual affine move of an admissible center. The endpoint in the body
is the convex combination from §3 of the paper, not a presumed feasible
center. -/
theorem translated_center_admissible
    {r ρ t ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hle : t * ε ≤ r) {b z w : E}
    (hb : ‖b‖ ≤ ρ) (hz : ‖z‖ ≤ ρ) :
    ‖r • b + t • w - t • (w + ε • (b - z))‖ ≤ r * ρ := by
  have hs : 0 ≤ t * ε := mul_nonneg ht hε
  have hsub : 0 ≤ r - t * ε := sub_nonneg.mpr hle
  have he : r • b + t • w - t • (w + ε • (b - z)) =
      (r - t * ε) • b + (t * ε) • z := by
    module
  rw [he]
  calc
    ‖(r - t * ε) • b + (t * ε) • z‖
        ≤ ‖(r - t * ε) • b‖ + ‖(t * ε) • z‖ := norm_add_le _ _
    _ = (r - t * ε) * ‖b‖ + (t * ε) * ‖z‖ := by
      simp [norm_smul, Real.norm_of_nonneg hsub, Real.norm_of_nonneg hs]
    _ ≤ (r - t * ε) * ρ + (t * ε) * ρ :=
      add_le_add (mul_le_mul_of_nonneg_left hb hsub)
        (mul_le_mul_of_nonneg_left hz hs)
    _ = r * ρ := by ring

/-- The ball supporting-normal calculation in §3. For a nonzero vector
minimizing the corresponding linear functional on a genuine closed ball,
the support point is its exact antipodal point. -/
theorem ball_support_point {ρ : ℝ} (hρ : 0 < ρ) {p b : E}
    (hp : p ≠ 0) (hb : ‖b‖ ≤ ρ)
    (hmin : ∀ y : E, ‖y‖ ≤ ρ → 0 ≤ @inner ℝ _ _ p (y - b)) :
    b = (-(ρ / ‖p‖)) • p := by
  have hpN : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let y : E := (-(ρ / ‖p‖)) • p
  have hy : ‖y‖ ≤ ρ := by
    rw [show y = (-(ρ / ‖p‖)) • p by rfl, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (div_nonneg hρ.le hpN.le)]
    field_simp [hpN.ne']
  have hin := hmin y hy
  rw [inner_sub_right] at hin
  have hey : @inner ℝ _ _ p y = -(ρ * ‖p‖) := by
    dsimp [y]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpN.ne'] <;> ring
  rw [hey] at hin
  have hbound : @inner ℝ _ _ p b ≤ -(ρ * ‖p‖) := by linarith
  have hn : ‖b + (ρ / ‖p‖) • p‖ ^ 2 ≤ 0 := by
    rw [norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg (div_nonneg hρ.le hpN.le), real_inner_smul_right]
    have hbnd : @inner ℝ _ _ b p ≤ -(ρ * ‖p‖) := by simpa [real_inner_comm b p] using hbound
    have hmul := mul_le_mul_of_nonneg_left hbnd (div_nonneg hρ.le hpN.le)
    have hh : (ρ / ‖p‖) * ‖p‖ = ρ := by field_simp [hpN.ne']
    have hbr : ‖b‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg b]
    rw [show -(ρ * ‖p‖) = ‖p‖ * (-ρ) by ring, ← mul_assoc, hh] at hmul
    rw [hh]
    nlinarith
  have hz : ‖b + (ρ / ‖p‖) • p‖ = 0 := by
    nlinarith [norm_nonneg (b + (ρ / ‖p‖) • p)]
  have hv := norm_eq_zero.mp hz
  have hb' : b = -((ρ / ‖p‖) • p) := eq_neg_of_add_eq_zero_left hv
  simpa [neg_smul] using hb'

/-- Exact inward segment at a ball's support point: the length parameter
can be any t in [0,2 ρ η]. -/
theorem ball_backward_segment {ρ η t : ℝ} (hρ : 0 < ρ)
    (hη : 0 ≤ η) (ht : 0 ≤ t) (ht' : t ≤ 2*ρ*η)
    {p w : E} (hp : p ≠ 0) (hw : ‖w‖ = 1)
    (hn : @inner ℝ _ _ p w ≤ -η * ‖p‖) :
    ‖(-(ρ / ‖p‖)) • p - t • w‖ ≤ ρ := by
  have hpN : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hb : ‖(-(ρ / ‖p‖)) • p‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hρ.le hpN.le)]
    field_simp [hpN.ne']
  have hi : ρ * η ≤ @inner ℝ _ _ ((-(ρ / ‖p‖)) • p) w := by
    rw [real_inner_smul_left]
    have hm := mul_le_mul_of_nonpos_left hn
      (neg_nonpos.mpr (div_nonneg hρ.le hpN.le))
    have hcalc : -(ρ / ‖p‖) * (-η * ‖p‖) = ρ * η := by
      field_simp [hpN.ne'] <;> ring
    rw [hcalc] at hm
    exact hm
  have hsq : ‖(-(ρ / ‖p‖)) • p - t • w‖ ^ 2 ≤ ρ ^ 2 := by
    rw [norm_sub_sq_real, hb, norm_smul, Real.norm_of_nonneg ht, hw,
      mul_one, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hi ht, mul_le_mul_of_nonneg_left ht' ht]
  exact le_of_not_gt (fun hh => (not_lt_of_ge hsq) (by
    nlinarith [norm_nonneg ((-(ρ / ‖p‖)) • p - t • w)]))

/-- An actual function whose value is minimal on a convex containing body
has a nonnegative gradient in every segment reaching another body point. -/
theorem gradient_body_support [CompleteSpace E] {G : E → ℝ} {p x y : E} {S : Set E}
    (hx : x ∈ S) (hy : y ∈ S) (hconv : Convex ℝ S)
    (hmin : ∀ z ∈ S, G x ≤ G z)
    (hd : HasGradientAt G p x) :
    0 ≤ @inner ℝ _ _ p (y - x) := by
  have hlocal : IsLocalMinOn G S x := (isMinOn_iff.mpr hmin).localize
  have hcone := sub_mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hx hy)
  have h := hlocal.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt hcone
  simpa only [InnerProductSpace.toDual_apply] using h

end
end R17
