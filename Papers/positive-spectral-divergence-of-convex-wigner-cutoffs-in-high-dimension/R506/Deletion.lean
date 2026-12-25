import R506.SignSelection
import Mathlib.Tactic
open scoped BigOperators
namespace PTZ.R506
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Applying the disjoint-deletion indicator to an integral with value B on
the ball and values D on the removed groups. -/
def afterDeletion (B : ℝ) (D : ι → ℝ) (s : Signs ι) : ℝ :=
  B - ∑ i, del s i * D i

theorem signed_first_response (j : ι) (B : ℝ) (D : ι → ℝ) :
    2 * (∑ s : Signs ι, sign s j * afterDeletion B D s) =
      -(Fintype.card (Signs ι) : ℝ) * D j := by
  classical
  unfold afterDeletion
  have expand (s : Signs ι) : sign s j * (B - ∑ i, del s i * D i) =
      sign s j * B - ∑ i, (sign s j * del s i) * D i := by
    simp [mul_sub, Finset.mul_sum, mul_assoc]
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_sign, zero_mul, zero_sub, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_eq_single j]
  · have h := twice_sum_sign_del_self j
    linear_combination -(D j) * h
  · intro b _ hb
    rw [sum_sign_del_of_ne j b hb, zero_mul]
  · simp

theorem signed_mixed_response (j k : ι) (h : j ≠ k) (B : ℝ) (D : ι → ℝ) :
    (∑ s : Signs ι, (sign s j * sign s k) * afterDeletion B D s) = 0 := by
  classical
  unfold afterDeletion
  simp_rw [mul_sub,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul, sum_sign_pair_of_ne j k h,
    zero_mul,zero_sub,Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_pair_del j k _ h,zero_mul]
  simp

/-- The sign expectation identity for the *total* off-diagonal numerator,
without any bound at all on satellite-satellite coefficients.  W is the
upper triangle (or any other collection of distinct pairs). -/
theorem combined_response (W : Finset (ι × ι)) (hW : ∀ p∈W, p.1 ≠ p.2)
    (coeff : ι → ℝ) (B : ι → ℝ) (D : ι → ι → ℝ)
    (B' : ι × ι → ℝ) (D' : ι × ι → ι → ℝ) :
    (∑ s : Signs ι,
      ((∑ j, (2 * (sign s j * afterDeletion (B j) (D j) s)) * coeff j) +
       ∑ p ∈ W, ((sign s p.1 * sign s p.2) *
         afterDeletion (B' p) (D' p) s) * (2*coeff p.1*coeff p.2))) =
    -(Fintype.card (Signs ι) : ℝ) * ∑ j, D j j * coeff j := by
  classical
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := W)]
  simp_rw [← Finset.sum_mul,← Finset.mul_sum,signed_first_response]
  have z : (∑ p ∈ W, (∑ s : Signs ι, sign s p.1 * sign s p.2 *
      afterDeletion (B' p) (D' p) s) * (2 * coeff p.1 * coeff p.2)) = 0 := by
    apply Finset.sum_eq_zero; intro p hp
    rw [signed_mixed_response _ _ (hW p hp),zero_mul]
  rw [z,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring
end PTZ.R506
