import R17.Foundations

namespace R17
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I P Q : Type*}

/-- Exact equality in source (4.1): weighted children with vector sums
conserving the parent direction. Scalar mass need not be conserved. -/
theorem refinement_defect [Fintype I] (w a : I → ℝ) (θ : I → E)
    (A : ℝ) (θp : E) (hu : ∀ i, ‖θ i‖ = 1) (hp : ‖θp‖ = 1)
    (hvec : (∑ i, (w i*a i) • θ i) = A • θp) :
    (∑ i, w i*a i) - A =
      (1/2 : ℝ) * ∑ i, w i*a i * ‖θ i-θp‖^2 := by
  have hin := congrArg (fun v : E => @inner ℝ _ _ θp v) hvec
  simp only [inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, one_pow, mul_one] at hin
  have he : ∀ i, ‖θ i-θp‖^2 = 2 - 2*@inner ℝ _ _ θp (θ i) := by
    intro i
    rw [norm_sub_sq_real, hu i, hp, real_inner_comm (θ i) θp]
    norm_num
    ring
  simp_rw [he, mul_sub, ← mul_assoc, sum_sub_distrib]
  rw [show (∑ i, w i*a i*2*@inner ℝ _ _ θp (θ i)) =
      2*∑ i, w i*a i*@inner ℝ _ _ θp (θ i) by
        rw [mul_sum]
        apply sum_congr rfl; intro i hi; ring,
    show (∑ i, w i*a i*2) = 2*∑ i, w i*a i by
      rw [mul_sum]
      apply sum_congr rfl; intro i hi; ring, hin]
  ring

/-- Nonnegative mass increases, proved from the actual defect identity. -/
theorem refinement_scalar_le [Fintype I] (w a : I → ℝ) (θ : I → E)
    (A : ℝ) (θp : E) (hw : ∀ i, 0≤w i) (ha : ∀ i, 0≤a i)
    (hu : ∀ i, ‖θ i‖=1) (hp : ‖θp‖=1)
    (hvec : (∑ i, (w i*a i) • θ i) = A • θp) :
    A ≤ ∑ i, w i*a i := by
  have he := refinement_defect w a θ A θp hu hp hvec
  have hnon : 0 ≤ (1/2:ℝ)*∑ i, w i*a i * ‖θ i-θp‖^2 := by
    apply mul_nonneg (by norm_num)
    exact sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hw i) (ha i)) (sq_nonneg _))
  linarith

/-- Column-stochastic coefficients transport total scalar mass exactly. -/
theorem sum_refinement_columns [Fintype P] [Fintype Q] (w : P → Q → ℝ)
    (a : Q→ℝ) (hcol : ∀ q, ∑ p, w p q=1) :
    (∑ p, ∑ q, w p q * a q) = ∑ q, a q := by
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [← sum_mul,hcol q,one_mul]

/-- Global defect identity, summing the actual per-parent weighted directions. -/
theorem global_refinement_defect [Fintype P] [Fintype Q] (w : P→Q→ℝ)
    (a : Q→ℝ) (θ : Q→E) (A : P→ℝ) (θp : P→E)
    (hcol : ∀ q, ∑ p,w p q=1) (hu : ∀ q,‖θ q‖=1)
    (hp : ∀ p,‖θp p‖=1)
    (hv : ∀ p,(∑ q,(w p q*a q) • θ q)=A p • θp p) :
    (∑ q,a q)-(∑ p,A p) =
      (1/2:ℝ)*∑ p,∑ q,w p q*a q*‖θ q-θp p‖^2 := by
  have hs := congrArg (fun f : P→ℝ => ∑ p,f p)
    (funext fun p => refinement_defect (w p) a θ (A p) (θp p) hu (hp p) (hv p))
  simp only at hs
  rw [sum_sub_distrib,sum_refinement_columns w a hcol,←mul_sum] at hs
  exact hs

/-- The exact local direction-comparison cost used in the spatial estimate.
A reference parent receiving both cells with coefficients >= c, and the
second cell no smaller than the first, pays their squared direction gap. -/
theorem direction_pair_charge {a b L M c : ℝ} (ha : 0≤a) (hab : a≤b)
    (hc : 0≤c) (hL : c≤L) (hM : c≤M) (u v p : E) :
    (c*a/2)*‖u-v‖^2 ≤ L*a*‖u-p‖^2 + M*b*‖v-p‖^2 := by
  have htri : ‖u-v‖ ≤ ‖u-p‖+‖v-p‖ := by
    simpa [norm_sub_rev v p, sub_add_sub_cancel] using norm_add_le (u-p) (p-v)
  have hsq : ‖u-v‖^2 ≤ 2*(‖u-p‖^2+‖v-p‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg (u-v)) htri 2
    nlinarith [sq_nonneg (‖u-p‖-‖v-p‖)]
  have h1 := mul_le_mul_of_nonneg_left hsq (show 0≤c*a/2 by positivity)
  have h2 : c*a ≤ L*a := mul_le_mul_of_nonneg_right hL ha
  have h3 : c*a ≤ M*b := (mul_le_mul_of_nonneg_right hM ha).trans
    (mul_le_mul_of_nonneg_left hab (hc.trans hM))
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u-p‖),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v-p‖)]

end
end R17
