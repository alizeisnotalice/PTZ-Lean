import Gilbert.Network
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS
variable {d : ℕ} {ι : Type*}
private theorem swap_three {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ i ∈ s, ∑ a ∈ t, ∑ b ∈ u, f i a b) = ∑ a ∈ t, ∑ b ∈ u, ∑ i ∈ s, f i a b := by
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm

private theorem coordinate_inner (v w : Space d) : ⟪v,w⟫ = ∑ a, v a * w a := by
  simp [PiLp.inner_apply, mul_comm]

def covariance (s : Finset ι) (e : ι → Space d) (a b : Fin d) : ℝ := ∑ i ∈ s, e i a * e i b

theorem gram_square_expand (s : Finset ι) (e : ι → Space d) :
    (∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫ ^ 2) = ∑ a, ∑ b, (covariance s e a b) ^ 2 := by
  have pair (i j : ι) : ⟪e i,e j⟫ ^ 2 =
      ∑ a, ∑ b, (e i a * e i b) * (e j a * e j b) := by
    rw [coordinate_inner, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; ring
  simp_rw [pair]
  rw [show (∑ i ∈ s, ∑ j ∈ s, ∑ a, ∑ b, (e i a * e i b) * (e j a * e j b)) =
    (∑ i ∈ s, ∑ a, ∑ b, (e i a * e i b) * covariance s e a b) from by
      apply Finset.sum_congr rfl; intro i _
      rw [swap_three]; simp only [covariance, Finset.mul_sum]]
  rw [swap_three]
  simp only [covariance, sq, Finset.sum_mul]

theorem gram_linear_sum (s : Finset ι) (e : ι → Space d) :
    (∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫) = ‖∑ i ∈ s, e i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]; simp only [sum_inner, inner_sum]; exact Finset.sum_comm

theorem gram_rank_bound (s : Finset ι) (e : ι → Space d) (unit : ∀ i ∈ s, ‖e i‖ = 1) :
    (s.card : ℝ)^2 ≤ d * ∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫ ^ 2 := by
  have trace : (∑ a, covariance s e a a) = s.card := by
    unfold covariance; rw [Finset.sum_comm]
    calc
      _ = ∑ i ∈ s, (1:ℝ) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [← coordinate_inner, real_inner_self_eq_norm_sq, unit i hi, one_pow]
      _ = _ := by simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin d))
      (fun _ => (1:ℝ)) (fun a => covariance s e a a)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, trace] at cs
  rw [gram_square_expand]
  apply cs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum; intro a _
  exact Finset.single_le_sum (fun b _ => sq_nonneg (covariance s e a b)) (Finset.mem_univ a)

theorem projection_block_gram_bound (s : Finset ι) (e : ι → Space d) {A : ℝ}
    (unit : ∀ i ∈ s, ‖e i‖ = 1)
    (projections : ∀ v : Space d, ‖v‖ = 1 → ∑ j ∈ s, ⟪v,e j⟫^2 ≤ A) :
    (∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫^2) ≤ s.card * A := by
  calc
    _ ≤ ∑ _i ∈ s, A := Finset.sum_le_sum fun i hi => projections _ (unit i hi)
    _ = _ := by simp

/-- Full-family lower bound for the polynomial used on residue classes in Proposition 2.2. -/
theorem gram_polynomial_lower (s : Finset ι) (e : ι → Space d) (unit : ∀ i ∈ s, ‖e i‖=1)
    (hd : 0 < d) {ε : ℝ} (hε : ε ≤ 1) :
    (1/(d:ℝ)-ε) * s.card^2 ≤ ∑ i ∈ s, ∑ j ∈ s, (⟪e i,e j⟫-ε)*(⟪e i,e j⟫+1) := by
  let sqSum := ∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫^2
  have id (x : ℝ) : (x-ε)*(x+1)=x^2+(1-ε)*x-ε := by ring
  have rank := gram_rank_bound s e unit
  have lower : s.card^2 / (d:ℝ) ≤ sqSum := by
    apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr; simpa [sqSum,mul_comm] using rank
  have nonneg := mul_nonneg (sub_nonneg.mpr hε) (sq_nonneg ‖∑ i ∈ s, e i‖)
  simp_rw [id, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [gram_linear_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (s.card:ℝ)^2/(d:ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪e i,e j⟫^2 at lower
  nlinarith [show (s.card:ℝ)^2/(d:ℝ) = (1/(d:ℝ))*s.card^2 by ring,
    show (s.card:ℝ) * ((s.card:ℝ)*ε) = ε*s.card^2 by ring]
end GS
