import Gilbert.Blocks
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS
variable {d : ℕ} {ι : Type*}
theorem shell_vector_sum (s : Finset ι) (m : ι → ℝ) (e : ι → Space d)
    {p l : ℝ} (hp : 0<p) (hl : 0<l) (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (local_test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p) :
    ‖∑ j ∈ s, e j‖ ≤ (2:ℝ)^p*(s.card:ℝ)^p := by
  classical
  let U := ∑ j ∈ s, e j
  let P := s.filter (fun i => 0 ≤ ⟪e i,U⟫)
  let M := (2:ℝ)^p*(s.card:ℝ)^p
  have ht : P ⊆ s := Finset.filter_subset _ _
  have inc : ‖U‖^2 ≤ ∑ i ∈ P, ⟪e i,U⟫ := calc
    ‖U‖^2 = ∑ i ∈ s, ⟪e i,U⟫ := by rw [←sum_inner]; exact (real_inner_self_eq_norm_sq U).symm
    _ ≤ _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum; intro i _; split_ifs with h
      · rfl
      · exact (lt_of_not_ge h).le
  have hm : ∑ j ∈ P, m j ≤ (s.card:ℝ)*(2*l) := calc
    _ ≤ (P.card:ℝ)*(2*l) := by simpa using P.sum_le_card_nsmul m (2*l) (fun j hj => (mass j (ht hj)).2)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card ht) (by positivity)
  have step : l^p*‖U‖^2 ≤ (l^p*M)*‖U‖ := calc
    _ ≤ l^p*(∑ i ∈ P, ⟪e i,U⟫) := mul_le_mul_of_nonneg_left inc (Real.rpow_nonneg hl.le _)
    _ ≤ ∑ i ∈ P, m i^p*⟪e i,U⟫ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hl.le (mass i (ht hi)).1 hp.le) ((Finset.mem_filter.mp hi).2)
    _ = ⟪∑ i ∈ P, m i^p • e i,U⟫ := by rw [sum_inner]; simp only [real_inner_smul_left]
    _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((local_test P ht).trans (by
      have pow := Real.rpow_le_rpow (Finset.sum_nonneg (fun j hj => hl.le.trans (mass j (ht hj)).1)) hm hp.le
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ 2*l),Real.mul_rpow (by norm_num : (0:ℝ)≤2) hl.le] at pow
      simpa only [M,mul_assoc,mul_left_comm,mul_comm] using pow)) (norm_nonneg _))
  have lp := Real.rpow_pos_of_pos hl p
  change ‖U‖ ≤ M
  by_cases h : ‖U‖ = 0
  · rw [h]; dsimp [M]; positivity
  apply (mul_le_mul_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).mp
  rw [mul_assoc] at step
  simpa [sq] using (mul_le_mul_left lp).mp step
end GS
