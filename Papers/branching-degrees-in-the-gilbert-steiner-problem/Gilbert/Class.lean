import Gilbert.BlockSum
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d : ℕ} {ι κ : Type*} [DecidableEq κ]

/-- Discard cross-block terms only when the polynomial has the correct sign.
The remaining contribution is the sum of the true within-block Gram and vector-square terms. -/
theorem polynomial_split (s : Finset ι) (types : Finset κ) (key : ι → κ) (maps : ∀ i ∈ s, key i ∈ types)
    (e : ι → Space d) (unit : ∀ i ∈ s, ‖e i‖=1) {ε : ℝ} (hε : 0≤ε)
    (cross : ∀ i ∈ s, ∀ j ∈ s, key i ≠ key j → ⟪e i,e j⟫ ≤ ε) :
    ∑ i ∈ s, ∑ j ∈ s, (⟪e i,e j⟫-ε)*(⟪e i,e j⟫+1) ≤
    ∑ c ∈ types, let T := s.filter (fun i => key i=c)
                 (∑ i ∈ T, ∑ j ∈ T, ⟪e i,e j⟫^2) + ‖∑ i ∈ T, e i‖^2 := by
  classical
  have row (i : ι) (hi : i ∈ s) : ∑ j ∈ s, (⟪e i,e j⟫-ε)*(⟪e i,e j⟫+1) ≤
    ∑ j ∈ s with key j=key i, (⟪e i,e j⟫^2 + ⟪e i,e j⟫) := by
    rw [Finset.sum_filter]; apply Finset.sum_le_sum; intro j hj
    have habs : |⟪e i,e j⟫| ≤ 1 := by
      simpa only [unit i hi, unit j hj, one_mul] using abs_real_inner_le_norm (e i) (e j)
    have low := (abs_le.mp habs).1
    by_cases hc : key j=key i
    · rw [if_pos hc]; nlinarith [mul_nonneg hε (show 0≤⟪e i,e j⟫+1 by linarith)]
    · rw [if_neg hc]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cross _ hi _ hj (Ne.symm hc))) (by linarith)
  apply (Finset.sum_le_sum row).trans
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_le_sum; intro c hc
  let T := s.filter (fun i => key i=c)
  change (∑ i ∈ T, ∑ j ∈ s with key j=key i, _) ≤ (∑ i ∈ T, ∑ j ∈ T, _) + _
  have combine : (∑ i ∈ T, ∑ j ∈ T, (⟪e i,e j⟫^2 + ⟪e i,e j⟫)) =
      (∑ i ∈ T, ∑ j ∈ T, ⟪e i,e j⟫^2) + ‖∑ i ∈ T, e i‖^2 := by
    simp only [Finset.sum_add_distrib, gram_linear_sum]
  rw [←combine]
  apply le_of_eq
  apply Finset.sum_congr rfl; intro i hi; rw [(Finset.mem_filter.mp hi).2]

theorem sum_power_of_card_blocks (s : Finset ι) (types : Finset κ) (key : ι → κ) (maps : ∀ i ∈ s, key i ∈ types)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ c ∈ types, ((s.filter (fun i => key i=c)).card:ℝ)^p) ≤ (s.card:ℝ)^p := by
  classical
  have helper (t : Finset κ) (z : κ → ℝ) (hz : ∀ i,0≤z i) :
      (∑ c ∈ t, z c^p) ≤ (∑ c ∈ t, z c)^p := by
    induction t using Finset.induction_on with
    | empty => simp [Real.zero_rpow (show p≠0 by linarith)]
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add_left ih _).trans (Real.add_rpow_le_rpow_add (hz _) (Finset.sum_nonneg (fun j _ => hz j)) hp)
  have h := helper types (fun c => ((s.filter (fun i => key i=c)).card:ℝ)) (fun _ => Nat.cast_nonneg _)
  have sumcard := Finset.card_eq_sum_card_fiberwise (f:=key) (s:=s) (t:=types) maps
  have hn : (s.card:ℝ) = ∑ c ∈ types, ((s.filter (fun i => key i=c)).card:ℝ) := by exact_mod_cast sumcard
  rwa [←hn] at h
end GS
