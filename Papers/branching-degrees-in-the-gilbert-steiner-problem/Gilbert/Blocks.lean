import Gilbert.LocalFamily
import Gilbert.Projection
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d : ℕ} {ι : Type*}

/-- Select a same-scale family and its nonnegative projections. m∈[l,2l] and
the all-subset vector inequality force each positive order statistic at rank k
to be at most 2^p k^(p−1). -/
lemma projection_min_bound (s : Finset ι) (m : ι → ℝ) (e : ι → Space d)
    (v : Space d) (hv : ‖v‖=1) {p l : ℝ} (hp : 0<p) (hl : 0<l)
    (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (local_test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p)
    {t : Finset ι} (ht : t ⊆ s) {i : ι} (hi : i ∈ t)
    (hx : 0 ≤ ⟪e i,v⟫) (hmin : ∀ j ∈ t, ⟪e i,v⟫ ≤ ⟪e j,v⟫) :
    ⟪e i,v⟫ ≤ (2:ℝ)^p*(t.card:ℝ)^(p-1) := by
  classical
  have hkN : 0<t.card := Finset.card_pos.mpr ⟨i,hi⟩
  have hk : 0<(t.card:ℝ) := by exact_mod_cast hkN
  have hlo : 0 < l^p := Real.rpow_pos_of_pos hl _
  have hsum : ∑ j ∈ t, m j ≤ (t.card:ℝ)*(2*l) := by
    simpa using t.sum_le_card_nsmul m (2*l) (fun j hj => (mass j (ht hj)).2)
  have hgood : 0 ≤ ∑ j ∈ t, m j := Finset.sum_nonneg (fun j hj => hl.le.trans (mass j (ht hj)).1)
  have hh : (t.card:ℝ)*(l^p * ⟪e i,v⟫) ≤ (t.card:ℝ)^p * ((2:ℝ)^p*l^p) := calc
    _ = ∑ _j ∈ t, (l^p * ⟪e i,v⟫) := by simp
    _ ≤ ∑ j ∈ t, m j^p * ⟪e j,v⟫ := by
      apply Finset.sum_le_sum; intro j hj
      exact mul_le_mul (Real.rpow_le_rpow hl.le (mass j (ht hj)).1 hp.le) (hmin j hj) hx
        (Real.rpow_nonneg (hl.le.trans (mass j (ht hj)).1) _)
    _ = ⟪∑ j ∈ t, m j ^ p • e j,v⟫ := by rw [sum_inner]; simp only [real_inner_smul_left]
    _ ≤ ‖∑ j ∈ t, m j^p • e j‖ := by simpa [hv] using real_inner_le_norm (∑ j ∈ t, m j^p • e j) v
    _ ≤ (∑ j ∈ t, m j)^p := local_test t ht
    _ ≤ _ := by
      convert Real.rpow_le_rpow hgood hsum hp.le using 1
      rw [Real.mul_rpow hk.le (by positivity : (0:ℝ)≤2*l), Real.mul_rpow (by norm_num : (0:ℝ)≤2) hl.le]
  rw [Real.rpow_sub_one hk.ne', ← mul_div_assoc]
  apply (le_div_iff₀ hk).mpr
  apply (mul_le_mul_right hlo).mp
  convert hh using 1 <;> ring

theorem shell_squared_projection (s : Finset ι) (m : ι → ℝ) (e : ι → Space d)
    (v : Space d) (hv : ‖v‖=1) {p l : ℝ} (hp : 1/2<p) (hp' : p<1) (hl : 0<l)
    (mass : ∀ i ∈ s, l ≤ m i ∧ m i ≤ 2*l)
    (local_test : ∀ t ⊆ s, ‖∑ j ∈ t, m j ^ p • e j‖ ≤ (∑ j ∈ t, m j)^p) :
    ∑ j ∈ s, ⟪e j,v⟫^2 ≤ 2*((2:ℝ)^p)^2/(2*p-1)*(s.card:ℝ)^(2*p-1) := by
  classical
  let C := ((2:ℝ)^p)^2/(2*p-1)
  have hq : 0<2*p-1 := by linarith
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) hq.le
  have oneSide (t : Finset ι) (ht : t ⊆ s) (w : Space d) (hw : ‖w‖=1) (hx : ∀ j ∈ t, 0≤⟪e j,w⟫) :
      ∑ j ∈ t, ⟪e j,w⟫^2 ≤ C * (s.card:ℝ)^(2*p-1) := by
    apply le_trans (exceedance_to_square t (fun j => ⟪e j,w⟫) hp hp' hx (A:=(2:ℝ)^p) ?_)
    · apply mul_le_mul_of_nonneg_left _ hC
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hq.le
      exact_mod_cast Finset.card_le_card ht
    · intro T hT i hi hmin
      exact projection_min_bound s m e w hw (by linarith) hl mass local_test (hT.trans ht) hi
        (hx i (hT hi)) hmin
  let P := s.filter (fun i => 0 ≤ ⟪e i,v⟫)
  let N := s.filter (fun i => ¬0 ≤ ⟪e i,v⟫)
  have h1 := oneSide P (Finset.filter_subset _ _) v hv (fun j hj => (Finset.mem_filter.mp hj).2)
  have h2 := oneSide N (Finset.filter_subset _ _) (-v) (by simpa using hv)
    (fun j hj => by rw [inner_neg_right]; exact neg_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hj).2))
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ ⟪e i,v⟫)]
  simp only [inner_neg_right, neg_sq] at h2
  change (∑ i ∈ P, ⟪e i,v⟫^2) + (∑ i ∈ N, ⟪e i,v⟫^2) ≤ _
  calc
    _ ≤ C*(s.card:ℝ)^(2*p-1)+C*(s.card:ℝ)^(2*p-1) := add_le_add h1 h2
    _ = _ := by dsimp only [C]; ring
end GS
