import Gilbert.Gram
noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace GS

/-- Concavity tangent at k, including k=1 and 0<q≤1. -/
lemma pow_increment {k q : ℝ} (hk : 1 ≤ k) (hq : 0<q) (hq' : q≤1) :
    q*k^(q-1) ≤ k^q - (k-1)^q := by
  have hkp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hdiv : 1/k ≤ 1 := (div_le_one hkp).mpr hk
  have h := rpow_one_add_le_one_add_mul_self (s := -(1/k)) (by linarith) hq.le hq'
  have he : k-1 = k*(1+ -(1/k)) := by field_simp; ring
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hkp.le q)
  rw [he, Real.mul_rpow hkp.le (by linarith),Real.rpow_sub_one hkp.ne']
  linarith only [hm, show k^q*(1+q * -(1/k)) = k^q-q*(k^q/k) by ring]

/-- Sharp weak-to-strong sum bound for finite positive projection lists. Instead
of sorting, peel a minimizing entry and charge it to a concavity increment. -/
theorem exceedance_to_square {ι : Type*} (s : Finset ι) (x : ι → ℝ) {p A : ℝ}
    (hp : 1/2 < p) (hp' : p < 1)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (weak : ∀ t ⊆ s, ∀ i ∈ t, (∀ j ∈ t, x i ≤ x j) → x i ≤ A*(t.card:ℝ)^(p-1)) :
    ∑ i ∈ s, x i^2 ≤ A^2/(2*p-1) * (s.card:ℝ)^(2*p-1) := by
  classical
  let q := 2*p-1
  have hq : 0<q := by dsimp [q]; linarith
  have hq' : q≤1 := by dsimp [q]; linarith
  change _ ≤ A^2/q*(s.card:ℝ)^q
  induction' s using Finset.strongInductionOn with s ih
  by_cases h : s.Nonempty
  · obtain ⟨i,hi,hm⟩ := s.exists_min_image x h
    have wi := weak s (Finset.Subset.refl s) i hi hm
    have wi2 := mul_self_le_mul_self (hx i hi) wi
    have equality : (s.card:ℝ)^(p-1)*(s.card:ℝ)^(p-1) = (s.card:ℝ)^(q-1) := by
      rw [← Real.rpow_add (by exact_mod_cast (Finset.card_pos.mpr h) : (0:ℝ)<s.card)]; congr 1; dsimp [q]; ring
    have hi2 : x i^2 ≤ A^2 * (s.card:ℝ)^(q-1) := by
      rw [← equality]; simpa [sq,mul_mul_mul_comm] using wi2
    have herase := ih (s.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hx _ (Finset.mem_of_mem_erase hj))
      (fun t ht => weak t (ht.trans (Finset.erase_subset _ _)))
    have hc : ((s.erase i).card:ℝ) = (s.card:ℝ)-1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr h)]; norm_num
    rw [hc] at herase
    have inc := pow_increment (k := s.card) (q := q) (by exact_mod_cast Finset.one_le_card.mpr h) hq hq'
    have hpos : 0 ≤ A^2/q := by positivity
    have step := mul_le_mul_of_nonneg_left inc hpos
    have cancel : (A^2/q)*q = A^2 := div_mul_cancel₀ _ hq.ne'
    rw [← Finset.add_sum_erase _ _ hi]
    nlinarith [show A^2/q*(q*(s.card:ℝ)^(q-1)) = A^2*(s.card:ℝ)^(q-1) by rw [← mul_assoc,cancel]]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h,Real.zero_rpow hq.ne']

end GS
