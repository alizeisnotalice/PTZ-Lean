import R17.RunStartBudget
import R17.GridMarkovLaw

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 4500000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma actualRow_entry_bounds {P:I→I→ℝ} (hP:RowStochastic P) (i j:I):0 ≤ P i j∧P i j ≤ 1:=
  ⟨hP.1 i j,(single_le_sum (fun t _=>hP.1 i t) (Finset.mem_univ j)).trans_eq (hP.2 i)⟩

lemma actualMarginal_bounds (P:ℕ→I→I→ℝ) (u:I→ℝ)
    (hu:∀i,0 ≤ u i) (hum:∑i,u i=1) (hP:∀l,RowStochastic (P l)) (k:ℕ) (i:I):
    0 ≤ marginals P u k i∧marginals P u k i ≤ 1:=
  ⟨marginals_nonneg P u hu hP k i,(single_le_sum (fun j _=>marginals_nonneg P u hu hP k j) (Finset.mem_univ i)).trans_eq
    ((marginals_mass P u hP k).trans hum)⟩

/-- Spatial probability marginals are genuinely globally Lipschitz
when each actual transition entry is. Constants may depend on the finite
depth; only the derivative receiver controls their uniform integral. -/
theorem actualMarginal_lipschitz (P:ℕ→I→I→X d→ℝ) (u:I→ℝ)
    (hu:∀i,0 ≤ u i) (hum:∑i,u i=1)
    (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)):
    ∀k i,∃K:ℝ≥0,LipschitzWith K (fun x=>marginals (fun l a b=>P l a b x) u k i):=by
  intro k
  induction k with
  | zero=>
    intro i
    exact ⟨0,by simpa [marginals] using (LipschitzWith.const (u i) : LipschitzWith 0 (fun _:X d=>u i))⟩
  | succ k ih=>
    intro i
    change ∃K:ℝ≥0,LipschitzWith K (fun x=>∑j,marginals (fun l a b=>P l a b x) u k j*P k j i x)
    apply finiteLipschitz_sum
    intro j
    obtain ⟨K,hK⟩:=ih j
    obtain ⟨L,hL⟩:=hLip k j i
    refine ⟨K*1+1*L,?_⟩
    change LipschitzWith _ (fun x=>marginals (fun l a b=>P l a b x) u k j *P k j i x)
    have hB:∀x,‖marginals (fun l a b=>P l a b x) u k j‖ ≤ (1:ℝ≥0):=by
      intro x
      have H:=actualMarginal_bounds (fun l a b=>P l a b x) u hu hum (fun l=>hP l x) k j
      simpa [Real.norm_of_nonneg H.1] using H.2
    have hB':∀x,‖P k j i x‖ ≤ (1:ℝ≥0):=by
      intro x
      have H:=actualRow_entry_bounds (hP k x) j i
      simpa [Real.norm_of_nonneg H.1] using H.2
    simpa [add_comm,mul_comm] using bounded_lipschitz_mul hK hL hB hB'

theorem runMass_lipschitz (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1)
    (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)) (k:ℕ) (i:Fin (N+1)) (n:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>runMass N (fun l a b=>P l a b x) u k i n):=by
  let Q:=fun l (a b:Fin (N+1)×I) (x:X d)=>runStartRow (timeTag N l) (fun j j'=>P l j j' x) a b
  have hQ:∀l x,RowStochastic (fun a b=>Q l a b x):=fun l x=>runStartRow_stochastic _ (hP l x)
  have hQL:∀l a b,∃K:ℝ≥0,LipschitzWith K (Q l a b):=by
    intro l a b
    unfold Q runStartRow
    split_ifs
    all_goals first | exact hLip _ _ _ | exact ⟨0,LipschitzWith.const 0⟩
  exact actualMarginal_lipschitz Q u hu hum hQ hQL (k+1) (i,n)

lemma blockMaximum_lipschitz (G:ℕ→X d→ℝ) {K:ℝ≥0} (hG:∀i,LipschitzWith K (G i))
    (i k:ℕ) : LipschitzWith K (blockMaximum G i k):=by
  by_cases hik:i ≤ k
  · exact finiteMaximum_lipschitz (nonempty_Icc.mpr hik) (fun j _=>hG j)
  · have he:Finset.Icc i k=∅:=by exact Finset.Icc_eq_empty hik
    unfold blockMaximum finiteMaximum
    simp only [he,Finset.coe_empty,Set.image_empty]
    exact (LipschitzWith.const (sSup (∅:Set ℝ))).weaken bot_le

lemma blockMaximum_compact (G:ℕ→X d→ℝ) (hG:∀i,HasCompactSupport (G i)) (i k:ℕ):
    HasCompactSupport (blockMaximum G i k):=by
  by_cases hik:i ≤ k
  · let U:=⋃j∈(Finset.Icc i k:Set ℕ),tsupport (G j)
    have hU:IsCompact U:=(Finset.Icc i k).isCompact_biUnion (f:=fun j=>tsupport (G j)) (fun j _=>hG j)
    refine HasCompactSupport.of_support_subset_isCompact hU ?_
    intro x hx
    obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
    exact Set.mem_iUnion₂.mpr ⟨j,hj,subset_tsupport _ (by intro H;exact hx (he.trans H))⟩
  · have he:Finset.Icc i k=∅:=Finset.Icc_eq_empty hik
    unfold blockMaximum finiteMaximum
    simp [he]
    exact HasCompactSupport.zero

lemma blockIncrement_lipschitz (G H:ℕ→X d→ℝ) {KG KH:ℝ≥0}
    (hG:∀i,LipschitzWith KG (G i)) (hH:∀i,LipschitzWith KH (H i)) (i k:ℕ):
    ∃K:ℝ≥0,LipschitzWith K (blockIncrement G H i k):=by
  unfold blockIncrement
  split_ifs
  · exact ⟨KG+KH,(blockMaximum_lipschitz G hG i k).sub (hH i)⟩
  · exact ⟨KG+KG,(blockMaximum_lipschitz G hG i k).sub (blockMaximum_lipschitz G hG i (k-1))⟩

lemma blockIncrement_compact (G H:ℕ→X d→ℝ)
    (hG:∀i,HasCompactSupport (G i)) (hH:∀i,HasCompactSupport (H i)) (i k:ℕ):
    HasCompactSupport (blockIncrement G H i k):=by
  unfold blockIncrement
  split_ifs
  · simpa only [sub_eq_add_neg] using (blockMaximum_compact G hG i k).add (hH i).neg'
  · simpa only [sub_eq_add_neg] using (blockMaximum_compact G hG i k).add (blockMaximum_compact G hG i (k-1)).neg'

lemma blockMaximum_succ (G:ℕ→X d→ℝ) {i k:ℕ} (hik:i ≤ k) (x:X d):
    blockMaximum G i (k+1) x=max (blockMaximum G i k x) (G (k+1) x):=by
  apply le_antisymm
  · obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (by omega:i ≤ k+1)) G x
    change blockMaximum G i (k+1) x=G j x at he
    rw [he]
    have hj':=(Finset.mem_Icc.mp hj)
    by_cases h:j ≤ k
    · exact (blockMaximum_ge G hj'.1 h x).trans (le_max_left _ _)
    · have he:j=k+1:=by omega
      rw [he];exact le_max_right _ _
  · apply max_le
    · obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
      change blockMaximum G i k x=G j x at he
      rw [he]
      exact blockMaximum_ge G (Finset.mem_Icc.mp hj).1 (by have H:=(Finset.mem_Icc.mp hj).2;omega) x
    · exact blockMaximum_ge G (by omega) le_rfl x

/-- Exact shared-radius receiver for actual increments, conditional only
on the literal common reference values W and their oscillation envelope. -/
theorem blockIncrement_abs_bound (G H W:ℕ→X d→ℝ) (v:ℕ→X d→ℝ)
    (hprev:∀k>0,∀x,W k x ≤ G (k-1) x) (hcur:∀k x,W k x ≤ G k x)
    (hGH:∀k x,|G k x-H k x| ≤ v k x)
    (hGW:∀k x,|G k x-W k x| ≤ v k x)
    {i k:ℕ} (hik:i ≤ k) (x:X d):|blockIncrement G H i k x| ≤ v k x:=by
  unfold blockIncrement
  by_cases he:k=i
  · rw [if_pos he,he,blockMaximum_self]
    exact hGH _ _
  · rw [if_neg he]
    have hlt:i ≤ k-1:=by omega
    have hk:0 < k:=by omega
    have H:=blockMaximum_succ G hlt x
    rw [show k-1+1=k by omega] at H
    rw [H]
    have H1:=max_increment_shared ((hprev k hk x).trans (blockMaximum_ge G hlt le_rfl x))
      (hcur k x) ((le_abs_self _).trans (hGW k x))
    rw [abs_of_nonneg H1.1]
    exact H1.2

end
end R17
