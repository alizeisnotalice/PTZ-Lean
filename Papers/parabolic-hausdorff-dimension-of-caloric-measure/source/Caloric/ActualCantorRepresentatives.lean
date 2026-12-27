import Caloric.ActualSpatialSharpForeignSeparation

/-! Exact source representatives: true rightmost point in each compact
prefix group. Siblings have separation exactly b; distinct parents
have the stronger G=b/ρ−1. The group hull intervals are genuine with
both endpoints attained, which allows actual time-law gap alignment. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset

theorem actual_sibling_representatives_dist {b ρ:ℝ}(hb:0 < b)(hρ:0 < ρ)
    {k:ℕ}(hk:0 < k){e f:Fin k → Bool}
    (hSib:∀j:Fin k,(j:ℕ) < k-1 → e j=f j)
    (hLast:e ⟨k-1,by omega⟩≠f ⟨k-1,by omega⟩):
    |rescaledCantorPoint b ρ e-rescaledCantorPoint b ρ f|=b := by
  classical
  let i:Fin k:=⟨k-1,by omega⟩
  let E(j:Fin k):ℝ:=digit (e j)*ρ^(j:ℕ)
  let F(j:Fin k):ℝ:=digit (f j)*ρ^(j:ℕ)
  have hEq:(∑j∈(univ:Finset (Fin k)).erase i,E j)=∑j∈(univ:Finset (Fin k)).erase i,F j:=by
    apply sum_congr rfl
    intro j hj
    have hne:j≠i:=(mem_erase.mp hj).1
    have hlt:(j:ℕ) < k-1:=by
      by_contra hn
      apply hne
      apply Fin.ext
      dsimp [i];omega
    unfold E F;rw [hSib j hlt]
  have hE: (∑j:Fin k,E j)= (∑j∈(univ:Finset (Fin k)).erase i,E j)+E i:=
    (sum_erase_add _ _ (mem_univ i)).symm
  have hF: (∑j:Fin k,F j)= (∑j∈(univ:Finset (Fin k)).erase i,F j)+F i:=
    (sum_erase_add _ _ (mem_univ i)).symm
  have he:rescaledCantorPoint b ρ e-rescaledCantorPoint b ρ f= -b*(digit (e i)-digit (f i)):=by
    unfold rescaledCantorPoint cantorPrefix
    change -b*(∑j,E j)/ρ^(k-1)- -b*(∑j,F j)/ρ^(k-1)=_
    rw [hE,hF,hEq]
    unfold E F i
    field_simp [ne_of_gt (pow_pos hρ (k-1))]
    ring
  have hD:|digit (e i)-digit (f i)|=1:=by
    have hne:e i≠f i:=hLast
    cases he':e i <;> cases hf':f i
    · exact (hne (he'.trans hf'.symm)).elim
    · norm_num [he',hf',digit]
    · norm_num [he',hf',digit]
    · exact (hne (he'.trans hf'.symm)).elim
  rw [he,abs_mul,abs_neg,abs_of_pos hb,hD,mul_one]

/-- Distinct canonical true representatives are separated by at least b. -/
theorem actual_distinct_representatives_dist {b ρ:ℝ}(hb:0 < b)(hb1:b ≤ 1)
    (hρ:0 < ρ)(hρ3:ρ ≤ 1/3)(hB:b ≤ 1-ρ)(hSmall:2*ρ ≤ b)
    {k:ℕ}(hk:0 < k){e f:Fin k → Bool}(hNe:e≠f):
    b ≤ |rescaledCantorPoint b ρ e-rescaledCantorPoint b ρ f| := by
  have hρ1:ρ < 1:=by linarith
  by_cases hParent:∃j:Fin k,(j:ℕ) < k-1∧e j≠f j
  · have hSep:=actual_foreign_parent_separation hb hρ hρ3 hB hParent
      (actual_rescaled_prefix_right_mem (b:=b) hρ hρ1 e)
      (actual_rescaled_prefix_right_mem (b:=b) hρ hρ1 f)
    have hG:b ≤ b/ρ-1:=by
      have h2:2 ≤ b/ρ:=(le_div_iff₀ hρ).2 (by linarith)
      linarith
    exact hG.trans hSep
  · have hSib:∀j:Fin k,(j:ℕ) < k-1 → e j=f j:=by
      intro j hj;by_contra he;exact hParent ⟨j,hj,he⟩
    have hLast:e ⟨k-1,by omega⟩≠f ⟨k-1,by omega⟩:=by
      intro hEq
      apply hNe;funext j
      by_cases hLt:(j:ℕ) < k-1
      · exact hSib j hLt
      · have hj:j=⟨k-1,by omega⟩:=Fin.ext (by change j.val=k-1;omega)
        rwa [hj]
    exact (actual_sibling_representatives_dist hb hρ hk hSib hLast).ge

/-- Actual ordered hull geometry, all points of the right group lie at
least b−ξ above all points of the left group. In particular, the true
aligned shorter gap has length  ≥ b−2ξ, even if representative positions
are arbitrary within their own attained hulls. -/
theorem actual_ordered_group_hull_gap {b ρ:ℝ}(hb:0 < b)(hb1:b ≤ 1)(hρ:0 < ρ)
    (hρ3:ρ ≤ 1/3)(hB:b ≤ 1-ρ)(hSmall:2*ρ ≤ b)
    {k:ℕ}(hk:0 < k){e f:Fin k → Bool}
    (hOrd:rescaledCantorPoint b ρ e < rescaledCantorPoint b ρ f)
    {x y:ℝ}(hx:x∈rescaledCantorPiece b ρ e)(hy:y∈rescaledCantorPiece b ρ f):
    b-groupHullWidth b ρ ≤ y-x := by
  have hρ1:ρ < 1:=by linarith
  have hNe:e≠f:=fun h=>hOrd.ne (congrArg (rescaledCantorPoint b ρ) h)
  have hSep:=actual_distinct_representatives_dist hb hb1 hρ hρ3 hB hSmall hk hNe
  rw [abs_of_neg (sub_neg.mpr hOrd)] at hSep
  have hX:=rescaled_piece_box hb.le hρ hρ1 hk e hx
  have hY:=rescaled_piece_box hb.le hρ hρ1 hk f hy
  linarith [hX.2,hY.1]

end Caloric.Actual
