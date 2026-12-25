import R411.ScalarHilbertL2
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

abbrev CZInterval := ℝ×ℝ
def czInterval (i : CZInterval) := Ico i.1 i.2
def czLength (i : CZInterval) := i.2-i.1
def czMass (f : ℝ→ℂ) (i : CZInterval) : ℝ := ∫ x in czInterval i,‖f x‖

lemma czMass_nonneg (f : ℝ→ℂ) (i : CZInterval) : 0 ≤ czMass f i :=
  integral_nonneg (fun _=>norm_nonneg _)

lemma czMass_le {f : ℝ→ℂ} (hf : Integrable f) {i j : CZInterval} (h : czInterval i⊆czInterval j) :
    czMass f i ≤ czMass f j :=
  setIntegral_mono_set hf.norm.integrableOn (by filter_upwards; exact fun _=>norm_nonneg _) (Eventually.of_forall h)

structure CZSelection (f : ℝ→ℂ) (α : ℝ) (a b : ℝ) (J : ℕ) where
  S : Finset CZInterval
  inside : ∀ i ∈ S,a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b
  heavy : ∀ i ∈ S,α*czLength i < czMass f i ∧ czMass f i ≤ 2*α*czLength i
  disjoint : ∀ i ∈ S,∀ j ∈ S,i ≠ j→Disjoint (czInterval i) (czInterval j)
  light : ∀ x ∈ Ico a b,(∀ i ∈ S,x ∉ czInterval i)→
    ∃ i : CZInterval,x ∈ czInterval i ∧ 0 < czLength i ∧ czLength i ≤ (b-a)/(2:ℝ)^J ∧ czMass f i ≤ α*czLength i

/-- Finite genuine dyadic first-hit selection. Heavy intervals stop at
their first crossing; every unselected point is in an actual tiny
low-average leaf. No differentiation or hidden maximal decomposition
premise is used. -/
theorem czSelection_exists {f : ℝ→ℂ} (hf : Integrable f) {α : ℝ} (hα : 0 < α) :
    ∀ J : ℕ,∀ a b : ℝ,a < b→czMass f (a,b) ≤ 2*α*(b-a)→Nonempty (CZSelection f α a b J) := by
  intro J
  induction J with
  | zero =>
    intro a b hab hm
    by_cases h : α*(b-a) < czMass f (a,b)
    · refine ⟨⟨{(a,b)},?_,?_,?_,?_⟩⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨le_rfl,hab,le_rfl⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨h,hm⟩
      · intro i hi j hj hij; exact (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
      · intro x hx hnot; exact (hnot (a,b) (by simp) hx).elim
    · refine ⟨⟨∅,by simp,by simp,by simp,?_⟩⟩
      intro x hx hnot
      exact ⟨(a,b),hx,sub_pos.mpr hab,by simp [czLength],le_of_not_gt h⟩
  | succ J IH =>
    intro a b hab hm
    by_cases h : α*(b-a) < czMass f (a,b)
    · refine ⟨⟨{(a,b)},?_,?_,?_,?_⟩⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨le_rfl,hab,le_rfl⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; exact ⟨h,hm⟩
      · intro i hi j hj hij; exact (hij ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim
      · intro x hx hnot; exact (hnot (a,b) (by simp) hx).elim
    · let c := (a+b)/2
      have hac : a < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hML : czMass f (a,c) ≤ 2*α*(c-a) := by
        refine (czMass_le hf (i:=(a,c)) (j:=(a,b)) (show Ico a c⊆Ico a b from Ico_subset_Ico_right hcb.le)).trans ((le_of_not_gt h).trans_eq ?_)
        dsimp [c]; ring
      have hMR : czMass f (c,b) ≤ 2*α*(b-c) := by
        refine (czMass_le hf (i:=(c,b)) (j:=(a,b)) (show Ico c b⊆Ico a b from Ico_subset_Ico_left hac.le)).trans ((le_of_not_gt h).trans_eq ?_)
        dsimp [c]; ring
      obtain ⟨L⟩ := IH a c hac hML
      obtain ⟨R⟩ := IH c b hcb hMR
      refine ⟨⟨L.S∪R.S,?_,?_,?_,?_⟩⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h|h
        · obtain ⟨h1,h2,h3⟩ := L.inside i h
          exact ⟨h1,h2,h3.trans hcb.le⟩
        · obtain ⟨h1,h2,h3⟩ := R.inside i h
          exact ⟨hac.le.trans h1,h2,h3⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h|h
        · exact L.heavy i h
        · exact R.heavy i h
      · intro i hi j hj hij
        have hcross (i j : CZInterval) (hi : i ∈ L.S) (hj : j ∈ R.S) : Disjoint (czInterval i) (czInterval j) := by
          rw [Set.disjoint_left]
          intro x hx hy
          exact not_lt_of_ge ((R.inside j hj).1.trans hy.1) (hx.2.trans_le (L.inside i hi).2.2)
        rcases Finset.mem_union.mp hi with hi|hi  <;> rcases Finset.mem_union.mp hj with hj|hj
        · exact L.disjoint i hi j hj hij
        · exact hcross i j hi hj
        · exact (hcross j i hj hi).symm
        · exact R.disjoint i hi j hj hij
      · intro x hx hnot
        by_cases hx' : x < c
        · obtain ⟨i,hi,hpos,hsmall,hlight⟩ := L.light x ⟨hx.1,hx'⟩ (fun i hi=>hnot i (Finset.mem_union_left _ hi))
          refine ⟨i,hi,hpos,hsmall.trans_eq ?_,hlight⟩
          dsimp [c]
          rw [pow_succ]
          field_simp
          ring
        · obtain ⟨i,hi,hpos,hsmall,hlight⟩ := R.light x ⟨le_of_not_gt hx',hx.2⟩ (fun i hi=>hnot i (Finset.mem_union_right _ hi))
          refine ⟨i,hi,hpos,hsmall.trans_eq ?_,hlight⟩
          dsimp [c]
          rw [pow_succ]
          field_simp
          ring

end
end R411
