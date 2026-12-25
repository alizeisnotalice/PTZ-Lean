import R411.ScalarCZDecomposition
import R411.ScalarBadKernel
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

/-- A fixed real point can belong to at most two closures of half-open
intervals with disjoint interiors and positive lengths. -/
lemma czClosedMultiplicity (S : Finset CZInterval) (hpos : ∀ i∈S,i.1 < i.2)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) (t : ℝ) :
    (S.filter fun i=>t∈Icc i.1 i.2).card≤2 := by
  let T := S.filter fun i=>t∈Icc i.1 i.2
  let f (i : T) : Bool := decide (i.val.1<t)
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hi := Finset.mem_filter.mp i.property
    have hj := Finset.mem_filter.mp j.property
    have hsame : i.val.1<t ↔ j.val.1<t := by
      constructor <;> intro h
      · have H : f i=true := by simp [f,h]
        have H' : f j=true := hij.symm.trans H
        simpa [f] using H'
      · have H : f j=true := by simp [f,h]
        have H' : f i=true := hij.trans H
        simpa [f] using H'
    have hd' := Set.disjoint_left.mp (hd i.val hi.1 j.val hj.1 hne)
    by_cases h : i.val.1<t
    · have hj' := hsame.mp h
      let x := (max i.val.1 j.val.1+t)/2
      have hh : max i.val.1 j.val.1<t := max_lt h hj'
      have hx1 : max i.val.1 j.val.1≤x := by dsimp [x]; linarith
      have hx2 : x<t := by dsimp [x]; linarith
      exact hd' ⟨(le_max_left _ _).trans hx1,hx2.trans_le hi.2.2⟩
        ⟨(le_max_right _ _).trans hx1,hx2.trans_le hj.2.2⟩
    · have hj' : ¬j.val.1<t := fun h'=>h (hsame.mpr h')
      have he : i.val.1=t := le_antisymm hi.2.1 (le_of_not_gt h)
      have he' : j.val.1=t := le_antisymm hj.2.1 (le_of_not_gt hj')
      exact hd' ⟨hi.2.1,by rw [← he]; exact hpos _ hi.1⟩ ⟨hj.2.1,by rw [← he']; exact hpos _ hj.1⟩
  simpa using Fintype.card_le_of_injective f hf

lemma czNear_boundaries (i : CZInterval) (x r : ℝ)
    (h : abs (r-abs (x-czCenter i))≤czHalf i) :
    x-r∈Icc i.1 i.2 ∨ x+r∈Icc i.1 i.2 := by
  unfold czHalf czCenter at h
  rcases le_or_gt 0 (x-(i.1+i.2)/2) with hp|hn
  · rw [abs_of_nonneg hp,abs_le] at h
    left
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  · rw [abs_of_neg hn,abs_le] at h
    right
    exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma czNearMultiplicity (S : Finset CZInterval) (hpos : ∀ i∈S,i.1 < i.2)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) (x r : ℝ) :
    (S.filter fun i=>abs (r-abs (x-czCenter i))≤czHalf i).card≤4 := by
  let A := S.filter fun i=>x-r∈Icc i.1 i.2
  let B := S.filter fun i=>x+r∈Icc i.1 i.2
  have H : (S.filter fun i=>abs (r-abs (x-czCenter i))≤czHalf i)⊆A∪B := by
    intro i hi
    obtain ⟨hi,hnear⟩ := Finset.mem_filter.mp hi
    rcases czNear_boundaries i x r hnear with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  have hA : A.card≤2 := czClosedMultiplicity S hpos hd (x-r)
  have hB : B.card≤2 := czClosedMultiplicity S hpos hd (x+r)
  exact (Finset.card_le_card H).trans ((Finset.card_union_le _ _).trans (by omega))

end
end R411
