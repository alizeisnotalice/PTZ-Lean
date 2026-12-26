import R339.CSWZEntropyIncrement
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
local instance (priority:=2000) {I:Type*}:DecidableEq (Option I):=Classical.decEq _

def truncationLabel {I:Type*}(p:I→Prop)(i:I):Option I:=if p i then some i else none

lemma truncation_weight_good {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop){i:I}(hi:i∈T)(hp:p i):
    pushWeight T w (truncationLabel p) (some i)=w i:=by
  unfold pushWeight
  have he:T.filter (fun j=>truncationLabel p j=some i)={i}:=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_singleton]
    unfold truncationLabel
    split
    · simp only [Option.some.injEq]
      constructor
      · exact fun h=>h.2
      · rintro rfl;exact ⟨hi,rfl⟩
    · simp
      intro hj
      exact False.elim (by subst j;contradiction)
  rw [he,Finset.sum_singleton]

lemma truncation_weight_bad {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop):
    pushWeight T w (truncationLabel p) none=∑i∈T.filter (fun i=>¬p i),w i:=by
  unfold pushWeight
  apply Finset.sum_congr
  · ext i;simp [truncationLabel]
  · simp

lemma truncation_image {I:Type*}(T:Finset I)(p:I→Prop):
    T.image (truncationLabel p)=((T.filter p).image some)∪
      (if (T.filter fun i=>¬p i).Nonempty then {none} else ∅):=by
  ext z
  cases z with
  |none=>
    simp only [Finset.mem_image,Finset.mem_union,Finset.mem_filter,reduceCtorEq,false_and,and_false,exists_false,false_or]
    by_cases h:(T.filter fun i=>¬p i).Nonempty
    · simp only [h,if_true,Finset.mem_singleton]
      obtain ⟨i,hi⟩:=h
      exact ⟨fun _=>trivial,fun _=>⟨i,(Finset.mem_filter.mp hi).1,by simp [truncationLabel,(Finset.mem_filter.mp hi).2]⟩⟩
    · simp only [h,if_false,Finset.notMem_empty,iff_false]
      intro ⟨i,hi,he⟩
      by_cases H:p i
      · simp [truncationLabel,H] at he
      · exact h ⟨i,Finset.mem_filter.mpr ⟨hi,H⟩⟩
  |some i=>
    simp only [Finset.mem_image,Finset.mem_union,Finset.mem_filter,Option.some.injEq]
    have hNone: some i∉(if (T.filter fun i=>¬p i).Nonempty then ({none}:Finset (Option I)) else ∅):=by split <;> simp
    rw [or_iff_left hNone]
    constructor
    · rintro ⟨j,hj,hE⟩
      by_cases H:p j
      · simp [truncationLabel,H] at hE
        exact ⟨j,⟨hj,H⟩,hE⟩
      · simp [truncationLabel,H] at hE
    · rintro ⟨j,⟨hj,H⟩,rfl⟩
      exact ⟨j,hj,by simp [truncationLabel,H]⟩

lemma shannon_truncate_formula {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop):
    shannon (T.image (truncationLabel p)) (pushWeight T w (truncationLabel p))=
      shannon (T.filter p) w+Real.negMulLog (∑i∈T.filter (fun i=>¬p i),w i):=by
  rw [truncation_image]
  unfold shannon
  rw [Finset.sum_union]
  · rw [Finset.sum_image (fun i hi j hj h=>Option.some.inj h)]
    have hG:∀i∈T.filter p,Real.negMulLog (pushWeight T w (truncationLabel p) (some i))=Real.negMulLog (w i):=by
      intro i hi
      rw [truncation_weight_good T w p (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hG]
    congr 1
    by_cases h:(T.filter fun i=>¬p i).Nonempty
    · simp [h,truncation_weight_bad]
    · rw [if_neg h,Finset.sum_empty,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,Real.negMulLog_zero]
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    by_cases h:(T.filter fun i=>¬p i).Nonempty <;> simp [h] at hz'

lemma shannon_truncate_loss {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop):
    shannon T w-shannon (T.image (truncationLabel p)) (pushWeight T w (truncationLabel p))=
      shannon (T.filter fun i=>¬p i) w-Real.negMulLog (∑i∈T.filter (fun i=>¬p i),w i):=by
  rw [shannon_truncate_formula]
  unfold shannon
  rw [←Finset.sum_filter_add_sum_filter_not (s:=T) (p:=p)]
  ring

/-- Discarding an aligned outside region cannot increase the
entropy gain between two genuinely nested partitions. The inside
labels remain distinct and the outside labels are each coalesced
to one atom at both scales. -/
theorem shannon_truncated_increment_le {I J:Type*}(T:Finset I)(w:I→ℝ)(g:I→J)
    (hw:∀i∈T,0≤w i)(p:I→Prop)(q:J→Prop)(hPQ:∀i∈T,p i↔q (g i)):
    shannon (T.image (truncationLabel p)) (pushWeight T w (truncationLabel p))-
      shannon ((T.image g).image (truncationLabel q)) (pushWeight (T.image g) (pushWeight T w g) (truncationLabel q))≤
      shannon T w-shannon (T.image g) (pushWeight T w g):=by
  let U:=T.filter (fun i=>¬p i)
  let V:=(T.image g).filter (fun j=>¬q j)
  have hV:U.image g=V:=by
    ext j
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨hi,hp⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi,fun H=>hp ((hPQ i hi).mpr H)⟩
    · intro h
      obtain ⟨hJ,hq⟩:=Finset.mem_filter.mp h
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hJ
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,fun H=>hq ((hPQ i hi).mp H)⟩,rfl⟩
  have hW:∀j∈V,pushWeight U w g j=pushWeight T w g j:=by
    intro j hj
    unfold pushWeight
    apply Finset.sum_congr
    · ext i
      simp only [U,Finset.mem_filter]
      exact ⟨fun H=>⟨H.1.1,H.2⟩,fun H=>⟨⟨H.1,fun hp=>(Finset.mem_filter.mp hj).2 (by rw [←H.2];exact (hPQ i H.1).mp hp)⟩,H.2⟩⟩
    · simp
  have hMass:∑j∈V,pushWeight T w g j=∑i∈U,w i:=by
    rw [Finset.sum_congr rfl (fun j hj=>(hW j hj).symm),←hV,pushWeight_sum]
  have hE:shannon V (pushWeight T w g)≤shannon U w:=by
    unfold shannon
    rw [Finset.sum_congr rfl (fun j hj=>congrArg Real.negMulLog (hW j hj).symm),←hV]
    exact shannon_push_le U w g (fun i hi=>hw i (Finset.mem_filter.mp hi).1)
  have h1:=shannon_truncate_loss T w p
  have h2:=shannon_truncate_loss (T.image g) (pushWeight T w g) q
  change _=shannon U w-Real.negMulLog (∑i∈U,w i) at h1
  change _=shannon V (pushWeight T w g)-Real.negMulLog (∑j∈V,pushWeight T w g j) at h2
  rw [hMass] at h2
  linarith

end
end R339.CSWZ
