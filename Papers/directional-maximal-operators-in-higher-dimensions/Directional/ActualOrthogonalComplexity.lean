import Directional.ActualRankReduction
import Mathlib.Analysis.InnerProductSpace.Orthonormal
namespace Directional
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def vectorForm {d:ℕ}(v:EVec d):Form (EVec d):=(innerSL ℝ v).toLinearMap
@[simp] lemma vectorForm_apply {d:ℕ}(v u:EVec d):vectorForm v u=⟪v,u⟫_ℝ:=rfl

/-- Literal orthogonal complexity. Unlike ordinary complexity, it has
no arbitrary linear-image constructor that could trivialize the
orthogonal requirement. A slice acts in an actual containing
Euclidean subspace, with one orthonormal basis for all coordinate pairs. -/
inductive OrthComplexity:(d:ℕ)→ℕ→Set (EVec d)→Prop
  | axis {d b:ℕ}(S:Set (EVec d))(v:EVec d)(h:∀u∈S,∃a:ℝ,u=a•v):OrthComplexity d b S
  | widen {d b:ℕ}{S:Set (EVec d)}(h:OrthComplexity d b S):OrthComplexity d (b+1) S
  | union {d b:ℕ}{S T:Set (EVec d)}(hS:OrthComplexity d b S)(hT:OrthComplexity d b T):OrthComplexity d (b+1) (S∪T)
  | slice {d m b:ℕ}(hm:2 ≤ m)(f:Fin m→EVec d)(hf:Orthonormal ℝ f)(S:Set (EVec d))
      (hspan:S⊆Submodule.span ℝ (Set.range f))
      (hz:∀i,OrthComplexity d b (coordinateZero (fun j=>vectorForm (f j)) i S))
      (hs:∀i j:Fin m,i < j→∀l:ℤ,OrthComplexity d b (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S)):
      OrthComplexity d (b+1) S

lemma orth_empty (d b:ℕ):OrthComplexity d b ∅:=OrthComplexity.axis _ 0 (fun _ h=>False.elim (not_mem_empty _ h))
lemma orth_widen {d b c:ℕ}{S:Set (EVec d)}(h:OrthComplexity d b S)(hbc:b ≤ c):OrthComplexity d c S:=by
  induction c,hbc using Nat.le_induction with
  |base=>exact h
  |succ c hc ih=>exact OrthComplexity.widen ih
theorem orth_hereditary {d b:ℕ}{S:Set (EVec d)}(h:OrthComplexity d b S){T:Set (EVec d)}(hT:T⊆S):OrthComplexity d b T:=by
  induction h generalizing T with
  |axis S v h=>exact OrthComplexity.axis T v (fun u hu=>h u (hT hu))
  |widen h ih=>exact OrthComplexity.widen (ih hT)
  |@union b S1 S2 h1 h2 ih1 ih2=>
    have he:T=(T∩S1)∪(T∩S2):=by
      ext x;constructor
      · intro hx;exact (hT hx).elim (fun hx'=>Or.inl ⟨hx,hx'⟩) (fun hx'=>Or.inr ⟨hx,hx'⟩)
      · rintro (hx|hx) <;> exact hx.1
    rw [he]
    exact OrthComplexity.union (ih1 inter_subset_right) (ih2 inter_subset_right)
  |@slice m b hm f hf S hspan hz hs ihz ihs=>
    exact OrthComplexity.slice hm f hf T (hT.trans hspan)
      (fun i=>ihz i (fun _ h=>⟨hT h.1,h.2⟩))
      (fun i j hij l=>ihs i j hij l (fun _ h=>⟨hT h.1,h.2⟩))
lemma orth_finset_union {d b:ℕ}{I:Type*}(K:Finset I)(F:I→Set (EVec d))
    (hF:∀i∈K,OrthComplexity d b (F i)):
    OrthComplexity d (b+K.card) (⋃ i∈K,F i):=by
  classical
  induction K using Finset.induction_on with
  |empty=>simpa using orth_empty d b
  |insert a K ha ih=>
    have he:(⋃i∈insert a K,F i)=F a∪⋃i∈K,F i:=by ext x;simp [Finset.mem_insert,or_and_right,exists_or]
    rw [he,Finset.card_insert_of_notMem ha]
    exact OrthComplexity.union (orth_widen (hF a (Finset.mem_insert_self ..)) (Nat.le_add_right b K.card))
      (ih (fun i hi=>hF i (Finset.mem_insert_of_mem hi)))
lemma orth_fintype_cover {d b:ℕ}{I:Type*}[Fintype I](F:I→Set (EVec d))(hF:∀ i,OrthComplexity d b (F i))
    {S:Set (EVec d)}(hSub:S⊆⋃ i,F i):OrthComplexity d (b+Fintype.card I) S:=by
  have H:=orth_finset_union (Finset.univ:Finset I) F (fun i _=>hF i)
  simp only [Finset.card_univ,Finset.mem_univ,iUnion_true] at H
  exact orth_hereditary H hSub
lemma orth_ratioInterval {d:ℕ}(H G:Form (EVec d))(S:Set (EVec d)){b N:ℕ}{r M:ℝ}
    (hr:0 < r)(hM:M ≤ (2:ℝ)^N)(hOld:∀ l,OrthComplexity d b (ratioSlice H G l S)):
    OrthComplexity d (b+(N+2)) (ratioInterval H G r M S):=by
  obtain ⟨a,ha⟩:=dyadic_band_indices hr N hM
  have HH:=orth_fintype_cover (fun i=>ratioSlice H G (a i) S) (fun i=>hOld _) (S:=ratioInterval H G r M S) (by
    intro u hu
    obtain ⟨i,hi⟩:=ha _ hu.2.2.1 hu.2.2.2
    exact mem_iUnion.mpr ⟨i,hu.1,hu.2.1,hi.1,hi.2⟩)
  simpa using HH
lemma orth_ratioSlice_reverse {d:ℕ}(H G:Form (EVec d))(S:Set (EVec d)){b:ℕ}
    (hOld:∀l,OrthComplexity d b (ratioSlice H G l S))(l:ℤ):
    OrthComplexity d (b+3) (ratioSlice G H l S):=by
  have hR:0 < (2:ℝ)^l:=by positivity
  have hSub:ratioSlice G H l S⊆ratioInterval G H ((2:ℝ)^l) 2 S:=fun u hu=>
    ⟨hu.1,hu.2.1,hu.2.2.1.le,by
      rw [mul_comm,←zpow_add_one₀ (by norm_num:(2:ℝ)≠0)]
      exact hu.2.2.2⟩
  have H':ratioSlice G H l S⊆ratioInterval H G (1/(2*(2:ℝ)^l)) 2 S:=
    hSub.trans (ratioInterval_reverse G H S hR (by norm_num))
  have hC:=orth_ratioInterval H G S (show 0 < 1/(2*(2:ℝ)^l) by positivity) (N:=1) (M:=2) (by norm_num) hOld
  exact orth_hereditary hC H'
end
end Directional
