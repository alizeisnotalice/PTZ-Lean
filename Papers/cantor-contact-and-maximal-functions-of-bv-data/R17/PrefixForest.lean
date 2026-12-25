import R17.RefinementPaths
import R17.TerminalBirthOccupation

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual finite unrolled forest, with every possible prefix
present (zero coefficients simply produce zero-mass nodes). -/
def PrefixNode (N:ℕ) (I:Type*):=Σ k:Fin (N+1),Fin (k.val+1)→I

instance (N:ℕ):Fintype (PrefixNode N I):=inferInstanceAs (Fintype (Σ k:Fin (N+1),Fin (k.val+1)→I))
instance (N:ℕ):DecidableEq (PrefixNode N I):=Classical.decEq _

def prefixLevel {N:ℕ} (p:PrefixNode N I):ℕ:=(p:Σ k:Fin (N+1),Fin (k.val+1)→I).1.val

def prefixLabel {N:ℕ} (p:PrefixNode N I):I:=p.2 (Fin.last p.1.val)

def prefixParent {N:ℕ} (q:PrefixNode N I):Option (PrefixNode N I):=
  if h:0<q.1.val then some ⟨⟨q.1.val-1,by omega⟩,fun i=>q.2 ⟨i.val,by have hi:=i.isLt; change i.val<q.1.val-1+1 at hi;omega⟩⟩ else none

def prefixChild {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p<N) (i:I):PrefixNode N I:=
  ⟨⟨p.1.val+1,by unfold prefixLevel at hp;omega⟩,Fin.snoc p.2 i⟩

lemma prefixLevel_child {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p<N) (i:I):
    prefixLevel (prefixChild p hp i)=prefixLevel p+1:=rfl

lemma prefixLabel_child {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p<N) (i:I):
    prefixLabel (prefixChild p hp i)=i:=by
  change Fin.snoc (α:=fun _=>I) p.2 i (Fin.last (p.1.val+1))=i
  simp

lemma prefixNode_ext {N:ℕ} {p q:PrefixNode N I} (h:prefixLevel p=prefixLevel q)
    (hv:∀i:Fin (prefixLevel p+1),p.2 i=q.2 ⟨i.val,by have hi:=i.isLt;unfold prefixLevel at *;omega⟩):p=q:=by
  rcases p with ⟨p,u⟩
  rcases q with ⟨q,v⟩
  have H:p=q:=Fin.ext h
  subst q
  congr
  funext i
  exact hv i

lemma prefixParent_child {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p<N) (i:I):
    prefixParent (prefixChild p hp i)=some p:=by
  unfold prefixParent
  rw [dif_pos (by change 0<p.1.val+1;omega)]
  congr 1
  refine prefixNode_ext (by simp [prefixLevel,prefixChild]) ?_
  intro j
  change Fin.snoc (α:=fun _=>I) p.2 i j.castSucc=p.2 _
  rw [Fin.snoc_castSucc]
  congr

lemma prefixParent_level {N:ℕ} {p q:PrefixNode N I} (h:prefixParent q=some p):
    prefixLevel q=prefixLevel p+1:=by
  unfold prefixParent at h
  split_ifs at h with H
  · cases h
    change q.1.val=q.1.val-1+1
    omega

lemma prefixChild_parent {N:ℕ} {p q:PrefixNode N I} (h:prefixParent q=some p)
    (hp:prefixLevel p<N):prefixChild p hp (prefixLabel q)=q:=by
  rcases q with ⟨⟨k,hk⟩,v⟩
  cases k with
  | zero => simp [prefixParent] at h
  | succ k =>
    have H : prefixParent (⟨⟨k+1,hk⟩,v⟩:PrefixNode N I)=
        some ⟨⟨k,by omega⟩,Fin.init v⟩:=by
      unfold prefixParent
      rw [dif_pos (by exact Nat.zero_lt_succ k)]
      rfl
    rw [H] at h
    have he:p=(⟨⟨k,by omega⟩,Fin.init v⟩:PrefixNode N I):=(Option.some.inj h).symm
    revert hp
    rw [he]
    intro hp
    change (⟨⟨k+1,hk⟩,Fin.snoc (Fin.init v) (v (Fin.last (k+1)))⟩:PrefixNode N I)=_
    rw [Fin.snoc_init_self]

/-- Exactly the append-children, each once, in the actual global forest. -/
def prefixChildEquiv {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p<N):
    I ≃ {q:PrefixNode N I // prefixParent q=some p} where
  toFun i:=⟨prefixChild p hp i,prefixParent_child p hp i⟩
  invFun q:=prefixLabel q.val
  left_inv:=prefixLabel_child p hp
  right_inv q:=Subtype.ext (prefixChild_parent q.property hp)

lemma prefixNode_mass_children {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p<N)
    (a:PrefixNode N I→ℝ):
    childTotal prefixParent a p=∑i:I,a (prefixChild p hp i):=by
  unfold childTotal stoppedEdgeWeight
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  refine Finset.sum_bij (fun q _=>prefixLabel q) ?_ ?_ ?_ ?_
  · intro q hq;exact mem_univ _
  · intro q hq r hr he
    have Hq:prefixParent q=some p:=(mem_filter.mp hq).2
    have Hr:prefixParent r=some p:=(mem_filter.mp hr).2
    change prefixLabel q=prefixLabel r at he
    rw [←prefixChild_parent Hq hp,←prefixChild_parent Hr hp,he]
  · intro i hi
    exact ⟨prefixChild p hp i,mem_filter.mpr ⟨mem_univ _,prefixParent_child p hp i⟩,prefixLabel_child p hp i⟩
  · intro q hq
    rw [prefixChild_parent (mem_filter.mp hq).2 hp]

end
end R17
