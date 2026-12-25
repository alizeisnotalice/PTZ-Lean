import R411.ArrangementFlags
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))(wall:Finset (Fin F))

lemma selected_injective (S:FullChain a c C): Function.Injective (selected a c C wall S):=by
  intro i j eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with less|greater
  · have le:i.succ≤j.castSucc:=by
      change i.val<j.val at less
      change i.val+1≤j.val;omega
    have mem:=enters_mem_span a c C S i (selected_enters a c C wall S i)
    have M:=normalSpan_mono a (atRank_below a c C S le) mem
    rw [eq] at M
    exact enters_not_span a c C S j (selected_enters a c C wall S j) M
  · have le:j.succ ≤ i.castSucc:=by
      change j.val < i.val at greater
      change j.val+1 ≤ i.val;omega
    have mem:=enters_mem_span a c C S j (selected_enters a c C wall S j)
    have M:=normalSpan_mono a (atRank_below a c C S le) mem
    rw [←eq] at M
    exact enters_not_span a c C S i (selected_enters a c C wall S i) M

def tuple (S:FullChain a c C):Fin d↪Fin F:=⟨selected a c C wall S,selected_injective a c C wall S⟩

lemma selected_vertex_zero (S:FullChain a c C)(i:Fin d):
    value a c (selected a c C wall S i) (center a c C (atRank a c C S (Fin.last d)))=0:=by
  have L: i.succ≤Fin.last d:=by change i.val+1≤d;omega
  have B:=atRank_below a c C S L (selected a c C wall S i)
  have z:=(selected_enters a c C wall S i).1
  have h:(atRank a c C S (Fin.last d)).val (selected a c C wall S i)=none:=B.elim id (fun H=>H.trans z)
  exact (exactFace_zero a c (center_exact a c C _) _).2 h

lemma normalSpan_zero (S:FullChain a c C):normalSpan a (atRank a c C S 0).val=⊥:=by
  apply Submodule.finrank_eq_zero.mp
  exact atRank_rank a c C S 0
lemma normalSpan_top (S:FullChain a c C):normalSpan a (atRank a c C S (Fin.last d)).val=⊤:=by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_euclideanSpace_fin]
  exact atRank_rank a c C S (Fin.last d)

lemma selected_same_spans {S T:FullChain a c C}(eq:tuple a c C wall S=tuple a c C wall T):
    ∀ i:Fin (d+1),normalSpan a (atRank a c C S i).val=normalSpan a (atRank a c C T i).val:=by
  intro i
  induction i using Fin.induction with
  | zero=>rw [normalSpan_zero,normalSpan_zero]
  | succ i ih=>
    have h: selected a c C wall S i=selected a c C wall T i :=congrArg (fun f:Fin d↪Fin F=>f i) eq
    rw [enters_span_step a c C S i (selected_enters a c C wall S i),
      enters_span_step a c C T i (selected_enters a c C wall T i),ih,h]

/-- The selected d labelled hyperplanes have exactly one common point,
namely the last rank stratum vertex. -/
theorem selected_vertex_unique (S:FullChain a c C):
    ∃! x:DVec d,∀ i:Fin d,value a c (tuple a c C wall S i) x=0:=by
  refine ⟨center a c C (atRank a c C S (Fin.last d)),selected_vertex_zero a c C wall S,?_⟩
  intro y hy
  let x:=center a c C (atRank a c C S (Fin.last d))
  have Eq (i:Fin d):inner ℝ (selected a c C wall S i |> a) (y-x)=0:=by
    have H:=hy i
    change value a c (selected a c C wall S i) y=0 at H
    have X:=selected_vertex_zero a c C wall S i
    change value a c (selected a c C wall S i) x=0 at X
    unfold value at H X
    rw [inner_sub_right];linarith
  have orth (i:Fin (d+1)):∀ v∈normalSpan a (atRank a c C S i).val,inner ℝ v (y-x)=0:=by
    induction i using Fin.induction with
    | zero=>intro v hv;rw [normalSpan_zero,Submodule.mem_bot] at hv;simp [hv]
    | succ i ih=>
      intro v hv
      rw [enters_span_step a c C S i (selected_enters a c C wall S i)] at hv
      obtain ⟨s,hs,t,ht,rfl⟩:=Submodule.mem_sup.mp hv
      obtain ⟨r,rfl⟩:=Submodule.mem_span_singleton.mp ht
      rw [inner_add_left,real_inner_smul_left,ih s hs,Eq,mul_zero,add_zero]
  have J:=orth (Fin.last d)
  rw [normalSpan_top] at J
  have K:=J (y-x) (Submodule.mem_top)
  rwa [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at K

end
end R411.Arrangement
