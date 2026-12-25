import R411.ArrangementTriangulate
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma rank_inj {S:Finset (Face a c C)}(h:Chain a c C S):
    Set.InjOn (fun s:Face a c C=>normalRank a s.val) S :=by
  intro r hr s hs eq
  by_contra ne
  rcases h r hr s hs ne with e|e
  · have L:=proper_rank a c C e;change normalRank a r.val=normalRank a s.val at eq;omega
  · have L:=proper_rank a c C e;change normalRank a r.val=normalRank a s.val at eq;omega

lemma fullRank_image (S:FullChain a c C):
    S.val.image (fun s=>normalRank a s.val)=Finset.range (d+1):=by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (normalRank_le a _))
  · rw [Finset.card_image_of_injOn (rank_inj a c C S.2.1),S.2.2,Finset.card_range]

lemma exists_at_rank (S:FullChain a c C)(k:Fin (d+1)):
    ∃ s∈S.val,normalRank a s.val=k.val:=by
  apply Finset.mem_image.mp
  rw [fullRank_image a c C S];exact Finset.mem_range.mpr k.isLt

def atRank (S:FullChain a c C)(k:Fin (d+1)):Face a c C:=
  Classical.choose (exists_at_rank a c C S k)
lemma atRank_mem (S:FullChain a c C)(k:Fin (d+1)):atRank a c C S k∈S.val:=
  (Classical.choose_spec (exists_at_rank a c C S k)).1
lemma atRank_rank (S:FullChain a c C)(k:Fin (d+1)):normalRank a (atRank a c C S k).val=k.val:=
  (Classical.choose_spec (exists_at_rank a c C S k)).2

lemma atRank_proper (S:FullChain a c C){i j:Fin (d+1)}(lt:i<j):
    Proper a c C (atRank a c C S j) (atRank a c C S i):=by
  apply proper_of_rank_le a c C S.2.1 (atRank_mem a c C S j) (atRank_mem a c C S i)
  · intro eq;have R:=congrArg (fun s:Face a c C=>normalRank a s.val) eq
    beta_reduce at R
    rw [atRank_rank,atRank_rank] at R
    have l:i.val<j.val:=lt
    omega
  · rw [atRank_rank,atRank_rank];exact le_of_lt lt

lemma atRank_below (S:FullChain a c C){i j:Fin (d+1)}(le:i≤j):
    below (atRank a c C S j).val (atRank a c C S i).val:=by
  by_cases eq:i=j
  · subst j; exact below_refl _
  · exact (atRank_proper a c C S (lt_of_le_of_ne le eq)).1

lemma atRank_all (S:FullChain a c C):range (atRank a c C S)=(S.val:Set (Face a c C)):=by
  ext s
  constructor
  · rintro ⟨i,rfl⟩;exact atRank_mem a c C S i
  · intro h
    let j:Fin (d+1):=⟨normalRank a s.val,Nat.lt_succ_of_le (normalRank_le a _)⟩
    refine ⟨j,rank_inj a c C S.2.1 (atRank_mem a c C S j) h ?_⟩
    change normalRank a (atRank a c C S j).val=normalRank a s.val
    rw [atRank_rank]

def enters (S:FullChain a c C)(i:Fin d)(j:Fin F):Prop :=
  (atRank a c C S i.succ).val j=none ∧ (atRank a c C S i.castSucc).val j≠none

lemma exists_enters (S:FullChain a c C)(i:Fin d):∃ j,enters a c C S i j :=
  strictBelow_exists (atRank_proper a c C S (Fin.castSucc_lt_succ i))

/-- Prioritize active parent-wall normals whenever the flag gains one.
This ensures that every flag with a boundary vertex has at least one
parent wall among its selected ordered normals. -/
def selected (wall:Finset (Fin F))(S:FullChain a c C)(i:Fin d):Fin F :=
  if h:∃ j∈wall,enters a c C S i j then Classical.choose h
  else Classical.choose (exists_enters a c C S i)
lemma selected_enters (wall:Finset (Fin F))(S:FullChain a c C)(i:Fin d):
    enters a c C S i (selected a c C wall S i):=by
  unfold selected
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact Classical.choose_spec (exists_enters a c C S i)
lemma selected_wall (wall:Finset (Fin F))(S:FullChain a c C)(i:Fin d)
    (h:∃ j∈wall,enters a c C S i j):
    selected a c C wall S i∈wall:=by
  unfold selected;rw [dif_pos h];exact (Classical.choose_spec h).1

lemma enters_not_span (S:FullChain a c C)(i:Fin d){j:Fin F}(h:enters a c C S i j):
    a j∉normalSpan a (atRank a c C S i.castSucc).val:=by
  let r:=atRank a c C S i.castSucc
  let s:=atRank a c C S i.succ
  have sb:=atRank_proper a c C S (Fin.castSucc_lt_succ i)
  intro mem
  have O:=diff_orthogonal a c (center_closed a c C r) (closedFace_subset a c sb.1 (center_closed a c C s))
  have K:=((Submodule.mem_orthogonal _ _).mp O) _ mem
  rw [inner_sub_right] at K
  have Z:value a c j (center a c C s)=0:=(exactFace_zero a c (center_exact a c C s) j).2 h.1
  have N:value a c j (center a c C r)≠0:=fun eq=>h.2 ((exactFace_zero a c (center_exact a c C r) j).1 eq)
  apply N;unfold value at *;linarith
lemma enters_mem_span (S:FullChain a c C)(i:Fin d){j:Fin F}(h:enters a c C S i j):
    a j∈normalSpan a (atRank a c C S i.succ).val:=Submodule.subset_span ⟨j,h.1,rfl⟩

lemma enters_span_step (S:FullChain a c C)(i:Fin d){j:Fin F}(h:enters a c C S i j):
    normalSpan a (atRank a c C S i.succ).val=
      normalSpan a (atRank a c C S i.castSucc).val ⊔ ℝ ∙ a j :=by
  let V:=normalSpan a (atRank a c C S i.castSucc).val
  let W:=normalSpan a (atRank a c C S i.succ).val
  let U:=V⊔ℝ∙a j
  have vs:V≤W:=normalSpan_mono a (atRank_below a c C S (Fin.castSucc_lt_succ i).le)
  have us:U≤W:=sup_le vs ((Submodule.span_singleton_le_iff_mem _ _).mpr (enters_mem_span a c C S i h))
  have l:V<U:=by
    apply lt_of_le_of_ne le_sup_left
    intro eq
    have m:a j∈U:=Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    change a j∈ V⊔ℝ∙a j at m
    rw [←eq] at m
    exact enters_not_span a c C S i h m
  have lr:=Submodule.finrank_lt_finrank_of_lt l
  apply le_antisymm _ us
  by_contra! neg
  have L:=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne us (fun eq=>neg eq.symm.le))
  have vR:Module.finrank ℝ V=i.val:=atRank_rank a c C S i.castSucc
  have wR:Module.finrank ℝ W=i.val+1:=atRank_rank a c C S i.succ
  omega
end
end R411.Arrangement
