import R411.ArrangementCodeInjective
import R411.ChanSampleVertices
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))(wall:Finset (Fin F))

lemma no_selected_wall_means_no_vertex_wall (hA:∀ j∈wall,a j≠0) (S:FullChain a c C)
    (hN:∀ i,selected a c C wall S i∉wall) (j:Fin F)(hj:j∈wall):
    ∀ i:Fin (d+1),(atRank a c C S i).val j≠none:=by
  intro i
  induction i using Fin.induction with
  | zero=>
    intro eq
    have M:a j∈normalSpan a (atRank a c C S 0).val:=Submodule.subset_span ⟨j,eq,rfl⟩
    rw [normalSpan_zero,Submodule.mem_bot] at M
    exact hA j hj M
  | succ i ih=>
    intro eq
    exact hN i (selected_wall a c C wall S i ⟨j,hj,eq,ih⟩)


def boundaryTuples : Finset (Fin d↪Fin F):=
  Finset.univ.filter (fun e=>∃ i,e i∈wall)

def interiorTuples : Finset (Fin d↪Fin F):=
  Finset.univ.filter (fun e=>(∀ i,e i∉wall) ∧ ∃ x∈interior C,chanVertexPoint a c e=some x)

lemma selected_vertex_point (S:FullChain a c C):
    chanVertexPoint a c (tuple a c C wall S)=some (center a c C (atRank a c C S (Fin.last d))) :=by
  have uniq:=selected_vertex_unique a c C wall S
  change ∃! x:DVec d,∀ j:Fin d,c (tuple a c C wall S j)+inner ℝ (a (tuple a c C wall S j)) x=0 at uniq
  unfold chanVertexPoint
  rw [dif_pos uniq]
  apply congrArg some
  exact uniq.unique (Classical.choose_spec uniq.exists) (selected_vertex_zero a c C wall S)

/-- The actual full-chain count is controlled by labeled interior
vertex tuples plus boundary-incident tuples, times at most 2^d signs. -/
theorem fullChain_count (hA:∀ j∈wall,a j≠0)
    (interior_test:∀ x∈C,(∀ j∈wall,value a c j x≠0)→x∈interior C):
    Fintype.card (FullChain a c C)≤
      ((interiorTuples a c C wall).card+(boundaryTuples (d:=d) wall).card)*2^d:=by
  let U:Finset ((Fin d↪Fin F)×(Fin d→Bool)):=
    ((interiorTuples a c C wall)∪(boundaryTuples (d:=d) wall)).product Finset.univ
  have inc (S:FullChain a c C):code a c C wall S∈U:=by
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    change tuple a c C wall S∈interiorTuples a c C wall∪boundaryTuples wall
    by_cases h:∃ i,selected a c C wall S i∈wall
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · push_neg at h
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,h,center a c C (atRank a c C S (Fin.last d)),?_,selected_vertex_point a c C wall S⟩
      apply interior_test _ (center_parent a c C _)
      intro j hj H
      exact no_selected_wall_means_no_vertex_wall a c C wall hA S h j hj (Fin.last d)
        ((exactFace_zero a c (center_exact a c C _) j).1 H)
  have b := Finset.card_le_card_of_injOn (code a c C wall) (s:=Finset.univ) (t:=U)
    (fun S _=>inc S) (code_injective a c C wall).injOn
  rw [Finset.card_univ,show U.card=((interiorTuples a c C wall)∪boundaryTuples (d:=d) wall).card*2^d by
    change (((interiorTuples a c C wall)∪boundaryTuples (d:=d) wall) ×ˢ (Finset.univ:Finset (Fin d→Bool))).card=_
    rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]] at b
  exact b.trans (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))

/-- Charging one wall-containing tuple to one selected position, one
wall label, and the remaining d−1 coordinates. -/
theorem boundaryTuple_count {r:ℕ} :
    (boundaryTuples (d:=r+1) wall).card≤(r+1)*wall.card*F^r:=by
  let B:=boundaryTuples (d:=r+1) wall
  have ex (g:B):∃ i:Fin (r+1),g.val i∈wall:=(Finset.mem_filter.mp g.property).2
  let i (g:B):Fin (r+1):=Classical.choose (ex g)
  let j (g:B):wall:=⟨g.val (i g),Classical.choose_spec (ex g)⟩
  let f (g:B):Fin r→Fin F:=fun k=>g.val ((i g).succAbove k)
  let code (g:B):Fin (r+1)×wall×(Fin r→Fin F):=(i g,j g,f g)
  have inj:Function.Injective code:=by
    intro g h eq
    have I:i g=i h:=congrArg Prod.fst eq
    have J:g.val (i g)=h.val (i h):=congrArg (fun p=>p.2.1.val) eq
    have Feq:f g=f h:=congrArg (fun p=>p.2.2) eq
    apply Subtype.ext;apply Function.Embedding.ext
    intro k
    by_cases same:k=i g
    · rw [same,I]
      rwa [I] at J
    · obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq same
      have E:=congrFun Feq l
      change g.val ((i g).succAbove l)=h.val ((i h).succAbove l) at E
      rwa [←I] at E
  have H:=Fintype.card_le_of_injective code inj
  simpa [B,Fintype.card_fun,mul_assoc] using H

end
end R411.Arrangement
