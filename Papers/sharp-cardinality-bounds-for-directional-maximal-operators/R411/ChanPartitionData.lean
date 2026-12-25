import R411.ChanLocalCut
import R411.ChanGlobalParameters
import R411.ChanConflictTransfer
import R411.ChanCrossingBudget
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

/-- Actual finite partition of labelled points into nonempty assigned
cells, with fixed-complexity closed bounded full-dimensional polyhedra
and pairwise disjoint interiors. Cells may meet at boundary points. -/
structure ChanPartitionCells (d F:ℕ) (Q:Type) [Fintype Q] (y:Q→DVec d) where
  I:Type
  instI:Fintype I
  a:I→Fin F→DVec d
  c:I→Fin F→ℝ
  hA:∀ i j,a i j≠0
  hInt:∀ i,(interior (geometryPolytope (a i) (c i))).Nonempty
  hBound:∀ i,∃ R:ℝ,∀ x∈geometryPolytope (a i) (c i),‖x‖ ≤ R
  path:Q→I
  hSurj:Function.Surjective path
  hMem:∀ q,y q∈geometryPolytope (a (path q)) (c (path q))
  hDisj:∀ i j,i≠j→Disjoint (interior (geometryPolytope (a i) (c i))) (interior (geometryPolytope (a j) (c j)))

attribute [instance] ChanPartitionCells.instI

def ChanPartitionCells.cell {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) : Set (DVec d) := geometryPolytope (P.a i) (P.c i)

def ChanPartitionCells.fiber {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) := {q:Q // P.path q=i}

instance ChanPartitionCells.fiberFintype {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) : Fintype (P.fiber i) :=
  by unfold ChanPartitionCells.fiber; exact Fintype.ofFinite _

lemma ChanPartitionCells.fiber_card_sum {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) : (∑ i:P.I,Fintype.card (P.fiber i))=Fintype.card Q := by
  let E : (Σ i:P.I,P.fiber i) ≃ Q :=
    { toFun:=fun p=>p.2.val
      invFun:=fun q=>⟨P.path q,⟨q,rfl⟩⟩
      left_inv:=by rintro ⟨i,q,hq⟩; subst i; rfl
      right_inv:=fun _=>rfl }
  rw [←Fintype.card_sigma]
  exact Fintype.card_congr E

/-- A genuine refinement inside one parent, including total child count
and every assigned-point capacity. -/
structure ChanChildCells {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) (b cap:ℕ) where
  D:ChanPartitionCells d F (P.fiber i) (fun q=>y q.val)
  sub:∀ j,D.cell j⊆P.cell i
  hCount:(Fintype.card D.I:ℝ) ≤ (b:ℝ)/4+(Fintype.card (P.fiber i):ℝ)/cap
  hCap:∀ j,Fintype.card (D.fiber j) ≤ cap

def ChanPartitionCells.combine {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap) :
    ChanPartitionCells d F Q y where
  I:=Σ i:P.I,(D i).D.I
  instI:=inferInstance
  a:=fun p=>(D p.1).D.a p.2
  c:=fun p=>(D p.1).D.c p.2
  hA:=fun p j=>(D p.1).D.hA p.2 j
  hInt:=fun p=>(D p.1).D.hInt p.2
  hBound:=fun p=>(D p.1).D.hBound p.2
  path:=fun q=>⟨P.path q,(D (P.path q)).D.path ⟨q,rfl⟩⟩
  hSurj:=by
    rintro ⟨i,j⟩
    obtain ⟨q,hq⟩:=(D i).D.hSurj j
    refine ⟨q.val,?_⟩
    obtain ⟨q,h⟩:=q
    change P.path q=i at h
    subst i
    exact Sigma.ext rfl (heq_of_eq hq)
  hMem:=fun q=>(D (P.path q)).D.hMem ⟨q,rfl⟩
  hDisj:=by
    rintro ⟨i,u⟩ ⟨j,v⟩ hne
    by_cases he:i=j
    · subst j
      exact (D i).D.hDisj u v (fun h=>hne (by subst v;rfl))
    · exact (P.hDisj i j he).mono (interior_mono ((D i).sub u)) (interior_mono ((D j).sub v))

lemma ChanPartitionCells.combine_card {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap) :
    (Fintype.card (P.combine D).I:ℝ) ≤ (Fintype.card P.I:ℝ)*(b:ℝ)/4+(Fintype.card Q:ℝ)/cap := by
  change (Fintype.card (Σ i:P.I,(D i).D.I):ℝ) ≤ _
  rw [Fintype.card_sigma,Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _=>(D i).hCount)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_div,←Nat.cast_sum,
    P.fiber_card_sum]
  ring

lemma ChanPartitionCells.combine_parent_card {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap) (i:P.I) :
    (Finset.univ.filter (fun j:(P.combine D).I=>j.1=i)).card=Fintype.card (D i).D.I := by
  classical
  symm
  rw [←Finset.card_univ]
  apply Finset.card_bij (fun j _=>⟨i,j⟩)
  · intro j hj;simp
  · intro j k hj hk h
    exact eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
  · rintro ⟨j,k⟩ h
    have he:j=i := (Finset.mem_filter.mp h).2
    subst j
    exact ⟨k,Finset.mem_univ _,rfl⟩

lemma ChanPartitionCells.combine_fiber_card {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap)
    (j:(P.combine D).I) :
    Fintype.card ((P.combine D).fiber j)=Fintype.card ((D j.1).D.fiber j.2) := by
  classical
  rcases j with ⟨i,j⟩
  let f (q:(P.combine D).fiber ⟨i,j⟩) : (D i).D.fiber j := by
    obtain ⟨a,ha⟩:=q
    have h:P.path a=i:=congrArg Sigma.fst ha
    refine ⟨⟨a,h⟩,?_⟩
    change (⟨P.path a,(D (P.path a)).D.path ⟨a,rfl⟩⟩ : Σ i:P.I,(D i).D.I)=⟨i,j⟩ at ha
    revert j
    subst i
    intro j ha
    exact eq_of_heq (Sigma.mk.inj_iff.mp ha).2
  let g (q:(D i).D.fiber j) : (P.combine D).fiber ⟨i,j⟩ := by
    obtain ⟨⟨a,ha⟩,hq⟩:=q
    refine ⟨a,?_⟩
    change P.path a=i at ha
    subst i
    exact Sigma.ext rfl (heq_of_eq hq)
  exact Fintype.card_congr ⟨f,g,fun a=>Subtype.ext rfl,fun a=>Subtype.ext (Subtype.ext rfl)⟩

end
end R411
