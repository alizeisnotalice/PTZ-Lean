import R411.ArrangementDisjoint
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma center_range (S:Finset (Face a c C)):
    range (fun x:S=>center a c C x.val)=center a c C '' (S:Set (Face a c C)):=by
  ext x;constructor
  · rintro ⟨y,rfl⟩;exact ⟨y.val,y.property,rfl⟩
  · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy⟩,rfl⟩

lemma short_chain_interior_empty {S:Finset (Face a c C)}(chain:Chain a c C S)
    (small:S.card<d+1):interior (chainSimplex a c C S)=∅:=by
  by_contra! non
  have he:(interior (chainSimplex a c C S)).Nonempty:=non
  unfold chainSimplex at he
  rw [←center_range a c C S] at he
  have hA:affineSpan ℝ (range (fun x:S=>center a c C x.val))=⊤:=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp he
  have E:= (chain_independent a c C chain).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hA
  simp only [Fintype.card_coe,finrank_euclideanSpace_fin] at E
  omega

lemma interior_positive {S:Finset (Face a c C)}(chain:Chain a c C S)(size:S.card=d+1)
    {x:DVec d}(hx:x∈interior (chainSimplex a c C S)):
    ∃ w:Face a c C→ℝ,(∀ i∈S,0<w i) ∧ (∑ i∈S,w i=1) ∧
      x=∑ i∈S,w i•center a c C i :=by
  have ind:=chain_independent a c C chain
  let b : AffineBasis S ℝ (DVec d):=
    ⟨fun x=>center a c C x.val,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa only [Fintype.card_coe,finrank_euclideanSpace_fin] using size)⟩
  have sub :range b=center a c C '' (S:Set (Face a c C)):=center_range a c C S
  have pos:∀ i,0<b.coord i x:=by
    rw [chainSimplex,←sub,b.interior_convexHull] at hx
    exact hx
  let w (i:Face a c C):ℝ := if h:i∈S then b.coord ⟨i,h⟩ x else 0
  have conv (i:S):w i.val=b.coord i x:=dif_pos i.property
  refine ⟨w,fun i hi=>by simpa [w,hi] using pos ⟨i,hi⟩,?_,?_⟩
  · rw [←Finset.sum_attach]
    simp only [conv,Finset.attach_eq_univ,b.sum_coord_apply_eq_one]
  · have H:=b.affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one x)] at H
    rw [←Finset.sum_attach]
    simp only [conv,Finset.attach_eq_univ]
    exact H.symm

theorem chain_interiors_disjoint {S T:Finset (Face a c C)}(hS:Chain a c C S)(hT:Chain a c C T)
    (sc:S.card=d+1)(tc:T.card=d+1)(ne:S≠T):
    Disjoint (interior (chainSimplex a c C S)) (interior (chainSimplex a c C T)):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨v,vp,vs,xv⟩:=interior_positive a c C hS sc hx
  obtain ⟨w,wp,ws,xw⟩:=interior_positive a c C hT tc hy
  exact ne (chain_positive_unique a c C hS hT (sc.trans tc.symm) v w vp wp vs ws (xv.symm.trans xw))

def FullChain := {S:Finset (Face a c C)//Chain a c C S ∧ S.card=d+1}
instance : Fintype (FullChain a c C) := by unfold FullChain;exact Fintype.ofFinite _

def FullCover : Set (DVec d):=⋃ T:FullChain a c C,chainSimplex a c C T.val
def SmallChain := {S:Finset (Face a c C)//Chain a c C S ∧ S.card<d+1}
instance : Fintype (SmallChain a c C) := by unfold SmallChain;exact Fintype.ofFinite _
def ShortCover : Set (DVec d):=⋃ T:SmallChain a c C,chainSimplex a c C T.val

lemma fullCover_closed:IsClosed (FullCover a c C):=isClosed_iUnion_of_finite fun _=>chainSimplex_closed a c C _
lemma shortCover_closed:IsClosed (ShortCover a c C):=isClosed_iUnion_of_finite fun _=>chainSimplex_closed a c C _

lemma finite_union_empty_interior {ι:Type*}[Fintype ι](A:ι→Set (DVec d))
    (hc:∀ i,IsClosed (A i))(he:∀ i,interior (A i)=∅):
    interior (⋃ i,A i)=∅:=by
  have H (S:Finset ι):interior (⋃ i∈S,A i)=∅:=by
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi IH=>
      rw [Finset.set_biUnion_insert]
      rw [interior_union_isClosed_of_interior_empty (hc i) IH,he i]
  simpa using H Finset.univ

lemma shortCover_interior_empty:interior (ShortCover a c C)=∅:=
  finite_union_empty_interior (fun T:SmallChain a c C=>chainSimplex a c C T.val)
    (fun _=>chainSimplex_closed a c C _) (fun T=>short_chain_interior_empty a c C T.2.1 T.2.2)

/-- The full flag simplices alone cover a genuine closed convex parent.
Lower-dimensional flags used in the radial proof have empty interior;
finite closedness then includes the boundary without extra pieces. -/
theorem fullCover_eq (hC:Convex ℝ C)(hc:IsClosed C)(hi:(interior C).Nonempty)
    (R:ℝ)(hb:∀ z∈C,‖z‖≤R)
    (scope:∀ x∈C,closedFace a c (signVector a c x)⊆C):FullCover a c C=C :=by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨T,hT⟩:=mem_iUnion.mp hx
    exact chainSimplex_subset a c C hC hT
  · have all:C⊆FullCover a c C∪ShortCover a c C:=by
      intro x hx
      let r:Face a c C:=⟨signVector a c x,⟨x,rfl⟩,scope x hx⟩
      obtain ⟨S,hr,hch,hs,hx⟩:=chain_cover a c C R hb r x (exact_mem_closed a c (show x∈exactFace a c r.val from rfl))
      by_cases eq:S.card=d+1
      · exact Or.inl (mem_iUnion.mpr ⟨⟨S,hch,eq⟩,hx⟩)
      · have small:S.card<d+1:=lt_of_le_of_ne (chain_card a c C hch) eq
        exact Or.inr (mem_iUnion.mpr ⟨⟨S,hch,small⟩,hx⟩)
    have I:interior C⊆FullCover a c C:=by
      let U:=interior C\FullCover a c C
      have Uopen:IsOpen U:=isOpen_interior.sdiff (fullCover_closed a c C)
      have Usub:U⊆ShortCover a c C:=fun x hx=>(all (interior_subset hx.1)).resolve_left hx.2
      have Uzero:U=∅:=by
        apply subset_antisymm _ (empty_subset _)
        have B:=interior_maximal Usub Uopen
        rwa [shortCover_interior_empty] at B
      intro x hx
      by_contra! H
      have h:x∈U:=⟨hx,H⟩
      rw [Uzero] at h;exact h
    have closureeq := hC.closure_interior_eq_closure_of_nonempty_interior hi
    rw [hc.closure_eq] at closureeq
    have hs:closure (interior C)⊆FullCover a c C:=closure_minimal I (fullCover_closed a c C)
    intro x hx;exact hs (by rwa [closureeq])

end
end R411.Arrangement
