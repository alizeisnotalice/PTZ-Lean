import R411.GeometryPolytopeVertices
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Extend an affinely independent finite subset within a full affine
span; unlike arbitrary ambient extension, all extra vertices remain
within the original finite generating set. -/
theorem geometryAffineExtend {d : ℕ} {s u : Set (DVec d)}
    (hsu : s⊆u) (hne : s.Nonempty) (hs : AffineIndependent ℝ ((↑):s→DVec d))
    (hu : affineSpan ℝ u=⊤) :
    ∃ t : Set (DVec d),s⊆t ∧ t⊆u ∧ AffineIndependent ℝ ((↑):t→DVec d) ∧ affineSpan ℝ t=⊤ := by
  obtain ⟨p,hp⟩:=hne
  let T := (fun q : DVec d=>q-ᵥp) '' (u\{p})
  let S := (fun q : DVec d=>q-ᵥp) '' (s\{p})
  have hST : S⊆T := image_subset _ (diff_subset_diff_left hsu)
  have hS : LinearIndepOn ℝ id S := by
    rw [← linearIndependent_subtype_iff]
    exact (affineIndependent_set_iff_linearIndependent_vsub ℝ hp).mp hs
  let W := hS.extend hST
  have hSW : S⊆W := hS.subset_extend hST
  have hWT : W⊆T := hS.extend_subset hST
  have hW : LinearIndepOn ℝ id W := hS.linearIndepOn_extend hST
  have hT : Submodule.span ℝ T=⊤ := by
    have H := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (DVec d) (DVec d) hu
    rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (hsu hp)] at H
    exact H
  have hWtop : Submodule.span ℝ W=⊤ := (hS.span_extend_eq_span hST).trans hT
  let t := {p} ∪ (fun v : DVec d=>v+ᵥp) '' W
  have h0 : ∀ v : DVec d,v∈W→v≠0 := by
    intro v hv
    obtain ⟨q,hq,rfl⟩:=hWT hv
    exact vsub_ne_zero.mpr hq.2
  have hInd : AffineIndependent ℝ ((↑):t→DVec d) := by
    rw [← linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ h0 p]
    rw [linearIndependent_subtype_iff]
    exact hW
  refine ⟨t,?_,?_,hInd,affineSpan_singleton_union_vadd_eq_top_of_span_eq_top p (by simpa only [Subtype.range_coe] using hWtop)⟩
  · intro q hq
    by_cases hqp : q=p
    · exact Or.inl hqp
    · exact Or.inr ⟨q-ᵥp,hSW ⟨q,⟨hq,hqp⟩,rfl⟩,vsub_vadd _ _⟩
  · intro q hq
    rcases hq with hq|⟨v,hv,rfl⟩
    · exact (mem_singleton_iff.mp hq) ▸ hsu hp
    · obtain ⟨r,hr,rfl⟩ := hWT hv
      change (r -ᵥ p) +ᵥ p ∈ u
      rw [vsub_vadd]
      exact hr.1

/-- A finite generating vertex set with full affine span yields a
uniform finite list of actual full-dimensional simplex vertex tuples.
Every point of its convex hull is covered with nonnegative
barycentric weights; zero weights are permitted on faces. -/
theorem geometryFiniteVertexSimplexCover {d V : ℕ} (hV : 0<V)
    (v : Fin V→DVec d) (hspan : affineSpan ℝ (range v)=⊤) :
    ∃ z : (Fin (d+1)→Fin V)→Fin (d+1)→DVec d,
      (∀ q,AffineIndependent ℝ (z q)) ∧ (∀ q l,z q l∈range v) ∧
      ∀ x∈convexHull ℝ (range v),∃ q,∃ lam : Fin (d+1)→ℝ,
        (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•z q l := by
  have H (x : DVec d) (hx : x∈convexHull ℝ (range v)) :
      ∃ (q : Fin (d+1)→Fin V) (lam : Fin (d+1)→ℝ),
      AffineIndependent ℝ (v ∘ q) ∧ (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•v (q l) := by
    rw [convexHull_eq_union] at hx
    simp only [mem_iUnion,exists_prop] at hx
    obtain ⟨t,ht,hInd,hx⟩:=hx
    have htne : (t : Set (DVec d)).Nonempty := by
      by_contra! h
      rw [h,convexHull_empty] at hx
      exact hx
    obtain ⟨U,hTU,hUV,hU,hUtop⟩ := geometryAffineExtend ht htne hInd hspan
    have hfin : U.Finite := (finite_range v).subset hUV
    letI : Fintype U := hfin.fintype
    have hcard : Fintype.card U=d+1 := by
      have E := (hU.affineSpan_eq_top_iff_card_eq_finrank_add_one).mp (by simpa using hUtop)
      simpa [finrank_euclideanSpace_fin] using E
    let e : Fin (d+1)≃U := (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨q,hq⟩ : ∃ q : Fin (d+1)→Fin V,∀ l,v (q l)=(e l).val := by
      have HH (l : Fin (d+1)) : (e l).val∈range v := hUV (e l).property
      choose q hq using HH
      exact ⟨q,hq⟩
    have hInd' : AffineIndependent ℝ (v ∘ q) := by
      have HH := hU.comp_embedding e.toEmbedding
      change AffineIndependent ℝ (fun l=> (e l).val) at HH
      simpa only [Function.comp_def,hq] using HH
    have hRange : range (v ∘ q)=U := by
      ext u
      constructor
      · rintro ⟨l,rfl⟩
        rw [Function.comp_apply,hq]
        exact (e l).property
      · intro hu
        refine ⟨e.symm ⟨u,hu⟩,?_⟩
        rw [Function.comp_apply,hq,e.apply_symm_apply]
    have hx' := (convexHull_mono hTU) hx
    rw [← hRange] at hx'
    let B : AffineBasis (Fin (d+1)) ℝ (DVec d) :=
      ⟨v ∘ q,hInd',by rw [hRange]; exact hUtop⟩
    have hL : ∀ l,0≤B.coord l x := by
      rw [← show convexHull ℝ (range B)=convexHull ℝ (range (v ∘ q)) by rfl,
        B.convexHull_eq_nonneg_coord] at hx'
      exact hx'
    refine ⟨q,fun l=>B.coord l x,hInd',hL,B.sum_coord_apply_eq_one _,?_⟩
    have HB := B.affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (B.sum_coord_apply_eq_one x)] at HB
    exact HB.symm
  letI : Nonempty (Fin V) := ⟨⟨0,hV⟩⟩
  obtain ⟨q₀,lam₀,hq₀,_,_,_⟩:=H (v ⟨0,hV⟩) (subset_convexHull _ _ (mem_range_self _))
  let z (q : Fin (d+1)→Fin V) := if AffineIndependent ℝ (v ∘ q) then v ∘ q else v ∘ q₀
  refine ⟨z,?_,?_,?_⟩
  · intro q
    unfold z
    split_ifs with h <;> assumption
  · intro q l
    unfold z
    split_ifs <;> exact mem_range_self _
  · intro x hx
    obtain ⟨q,lam,hq,hL,hSum,hEq⟩:=H x hx
    exact ⟨q,lam,hL,hSum,by simpa [z,hq,Function.comp_apply] using hEq⟩


/-- Explicit cardinal bound and padded vertex enumeration with no
duplicate-related loss. -/
theorem geometryVertices_enum {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (hne : (geometryVertices a c).Nonempty) :
    ∃ v : Fin (2^F)→DVec d,range v=geometryVertices a c := by
  letI : Fintype (geometryVertices a c) := (geometryVertices_finite a c).fintype
  have hcard : Fintype.card (geometryVertices a c)≤2^F := by
    have H := Fintype.card_le_of_injective _ (geometryVertices_active_injective a c)
    simpa [Fintype.card_finset] using H
  obtain ⟨z,hz⟩:=hne
  let e := Fintype.equivFin (geometryVertices a c)
  let v (i : Fin (2^F)) : DVec d :=
    if h : i.val < Fintype.card (geometryVertices a c) then (e.symm ⟨i.val,h⟩).val else z
  refine ⟨v,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    unfold v
    split_ifs
    · exact (e.symm _).property
    · exact hz
  · intro hx
    let j := e ⟨x,hx⟩
    refine ⟨⟨j.val,j.isLt.trans_le hcard⟩,?_⟩
    unfold v
    rw [dif_pos j.isLt]
    change (e.symm (e ⟨x,hx⟩)).val=x
    rw [e.symm_apply_apply]

/-- Full dimensional bounded finite half-space polyhedron has a
uniformly bounded cover by genuine full simplices, with no
triangulation-existence assumption. -/
theorem geometryPolytope_simplexCover {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R)
    (hint : (interior (geometryPolytope a c)).Nonempty) :
    ∃ z : Fin ((2^F)^(d+1))→Fin (d+1)→DVec d,
      (∀ q,AffineIndependent ℝ (z q)) ∧
      (∀ q l,z q l∈closure (interior (geometryPolytope a c))) ∧
      ∀ x∈geometryPolytope a c,∃ q,∃ lam : Fin (d+1)→ℝ,
        (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•z q l := by
  have HE := geometryPolytope_eq_convexHull_vertices a c R hR
  have hne := hint.mono interior_subset
  rw [HE] at hne
  have hV : (geometryVertices a c).Nonempty := by
    by_contra! h
    rw [h,convexHull_empty] at hne
    exact not_nonempty_empty hne
  obtain ⟨v,hv⟩ := geometryVertices_enum a c hV
  have hspan : affineSpan ℝ (range v)=⊤ := by
    rw [hv,← affineSpan_convexHull,← HE]
    exact affineSpan_eq_top_of_nonempty_interior (by simpa [(geometryPolytope_convex a c).convexHull_eq] using hint)
  obtain ⟨z,hz,hV',hCover⟩ :=
    geometryFiniteVertexSimplexCover (by positivity : 0 < 2^F) v hspan
  have hcard : Fintype.card (Fin (d+1)→Fin (2^F))=(2^F)^(d+1) := by simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨z ∘ e,fun i=>hz _,?_,?_⟩
  · intro q l
    rw [Function.comp_apply]
    have H := hV' (e q) l
    rw [hv] at H
    rw [(geometryPolytope_convex a c).closure_interior_eq_closure_of_nonempty_interior hint,
        (geometryPolytope_closed a c).closure_eq]
    exact H.1
  · intro x hx
    rw [HE,← hv] at hx
    obtain ⟨q,lam,hL,hSum,hEq⟩:=hCover x hx
    exact ⟨e.symm q,lam,hL,hSum,by simpa [Function.comp_apply] using hEq⟩

end
end R411
