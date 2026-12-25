import R411.GeometryTestSlice
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

def geometryTestConstraintNormal {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (ξ : DVec (d+1)) : Q⊕Bool→DVec (d+1)
  | Sum.inl a => geometryTestNormal y ξ a
  | Sum.inr false => geometryTestSum y ξ
  | Sum.inr true => -geometryTestSum y ξ

def geometryTestConstraintOffset {Q : Type} : Q⊕Bool→ℝ
  | Sum.inl _ => 0
  | Sum.inr false => -1
  | Sum.inr true => 1

def geometryTestConstraintA {d : ℕ} {Q : Type} [Fintype Q]
    (y : Q→DVec d) (ξ : DVec (d+1)) :
    Fin (Fintype.card (Q⊕Bool))→DVec (d+1) :=
  geometryTestConstraintNormal y ξ ∘ (Fintype.equivFin (Q⊕Bool)).symm

def geometryTestConstraintC (Q : Type) [Fintype Q] :
    Fin (Fintype.card (Q⊕Bool))→ℝ :=
  geometryTestConstraintOffset ∘ (Fintype.equivFin (Q⊕Bool)).symm

lemma geometryTestSlice_polytope {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (ξ : DVec (d+1)) :
    geometryPolytope (geometryTestConstraintA y ξ) (geometryTestConstraintC Q)=geometryTestSlice y ξ := by
  ext η
  unfold geometryPolytope geometryTestSlice
  constructor
  · intro h
    constructor
    · intro a
      have H := h (Fintype.equivFin (Q⊕Bool) (Sum.inl a))
      simpa [geometryTestConstraintA,geometryTestConstraintC,geometryTestConstraintNormal,geometryTestConstraintOffset] using H
    · have H1 := h (Fintype.equivFin (Q⊕Bool) (Sum.inr false))
      have H2 := h (Fintype.equivFin (Q⊕Bool) (Sum.inr true))
      simp only [geometryTestConstraintC,geometryTestConstraintA,Function.comp_apply,Equiv.symm_apply_apply,
        geometryTestConstraintOffset,geometryTestConstraintNormal,inner_neg_left] at H1 H2
      linarith
  · intro h i
    unfold geometryTestConstraintA geometryTestConstraintC
    simp only [Function.comp_apply]
    cases H : (Fintype.equivFin (Q⊕Bool)).symm i with
    | inl a => simpa [geometryTestConstraintOffset,geometryTestConstraintNormal] using h.1 a
    | inr b => cases b <;> simp [geometryTestConstraintOffset,geometryTestConstraintNormal,inner_neg_left,h.2]

def geometryTestPlane {d : ℕ} {Q : Type} (y : Q→DVec d) (η : DVec (d+1)) : Prop :=
  η≠0 ∧ ∃ e : Fin d ↪ Q,∀ i,actualChartEval η (y (e i))=0

/-- Vertex of the bounded sign chamber lies on at least d labelled
hyperplanes, since the normalization equality contributes only one
independent active normal. -/
theorem geometryTestSlice_vertex {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (ξ η : DVec (d+1))
    (hη : η∈geometryVertices (geometryTestConstraintA y ξ) (geometryTestConstraintC Q)) :
    geometryTestPlane y η := by
  have hS : η∈geometryTestSlice y ξ := geometryTestSlice_polytope y ξ ▸ hη.1
  have hη0 : η≠0 := by
    intro H
    have HH := hS.2
    rw [H,inner_zero_right] at HH
    norm_num at HH
  let A : Finset Q := Finset.univ.filter (fun a=>inner ℝ (geometryTestNormal y ξ a) η=0)
  let B : Finset (DVec (d+1)) := insert (geometryTestSum y ξ) (A.image (geometryTestNormal y ξ))
  have hSub : geometryActiveSpan (geometryTestConstraintA y ξ) (geometryTestConstraintC Q) η≤
      Submodule.span ℝ (B : Set (DVec (d+1))) := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,hi,rfl⟩
    have H := (geometryActive_mem _ _ _ _).mp hi
    unfold geometryTestConstraintA geometryTestConstraintC at H
    unfold geometryTestConstraintA
    simp only [Function.comp_apply] at H ⊢
    cases E : (Fintype.equivFin (Q⊕Bool)).symm i with
    | inl a =>
      rw [E] at H
      change 0+inner ℝ (geometryTestNormal y ξ a) η=0 at H
      have hA : a∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
      rw [geometryTestConstraintNormal]
      exact Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA))
    | inr b =>
      cases b
      · exact Submodule.subset_span (Finset.mem_insert_self _ _)
      · exact (Submodule.span ℝ (B : Set (DVec (d+1)))).neg_mem
          (Submodule.subset_span (Finset.mem_insert_self _ _))
  rw [hη.2] at hSub
  have hTop := top_le_iff.mp hSub
  have H := finrank_span_finset_le_card (R:=ℝ) B
  change Module.finrank ℝ (Submodule.span ℝ (B : Set (DVec (d+1))))≤B.card at H
  rw [hTop,finrank_top,finrank_euclideanSpace_fin] at H
  have hCard : B.card≤A.card+1 := by
    unfold B
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hAC : d≤A.card := by omega
  have hc : Fintype.card (Fin d)≤Fintype.card A := by simpa using hAC
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le hc
  let f : Fin d ↪ Q := e.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨hη0,f,?_⟩
  intro i
  have E := (Finset.mem_filter.mp (e i).property).2
  rw [geometryTestNormal_inner,geometryTestSign] at E
  change actualChartEval η (y (e i).val)=0
  split_ifs at E <;> linarith

/-- Finite Carathéodory sign-compatible decomposition into test
directions through d labels. No generic-position assumption on ξ or
the cell endpoints is needed. -/
theorem geometryTestSlice_decompose {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (e : Fin (d+1) ↪ Q) (he : AffineIndependent ℝ (y ∘ e))
    (ξ : DVec (d+1)) (hξ : ξ≠0) :
    ∃ (I : Type) (_ : Fintype I) (r : ℝ) (η : I→DVec (d+1)) (lam : I→ℝ),
      0<r ∧ Fintype.card I≤d+2 ∧
      (∀ i,η i∈geometryTestSlice y ξ) ∧ (∀ i,geometryTestPlane y (η i)) ∧
      (∀ i,0≤lam i) ∧ r•ξ=∑ i,lam i•η i := by
  obtain ⟨r,hr,hR⟩:=geometryTestSlice_contains_scaled y e he ξ hξ
  obtain ⟨R,hBound⟩:=geometryTestSlice_bound y e he ξ
  let A := geometryTestConstraintA y ξ
  let c := geometryTestConstraintC Q
  have hPoly : geometryPolytope A c=geometryTestSlice y ξ := geometryTestSlice_polytope _ _
  have hEq := geometryPolytope_eq_convexHull_vertices A c R (fun x hx=>hBound x (hPoly ▸ hx))
  rw [← hPoly,hEq] at hR
  obtain ⟨I,instI,η,lam,hVert,hInd,hLam,hSum,hX⟩:=eq_pos_convex_span_of_mem_convexHull hR
  have hCard0 := hInd.card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (range η))
  rw [finrank_euclideanSpace_fin] at hdim
  have hCard : Fintype.card I≤d+2 := by omega
  refine ⟨I,instI,r,η,lam,hr,hCard,?_,?_,fun i=>(hLam i).le,hX.symm⟩
  · intro i
    have hi := (hVert (mem_range_self i)).1
    exact hPoly ▸ hi
  · intro i
    exact geometryTestSlice_vertex y ξ (η i) (hVert (mem_range_self i))
end
end R411
