import R411.ArrangementParent
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

/-- The rank-indexed vertex list of each actual full-dimensional simplex. -/
def simplexVertices (S:FullChain a c C):Fin (d+1)→DVec d:=
  fun i=>center a c C (atRank a c C S i)

lemma simplexVertices_independent (S:FullChain a c C):
    AffineIndependent ℝ (simplexVertices a c C S):=by
  let J:Fin (d+1)↪S.val:=⟨fun i=>⟨atRank a c C S i,atRank_mem a c C S i⟩,fun i j E=>Fin.ext (by
      have H:=congrArg (fun s:S.val=>normalRank a s.val.val) E
      change normalRank a (atRank a c C S i).val=normalRank a (atRank a c C S j).val at H
      rwa [atRank_rank,atRank_rank] at H)⟩
  exact (chain_independent a c C S.2.1).comp_embedding J

lemma simplexVertices_range (S:FullChain a c C):
    range (simplexVertices a c C S)=center a c C '' (S.val:Set (Face a c C)):=by
  change range (center a c C ∘ atRank a c C S)=_
  rw [Set.range_comp,atRank_all]

lemma simplexVertices_hull (S:FullChain a c C):
    convexHull ℝ (range (simplexVertices a c C S))=chainSimplex a c C S.val:=by
  rw [simplexVertices_range,chainSimplex]

lemma simplexVertices_no_cross (S:FullChain a c C)(j:Fin F):
    ¬∃ x∈convexHull ℝ (range (simplexVertices a c C S)),
       ∃ y∈convexHull ℝ (range (simplexVertices a c C S)),0<value a c j x ∧ value a c j y<0:=by
  have h (x:DVec d)(hx:x∈convexHull ℝ (range (simplexVertices a c C S))):
      x∈closedFace a c (atRank a c C S 0).val:=by
    rw [simplexVertices_hull] at hx
    apply chainSimplex_face a c C _ hx
    intro r hr
    have e: r∈range (atRank a c C S):=by rw [atRank_all];exact hr
    obtain ⟨i,rfl⟩:=e
    exact atRank_below a c C S (Fin.zero_le _)
  rintro ⟨x,hx,y,hy,xp,yp⟩
  have X:=h x hx j;have Y:=h y hy j
  cases sign:(atRank a c C S 0).val j with
  | none=>simp [sign,weakSign] at X;linarith
  | some t=>cases t
            · simp [sign,weakSign] at X;linarith
            · simp [sign,weakSign] at Y;linarith

/-- Actual arrangement simplex family in a bounded polyhedral parent with
W nonzero wall facets and N labeled sample hyperplanes. All cells are
genuine full simplices with disjoint interiors and no sampled-plane
crossing. Local cardinal bound is sensitive to the number of sampled
vertices in the *interior* of the parent rather than N^d. -/
theorem actualArrangement_counted {r N W:ℕ}
    (A:Fin N→DVec (r+1))(b:Fin N→ℝ)(P:Fin W→DVec (r+1))(e:Fin W→ℝ)
    (pNonzero:∀ j,P j≠0)(hi:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ)(hb:∀ x∈geometryPolytope P e,‖x‖≤R):
    ∃ (M:ℕ)(η:Fin M→Fin ((r+1)+1)→DVec (r+1)),
      (M:ℝ)≤(2:ℝ)^(r+1)*(chanSampleVertexWeight A b (geometryPolytope P e) (id:Fin N→Fin N)
        +((r+1:ℕ):ℝ)*W*((N:ℝ)+W)^r) ∧
      (∀ i,AffineIndependent ℝ (η i)) ∧
      (∀ i,convexHull ℝ (range (η i))⊆geometryPolytope P e) ∧
      ((⋃ i,convexHull ℝ (range (η i)))=geometryPolytope P e) ∧
      (∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (η i)))) (interior (convexHull ℝ (range (η j))))) ∧
      (∀ i j,¬∃ x∈convexHull ℝ (range (η i)),∃ y∈convexHull ℝ (range (η i)),
         0<b j+inner ℝ (A j) x ∧ b j+inner ℝ (A j) y<0) :=by
  let a:=combinedA A P
  let c:=combinedC b e
  let C:=geometryPolytope P e
  let wall:=wallSet N W
  let M:=Fintype.card (FullChain a c C)
  let E:Fin M≃FullChain a c C:=(Fintype.equivFin _).symm
  let η (i:Fin M):=simplexVertices a c C (E i)
  have bound:=fullChain_count a c C wall (combined_wall_nonzero A P pNonzero) (parent_interior_test A b P e)
  have wallBound:=boundaryTuple_count (F:=N+W) wall (r:=r)
  have sBound:=interiorTuple_sample_count A b P e
  have H:(M:ℝ)≤(((interiorTuples a c C wall).card:ℝ)+(boundaryTuples (d:=r+1) wall).card)*2^(r+1):=by exact_mod_cast bound
  have Wb:((boundaryTuples (d:=r+1) wall).card:ℝ)≤((r+1:ℕ):ℝ)*W*((N:ℝ)+W)^r:=by
    have K:=wallBound
    rw [show wall.card=W from wallSet_card] at K
    exact_mod_cast K
  have total := H.trans (mul_le_mul_of_nonneg_right (add_le_add sBound Wb) (by positivity))
  have Cconv:=geometryPolytope_convex P e
  have cover:=fullCover_eq a c C Cconv (geometryPolytope_closed P e) hi R hb (parent_scope A b P e)
  refine ⟨M,η,by simpa only [mul_comm ((2:ℝ)^(r+1))] using total,fun i=>simplexVertices_independent a c C _,?_,?_,?_,?_⟩
  · intro i
    rw [show η i=simplexVertices a c C (E i) by rfl,simplexVertices_hull]
    exact chainSimplex_subset a c C Cconv
  · have H: (⋃ i:Fin M,convexHull ℝ (range (η i)))=FullCover a c C:=by
      ext x;constructor
      · rintro hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        change x∈convexHull ℝ (range (simplexVertices a c C (E i))) at hi
        rw [simplexVertices_hull] at hi
        exact mem_iUnion.mpr ⟨E i,hi⟩
      · intro hx
        obtain ⟨S,hS⟩:=mem_iUnion.mp hx
        refine mem_iUnion.mpr ⟨E.symm S,?_⟩
        change x∈convexHull ℝ (range (simplexVertices a c C (E (E.symm S))))
        rwa [E.apply_symm_apply,simplexVertices_hull]
    exact H.trans cover
  · intro i j ne
    change Disjoint (interior (convexHull ℝ (range (simplexVertices a c C (E i)))))
      (interior (convexHull ℝ (range (simplexVertices a c C (E j)))))
    rw [simplexVertices_hull,simplexVertices_hull]
    exact chain_interiors_disjoint a c C (E i).2.1 (E j).2.1 (E i).2.2 (E j).2.2
      (fun eq=>ne (E.injective (Subtype.ext eq)))
  · intro i j
    have Z:=simplexVertices_no_cross a c C (E i) (Fin.castAdd W j)
    dsimp only [a,c,η] at *
    simpa only [value,combinedA_sample,combinedC_sample] using Z

end
end R411.Arrangement
