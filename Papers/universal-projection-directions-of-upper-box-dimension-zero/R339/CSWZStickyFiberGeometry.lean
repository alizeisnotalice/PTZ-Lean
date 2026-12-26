import R339.CSWZStickyIntersections
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def rightCoord {k m:ℕ}(p:Param (k+m)):Param m:=fun i=> p (Fin.natAdd k i)
def leftCoord {k m:ℕ}(p:Param (k+m)):Param k:=fun i=> p (Fin.castAdd m i)
lemma projection_parts {k m:ℕ}(θ:Param (k*m))(p:Param (k+m)):
    coordinateProjection θ p=leftCoord p+slopeApply θ (rightCoord p):=rfl

lemma rightCoord_dist {k m:ℕ}(x y:Param (k+m)):dist (rightCoord x:Param m) (rightCoord y) ≤ dist x y:=by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (Fin.natAdd k i)
lemma leftCoord_dist {k m:ℕ}(x y:Param (k+m)):dist (leftCoord x:Param k) (leftCoord y) ≤ dist x y:=by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (Fin.castAdd m i)

lemma signed_slope_dist {k m:ℕ}(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(x y:Param m):
    dist (slopeApply θ x:Param k) (slopeApply θ y) ≤ (m:ℝ)*dist x y:=by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  change |(∑j:Fin m,θ (finProdFinEquiv (i,j))*x j)-(∑j:Fin m,θ (finProdFinEquiv (i,j))*y j)| ≤ _
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  calc
    _ ≤ ∑j:Fin m,|θ (finProdFinEquiv (i,j))*(x j-y j)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑j:Fin m,dist x y:=Finset.sum_le_sum fun j _=> by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hθ _) (abs_nonneg _)).trans
        (by rw [one_mul];simpa [Real.dist_eq] using dist_le_pi_dist x y j)
    _=_:=by simp

lemma signed_projection_dist {k m:ℕ}(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(x y:Param (k+m)):
    dist (coordinateProjection θ x) (coordinateProjection θ y) ≤ ((m:ℝ)+1)*dist x y:=by
  simp_rw [projection_parts]
  have H:=dist_add_add_le (leftCoord x) (slopeApply θ (rightCoord x)) (leftCoord y) (slopeApply θ (rightCoord y))
  exact H.trans ((add_le_add (leftCoord_dist x y) ((signed_slope_dist θ hθ (rightCoord x) (rightCoord y)).trans (mul_le_mul_of_nonneg_left (rightCoord_dist x y) (by positivity)))).trans_eq (by ring))

lemma sticky_shear_inverse_dist {k m:ℕ}(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(x y:Param (k+m))
    {r R:ℝ}(hr:0 ≤ r)(hR:0 ≤ R)(h1:dist (coordinateProjection θ x) (coordinateProjection θ y) ≤ r)
    (h2:dist (rightCoord x:Param m) (rightCoord y) ≤ R):
    dist x y ≤ r+((m:ℝ)+1)*R:=by
  have hL:dist (leftCoord x:Param k) (leftCoord y) ≤ r+(m:ℝ)*R:=by
    have H:dist (leftCoord x:Param k) (leftCoord y)  ≤ 
      dist (coordinateProjection θ x) (coordinateProjection θ y)+dist (slopeApply θ (rightCoord x)) (slopeApply θ (rightCoord y)):=by
      rw [projection_parts,projection_parts]
      have H:=dist_add_add_le (leftCoord x+slopeApply θ (rightCoord x)) (-slopeApply θ (rightCoord x))
          (leftCoord y+slopeApply θ (rightCoord y)) (-slopeApply θ (rightCoord y))
      simpa only [add_neg_cancel_right,dist_neg_neg] using H
    exact H.trans (add_le_add h1 ((signed_slope_dist θ hθ (rightCoord x) (rightCoord y)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))))
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  refine Fin.addCases (fun j:Fin k=> ?_) (fun j:Fin m=> ?_) i
  · exact (dist_le_pi_dist (leftCoord x:Param k) (leftCoord y) j).trans (hL.trans (by nlinarith only [hR]))
  · exact (dist_le_pi_dist (rightCoord x:Param m) (rightCoord y) j).trans (h2.trans (by nlinarith only [hr,hR,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg hR (Nat.cast_nonneg (α:=ℝ) m)]))

def fiberCandidate {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(r R:ℝ):Finset (Param (k+m)):=
  P.filter fun q=> dist (coordinateProjection θ q) (coordinateProjection θ p) ≤ r∧dist (rightCoord q:Param m) (rightCoord p) ≤ R
def fiberCode {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(r R:ℝ):Finset (Lattice m):=
  (fiberCandidate P θ p r R).image (fun q=> gridIndex r (rightCoord q:Param m))
def fiberCount {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(r R:ℝ):ℕ:=(fiberCode P θ p r R).card

lemma fiberCandidate_subset {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{p:Param (k+m)}{r R:ℝ}:
    fiberCandidate P θ p r R⊆P:=Finset.filter_subset _ _
lemma fiberCandidate_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{p q:Param (k+m)}{r R:ℝ}:
    q∈fiberCandidate P θ p r R↔q∈P∧dist (coordinateProjection θ q) (coordinateProjection θ p) ≤ r∧dist (rightCoord q:Param m) (rightCoord p) ≤ R:=Finset.mem_filter
lemma fiberCandidate_located {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{p q:Param (k+m)}{r R:ℝ}
    (hθ:∀i,|θ i| ≤ 1)(hr:0 ≤ r)(hR:r ≤ R)(hq:q∈fiberCandidate P θ p r R):
    dist q p ≤ ((m:ℝ)+2)*R:=by
  have H:=fiberCandidate_mem.mp hq
  exact (sticky_shear_inverse_dist θ hθ q p hr (hr.trans hR) H.2.1 H.2.2).trans (by nlinarith only [hR])

/-- Exact geometric cap for vertical r-codes of a local approximate
fiber: independent of any projection regularity theorem. -/
lemma fiberCount_geometric {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m)){r:ℝ}(hr:0 < r)(N:ℕ):
    fiberCount P θ p r ((N:ℝ)*r) ≤ (2*N+3)^m:=by
  let U:=gridNeighbors ((N:ℤ)+1) (gridIndex r (rightCoord p:Param m))
  have hSub:fiberCode P θ p r ((N:ℝ)*r)⊆U:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    exact gridNeighbors_mem (gridIndex_near hr _ _ N (fiberCandidate_mem.mp hq).2.2)
  unfold fiberCount
  refine (Finset.card_le_card hSub).trans_eq ?_
  unfold U
  rw [gridNeighbors_card (by positivity:0 ≤ (N:ℤ)+1)]
  congr 1

lemma right_gridIndex {k m:ℕ}(r:ℝ)(p:Param (k+m))(i:Fin m):
    gridIndex r (rightCoord p:Param m) i=gridIndex r p (Fin.natAdd k i):=rfl
lemma right_cover_le_ambient {k m:ℕ}(r:ℝ)(P:Finset (Param (k+m))):
    projectionCoverCount r (P.image (rightCoord (k:=k) (m:=m))) ≤ projectionCoverCount r P:=by
  unfold projectionCoverCount
  rw [Finset.image_image]
  have H:P.image (fun p=> gridIndex r (rightCoord p:Param m))=
    (P.image (gridIndex r)).image (fun u:Actual.Lattice (k+m)=> fun i:Fin m=> u (Fin.natAdd k i)):=by
    rw [Finset.image_image]
    rfl
  change (P.image (fun p=>gridIndex r (rightCoord p:Param m))).card≤(P.image (gridIndex r)).card
  rw [H]
  exact Finset.card_image_le

/-- Code fibers of bounded diameter yield an actual cover count,
not an assumption that arbitrary image cardinal is its ambient size. -/
theorem finite_cover_from_code {d:ℕ}{I:Type*}(r:ℝ)(hr:0 < r)(P:Finset (Param d))(f:Param d→I)(J:ℕ)
    (hD:∀p∈P,∀q∈P,f p=f q→dist p q ≤ (J:ℝ)*r):
    projectionCoverCount r P ≤ (P.image f).card*(2*J+3)^d:=by
  have hA:∀z:I,∃p:Param d,z∈P.image f→p∈P∧f p=z:=by
    intro z
    by_cases hz:z∈P.image f
    · obtain ⟨p,hp,hEq⟩:=Finset.mem_image.mp hz
      exact ⟨p,fun _=> ⟨hp,hEq⟩⟩
    · exact ⟨0,fun h=> (hz h).elim⟩
  choose c hc using hA
  let U:=(P.image f).image (fun z=> gridIndex r (c z))
  have hSub:P.image (gridIndex r)⊆gridExpand ((J:ℤ)+1) U:=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    have hZ:f p∈P.image f:=Finset.mem_image_of_mem f hp
    have H:=hD p hp (c (f p)) (hc _ hZ).1 (hc _ hZ).2.symm
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨f p,hZ,rfl⟩,gridNeighbors_mem (gridIndex_near hr _ _ J H)⟩
  unfold projectionCoverCount
  have H:((2*((J:ℤ)+1)+1).toNat)=2*J+3:=by omega
  calc
    _ ≤ (gridExpand ((J:ℤ)+1) U).card:=Finset.card_le_card hSub
    _ ≤ U.card*(2*J+3)^d:=by simpa only [H] using gridExpand_card (by positivity:0 ≤ (J:ℤ)+1) U
    _ ≤ _:=Nat.mul_le_mul_right _ Finset.card_image_le

end
end R339.CSWZ
