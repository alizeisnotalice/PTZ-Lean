import R411.ArrangementBound
import Mathlib.Analysis.InnerProductSpace.Dual
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1700000

/-- Full-dimensional simplex is exactly d+1 closed half spaces with
nonzero normals, represented by its actual affine barycentric coordinates. -/
theorem simplex_halfspaces {d:ℕ}(hd:0<d)(z:Fin (d+1)→DVec d)(hz:AffineIndependent ℝ z):
    ∃ (P:Fin (d+1)→DVec d)(e:Fin (d+1)→ℝ),
      (∀ j,P j≠0) ∧ geometryPolytope P e=convexHull ℝ (range z) :=by
  let B:AffineBasis (Fin (d+1)) ℝ (DVec d):=
    ⟨z,hz,hz.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace_fin])⟩
  let P (j:Fin (d+1)):=(InnerProductSpace.toDual ℝ (DVec d)).symm ((B.coord j).linear.toContinuousLinearMap)
  let e (j:Fin (d+1)):ℝ:=B.coord j 0
  have E (j:Fin (d+1))(x:DVec d):e j+inner ℝ (P j) x=B.coord j x:=by
    rw [show inner ℝ (P j) x=(B.coord j).linear x from InnerProductSpace.toDual_symm_apply]
    have H:=(B.coord j).map_vadd (0:DVec d) x
    simpa [e,add_comm] using H.symm
  refine ⟨P,e,?_,?_⟩
  · intro j H
    obtain ⟨k,hk⟩:∃ k:Fin (d+1),k≠j:=by
      letI:Nontrivial (Fin (d+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne j
    have X:=E j (B j)
    have Y:=E j (B k)
    rw [H,inner_zero_left,add_zero,B.coord_apply,if_pos rfl] at X
    rw [H,inner_zero_left,add_zero,B.coord_apply,if_neg hk.symm] at Y
    linarith
  · change geometryPolytope P e=convexHull ℝ (range B)
    rw [B.convexHull_eq_nonneg_coord]
    ext x
    change (∀ j,0≤e j+inner ℝ (P j) x)↔(∀ j,0≤B.coord j x)
    simp only [E]

/-- Appending two nonzero parallel half-space cuts represents an actual
closed slab intersection, and preserves the original facet budget. -/
def slabNormals {d W:ℕ}(P:Fin W→DVec d)(v:DVec d):Fin (W+2)→DVec d :=
  Fin.addCases P (fun j=>if j.val=0 then v else -v)

def slabOffsets {W:ℕ}(e:Fin W→ℝ)(l u:ℝ):Fin (W+2)→ℝ :=
  Fin.addCases e (fun j=>if j.val=0 then -l else u)

lemma slabNormals_ne_zero {d W:ℕ}(P:Fin W→DVec d)(p0:∀ i,P i≠0){v:DVec d}(v0:v≠0):
    ∀ i,slabNormals P v i≠0:=by
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa [slabNormals] using p0 j
  · simp only [slabNormals,Fin.addCases_right]
    split_ifs <;> simpa using v0

lemma slabPolytope_eq {d W:ℕ}(P:Fin W→DVec d)(e:Fin W→ℝ)(v:DVec d)(l u:ℝ):
    geometryPolytope (slabNormals P v) (slabOffsets e l u)=
      geometryPolytope P e ∩ {x|l ≤ inner ℝ v x ∧ inner ℝ v x ≤ u}:=by
  ext x
  change (∀ j,0≤slabOffsets e l u j+inner ℝ (slabNormals P v j) x)↔_
  constructor
  · intro H
    refine ⟨fun i=>?_,?_,?_⟩
    · simpa [slabNormals,slabOffsets] using H (Fin.castAdd 2 i)
    · have L:=H (Fin.natAdd W (0:Fin 2));simp only [slabOffsets,slabNormals,Fin.addCases_right,show (0:Fin 2).val=0 by decide,if_true] at L;linarith
    · have U:=H (Fin.natAdd W (1:Fin 2));simp only [slabOffsets,slabNormals,Fin.addCases_right,show (1:Fin 2).val≠0 by decide,if_false] at U;rw [inner_neg_left] at U;linarith
  · rintro ⟨H,L,U⟩ j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simpa [slabNormals,slabOffsets] using H i
    · simp only [slabNormals,slabOffsets,Fin.addCases_right]
      split_ifs with h
      · linarith
      · rw [inner_neg_left];linarith

/-- A strict slab containing even a boundary point of a full-dimensional
polytope has nonempty full interior. -/
theorem slab_interior_nonempty {d W:ℕ}(P:Fin W→DVec d)(e:Fin W→ℝ)(v:DVec d)(l u:ℝ)
    (hi:(interior (geometryPolytope P e)).Nonempty)
    (x:DVec d)(hx:x∈geometryPolytope P e)(hl:l < inner ℝ v x)(hu:inner ℝ v x < u):
    (interior (geometryPolytope (slabNormals P v) (slabOffsets e l u))).Nonempty:=by
  let C:=geometryPolytope P e
  let U : Set (DVec d):={x|l < inner ℝ v x ∧ inner ℝ v x < u}
  have hU:IsOpen U:=by
    change IsOpen ({x:DVec d|l < inner ℝ v x}∩{x:DVec d|inner ℝ v x < u})
    exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have xu:x∈U:=⟨hl,hu⟩
  have close:x∈closure (interior C):=by rw [(geometryPolytope_convex P e).closure_interior_eq_closure_of_nonempty_interior hi,(geometryPolytope_closed P e).closure_eq];exact hx
  obtain ⟨y,hy,hU'⟩:=mem_closure_iff.1 close U hU xu
  rw [slabPolytope_eq]
  refine ⟨y,interior_maximal (show interior C∩U⊆C∩{x|l ≤ inner ℝ v x ∧ inner ℝ v x ≤ u} from
    fun z hz=>⟨interior_subset hz.1,hz.2.1.le,hz.2.2.le⟩) (isOpen_interior.inter hU) ⟨hU',hy⟩⟩

end
end R411.Capacity
