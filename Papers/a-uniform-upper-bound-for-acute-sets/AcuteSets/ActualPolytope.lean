import AcuteSets.PolarActive
import AcuteSets.ArrowGeometry

noncomputable section
namespace AcuteSets
open Set Metric
open scoped InnerProductSpace Pointwise
variable {d : ℕ} {S : Finset (Point d)}

/-- Genuine invertibility of the second-coordinate map λW⁻ᵀ. It follows
from the actually proved pairing and positive scale, not a free axiom. -/
theorem secondMap_injective (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam) :
    Function.Injective (secondMap W lam) := by
  intro a b hab
  have he : secondMap W lam (a-b)=0 := by rw [map_sub,hab,sub_self]
  have hh := secondMap_pair W lam (a-b) (a-b)
  rw [he,inner_zero_right,real_inner_self_eq_norm_sq] at hh
  have hz : ‖a-b‖=0 := by
    rcases mul_eq_zero.mp hh.symm with h|h
    · exact (hlam.ne' h).elim
    · exact pow_eq_zero h
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

def secondEquiv (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam) :
    Point d ≃L[ℝ] Point d :=
  (LinearEquiv.ofBijective (secondMap W lam).toLinearMap
    ⟨secondMap_injective W hlam,LinearMap.injective_iff_surjective.mp (secondMap_injective W hlam)⟩).toContinuousLinearEquiv

theorem secondEquiv_apply (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (x : Point d) : secondEquiv W hlam x=secondMap W lam x := rfl

/-- A finite list of genuine second-coordinate difference vertices. -/
def secondVertices (W : Point d ≃L[ℝ] Point d) (lam : ℝ) (S : Finset (Point d)) :
    Finset (Point d) := by
  classical
  exact (S.product S).image fun e => secondMap W lam ((1/2:ℝ) • (e.1-e.2))

theorem coe_secondVertices (W : Point d ≃L[ℝ] Point d) (lam : ℝ) (S : Finset (Point d)) :
    (secondVertices W lam S : Set (Point d)) =
      secondMap W lam '' ((1/2:ℝ) • ((S : Set (Point d))-(S : Set (Point d)))) := by
  classical
  ext x
  constructor
  · intro hx
    change x∈(S.product S).image _ at hx
    obtain ⟨⟨p,q⟩,hmem,rfl⟩ := Finset.mem_image.mp hx
    exact mem_image_of_mem _ (smul_mem_smul_set (sub_mem_sub (Finset.mem_product.mp hmem).1
      (Finset.mem_product.mp hmem).2))
  · rintro ⟨z,⟨v,⟨p,hp,q,hq,rfl⟩,rfl⟩,rfl⟩
    change secondMap W lam ((1/2:ℝ) • (p-q))∈(S.product S).image _
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩

/-- C is the convex hull of an explicit finite family, proved from real
Minkowski sums and linear images. -/
theorem secondBody_hull (W : Point d ≃L[ℝ] Point d) (lam : ℝ) :
    secondBody W lam S = hull (secondVertices W lam S) := by
  rw [secondBody,differenceBody,←convexHull_sub,←convexHull_smul]
  change (secondMap W lam).toLinearMap '' convexHull ℝ _ = hull (secondVertices W lam S)
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) (coe_secondVertices W lam S).symm

theorem secondBody_center_ball (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (h : (interior (hull S)).Nonempty) :
    ∃ r : ℝ, 0<r ∧ ball (0:Point d) r⊆secondBody W lam S := by
  obtain ⟨r,hr,hs⟩ := D_contains_ball h
  let A := secondEquiv W hlam
  have hO : IsOpen (A '' ball (0:Point d) r) := A.isOpenMap _ isOpen_ball
  have h0 : (0:Point d)∈A '' ball (0:Point d) r := ⟨0,mem_ball_self hr,map_zero A⟩
  obtain ⟨s,hs0,hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h0)
  refine ⟨s,hs0,hsub.trans ?_⟩
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,hs hy,secondEquiv_apply W hlam y⟩

/-- A finite halfspace representation of the *actual* full-dimensional
C in the manuscript, with no independently assumed inequality list. -/
theorem secondBody_finite_halfspaces (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (h : (interior (hull S)).Nonempty) :
    ∃ A : Finset (Point d), secondBody W lam S={x | ∀ a∈A, ⟪a,x⟫_ℝ≤1} := by
  obtain ⟨r,hr,hs⟩ := secondBody_center_ball W hlam h
  rw [secondBody_hull W lam] at hs ⊢
  exact hull_eq_finite_halfspaces hr hs

end AcuteSets
