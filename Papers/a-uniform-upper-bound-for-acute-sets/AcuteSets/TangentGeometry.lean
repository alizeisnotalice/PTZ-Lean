import AcuteSets.ArrowGeometry

noncomputable section
namespace AcuteSets
open Set Metric
open scoped InnerProductSpace Pointwise
variable {d : ℕ} {S : Finset (Point d)}

/-- Exact halfspace representation of a closed ball condition. This is
the local geometric foundation of facet slack and tangent radius. -/
theorem ball_subset_halfspaces {ι : Type*} (N : ι → Point d) (b : ι → ℝ)
    (hn : ∀ i, ‖N i‖=1) (x : Point d) {r : ℝ} (hr : 0≤r) :
    closedBall x r ⊆ {z | ∀ i, ⟪N i,z⟫_ℝ≤b i} ↔
      ∀ i, ⟪N i,x⟫_ℝ+r≤b i := by
  constructor
  · intro h i
    have hm : x+r • N i∈closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg hr,hn i,mul_one]
    have hh := h hm i
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn i] at hh
    linarith
  · intro h z hz i
    have hd := mem_closedBall.mp hz
    rw [dist_eq_norm] at hd
    have hc := real_inner_le_norm (N i) (z-x)
    rw [inner_sub_right,hn i,one_mul] at hc
    linarith [h i]

/-- The tangent-ball inequalities are exact for *all* halfspaces,
not an independently postulated radius. For finite facets these
linear constraints yield the minimum of finitely many explicit radii. -/
theorem tangent_ball_iff {ι : Type*} (N : ι → Point d) (b : ι → ℝ)
    (hn : ∀ i, ‖N i‖=1) (i : ι) (y : Point d) {r : ℝ} (hr : 0≤r) :
    closedBall (y-r • N i) r ⊆ {z | ∀ j, ⟪N j,z⟫_ℝ≤b j} ↔
      ∀ j, r*(1-⟪N j,N i⟫_ℝ)≤b j-⟪N j,y⟫_ℝ := by
  rw [ball_subset_halfspaces N b hn _ hr]
  simp_rw [inner_sub_right,real_inner_smul_right]
  constructor <;> intro h j <;> linarith [h j]

/-- A real tangent ball forces the appropriate support inequality in
every unit direction. The normal need not be a facet normal; it is
the unit inner direction of the actual contained ball. -/
theorem tangent_support_lower {C : Set (Point d)} {y n ω : Point d} {R hω : ℝ}
    (hR : 0≤R) (hunit : ‖ω‖=1) (hball : closedBall (y-R • n) R⊆C)
    (hSupp : ∀ z∈C, ⟪ω,z⟫_ℝ≤hω) :
    ⟪ω,y-R • n⟫_ℝ+R≤hω := by
  have hm : (y-R • n)+R • ω∈closedBall (y-R • n) R := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hR,hunit,mul_one]
  have hh := hSupp _ (hball hm)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hunit] at hh
  linarith

/-- Exterior cone bound (equation outercone), at an actual tangent ball. -/
theorem exterior_cone {C : Set (Point d)} {y n ω : Point d} {R hω s h : ℝ}
    (hR : 0≤R) (hunit : ‖ω‖=1) (hball : closedBall (y-R • n) R⊆C)
    (hSupp : ∀ z∈C, ⟪ω,z⟫_ℝ≤hω)
    (hheight : h<⟪ω,y+s • n⟫_ℝ-hω) :
    R+h<(R+s)*⟪n,ω⟫_ℝ := by
  have hh := tangent_support_lower hR hunit hball hSupp
  rw [inner_sub_right,real_inner_smul_right] at hh
  rw [inner_add_right,real_inner_smul_right] at hheight
  rw [real_inner_comm ω n]
  linarith

/-- Interior cone bound (equation innercone), with reversed direction
ν=-ω and the actual tangent ball. -/
theorem interior_cone {C : Set (Point d)} {y n ν : Point d} {R hν u h : ℝ}
    (hR : 0≤R) (hunit : ‖ν‖=1) (hball : closedBall (y-R • n) R⊆C)
    (hSupp : ∀ z∈C, ⟪ν,z⟫_ℝ≤hν)
    (hheight : hν-⟪ν,y-u • n⟫_ℝ≤h) :
    R-(R-u)*⟪n,ν⟫_ℝ≤h := by
  have hh := tangent_support_lower hR hunit hball hSupp
  rw [inner_sub_right,real_inner_smul_right] at hh hheight
  rw [real_inner_comm ν n]
  linarith

/-- Pointwise shared-vector step of the interior heat argument.
For ANY one vector z, possibly obtained as y+tG, every surviving
pair reverses to an arrow at that SAME exterior point z. This does
not allow independent randomness for distinct pairs. -/
theorem survivor_reversed_arrow (W : Point d ≃L[ℝ] Point d) {lam : ℝ}
    (hlam : 0<lam) (hS : IsAcute (S : Set (Point d)))
    {z p q : Point d} (hp : p∈S) (hq : q∈S) (hpq : p≠q)
    (hsurvive : z+secondMap W lam (q-p)∈interior (secondBody W lam S)) :
    z∉secondBody W lam S ∧ HasArrow W lam S z q p := by
  have hs := second_support W hlam hS hp hq hpq
  have hu := strict_inside_upper (W_sub_ne_zero W hpq) hs.1 hsurvive
  rw [inner_add_right,secondMap_pair,real_inner_self_eq_norm_sq] at hu
  refine ⟨?_,hq,hp,?_⟩
  · intro hz
    linarith [hs.2.1 z hz]
  · have he : z-secondMap W lam (p-q)=z+secondMap W lam (q-p) := by
      simp_rw [map_sub]; abel
    rwa [he]

end AcuteSets
