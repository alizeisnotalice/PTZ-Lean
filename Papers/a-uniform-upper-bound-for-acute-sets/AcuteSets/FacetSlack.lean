import AcuteSets.TangentGeometry
import Mathlib.Data.Finset.Lattice.Fold

noncomputable section
namespace AcuteSets
open Set Metric MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal
variable {d m : ℕ}

def halfspaceBody (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) : Set (Point d) :=
  {x | ∀ i, ⟪N i,x⟫_ℝ≤b i}

def slack (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (i : Fin (m+1)) (x : Point d) : ℝ :=
  b i-⟪N i,x⟫_ℝ

def minSlack (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (x : Point d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => slack N b i x)

theorem minSlack_le (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (x : Point d) (i : Fin (m+1)) :
    minSlack N b x≤slack N b i x := Finset.inf'_le _ (Finset.mem_univ i)

theorem minSlack_attained (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (x : Point d) :
    ∃ i, minSlack N b x=slack N b i x := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin (m+1) => slack N b i x)
  exact ⟨i,he⟩

theorem minSlack_nonneg {N : Fin (m+1) → Point d} {b : Fin (m+1) → ℝ} {x : Point d}
    (hx : x∈halfspaceBody N b) : 0≤minSlack N b x := by
  apply Finset.le_inf'
  intro i hi
  exact sub_nonneg.mpr (hx i)

/-- Exact nearest-boundary slack formula for genuine finite unit
halfspaces. The upper bound is realized in the limit by a point violating
the attaining inequality; the lower bound uses Cauchy–Schwarz. -/
theorem minSlack_eq_complDist (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hN : ∀ i, ‖N i‖=1) {x : Point d} (hx : x∈halfspaceBody N b) :
    Metric.infDist x (halfspaceBody N b)ᶜ=minSlack N b x := by
  classical
  let u := minSlack N b x
  have hu : 0≤u := minSlack_nonneg hx
  obtain ⟨i,hi⟩ := minSlack_attained N b x
  have hout (e : ℝ) (he : 0<e) : x+(u+e) • N i∈(halfspaceBody N b)ᶜ := by
    intro h
    have hh := h i
    change ⟪N i,x+(u+e) • N i⟫_ℝ≤b i at hh
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hN i] at hh
    change u=b i-⟪N i,x⟫_ℝ at hi
    linarith
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro e he
    have hd := infDist_le_dist_of_mem (x:=x) (hout e he)
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (add_nonneg hu he.le),hN i,mul_one] at hd
    exact hd
  · apply (le_infDist ⟨x+(u+1) • N i,hout 1 zero_lt_one⟩).mpr
    intro y hy
    have hbad : ∃ j, b j<⟪N j,y⟫_ℝ := by
      by_contra! h
      exact hy h
    obtain ⟨j,hj⟩ := hbad
    have hh := real_inner_le_norm (N j) (y-x)
    rw [inner_sub_right,hN j,one_mul,←dist_eq_norm,dist_comm] at hh
    have huj := minSlack_le N b x j
    change u≤b j-⟪N j,x⟫_ℝ at huj
    linarith

/-- The geometric slack equals actual boundary distance for compact bodies
with a nonempty interior in a nontrivial ambient Euclidean space. -/
theorem minSlack_eq_boundaryDist [Nontrivial (Point d)]
    (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hN : ∀ i, ‖N i‖=1) (hC : IsCompact (halfspaceBody N b))
    {x : Point d} (hx : x∈halfspaceBody N b) :
    Metric.infDist x (frontier (halfspaceBody N b))=minSlack N b x := by
  rw [boundaryDistance_eq_compl hC hx,minSlack_eq_complDist N b hN hx]

/-- Strict relative facet interiors in the actual unit-halfspace list. -/
def openFacet (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    Set (Point d) := {y | ⟪N i,y⟫_ℝ=b i ∧ ∀ j, j≠i → ⟪N j,y⟫_ℝ<b j}

/-- The unique smallest slack gives precisely the projection onto a point
in one facet's relative interior; the tangent ball of that radius is
contained in the actual body. -/
theorem uniqueSlack_normal_coordinates (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    (hN : ∀ i, ‖N i‖=1) {x : Point d} (hx : x∈halfspaceBody N b)
    (i : Fin (m+1)) (hi : minSlack N b x=slack N b i x)
    (hstrict : ∀ j, j≠i → minSlack N b x<slack N b j x) :
    let u := minSlack N b x
    let y := x+u • N i
    y∈openFacet N b i ∧ x=y-u • N i ∧ closedBall x u⊆halfspaceBody N b := by
  dsimp only
  let u := minSlack N b x
  let y := x+u • N i
  change y∈openFacet N b i ∧ x=y-u • N i ∧ closedBall x u⊆halfspaceBody N b
  have hu : 0≤u := minSlack_nonneg hx
  have hu_i : u=b i-⟪N i,x⟫_ℝ := hi
  refine ⟨?_,by dsimp [y]; module,?_⟩
  · refine ⟨?_,?_⟩
    · change ⟪N i,x+u • N i⟫_ℝ=b i
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hN i]
      linarith
    · intro j hj
      change ⟪N j,x+u • N i⟫_ℝ<b j
      rw [inner_add_right,real_inner_smul_right]
      have h := real_inner_le_norm (N j) (N i)
      rw [hN j,hN i,one_mul] at h
      have hc := mul_le_mul_of_nonneg_left h hu
      have hj' : u<b j-⟪N j,x⟫_ℝ := hstrict j hj
      linarith
  · apply (ball_subset_halfspaces N b hN x hu).mpr
    intro j
    have hh : u≤b j-⟪N j,x⟫_ℝ := minSlack_le N b x j
    linarith

/-- Hyperplanes of a nonzero real inner functional have zero genuine
Haar measure, even for affine rather than central level sets. -/
theorem inner_hyperplane_null {v : Point d} (hv : v≠0) (c : ℝ) :
    volume {x : Point d | ⟪v,x⟫_ℝ=c}=0 := by
  let L := innerₗ (Point d) v
  have hk : LinearMap.ker L≠⊤ := by
    intro h
    have hm : v∈LinearMap.ker L := h.symm ▸ Submodule.mem_top
    exact hv (inner_self_eq_zero.mp (LinearMap.mem_ker.mp hm))
  have hnull := Measure.addHaar_submodule (volume : Measure (Point d)) (LinearMap.ker L) hk
  rcases eq_empty_or_nonempty {x : Point d | ⟪v,x⟫_ℝ=c} with he|⟨y,hy⟩
  · rw [he,measure_empty]
  · have hs : {x : Point d | ⟪v,x⟫_ℝ=c}=({y}:Set (Point d))+(LinearMap.ker L : Set (Point d)) := by
      ext x; constructor
      · intro hx
        refine ⟨y,mem_singleton y,x-y,?_,by module⟩
        apply LinearMap.mem_ker.mpr
        change ⟪v,x-y⟫_ℝ=0
        rw [inner_sub_right,hx,hy,sub_self]
      · rintro ⟨a,ha,z,hz,rfl⟩
        have he := mem_singleton_iff.mp ha
        subst a
        have hkz : ⟪v,z⟫_ℝ=0 := LinearMap.mem_ker.mp hz
        change ⟪v,y+z⟫_ℝ=c
        rw [inner_add_right,hy,hkz,add_zero]
    rw [hs,volume_translate,hnull]

/-- Tie regions between distinct normals are null. Identical normals with
unequal thresholds have no ties. A finite list without duplicate pairs
therefore has an almost-everywhere unique nearest facet constraint. -/
theorem tie_null (N : Fin (m+1) → Point d) (b : Fin (m+1) → ℝ)
    {i j : Fin (m+1)} (hneq : (N i,b i)≠(N j,b j)) :
    volume {x : Point d | slack N b i x=slack N b j x}=0 := by
  by_cases hN : N i=N j
  · have hb : b i≠b j := fun h => hneq (Prod.ext hN h)
    have he : {x : Point d | slack N b i x=slack N b j x}=∅ := by
      ext x
      simp [slack,hN,hb]
    rw [he,measure_empty]
  · have he : {x : Point d | slack N b i x=slack N b j x}=
        {x : Point d | ⟪N i-N j,x⟫_ℝ=b i-b j} := by
      ext x
      change (b i-⟪N i,x⟫_ℝ=b j-⟪N j,x⟫_ℝ) ↔ (⟪N i-N j,x⟫_ℝ=b i-b j)
      rw [inner_sub_left]
      constructor <;> intro h <;> linarith
    rw [he]
    exact inner_hyperplane_null (sub_ne_zero.mpr hN) _

end AcuteSets
