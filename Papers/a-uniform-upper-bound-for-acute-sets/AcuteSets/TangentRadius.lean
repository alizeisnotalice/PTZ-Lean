import AcuteSets.FacetPartition
import AcuteSets.ConeSecond

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal
variable {d m : ℕ}

def radiusCoeff (N : Fin (m+1)→Point d) (i j : Fin (m+1)) : ℝ := 1-⟪N j,N i⟫_ℝ

def positiveCoeffs (N : Fin (m+1)→Point d) (i : Fin (m+1)) : Finset (Fin (m+1)) :=
  Finset.univ.filter fun j=>0<radiusCoeff N i j

theorem radiusCoeff_nonneg (N : Fin (m+1)→Point d) (hN : ∀ i,‖N i‖=1) (i j : Fin (m+1)) : 0≤radiusCoeff N i j := by
  have h := real_inner_le_norm (N j) (N i)
  rw [hN j,hN i,one_mul] at h
  exact sub_nonneg.mpr h

theorem radiusCoeff_self (N : Fin (m+1)→Point d) (hN : ∀ i,‖N i‖=1) (i : Fin (m+1)) : radiusCoeff N i i=0 := by
  rw [radiusCoeff,real_inner_self_eq_norm_sq,hN i]; norm_num

/-- A compact nonempty finite-halfspace body has at least one positive
opposing-normal coefficient for every listed normal. Otherwise moving
arbitrarily far in its negative direction remains in the body. -/
theorem positiveCoeffs_nonempty (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hne : (halfspaceBody N b).Nonempty)
    (i : Fin (m+1)) : (positiveCoeffs N i).Nonempty := by
  by_contra! h
  have hall (j : Fin (m+1)) : radiusCoeff N i j=0 := by
    by_contra! hne'
    have hp := lt_of_le_of_ne (radiusCoeff_nonneg N hN i j) (Ne.symm hne')
    exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨x,hx⟩ := hne
  have hcompact := hC.image (continuous_const.inner continuous_id : Continuous (fun y : Point d=>⟪N i,y⟫_ℝ))
  obtain ⟨L,hL⟩ := hcompact.bddBelow
  let r := max 0 (⟪N i,x⟫_ℝ-L)+1
  have hr : 0≤r := by change 0≤max 0 (⟪N i,x⟫_ℝ-L)+1; linarith [le_max_left 0 (⟪N i,x⟫_ℝ-L)]
  have hy : x-r • N i∈halfspaceBody N b := by
    intro j
    have hj := hx j
    have hdot : ⟪N j,N i⟫_ℝ=1 := by have hh:=hall j; unfold radiusCoeff at hh;linarith
    change ⟪N j,x-r • N i⟫_ℝ≤b j
    rw [inner_sub_right,real_inner_smul_right,hdot,mul_one]
    linarith
  have hh := hL (mem_image_of_mem (fun y : Point d=>⟪N i,y⟫_ℝ) hy)
  change L≤⟪N i,x-r • N i⟫_ℝ at hh
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hN i,one_pow,mul_one] at hh
  change L≤⟪N i,x⟫_ℝ-(max 0 (⟪N i,x⟫_ℝ-L)+1) at hh
  linarith [le_max_right 0 (⟪N i,x⟫_ℝ-L)]

/-- The actual radius as a minimum of finitely many affine constraints,
with its nonempty index set supplied by compactness. -/
def tangentRadius (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (y : Point d) : ℝ :=
  (positiveCoeffs N i).inf' hne (fun j=>slack N b j y/radiusCoeff N i j)

theorem tangentRadius_continuous (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) : Continuous (tangentRadius N b i hne) := by
  unfold tangentRadius
  exact Continuous.finset_inf'_apply hne (fun j _=>(continuous_const.sub (continuous_const.inner continuous_id)).div_const _)

theorem openFacet_subset_body (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ) (i : Fin (m+1)) : openFacet N b i⊆halfspaceBody N b := by
  intro y hy j
  by_cases he : i=j
  · subst j;exact hy.1.le
  · exact (hy.2 j (Ne.symm he)).le

theorem openFacet_measurable (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ) (i : Fin (m+1)) :
    MeasurableSet (openFacet N b i) := by
  have he : openFacet N b i={x | ⟪N i,x⟫_ℝ=b i}∩(⋂ j,⋂ _ : j≠i,{x | ⟪N j,x⟫_ℝ<b j}) := by ext x; simp [openFacet]
  rw [he]
  exact (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet.inter
    (MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>(isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet)

/-- The true tangent radius is positive on every open facet. -/
theorem tangentRadius_pos (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty) {y : Point d} (hy : y∈openFacet N b i) :
    0<tangentRadius N b i hne y := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hne (fun j=>slack N b j y/radiusCoeff N i j)
  have hcoeff := (Finset.mem_filter.mp hj).2
  have hji : j≠i := by intro h; subst j; rw [radiusCoeff_self N hN] at hcoeff; exact lt_irrefl _ hcoeff
  change tangentRadius N b i hne y=slack N b j y/radiusCoeff N i j at he
  rw [he]
  exact div_pos (sub_pos.mpr (hy.2 j hji)) hcoeff

/-- The minimum-radius formula is exactly the maximum admissible
contained tangent ball, for every nonnegative radius. -/
theorem tangentRadius_ball_iff (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty) {y : Point d} (hy : y∈halfspaceBody N b)
    {r : ℝ} (hr : 0≤r) : closedBall (y-r • N i) r⊆halfspaceBody N b↔r≤tangentRadius N b i hne y := by
  rw [halfspaceBody,tangent_ball_iff N b hN i y hr]
  constructor
  · intro h
    unfold tangentRadius
    apply Finset.le_inf'
    intro j hj
    exact (le_div_iff₀ (Finset.mem_filter.mp hj).2).mpr (h j)
  · intro h j
    by_cases hp : 0<radiusCoeff N i j
    · have hm : j∈positiveCoeffs N i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
      have hh := Finset.inf'_le (fun j=>slack N b j y/radiusCoeff N i j) hm
      exact (le_div_iff₀ hp).mp (h.trans hh)
    · have he : radiusCoeff N i j=0 := le_antisymm (le_of_not_gt hp) (radiusCoeff_nonneg N hN i j)
      change r*radiusCoeff N i j≤slack N b j y
      rw [he,mul_zero]
      exact sub_nonneg.mpr (hy j)

/-- Actual normal parameterization on each open facet: the strict
nearest-facet region is exactly 0≤u<R(y). This derives the radius
condition and excludes the terminal tie boundary. -/
theorem normal_parameter_nearest (N : Fin (m+1)→Point d) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty) {y : Point d} (hy : y∈openFacet N b i)
    {u : ℝ} (hu : 0≤u) : y-u • N i∈nearestRegion N b i↔u<tangentRadius N b i hne y := by
  have hsi : slack N b i (y-u • N i)=u := by
    unfold slack
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hN i,one_pow,mul_one,hy.1]
    ring
  have hsj (j : Fin (m+1)) : slack N b j (y-u • N i)=slack N b j y+u*⟪N j,N i⟫_ℝ := by
    unfold slack;rw [inner_sub_right,real_inner_smul_right];ring
  constructor
  · intro hx
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hne (fun j=>slack N b j y/radiusCoeff N i j)
    have hcoeff := (Finset.mem_filter.mp hj).2
    have hji : j≠i := by intro h;subst j;rw [radiusCoeff_self N hN] at hcoeff;exact lt_irrefl _ hcoeff
    have h := hx.2 j hji
    rw [hsi,hsj] at h
    change tangentRadius N b i hne y=slack N b j y/radiusCoeff N i j at he
    rw [he]
    apply (lt_div_iff₀ hcoeff).mpr
    unfold radiusCoeff
    linarith
  · intro h
    have hball := (tangentRadius_ball_iff N b hN i hne (openFacet_subset_body N b i hy) hu).mpr h.le
    refine ⟨hball (mem_closedBall_self hu),?_⟩
    intro j hj
    rw [hsi,hsj]
    by_cases hp : 0<radiusCoeff N i j
    · have hm : j∈positiveCoeffs N i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
      have hh := Finset.inf'_le (fun j=>slack N b j y/radiusCoeff N i j) hm
      have hlt := (lt_div_iff₀ hp).mp (h.trans_le hh)
      unfold radiusCoeff at hlt
      linarith
    · have he : radiusCoeff N i j=0 := le_antisymm (le_of_not_gt hp) (radiusCoeff_nonneg N hN i j)
      unfold radiusCoeff at he
      have hs : 0<slack N b j y := sub_pos.mpr (hy.2 j hj)
      rw [show ⟪N j,N i⟫_ℝ=1 by linarith,mul_one]
      linarith

end AcuteSets
