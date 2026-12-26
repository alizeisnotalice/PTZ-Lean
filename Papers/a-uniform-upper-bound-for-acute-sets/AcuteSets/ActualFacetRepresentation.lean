import AcuteSets.ActualPolytope
import AcuteSets.FacetSlack

noncomputable section
namespace AcuteSets
open Set Metric
open scoped InnerProductSpace Pointwise
variable {d : ℕ}

/-- Convert an actual finite halfspace representation into a list of
distinct unit-normal/threshold pairs, by removing vacuous constraints
and normalizing each nonzero vector. -/
theorem finite_halfspaces_unit [Nontrivial (Point d)] {C : Set (Point d)}
    (hC : IsCompact C) (A : Finset (Point d)) (hA : C={x | ∀ a∈A, ⟪a,x⟫_ℝ≤1}) :
    ∃ m : ℕ, ∃ N : Fin (m+1) → Point d, ∃ b : Fin (m+1) → ℝ,
      (∀ i, ‖N i‖=1) ∧ Function.Injective (fun i => (N i,b i)) ∧ C=halfspaceBody N b := by
  classical
  let P := (A.filter fun a=>a≠0).image fun a=> (‖a‖⁻¹ • a,‖a‖⁻¹)
  have hdesc : C={x | ∀ p∈P, ⟪p.1,x⟫_ℝ≤p.2} := by
    rw [hA]
    ext x; constructor
    · intro hx p hp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      rw [real_inner_smul_left]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx a (Finset.mem_filter.mp ha).1)
        (inv_nonneg.mpr (norm_nonneg a))
    · intro hx a ha
      by_cases hz : a=0
      · rw [hz,inner_zero_left]; norm_num
      have hp : (‖a‖⁻¹ • a,‖a‖⁻¹)∈P := Finset.mem_image.mpr
        ⟨a,Finset.mem_filter.mpr ⟨ha,hz⟩,rfl⟩
      have hh := hx _ hp
      rw [real_inner_smul_left] at hh
      have hpos : 0<‖a‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
      exact (le_of_mul_le_mul_left (by simpa only [mul_one] using hh) hpos)
  have hpunit (p : Point d × ℝ) (hp : p∈P) : ‖p.1‖=1 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    have hpos : 0<‖a‖ := norm_pos_iff.mpr (Finset.mem_filter.mp ha).2
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']
  have hne : P.Nonempty := by
    by_contra! h
    have he : P=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have huniv : C=univ := by rw [hdesc,he]; simp
    exact hC.ne_univ huniv
  let m := P.card-1
  have hcardpos : 0<P.card := Finset.card_pos.mpr hne
  have hm : P.card=m+1 := by dsimp [m]; omega
  have hcard : Fintype.card ↥P=m+1 := by simpa using hm
  let e : Fin (m+1) ≃ ↥P := (Fintype.equivFinOfCardEq hcard).symm
  let N : Fin (m+1) → Point d := fun i => (e i : Point d × ℝ).1
  let b : Fin (m+1) → ℝ := fun i => (e i : Point d × ℝ).2
  refine ⟨m,N,b,fun i => hpunit _ (e i).property,?_,?_⟩
  · intro i j h
    exact e.injective (Subtype.ext h)
  · rw [hdesc]
    ext x; constructor
    · intro hx i; exact hx (e i) (e i).property
    · intro hx p hp
      obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
      have h := hx i
      change ⟪(e i : Point d × ℝ).1,x⟫_ℝ≤(e i : Point d × ℝ).2 at h
      rw [hi] at h
      exact h

/-- Actual second-coordinate body with no free finite facet list. -/
theorem secondBody_unit_halfspaces [Nontrivial (Point d)] {S : Finset (Point d)}
    (W : Point d ≃L[ℝ] Point d) {lam : ℝ} (hlam : 0<lam)
    (h : (interior (hull S)).Nonempty) :
    ∃ m : ℕ, ∃ N : Fin (m+1) → Point d, ∃ b : Fin (m+1) → ℝ,
      (∀ i, ‖N i‖=1) ∧ Function.Injective (fun i => (N i,b i)) ∧
      secondBody W lam S=halfspaceBody N b := by
  obtain ⟨A,hA⟩ := secondBody_finite_halfspaces W hlam h
  exact finite_halfspaces_unit (secondBody_compact W lam) A hA

end AcuteSets
