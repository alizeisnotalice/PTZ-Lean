import R144

open R144 R144.Actual Set MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate

-- Independent actual probability statement: double integral over all Borel
-- probabilities on a compact subset, not an abstract scalar energy model.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (E : Set (Ball H)) (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      (∀ τ : Measure E, IsProbabilityMeasure τ →
        (∫ x : E, ∫ y : E,(K x.val.val y.val.val).re ∂ν ∂ν) ≤
          (∫ x : E, ∫ y : E,(K x.val.val y.val.val).re ∂τ ∂τ)) ∧
      probabilityCapacity E=(∫ x : E, ∫ y : E,(K x.val.val y.val.val).re ∂ν ∂ν)⁻¹ := by
  obtain ⟨ν,hν,hmin,hcap⟩ := actual_probability_minimum hE hne
  exact ⟨ν,hν,fun τ hτ=>hmin.2 ⟨τ,hτ,rfl⟩,hcap⟩

-- Independently expanded paper's extended norm ratio and compact capacity.
-- The capacity uses the actual Borel probability double integral and
-- actual minima exist by the preceding theorem.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (μ : Measure (Ball H)) [IsFiniteMeasure μ] :
    let B := ⨆ E : {E : Set (Ball H) // IsCompact E ∧ E.Nonempty},
      μ E.val / ENNReal.ofReal ((sInf {t : ℝ | ∃ ν : Measure E.val,
        IsProbabilityMeasure ν ∧ t=∫ x : E.val,∫ y : E.val,(K x.val.val y.val.val).re ∂ν ∂ν})⁻¹)
    let N := ⨆ f : DruryHilbert H,
      (∫⁻ x,ENNReal.ofReal (‖⟪kernelVector x,f⟫_ℂ‖^2) ∂μ)/ENNReal.ofReal (‖f‖^2)
    B≤N ∧ N≤17286*B := by
  classical
  have hB : capacityConstant μ =
      ⨆ E : {E : Set (Ball H) // IsCompact E ∧ E.Nonempty},
        μ E.val / ENNReal.ofReal ((sInf {t : ℝ | ∃ ν : Measure E.val,
          IsProbabilityMeasure ν ∧ t=∫ x : E.val,∫ y : E.val,(K x.val.val y.val.val).re ∂ν ∂ν})⁻¹) := by
    unfold capacityConstant
    apply iSup_congr
    intro E
    simp only [probabilityCapacity,if_pos E.prop.2,energySet,probEnergy,R]
  have h := actual_R144_main μ
  rw [hB] at h
  exact h

#check K_quadratic_real_nonneg
#print axioms K_quadratic_real_nonneg
#check kernelVector_inner
#print axioms kernelVector_inner
#check druryEval_injective
#print axioms druryEval_injective
#check kernelVector_continuous
#print axioms kernelVector_continuous
#check actual_atomic_weak_max
#print axioms actual_atomic_weak_max
#check finite_equilibrium
#print axioms finite_equilibrium
#check actual_probability_energy
#print axioms actual_probability_energy
#check actual_capacity_eq_hull
#print axioms actual_capacity_eq_hull
#check actual_probability_minimum
#print axioms actual_probability_minimum
#check actual_dyadic_capacity
#print axioms actual_dyadic_capacity
#check actual_complex_embedding
#print axioms actual_complex_embedding
#check actual_capacity_necessary
#print axioms actual_capacity_necessary
#check actual_R144_main
#print axioms actual_R144_main
#check actualEmbeddingMap_ae_eval
#print axioms actualEmbeddingMap_ae_eval
#check actualEmbeddingMap_norm_sq
#print axioms actualEmbeddingMap_norm_sq
#check paper_orientation_norm
#print axioms paper_orientation_norm
