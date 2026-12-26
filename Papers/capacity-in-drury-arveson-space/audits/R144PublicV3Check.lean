import R144

open R144 R144.Actual MeasureTheory Set Complex
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate

-- Re-express the complete literal kernel comparison without assuming
-- anything about an abstract embedding constant.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace.SeparableSpace H] (μ:Measure (Ball H)) :
    let C : ℝ≥0∞ := ⨆ f:RealKernelHilbert H,
      (∫⁻ x,ENNReal.ofReal (‖⟪rKernelVector x,f⟫_ℂ‖^2) ∂μ)/
        ENNReal.ofReal (‖f‖^2)
    let N : ℝ≥0∞ := ⨆ f:DruryHilbert H,
      (∫⁻ x,ENNReal.ofReal (‖⟪kernelVector x,f⟫_ℂ‖^2) ∂μ)/
        ENNReal.ofReal (‖f‖^2)
    C≤N ∧ N≤2*C :=
  (actual_lemma_2_1 μ).2.2

-- Real-part quadratic form exactly a real nonnegative complex number.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι:Type*} [Fintype ι] (x:ι→Ball H) (c:ι→ℂ) :
    (∑ i,∑ j,conj (c i)*c j*(R (x i).val (x j).val:ℂ)) =
      ((‖∑ i,c i•rKernelVector (x i)‖^2:ℝ):ℂ) :=
  actual_R_gram_identity x c

-- Actual compact complex measure charge (no density hypotheses).
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (E:Set (Ball H)) (hE:IsCompact E) (ν:ComplexMeasure E) :
    (‖∫ z:E,complexDensity ν z•rKernelVector z.val ∂complexDom ν‖^2:ℂ)=
    ∫ x:E,∫ y:E,conj (complexDensity ν x)*complexDensity ν y*
      (R x.val.val y.val.val:ℂ) ∂complexDom ν ∂complexDom ν :=
  actual_complex_R_energy hE ν

-- Arbitrary actual finite compact measures, not only atomic measures.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (F:Set (Ball H)) (hF:IsCompact F)
    (lam:Measure (Ball H)) [IsFiniteMeasure lam] (hsupp:lam Fᶜ=0)
    (hU:∀ x∈F,(∫ z,R x.val z.val ∂lam)≤1) (x:Ball H) :
    (∀ s:ℝ,0<s→lam.real {z|Δ x.val z.val<s}≤81*s) ∧
    (∫ z,R x.val z.val ∂lam)≤1440 :=
  ⟨fun _ hs=>actual_measure_box hF lam hsupp hU x hs,
    actual_measure_maximum hF lam hsupp hU x⟩

-- Literal finite family, every compact level set of an arbitrary element
-- of the actual complex RKHS, exact public constant.
example {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
    (J:Finset ℤ) (f:RealKernelHilbert H) (E:ℤ→Set (Ball H))
    (hc:∀ j∈J,IsCompact (E j)) (he:∀ j∈J,∀ x∈E j,(2:ℝ)^j≤‖⟪rKernelVector x,f⟫_ℂ‖):
    ∑ j∈J,(4:ℝ)^j*probabilityCapacity (E j)≤2881*‖f‖^2 :=
  actual_r_strong_capacity J f E hc he

#check R_quadratic_real_nonneg
#print axioms R_quadratic_real_nonneg

#check actual_R_gram_identity
#print axioms actual_R_gram_identity

#check RK_average
#print axioms RK_average

#check rKernelVector_inner
#print axioms rKernelVector_inner

#check rKernelEval_reproduces
#print axioms rKernelEval_reproduces

#check rKernelEval_injective
#print axioms rKernelEval_injective

#check rKernelVector_continuous
#print axioms rKernelVector_continuous

#check rKernel_norm_identity
#print axioms rKernel_norm_identity

#check rKernelEval_average
#print axioms rKernelEval_average

#check rKernelEval_adjoint
#print axioms rKernelEval_adjoint

#check actual_R_bound_from_D
#print axioms actual_R_bound_from_D

#check actual_D_bound_from_R
#print axioms actual_D_bound_from_R

#check actual_lemma_2_1
#print axioms actual_lemma_2_1

#check rEmbeddingMap_ae_eval
#print axioms rEmbeddingMap_ae_eval

#check rEmbeddingMap_norm_sq
#print axioms rEmbeddingMap_norm_sq

#check probabilityCapacity_le_two
#print axioms probabilityCapacity_le_two

#check actual_atomic_probability_energy_approx
#print axioms actual_atomic_probability_energy_approx

#check actual_complex_measure_density
#print axioms actual_complex_measure_density

#check actual_complex_measure_set_integral
#print axioms actual_complex_measure_set_integral

#check actual_conjugate_measure_apply
#print axioms actual_conjugate_measure_apply

#check actual_ambient_complex_measure_representation
#print axioms actual_ambient_complex_measure_representation

#check actual_complex_R_energy
#print axioms actual_complex_R_energy

#check actual_complex_K_energy
#print axioms actual_complex_K_energy

#check actual_double_inner_integral
#print axioms actual_double_inner_integral

#check compact_charge_approx
#print axioms compact_charge_approx

#check actual_geometry_lemma
#print axioms actual_geometry_lemma

#check actual_measure_box_subtype
#print axioms actual_measure_box_subtype

#check actual_measure_maximum_subtype
#print axioms actual_measure_maximum_subtype

#check actual_measure_box
#print axioms actual_measure_box

#check actual_measure_maximum
#print axioms actual_measure_maximum

#check minimizing_probability_projection
#print axioms minimizing_probability_projection

#check actual_equilibrium_measure
#print axioms actual_equilibrium_measure

#check chargeEnergy_identity
#print axioms chargeEnergy_identity

#check rChargeEnergy_identity
#print axioms rChargeEnergy_identity

#check rChargeEnergy_eq_D
#print axioms rChargeEnergy_eq_D

#check actual_r_dyadic_hull
#print axioms actual_r_dyadic_hull

#check actual_r_strong_capacity
#print axioms actual_r_strong_capacity

#check actual_R144_main
#print axioms actual_R144_main

#check actual_probability_minimum
#print axioms actual_probability_minimum

#check actualEmbeddingMap_norm_sq
#print axioms actualEmbeddingMap_norm_sq
