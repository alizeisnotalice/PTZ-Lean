import R144.ActualComplexEnergy
import R144.ActualMeasureEquilibrium
import R144.ActualRDyadic
import R144.ActualROperatorNorm
namespace R144.Actual
open MeasureTheory Set Complex
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal
noncomputable section
set_option maxHeartbeats 1500000
section Generic
variable {α : Type*} [MeasurableSpace α]

/-- The conjugate measure is itself a genuine vector measure, with the
canonical conjugate density representing it on every measurable set. -/
def actualConjugateMeasure (ν : ComplexMeasure α) : ComplexMeasure α :=
  (complexDom ν).withDensityᵥ (fun x => conj (complexDensity ν x))

theorem actual_conjugate_measure_apply (ν : ComplexMeasure α) {s : Set α}
    (hs : MeasurableSet s) : actualConjugateMeasure ν s = conj (ν s) := by
  have hi : Integrable (fun x => conj (complexDensity ν x)) (complexDom ν) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (complexDensity_integrable ν)
  rw [actualConjugateMeasure,withDensityᵥ_apply hi hs,integral_conj,
    actual_complex_measure_set_integral ν hs]

end Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real-part kernel quadratic forms are exactly real squared norms. -/
theorem actual_R_gram_identity {ι:Type*} [Fintype ι] (x:ι→Ball H) (c:ι→ℂ):
    (∑ i,∑ j,conj (c i)*c j*RK (x i) (x j)) =
      ((‖∑ i,c i•rKernelVector (x i)‖^2:ℝ):ℂ) := by
  calc
    _ = ⟪∑ i,c i•rKernelVector (x i),∑ i,c i•rKernelVector (x i)⟫_ℂ := by
      simp_rw [sum_inner,inner_sum,inner_smul_left,inner_smul_right,rKernelVector_inner]
      simp only [mul_assoc]
    _ = _ := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K _

theorem actual_geometry_lemma (a b c : Ball H) :
    D a.val c.val ≤ 2*(D a.val b.val+D b.val c.val) ∧
      Δ a.val c.val ≤ 3*(Δ a.val b.val+Δ b.val c.val) :=
  ⟨D_quasi_triangle a.property b.property c.property,
    Δ_quasi_triangle a.property b.property c.property⟩

variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]

/-- Every finite ambient complex measure supported on a compact subset
is represented by an actual complex measure on that compact subtype.
The equality is an equality of countably additive vector measures. -/
theorem actual_ambient_complex_measure_representation {E : Set (Ball H)}
    (hE : IsCompact E) (ν : ComplexMeasure (Ball H))
    (hSupp : complexDom ν Eᶜ = 0) :
    ∃ νE : ComplexMeasure E, νE.map ((↑) : E → Ball H) = ν := by
  let μ := (complexDom ν).comap ((↑) : E → Ball H)
  let f : E → Ball H := (↑)
  have hf : MeasurableEmbedding f :=
    MeasurableEmbedding.subtype_coe hE.isClosed.measurableSet
  have hm : μ.map f = complexDom ν := charge_subtype_map hE _ hSupp
  have hInt : Integrable (complexDensity ν ∘ f) μ :=
    hf.integrable_map_iff.mp (hm ▸ complexDensity_integrable ν)
  refine ⟨μ.withDensityᵥ (complexDensity ν ∘ f),?_⟩
  ext s hs
  rw [VectorMeasure.map_apply _ hf.measurable hs,withDensityᵥ_apply hInt (hf.measurable hs)]
  change (∫ x in f ⁻¹' s,complexDensity ν (f x) ∂μ) = ν s
  rw [←hf.setIntegral_map (complexDensity ν) s,hm,actual_complex_measure_set_integral ν hs]

end
end R144.Actual
