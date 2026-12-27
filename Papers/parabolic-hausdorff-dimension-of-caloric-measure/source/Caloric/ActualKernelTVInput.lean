import Caloric.ActualKernelTVBind

/-! Variation under simultaneous changes of finite input and actual
subprobability transition laws. The positive-kernel proof integrates
true Hahn–Jordan residuals; applicable to Gaussian measures on rays
of infinite Lebesgue volume because the actual input is finite. -/
noncomputable section
open scoped ENNReal NNReal
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

instance actualCommonKernel_finite [MeasurableEq Y][MeasurableSpace.CountablyGenerated Y]
    (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]:IsFiniteKernel (actualCommonKernel κ η):=by
  unfold actualCommonKernel
  infer_instance

lemma actual_input_bind_add (μ ν:Measure X)(κ:Kernel X Y):
    (μ+ν).bind κ=μ.bind κ+ν.bind κ := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),Measure.add_apply,
    Measure.bind_apply hS (Kernel.aemeasurable _),Measure.bind_apply hS (Kernel.aemeasurable _),lintegral_add_measure]

lemma actual_input_bind_mass_le (μ:Measure X)(κ:Kernel X Y)
    (hκ:∀x,κ x univ≤1):μ.bind κ univ≤μ univ := by
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  exact (lintegral_mono hκ).trans_eq (by rw [lintegral_const,one_mul])

/-- Genuine TV contracts under any actual subprobability kernel, not
only by a test of the output mass. -/
theorem actual_subprobability_bind_tv_contract (μ ν:Measure X)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (κ:Kernel X Y)[IsFiniteKernel κ](hκ:∀x,κ x univ≤1):
    signedMeasureTV (μ.bind κ) (ν.bind κ)≤signedMeasureTV μ ν := by
  let C:=commonCouplingPart μ ν
  let A:=μ-ν
  let B:=ν-μ
  obtain ⟨hμ,hν⟩:=genuine_common_part_decomposition μ ν
  have h1:μ.bind κ=C.bind κ+A.bind κ:=by rw [←hμ,actual_input_bind_add]
  have h2:ν.bind κ=C.bind κ+B.bind κ:=by rw [←hν,actual_input_bind_add]
  letI:IsFiniteMeasure (μ.bind κ):=actual_kernel_bind_finite μ κ
  letI:IsFiniteMeasure (ν.bind κ):=actual_kernel_bind_finite ν κ
  letI:IsFiniteMeasure (C.bind κ):=actual_kernel_bind_finite C κ
  letI:IsFiniteMeasure (A.bind κ):=actual_kernel_bind_finite A κ
  letI:IsFiniteMeasure (B.bind κ):=actual_kernel_bind_finite B κ
  apply (actual_common_part_tv_bound h1 h2).trans
  rw [actual_signed_tv_residual]
  exact add_le_add (actual_input_bind_mass_le A κ hκ) (actual_input_bind_mass_le B κ hκ)

/-- Split a real physical input/kernel change into the Gaussian input
perturbation and the actual transition-law discrepancy. -/
theorem actual_two_input_kernel_tv_le [MeasurableEq Y][MeasurableSpace.CountablyGenerated Y]
    (μ ν:Measure X)[IsFiniteMeasure μ][IsFiniteMeasure ν](κ η:Kernel X Y)
    [IsFiniteKernel κ][IsFiniteKernel η](hη:∀x,η x univ≤1):
    signedMeasureTV (μ.bind κ) (ν.bind η)≤
      (∫⁻x,signedMeasureTV (κ x) (η x)∂μ)+signedMeasureTV μ ν := by
  letI:IsFiniteMeasure (μ.bind κ):=actual_kernel_bind_finite μ κ
  letI:IsFiniteMeasure (μ.bind η):=actual_kernel_bind_finite μ η
  letI:IsFiniteMeasure (ν.bind η):=actual_kernel_bind_finite ν η
  exact (actual_signed_tv_triangle (μ.bind κ) (μ.bind η) (ν.bind η)).trans
    (add_le_add (actual_kernel_bind_tv_le μ κ η) (actual_subprobability_bind_tv_contract μ ν η hη))

/-- Actual withDensity input TV controlled by integral of the true
pointwise density difference; measure itself need not be finite, as
long as both physical weighted laws are finite. -/
theorem actual_withDensity_tv (ω:Measure X)(f g:X→ℝ≥0∞)(hf:Measurable f)(hg:Measurable g)
    [IsFiniteMeasure (ω.withDensity f)][IsFiniteMeasure (ω.withDensity g)]:
    signedMeasureTV (ω.withDensity f) (ω.withDensity g)=∫⁻x,(f x-g x)+(g x-f x)∂ω := by
  rw [actual_signed_tv_residual,←Measure.withDensity_sub hf hg,←Measure.withDensity_sub hg hf,
    withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←lintegral_add_left (hf.sub hg)]
  rfl

end Caloric.Actual
