import Caloric.ActualMaximalCouplingKernel
import Caloric.ActualAlignedGapCoupling

/-! Actual signed total variation through arbitrary measurable finite
kernels: integrate their Hahn–Jordan positive residuals, not an
assumed Bochner structure on signed-measure-valued functions. This
supports integrating the literal static time sublaws across variable
aligned gaps, and repeated physical release couplings. -/
noncomputable section
open scoped ENNReal NNReal
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

lemma actual_signed_tv_residual {μ ν:Measure Y}[IsFiniteMeasure μ][IsFiniteMeasure ν]:
    signedMeasureTV μ ν=(μ-ν) univ+(ν-μ) univ := by
  unfold signedMeasureTV SignedMeasure.totalVariation
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub]
  change ((μ-ν)+(ν-μ)) univ=_
  rw [Measure.add_apply]

lemma actual_signed_tv_bound {μ ν:Measure Y}[IsFiniteMeasure μ][IsFiniteMeasure ν]:
    signedMeasureTV μ ν≤μ univ+ν univ := by
  rw [actual_signed_tv_residual]
  exact add_le_add (Measure.sub_le _) (Measure.sub_le _)

lemma actual_signed_tv_triangle (μ ν σ:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν][IsFiniteMeasure σ]:
    signedMeasureTV μ σ≤signedMeasureTV μ ν+signedMeasureTV ν σ := by
  unfold signedMeasureTV
  simp only [SignedMeasure.totalVariation_eq_variation]
  rw [show μ.toSignedMeasure-σ.toSignedMeasure=
    (μ.toSignedMeasure-ν.toSignedMeasure)+(ν.toSignedMeasure-σ.toSignedMeasure) by abel]
  simpa only [Measure.add_apply] using (VectorMeasure.variation_add_le
    (μ:=μ.toSignedMeasure-ν.toSignedMeasure) (ν:=ν.toSignedMeasure-σ.toSignedMeasure)) univ

/-- True cancellation of a common positive part in the actual total
variation; finite positive residual masses control its value. -/
lemma actual_common_part_tv_bound {μ ν C A B:Measure Y}
    [IsFiniteMeasure μ][IsFiniteMeasure ν][IsFiniteMeasure C][IsFiniteMeasure A][IsFiniteMeasure B]
    (hμ:μ=C+A)(hν:ν=C+B):signedMeasureTV μ ν≤A univ+B univ := by
  have hEq:μ.toSignedMeasure-ν.toSignedMeasure=A.toSignedMeasure-B.toSignedMeasure:=by
    rw [Measure.toSignedMeasure_congr hμ,Measure.toSignedMeasure_congr hν,Measure.toSignedMeasure_add,Measure.toSignedMeasure_add];abel
  unfold signedMeasureTV
  rw [hEq]
  exact actual_signed_tv_bound

instance actual_kernel_bind_finite (μ:Measure X)[IsFiniteMeasure μ](κ:Kernel X Y)[IsFiniteKernel κ]:
    IsFiniteMeasure (μ.bind κ):=by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  exact ((lintegral_mono (fun x=>κ.measure_le_bound x univ)).trans_eq (lintegral_const _)).trans_lt
    (ENNReal.mul_lt_top κ.bound_lt_top (measure_lt_top μ univ))

lemma actual_kernel_bind_sum (μ:Measure X)(κ η:Kernel X Y):
    μ.bind (κ+η)=μ.bind κ+μ.bind η := by
  ext S hS
  rw [Measure.bind_apply hS (Kernel.aemeasurable _),Measure.add_apply,
    Measure.bind_apply hS (Kernel.aemeasurable _),Measure.bind_apply hS (Kernel.aemeasurable _)]
  change (∫⁻ x,(κ x) S+(η x) S∂μ)=(∫⁻ x,(κ x) S∂μ)+(∫⁻ x,(η x) S∂μ)
  exact lintegral_add_left (Kernel.measurable_coe κ hS) _

/-- Literal total variation contraction after integrating two finite
kernels against the same finite positive input measure. This retains
ALL measurable output tests, not only the time marginal's mass. -/
theorem actual_kernel_bind_tv_le [MeasurableEq Y][MeasurableSpace.CountablyGenerated Y]
    (μ:Measure X)[IsFiniteMeasure μ](κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]:
    signedMeasureTV (μ.bind κ) (μ.bind η)≤∫⁻x,signedMeasureTV (κ x) (η x)∂μ := by
  let C:=actualCommonKernel κ η
  let A:=actualResidualKernel κ η
  let B:=actualResidualKernel η κ
  letI:IsFiniteMeasure (μ.bind κ):=actual_kernel_bind_finite μ κ
  letI:IsFiniteMeasure (μ.bind η):=actual_kernel_bind_finite μ η
  letI:IsFiniteKernel C:=by unfold C actualCommonKernel;infer_instance
  letI:IsFiniteMeasure (μ.bind C):=actual_kernel_bind_finite μ C
  letI:IsFiniteMeasure (μ.bind A):=actual_kernel_bind_finite μ A
  letI:IsFiniteMeasure (μ.bind B):=actual_kernel_bind_finite μ B
  have hκ:κ=C+A:=by
    ext x S hS
    have h:= (genuine_common_part_decomposition (κ x) (η x)).1
    rw [Kernel.add_apply,show C x=commonCouplingPart (κ x) (η x) from actualCommonKernel_apply κ η x,
      show A x=κ x-η x from actualResidualKernel_apply κ η x,h]
  have hη:η=C+B:=by
    ext x S hS
    have h:=(genuine_common_part_decomposition (κ x) (η x)).2
    rw [Kernel.add_apply,show C x=commonCouplingPart (κ x) (η x) from actualCommonKernel_apply κ η x,
      show B x=η x-κ x from actualResidualKernel_apply η κ x,h]
  have h1:μ.bind κ=μ.bind C+μ.bind A:=by rw [hκ,actual_kernel_bind_sum]
  have h2:μ.bind η=μ.bind C+μ.bind B:=by rw [hη,actual_kernel_bind_sum]
  apply (actual_common_part_tv_bound h1 h2).trans_eq
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _),
    Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _),←lintegral_add_left (Kernel.measurable_coe _ MeasurableSet.univ)]
  apply lintegral_congr
  intro x
  rw [actual_signed_tv_residual,show A x=κ x-η x from actualResidualKernel_apply κ η x,
    show B x=η x-κ x from actualResidualKernel_apply η κ x]


/-- Nonnegative scalar weights on true signed TV, including zero. -/
theorem actual_signed_tv_smul (a:ℝ≥0)(μ ν:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν]:
    signedMeasureTV (a•μ) (a•ν)=(a:ℝ≥0∞)*signedMeasureTV μ ν := by
  unfold signedMeasureTV
  rw [Measure.toSignedMeasure_smul,Measure.toSignedMeasure_smul,
    SignedMeasure.totalVariation_eq_variation,SignedMeasure.totalVariation_eq_variation]
  change (((a:ℝ)•μ.toSignedMeasure-(a:ℝ)•ν.toSignedMeasure).variation) univ=_
  rw [show (a:ℝ)•μ.toSignedMeasure-(a:ℝ)•ν.toSignedMeasure=
    (a:ℝ)•(μ.toSignedMeasure-ν.toSignedMeasure) from (smul_sub (a:ℝ) μ.toSignedMeasure ν.toSignedMeasure).symm]
  change (((a:ℝ)•(μ.toSignedMeasure-ν.toSignedMeasure)).variation) univ=
    (a:ℝ≥0∞)*(μ.toSignedMeasure-ν.toSignedMeasure).variation univ
  rw [VectorMeasure.variation_smul,Real.nnnorm_of_nonneg a.coe_nonneg]
  rfl

/-- The exact absolute scalar difference cost on any genuine finite
positive measure. -/
theorem actual_same_measure_weight_tv (a b:ℝ≥0)(μ:Measure Y)[IsFiniteMeasure μ]:
    signedMeasureTV (a•μ) (b•μ)=ENNReal.ofReal |(a:ℝ)-(b:ℝ)| * μ univ := by
  unfold signedMeasureTV
  rw [Measure.toSignedMeasure_smul,Measure.toSignedMeasure_smul,SignedMeasure.totalVariation_eq_variation]
  change (((a:ℝ)•μ.toSignedMeasure-(b:ℝ)•μ.toSignedMeasure).variation) univ=_
  rw [show (a:ℝ)•μ.toSignedMeasure-(b:ℝ)•μ.toSignedMeasure=
    ((a:ℝ)-(b:ℝ))•μ.toSignedMeasure from (sub_smul (a:ℝ) (b:ℝ) μ.toSignedMeasure).symm,
    VectorMeasure.variation_smul,Measure.variation_toSignedMeasure]
  rw [Measure.coe_nnreal_smul_apply]
  congr 1
  rw [←Real.norm_eq_abs,ofReal_norm]
  rfl

/-- General per-placement aligned static output bound; retain the whole
signed time law even when weights and actual exit law both change. -/
theorem actual_weighted_static_tv_le (a b:ℝ≥0)(μ ν:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν]:
    signedMeasureTV (a•μ) (b•ν)≤(a:ℝ≥0∞)*signedMeasureTV μ ν+
      ENNReal.ofReal |(a:ℝ)-(b:ℝ)| * ν univ := by
  apply (actual_signed_tv_triangle (a•μ) (a•ν) (b•ν)).trans_eq
  rw [actual_signed_tv_smul,actual_same_measure_weight_tv]

end Caloric.Actual
