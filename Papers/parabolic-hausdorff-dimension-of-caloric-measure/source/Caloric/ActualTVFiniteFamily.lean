import Caloric.ActualKernelTVBind

/-! True finite sums of signed output measures. The two bad positive
residuals are charged only their masses; each remaining piece keeps its
entire output measure and may be compared by actual aligned-gap laws.
This is a reusable positive-decomposition receiver, not source Lemma8
without the physical decomposition below. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Finset Function

variable {Y:Type*}[MeasurableSpace Y]

lemma actual_signed_tv_add_le (μ ν A B:Measure Y)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    [IsFiniteMeasure A][IsFiniteMeasure B]:
    signedMeasureTV (μ+A) (ν+B)≤signedMeasureTV μ ν+signedMeasureTV A B := by
  unfold signedMeasureTV
  simp only [Measure.toSignedMeasure_add,SignedMeasure.totalVariation_eq_variation]
  rw [show μ.toSignedMeasure+A.toSignedMeasure-(ν.toSignedMeasure+B.toSignedMeasure)=
    (μ.toSignedMeasure-ν.toSignedMeasure)+(A.toSignedMeasure-B.toSignedMeasure) by abel]
  simpa only [Measure.add_apply] using
    (VectorMeasure.variation_add_le (μ:=μ.toSignedMeasure-ν.toSignedMeasure)
      (ν:=A.toSignedMeasure-B.toSignedMeasure)) univ

lemma actual_finite_measure_sum {I:Type*}(S:Finset I)(μ:I→Measure Y)[∀i,IsFiniteMeasure (μ i)]:
    IsFiniteMeasure (∑i∈S,μ i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp;infer_instance
  | insert i S hi ih=>rw [Finset.sum_insert hi];letI:=ih;infer_instance

lemma actual_signed_tv_finset_sum {I:Type*}(S:Finset I)(μ ν:I→Measure Y)
    [∀i,IsFiniteMeasure (μ i)][∀i,IsFiniteMeasure (ν i)]:
    @signedMeasureTV Y _ (∑i∈S,μ i) (∑i∈S,ν i) (actual_finite_measure_sum S μ) (actual_finite_measure_sum S ν)≤
      ∑i∈S,signedMeasureTV (μ i) (ν i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>
    have he: (∑i∈(∅:Finset I),μ i)=(0:Measure Y):=Finset.sum_empty
    have hf: (∑i∈(∅:Finset I),ν i)=(0:Measure Y):=Finset.sum_empty
    rw [signedMeasureTV_congr he hf,Finset.sum_empty]
    simp [signedMeasureTV,SignedMeasure.totalVariation_eq_variation]
  | insert i S hi ih=>
    letI:=actual_finite_measure_sum S μ
    letI:=actual_finite_measure_sum S ν
    rw [signedMeasureTV_congr (Finset.sum_insert hi) (Finset.sum_insert hi),Finset.sum_insert hi]
    exact (actual_signed_tv_add_le (μ i) (ν i) (∑j∈S,μ j) (∑j∈S,ν j)).trans (add_le_add le_rfl ih)

/-- Finite segmented positive decomposition (arbitrary marks Y).
Two true decompositions and piecewise variation estimates imply the
sum bound, without discarding time distributions. -/
theorem actual_segmented_output_tv {I:Type*}(S:Finset I)(A B:Measure Y)
    [IsFiniteMeasure A][IsFiniteMeasure B](μ ν:I→Measure Y)
    [∀i,IsFiniteMeasure (μ i)][∀i,IsFiniteMeasure (ν i)]
    (P Q:Measure Y)[IsFiniteMeasure P][IsFiniteMeasure Q]
    (hP:P=A+∑i∈S,μ i)(hQ:Q=B+∑i∈S,ν i)
    (c:I→ℝ≥0∞)(hCost:∀i∈S,signedMeasureTV (μ i) (ν i)≤c i):
    signedMeasureTV P Q≤ A univ+B univ+∑i∈S,c i := by
  letI:=actual_finite_measure_sum S μ
  letI:=actual_finite_measure_sum S ν
  rw [signedMeasureTV_congr hP hQ]
  apply (actual_signed_tv_add_le A B (∑i∈S,μ i) (∑i∈S,ν i)).trans
  exact add_le_add actual_signed_tv_bound
    ((actual_signed_tv_finset_sum S μ ν).trans (Finset.sum_le_sum hCost))

end Caloric.Actual
