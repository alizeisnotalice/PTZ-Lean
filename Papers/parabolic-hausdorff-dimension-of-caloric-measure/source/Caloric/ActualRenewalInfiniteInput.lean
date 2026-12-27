import Caloric.ActualRenewalAcceptedOutput
import Mathlib.MeasureTheory.Measure.Sum

/-! Actual full-output renewal series for sigma-finite input: take
the countable sum of true finite incoming state measures and commute
only genuine positive transport operations. This covers the literal
Lebesgue unit input on the whole time line, not only a probability
or a finite initial window. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

variable {S J:Type*} [MeasurableSpace S] [Countable J]

theorem actual_subkernel_iterate_sum (K:S→Measure S) (hK:Measurable K) (μ:J→Measure S)
    (n:ℕ) : iterateSubkernel K (Measure.sum μ) n=Measure.sum (fun i=>iterateSubkernel K (μ i) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterateSubkernel_succ,ih]
    exact Measure.bind_sum _ _ hK.aemeasurable

theorem renewalFullOutputMeasure_sum {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:J→Measure RenewalReleaseState) :
    renewalFullOutputMeasure C w (Measure.sum μ)=Measure.sum (fun i=>renewalFullOutputMeasure C w (μ i)) := by
  unfold renewalFullOutputMeasure
  rw [Measure.prod_sum_left,Measure.restrict_sum _ (renewalFullFiniteRun_measurable hC w),
    Measure.map_sum (renewalAcceptedRecord_measurable hC w).aemeasurable]

theorem actual_measure_sum_series_reorder (Q:Set S) (hQ:MeasurableSet Q)
    (K L:S→Measure S) (hK:Measurable K) (hL:Measurable L) (μ:J→Measure S) :
    Measure.sum (fun i=> (μ i).restrict Q+Measure.sum (fun j:ℕ=>(iterateSubkernel K (μ i) j).bind L))=
      (Measure.sum μ).restrict Q+Measure.sum (fun j:ℕ=>(iterateSubkernel K (Measure.sum μ) j).bind L) := by
  rw [←Measure.sum_add_sum,←Measure.restrict_sum _ hQ,
    Measure.sum_comm (fun i j=>(iterateSubkernel K (μ i) j).bind L)]
  apply congrArg ((Measure.sum μ).restrict Q + ·)
  apply congrArg Measure.sum
  funext j
  rw [actual_subkernel_iterate_sum K hK μ j,Measure.bind_sum _ _ hL.aemeasurable]

set_option maxHeartbeats 800000 in
theorem renewalFullOutputMeasure_series_sum {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(μ:J→Measure RenewalReleaseState)[∀i,IsFiniteMeasure (μ i)]
    (hSupp:∀i,∀ᵐs∂μ i,s.2∈C) :
    renewalFullOutputMeasure C w (Measure.sum μ)=
      (Measure.sum μ).restrict (renewalClosedStarts w)+
      Measure.sum (fun j:ℕ=>(iterateSubkernel (renewalCompactReleaseKernel C hC w) (Measure.sum μ) j).bind
        (renewalCompactTerminalKernel C hC w)) := by
  let K:=renewalCompactReleaseKernel C hC w
  let L:=renewalCompactTerminalKernel C hC w
  have hK:Measurable K := Kernel.measurable _
  have hL:Measurable L := Kernel.measurable _
  let Q:=renewalClosedStarts w
  have hQ:MeasurableSet Q:=renewalClosedStarts_measurable w
  have hEach (i:J) : renewalFullOutputMeasure C w (μ i)=
      (μ i).restrict Q+Measure.sum (fun j=>(iterateSubkernel K (μ i) j).bind L) :=
    renewalFullOutputMeasure_series hC w (μ i) (hSupp i)
  change renewalFullOutputMeasure C w (Measure.sum μ)=
      (Measure.sum μ).restrict Q+Measure.sum (fun j:ℕ=>(iterateSubkernel K (Measure.sum μ) j).bind L)
  calc
    _=Measure.sum (fun i=>renewalFullOutputMeasure C w (μ i)) := renewalFullOutputMeasure_sum hC w μ
    _=Measure.sum (fun i=> (μ i).restrict Q+Measure.sum (fun j:ℕ=>(iterateSubkernel K (μ i) j).bind L)) :=
      congrArg Measure.sum (funext hEach)
    _=_ := actual_measure_sum_series_reorder Q hQ K L hK hL μ

end Caloric.Actual
