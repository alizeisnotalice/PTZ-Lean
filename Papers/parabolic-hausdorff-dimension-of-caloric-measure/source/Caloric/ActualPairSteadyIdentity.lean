import Caloric.ActualPairTerminalFlow
import Caloric.ActualRenewalInfiniteInput
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Identification of the manuscript steady release weights with the
actual sum of all physical release subkernel iterates. No finite-start
stationary surrogate. The incoming unit density is whole-line in the
fixed phase and all operations are nonnegative monotone limits. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

def pairUnitWeights (i:Bool) (_:ℤ) (_:ℝ) : ℝ≥0∞ := if i=false then 1 else 0

def pairDirectOpen (w:RenewalPhase) : Measure RenewalReleaseState :=
  pairReleaseWeightMeasure w pairUnitWeights

def pairDirectClosed (w:RenewalPhase) : Measure RenewalReleaseState :=
  pairClosedWeightMeasure w pairUnitWeights

lemma pairReleaseWeightMeasure_add (w:RenewalPhase) (A B:Bool→ℤ→ℝ→ℝ≥0∞)
    (hA:∀i j,Measurable (A i j)) (hB:∀i j,Measurable (B i j)) :
    pairReleaseWeightMeasure w (fun i j r=>A i j r+B i j r)=
      pairReleaseWeightMeasure w A+pairReleaseWeightMeasure w B := by
  apply Measure.ext_of_lintegral
  intro g hg
  change (∫⁻s,g s∂pairReleaseWeightMeasure w (fun i j=>A i j+B i j))=∫⁻s,g s∂(pairReleaseWeightMeasure w A+pairReleaseWeightMeasure w B)
  rw [pairReleaseWeightMeasure_integral w _ (fun i j=>(hA i j).add (hB i j)) hg,
    lintegral_add_measure,pairReleaseWeightMeasure_integral w A hA hg,
    pairReleaseWeightMeasure_integral w B hB hg,←ENNReal.tsum_add]
  apply tsum_congr
  intro i
  simp_rw [Pi.add_apply,add_mul]
  exact lintegral_add_left ((hA i.2 i.1).mul (hg.comp (pairOpenState_measurable w i.1 i.2)))
    (fun h=>B i.2 i.1 h*g (pairOpenState w i.1 i.2 h))

lemma pairClosedWeightMeasure_add (w:RenewalPhase) (A B:Bool→ℤ→ℝ→ℝ≥0∞)
    (hA:∀i j,Measurable (A i j)) (hB:∀i j,Measurable (B i j)) :
    pairClosedWeightMeasure w (fun i j r=>A i j r+B i j r)=
      pairClosedWeightMeasure w A+pairClosedWeightMeasure w B := by
  apply Measure.ext_of_lintegral
  intro g hg
  change (∫⁻s,g s∂pairClosedWeightMeasure w (fun i j=>A i j+B i j))=∫⁻s,g s∂(pairClosedWeightMeasure w A+pairClosedWeightMeasure w B)
  rw [pairClosedWeightMeasure_integral w _ (fun i j=>(hA i j).add (hB i j)) hg,
    lintegral_add_measure,pairClosedWeightMeasure_integral w A hA hg,
    pairClosedWeightMeasure_integral w B hB hg,←ENNReal.tsum_add]
  apply tsum_congr
  intro i
  simp_rw [Pi.add_apply,add_mul]
  exact lintegral_add_left ((hA i.2 i.1).mul (hg.comp (pairAgeState_measurable w i.1 i.2)))
    (fun r=>B i.2 i.1 r*g (pairAgeState w i.1 i.2 r))

lemma actual_bind_finset_sum {S:Type*} [MeasurableSpace S] (K:S→Measure S) (hK:Measurable K)
    (M:ℕ→Measure S) (n:ℕ) :
    (∑ j∈Finset.range n,M j).bind K=∑ j∈Finset.range n,(M j).bind K := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable,
    lintegral_finsetSum_measure,lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro j hj
  exact (Measure.lintegral_bind hK.aemeasurable hg.aemeasurable).symm

lemma actual_pair_label_stage_law (w:RenewalPhase) (n:ℕ) :
    pairReleaseWeightMeasure w (pairLabelStage w.1 n)=
      ∑j∈Finset.range (n+1),iterateSubkernel (pairRetryKernel w) (pairDirectOpen w) j := by
  induction n with
  | zero => simp [pairLabelStage,pairDirectOpen,iterateSubkernel_zero]; rfl
  | succ n ih =>
    have hMeas (i:Bool) (j:ℤ):Measurable (pairLabelStage w.1 n i j) :=
      (pairLabelStage_measurable n i j).comp (measurable_const.prodMk measurable_id)
    change pairReleaseWeightMeasure w (fun i j t=>pairUnitWeights i j t+
      pairLabelReturn (pairLabelStage w.1 n) w.1 i j t)=_
    rw [pairReleaseWeightMeasure_add w pairUnitWeights _
      (fun _ _=>measurable_const) (pairLabelReturn_fixed_measurable _ w hMeas),
      ←actual_pair_release_flow w _ hMeas,ih,
      actual_bind_finset_sum (pairRetryKernel w) (Kernel.measurable _) _
        (n+1)]
    change pairDirectOpen w+∑j∈Finset.range (n+1),iterateSubkernel (pairRetryKernel w) (pairDirectOpen w) (j+1)=_
    symm
    rw [Finset.sum_range_succ',iterateSubkernel_zero,add_comm]

lemma actual_tsum_iSup_nat_mono {ι:Type*} (F:ℕ→ι→ℝ≥0∞) (hM:Monotone F) :
    (∑'i,(⨆n:ℕ,F n i))=⨆n:ℕ,∑'i,F n i := by
  letI : MeasurableSpace ι := ⊤
  haveI : DiscreteMeasurableSpace ι := inferInstance
  simp_rw [←lintegral_count]
  exact lintegral_iSup (fun n=>Measurable.of_discrete) hM

/-- The physical cumulative release measure over all possible
release counts is exactly the literal steady labelled density. -/
theorem actual_pair_steady_release_law (w:RenewalPhase) :
    pairReleaseWeightMeasure w (pairLabelSteady w.1)=
      Measure.sum (fun j:ℕ=>iterateSubkernel (pairRetryKernel w) (pairDirectOpen w) j) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hMeas (n:ℕ) (i:Bool) (j:ℤ):Measurable (pairLabelStage w.1 n i j) :=
    (pairLabelStage_measurable n i j).comp (measurable_const.prodMk measurable_id)
  have hS (i:Bool) (j:ℤ):Measurable (pairLabelSteady w.1 i j) :=
    (pairLabelSteady_measurable i j).comp (measurable_const.prodMk measurable_id)
  let F (n:ℕ) (i:WindowIndex) (h:ℝ) :=
    pairLabelStage w.1 n i.2 i.1 h*g (pairOpenState w i.1 i.2 h)
  have hF (n:ℕ) (i:WindowIndex):Measurable (F n i) :=
    (hMeas n i.2 i.1).mul (hg.comp (pairOpenState_measurable _ _ _))
  have hMono (i:WindowIndex):Monotone (fun n=>F n i) := by
    apply monotone_nat_of_le_succ
    intro n h
    exact mul_le_mul' (pairLabelStage_mono_step w.1 n i.2 i.1 h) le_rfl
  have hEq (i:WindowIndex) :
      (∫⁻h,pairLabelSteady w.1 i.2 i.1 h*g (pairOpenState w i.1 i.2 h)∂unitResidualVolume)=
        ⨆n:ℕ,∫⁻h,F n i h∂unitResidualVolume := by
    unfold pairLabelSteady
    simp_rw [ENNReal.iSup_mul]
    exact lintegral_iSup (fun n=>hF n i) (hMono i)
  rw [pairReleaseWeightMeasure_integral w _ hS hg]
  simp_rw [hEq]
  rw [actual_tsum_iSup_nat_mono (fun n i=>∫⁻h,F n i h∂unitResidualVolume)
    (fun m n hmn i=>lintegral_mono (hMono i hmn))]
  have hCum (n:ℕ) :
      (∑'i:WindowIndex,∫⁻h,F n i h∂unitResidualVolume)=
        ∑j∈Finset.range (n+1),∫⁻s,g s∂iterateSubkernel (pairRetryKernel w) (pairDirectOpen w) j := by
    rw [←pairReleaseWeightMeasure_integral w _ (hMeas n) hg,actual_pair_label_stage_law w n,
      lintegral_finsetSum_measure]
  simp_rw [hCum]
  rw [lintegral_sum_measure]
  apply le_antisymm
  · apply iSup_le
    intro n
    exact ENNReal.sum_le_tsum _
  · rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ n))).trans (le_iSup (fun n:ℕ=>∑j∈Finset.range (n+1),∫⁻s,g s∂iterateSubkernel (pairRetryKernel w) (pairDirectOpen w) j) n)

end Caloric.Actual
