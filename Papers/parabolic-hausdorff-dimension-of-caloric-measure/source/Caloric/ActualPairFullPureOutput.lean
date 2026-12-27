import Caloric.ActualPairUnitInput

/-! Literal output density of a stationary pair experiment under an
incoming whole-line Lebesgue density on one representative. The
physical first hit and true infinite positive release series agree;
closed initial starts are retained, never counted as released legs. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def pairDirectOpenPiece (w:RenewalPhase) (i:WindowIndex) : Measure RenewalReleaseState :=
  Measure.map (pairOpenState w i.1 i.2) (unitResidualVolume.withDensity (pairUnitWeights i.2 i.1))

def pairDirectClosedPiece (w:RenewalPhase) (i:WindowIndex) : Measure RenewalReleaseState :=
  Measure.map (pairAgeState w i.1 i.2) ((closedResidualVolume w i).withDensity (pairUnitWeights i.2 i.1))

instance pairDirectOpenPiece_finite (w:RenewalPhase) (i:WindowIndex) :
    IsFiniteMeasure (pairDirectOpenPiece w i) := by
  refine ⟨?_⟩
  unfold pairDirectOpenPiece
  rw [Measure.map_apply (pairOpenState_measurable _ _ _) MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ]
  apply lt_of_le_of_lt (lintegral_mono (show ∀h:ℝ,pairUnitWeights i.2 i.1 h≤1 from fun h=>by cases i.2 <;> simp [pairUnitWeights]))
  simpa using (measure_lt_top unitResidualVolume univ)

instance pairDirectClosedPiece_finite (w:RenewalPhase) (i:WindowIndex) :
    IsFiniteMeasure (pairDirectClosedPiece w i) := by
  refine ⟨?_⟩
  unfold pairDirectClosedPiece
  rw [Measure.map_apply (pairAgeState_measurable _ _ _) MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ]
  apply lt_of_le_of_lt (lintegral_mono (show ∀h:ℝ,pairUnitWeights i.2 i.1 h≤1 from fun h=>by cases i.2 <;> simp [pairUnitWeights]))
  simpa using (measure_lt_top (closedResidualVolume w i) univ)

lemma pairOpenPiece_live_ae (w:RenewalPhase) (i:WindowIndex) :
    ∀ᵐs∂pairDirectOpenPiece w i,s∈renewalReleaseLive physicalPair w := by
  unfold pairDirectOpenPiece
  change ∀ᵐ s∂Measure.map (pairOpenState w i.1 i.2) (unitResidualVolume.withDensity (pairUnitWeights i.2 i.1)),s.2∈physicalPair∧renewalActualOpenAt s.1 w
  rw [ae_map_iff (pairOpenState_measurable w i.1 i.2).aemeasurable
    (renewalReleaseLive_measurable physicalPair_closed w)]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with h hh
  exact pair_openState_live w i.1 i.2 hh

lemma pairAgeState_closed (w:RenewalPhase) (i:WindowIndex) {r:ℝ}
    (hr:r∈actualPairClosedAge w.1 i.1) : pairAgeState w i.1 i.2 r∈renewalClosedStarts w := by
  change ¬renewalActualOpenAt (renewalOnset w i.1+1+r) w
  have hcy : palmCycle w.1 (w.2+(renewalOnset w i.1+1+r))=i.1 := by
    apply (palmCycle_eq_iff _ _ _).2
    unfold renewalOnset
    rw [palmOnset_succ]
    unfold actualPairClosedAge at hr
    constructor <;> linarith [hr.1,hr.2]
  rw [renewalActualOpenAt_age]
  have hAge : (renewalHistory (renewalOnset w i.1+1+r) w).2=1+r := by
    change w.2+(renewalOnset w i.1+1+r)-palmOnset w.1 (palmCycle w.1 (w.2+(renewalOnset w i.1+1+r)))=_
    rw [hcy]
    unfold renewalOnset
    ring
  rw [hAge]
  exact fun h=>by linarith [hr.1,h.2]

lemma pairClosedPiece_carrier_ae (w:RenewalPhase) (i:WindowIndex) :
    ∀ᵐs∂pairDirectClosedPiece w i,s.2∈physicalPair∧s∈renewalClosedStarts w := by
  unfold pairDirectClosedPiece
  have hM : MeasurableSet {s:RenewalReleaseState|s.2∈physicalPair∧s∈renewalClosedStarts w} :=
    (measurable_snd physicalPair_closed.measurableSet).inter (renewalClosedStarts_measurable w)
  rw [ae_map_iff (pairAgeState_measurable _ _ _).aemeasurable hM]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
  exact ⟨pairPoint_mem i.2,pairAgeState_closed w i hr⟩

lemma pairDirectOpen_restrict_closed (w:RenewalPhase) :
    (pairDirectOpen w).restrict (renewalClosedStarts w)=0 := by
  unfold pairDirectOpen pairReleaseWeightMeasure
  rw [Measure.restrict_sum _ (renewalClosedStarts_measurable w)]
  have h0 (i:WindowIndex) : (pairDirectOpenPiece w i).restrict (renewalClosedStarts w)=0 := by
    apply Measure.restrict_eq_zero.mpr
    have hAE:∀ᵐs∂pairDirectOpenPiece w i,s∉renewalClosedStarts w :=
      (pairOpenPiece_live_ae w i).mono (fun _ hs=>fun hc=>hc hs.2)
    simpa using (ae_iff.mp hAE)
  change Measure.sum (fun i:WindowIndex=>(pairDirectOpenPiece w i).restrict _)=0
  simp [h0]

lemma pairDirectClosed_restrict_closed (w:RenewalPhase) :
    (pairDirectClosed w).restrict (renewalClosedStarts w)=pairDirectClosed w := by
  unfold pairDirectClosed pairClosedWeightMeasure
  rw [Measure.restrict_sum _ (renewalClosedStarts_measurable w)]
  have hE (i:WindowIndex) : (pairDirectClosedPiece w i).restrict (renewalClosedStarts w)=pairDirectClosedPiece w i :=
    Measure.restrict_eq_self_of_ae_mem (pairClosedPiece_carrier_ae w i |>.mono fun _ hs=>hs.2)
  change Measure.sum (fun i:WindowIndex=>(pairDirectClosedPiece w i).restrict _)=Measure.sum (pairDirectClosedPiece w)
  exact congrArg Measure.sum (funext hE)

lemma pairRetryKernel_at_closed (w:RenewalPhase) {s:RenewalReleaseState}
    (hs:s∈renewalClosedStarts w) : pairRetryKernel w s=0 := by
  ext E hE
  unfold pairRetryKernel
  rw [renewalCompactReleaseKernel_apply physicalPair_closed w s hE]
  have hEmpty:{p:SpatialPath 1|(s,p)∈renewalStateContinue physicalPair w∧renewalStateNext physicalPair w (s,p)∈E}=∅ := by
    ext p; constructor
    · intro hp; exact (hs hp.1.1.2).elim
    · simp
  rw [hEmpty,measure_empty]; simp

lemma pairTerminalKernel_at_closed (w:RenewalPhase) {s:RenewalReleaseState}
    (hs:s∈renewalClosedStarts w) : pairTerminalKernel w s=0 := by
  ext E hE
  unfold pairTerminalKernel
  rw [renewalCompactTerminalKernel_apply physicalPair_closed w s hE]
  have hEmpty:{p:SpatialPath 1|(s,p)∈renewalTerminalEvent physicalPair w∧renewalStateNext physicalPair w (s,p)∈E}=∅ := by
    ext p; constructor
    · intro hp; exact (hs hp.1.1.2).elim
    · simp
  rw [hEmpty,measure_empty]; simp

lemma pairDirectClosed_bind_zero (w:RenewalPhase) (K:Kernel RenewalReleaseState RenewalReleaseState)
    (hK:∀s∈renewalClosedStarts w,K s=0) : (pairDirectClosed w).bind K=0 := by
  ext E hE
  unfold pairDirectClosed pairClosedWeightMeasure
  change (Measure.sum (pairDirectClosedPiece w)).bind K E=0
  rw [Measure.bind_sum _ _ (Kernel.measurable _).aemeasurable,Measure.sum_apply _ hE]
  have h0 (i:WindowIndex) : ((pairDirectClosedPiece w i).bind K) E=0 := by
    rw [Measure.bind_apply hE (Kernel.measurable _).aemeasurable]
    have hEq: (fun s=>K s E)=ᵐ[pairDirectClosedPiece w i] (fun _=>0) :=
      (pairClosedPiece_carrier_ae w i).mono (fun s hs=>by change K s E=0; rw [hK s hs.2]; simp)
    rw [lintegral_congr_ae hEq,lintegral_zero]
  simp [h0]

lemma pairClosedPure_iterate_terminal_zero (w:RenewalPhase) (j:ℕ) :
    (iterateSubkernel (pairRetryKernel w) (pairDirectClosed w) j).bind (pairTerminalKernel w)=0 := by
  cases j with
  | zero => exact pairDirectClosed_bind_zero w _ (fun _ hs=>pairTerminalKernel_at_closed _ hs)
  | succ j =>
    have hn (k:ℕ):iterateSubkernel (pairRetryKernel w) (pairDirectClosed w) (k+1)=0 := by
      induction k with
      | zero => exact pairDirectClosed_bind_zero w _ (fun _ hs=>pairRetryKernel_at_closed _ hs)
      | succ k hk => rw [iterateSubkernel_succ,hk,Measure.bind_zero_left]
    rw [hn j,Measure.bind_zero_left]

lemma actual_bind_add_measurable {S:Type*}[MeasurableSpace S] (K:S→Measure S) (hK:Measurable K)
    (μ ν:Measure S) : (μ+ν).bind K=μ.bind K+ν.bind K := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_bind hK.aemeasurable hf.aemeasurable,
    lintegral_add_measure,lintegral_add_measure,
    Measure.lintegral_bind hK.aemeasurable hf.aemeasurable,
    Measure.lintegral_bind hK.aemeasurable hf.aemeasurable]

lemma actual_iterate_add {S:Type*}[MeasurableSpace S] (K:S→Measure S) (hK:Measurable K)
    (μ ν:Measure S) (j:ℕ) : iterateSubkernel K (μ+ν) j=iterateSubkernel K μ j+iterateSubkernel K ν j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterateSubkernel_succ,ih,actual_bind_add_measurable K hK]; rfl

lemma actual_measure_bool_sum {S J:Type*} [MeasurableSpace S] (μ ν:J→Measure S) :
    Measure.sum (fun i:Bool×J=>if i.1 then μ i.2 else ν i.2)=Measure.sum μ+Measure.sum ν := by
  ext E hE
  rw [add_apply,Measure.sum_apply _ hE,Measure.sum_apply _ hE,Measure.sum_apply _ hE]
  let F (i:Bool×J):ℝ≥0∞:=(if i.1 then μ i.2 else ν i.2) E
  have hT:(∑'i:Bool×J,F i)=∑'b:Bool,∑'i:J,F (b,i):=ENNReal.tsum_prod'
  have hB:(∑'b:Bool,∑'i:J,F (b,i))=∑b:Bool,∑'i:J,F (b,i):=tsum_fintype _
  change (∑'i:Bool×J,F i)=_
  rw [hT,hB,Fintype.sum_bool]
  rfl

set_option maxHeartbeats 600000 in
/-- True stationary pair output as whole-line closed-age density. -/
theorem actual_pair_full_pure_output (w:RenewalPhase) :
    renewalFullOutputMeasure physicalPair w pairPureLebesgueInput=
      pairClosedWeightMeasure w (fun i j r=>actualPairClosedOutput w.1 j i r) := by
  let M (i:Bool×WindowIndex) := if i.1 then pairDirectOpenPiece w i.2 else pairDirectClosedPiece w i.2
  haveI (i:Bool×WindowIndex):IsFiniteMeasure (M i) := by
    rcases i with ⟨b,i⟩
    cases b
    · change IsFiniteMeasure (pairDirectClosedPiece w i); infer_instance
    · change IsFiniteMeasure (pairDirectOpenPiece w i); infer_instance
  have hSupp (i:Bool×WindowIndex):∀ᵐs∂M i,s.2∈physicalPair := by
    rcases i with ⟨b,i⟩
    cases b
    · exact (pairClosedPiece_carrier_ae w i).mono (fun _ h=>h.1)
    · exact (pairOpenPiece_live_ae w i).mono (fun _ h=>h.1)
  have hμ:pairPureLebesgueInput=Measure.sum M := by
    rw [actual_pair_unit_input_partition w]
    change Measure.sum (pairDirectOpenPiece w)+Measure.sum (pairDirectClosedPiece w)=Measure.sum M
    exact (actual_measure_bool_sum (pairDirectOpenPiece w) (pairDirectClosedPiece w)).symm
  rw [hμ,renewalFullOutputMeasure_series_sum physicalPair_closed w M hSupp,←hμ,
    actual_pair_unit_input_partition w,Measure.restrict_add, pairDirectOpen_restrict_closed,
    pairDirectClosed_restrict_closed,zero_add]
  change pairDirectClosed w+Measure.sum (fun j:ℕ=>(iterateSubkernel (pairRetryKernel w)
    (pairDirectOpen w+pairDirectClosed w) j).bind (pairTerminalKernel w))=_
  simp_rw [actual_iterate_add _ (Kernel.measurable _),actual_bind_add_measurable _ (Kernel.measurable _),
    pairClosedPure_iterate_terminal_zero,add_zero]
  rw [←Measure.bind_sum _ _ (Kernel.measurable _).aemeasurable,←actual_pair_steady_release_law w]
  have hS (i:Bool) (j:ℤ):Measurable (pairLabelSteady w.1 i j) :=
    (pairLabelSteady_measurable i j).comp (measurable_const.prodMk measurable_id)
  rw [actual_pair_terminal_flow w _ hS]
  unfold pairDirectClosed
  rw [←pairClosedWeightMeasure_add w pairUnitWeights _ (fun _ _=>measurable_const)
    (pairClosedReturn_fixed_measurable _ _ hS)]
  apply Measure.ext_of_lintegral
  intro g hg
  let A (i:Bool) (j:ℤ) (r:ℝ):=pairUnitWeights i j r+pairClosedReturn (pairLabelSteady w.1) w.1 i j r
  have hA(i:Bool)(j:ℤ):Measurable (A i j):=measurable_const.add (pairClosedReturn_fixed_measurable _ _ hS i j)
  let B (i:Bool) (j:ℤ) (r:ℝ):=actualPairClosedOutput w.1 j i r
  have hB(i:Bool)(j:ℤ):Measurable (B i j):=(actualPairClosedOutput_measurable j i).comp (measurable_const.prodMk measurable_id)
  change (∫⁻a,g a∂pairClosedWeightMeasure w A)=∫⁻a,g a∂pairClosedWeightMeasure w B
  rw [pairClosedWeightMeasure_integral w A hA hg,pairClosedWeightMeasure_integral w B hB hg]
  apply tsum_congr
  intro i
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
  unfold B actualPairClosedOutput
  rw [if_pos hr]
  congr 1

end Caloric.Actual
