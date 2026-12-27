import Caloric.ActualClosureMarkedLaw
import Caloric.ActualRenewalAcceptedOutput

/-! Genuine whole next static attempt of the original physical
renewal process. Finiteness is derived from the already proved
actual signed point return and deterministic Wiener frame, not a
hypothesis on a Markov transition model. Restricting its output by
the actual common time gate recovers both original subkernels. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

theorem actual_renewalStateStatic_finite {C:Set (Spatial 1)}(hC:IsClosed C)(hNon:C.Nonempty)
    (w:RenewalPhase)(s:RenewalReleaseState):
    ∀ᵐp∂wienerMeasure 1,renewalStateStaticReturn C w (s,p)≠⊤ := by
  obtain ⟨x,hx⟩:=hNon
  let P:=wienerMeasure 1
  let h:=renewalStateResidual w s
  let V (p:SpatialPath 1):StopState 1:=actualState s.2 p h
  let F (p:SpatialPath 1):StopFrame 1:=actualFrame s.2 p h
  let G(v:StopFrame 1):SpaceTime 1×SpatialPath 1:=((v.1.2,timeMake 0),v.2)
  have hG:Measurable G:=(measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd
  let T(v:StopFrame 1):ℝ≥0∞:=renewalCompactReturnTime C (G v).1 (G v).2
  have hT:Measurable T:=(renewalCompactReturnTime_joint_measurable hC).comp hG
  have hM:MeasurableSet {v:StopFrame 1|T v≠⊤}:=(measurableSet_eq_fun hT measurable_const).compl
  have hF:Measurable F:=(actualFrame_joint_continuous s.2).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hLaw:Measure.map F P=(Measure.map V P).prod P:=by
    have H:=deterministic_full_frame_law (wienerLaw_actual 1) s.2 h (A:=univ) MeasurableSet.univ
    simpa only [preimage_univ,Measure.restrict_univ] using H
  have hAE:∀ᵐv∂(Measure.map V P).prod P,T v≠⊤:=
    (Measure.ae_prod_iff_ae_ae hM).2 (ae_of_all _ (fun v:StopState 1=>
      renewalCompactReturnTime_finite hC hx (v.2,timeMake 0)))
  rw [←hLaw] at hAE
  exact (ae_map_iff hF.aemeasurable hM).1 hAE

/-- Whole genuine finite next-mark law. It is deliberately defined
from the physical actual next state, with no guessed density. -/
def actualRenewalAttemptKernel (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase):
    Kernel RenewalReleaseState RenewalReleaseState:=
  (Kernel.id ×ₖ Kernel.const RenewalReleaseState (wienerMeasure 1)).map (renewalStateNext C w)

instance actualRenewalAttemptKernel_markov (C:Set (Spatial 1))(hC:IsClosed C)(w:RenewalPhase):
    IsMarkovKernel (actualRenewalAttemptKernel C hC w):=by
  let K:Kernel RenewalReleaseState RenewalReleaseSample:=Kernel.id ×ₖ Kernel.const RenewalReleaseState (wienerMeasure 1)
  have hF:Measurable (renewalStateNext C w):=renewalStateNext_measurable hC w
  exact Kernel.IsMarkovKernel.map K hF

lemma actualRenewalAttemptKernel_apply {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)
    (s:RenewalReleaseState){B:Set RenewalReleaseState}(hB:MeasurableSet B):
    actualRenewalAttemptKernel C hC w s B=(wienerMeasure 1) {p|renewalStateNext C w (s,p)∈B}:=by
  rw [actualRenewalAttemptKernel,Kernel.map_apply' _ (renewalStateNext_measurable hC w) s hB,
    Kernel.id_prod_apply' _ _ ((renewalStateNext_measurable hC w) hB),Kernel.const_apply]
  rfl

lemma actualRenewalAttemptKernel_ae_C {C:Set (Spatial 1)}(hC:IsClosed C)(hNon:C.Nonempty)
    (w:RenewalPhase)(s:RenewalReleaseState):
    ∀ᵐv∂actualRenewalAttemptKernel C hC w s,v.2∈C:=by
  have hM:MeasurableSet {v:RenewalReleaseState|v.2∉C}:=(measurable_snd hC.measurableSet).compl
  rw [ae_iff,actualRenewalAttemptKernel_apply hC w s hM]
  change (wienerMeasure 1) {p:SpatialPath 1|¬(renewalStateNext C w (s,p)).2∈C}=0
  rw [←ae_iff]
  filter_upwards [actual_renewalStateStatic_finite hC hNon w s] with p hp
  exact renewalCompactReturnTime_at_C hC _ _ hp

/-- Exact actual retry after a live start is the open-gate restriction
of the whole physical same-path next law. -/
theorem actualRenewalAttemptKernel_continue {C:Set (Spatial 1)}(hC:IsClosed C)(hNon:C.Nonempty)
    (w:RenewalPhase)(s:RenewalReleaseState)(hs:s∈renewalReleaseLive C w):
    renewalCompactReleaseKernel C hC w s=(actualRenewalAttemptKernel C hC w s).restrict
      {v|renewalActualOpenAt v.1 w}:=by
  let O:Set RenewalReleaseState:={v|renewalActualOpenAt v.1 w}
  have hO:MeasurableSet O:=(measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable
  ext B hB
  rw [renewalCompactReleaseKernel_apply hC w s hB,Measure.restrict_apply hB,
    actualRenewalAttemptKernel_apply hC w s (hB.inter hO)]
  apply measure_congr
  filter_upwards [actual_renewalStateStatic_finite hC hNon w s] with p hp
  simp [renewalStateContinue,hs,hp,O,and_comm]

/-- Exact actual terminal law at the first returned CLOSED time. -/
theorem actualRenewalAttemptKernel_terminal {C:Set (Spatial 1)}(hC:IsClosed C)(hNon:C.Nonempty)
    (w:RenewalPhase)(s:RenewalReleaseState)(hs:s∈renewalReleaseLive C w):
    renewalCompactTerminalKernel C hC w s=(actualRenewalAttemptKernel C hC w s).restrict
      {v|¬renewalActualOpenAt v.1 w}:=by
  let O:Set RenewalReleaseState:={v|¬renewalActualOpenAt v.1 w}
  have hO:MeasurableSet O:=((measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable).compl
  ext B hB
  rw [renewalCompactTerminalKernel_apply hC w s hB,Measure.restrict_apply hB,
    actualRenewalAttemptKernel_apply hC w s (hB.inter hO)]
  apply measure_congr
  filter_upwards [actual_renewalStateStatic_finite hC hNon w s] with p hp
  simp [renewalTerminalEvent,hs,hp,O,and_comm]

end Caloric.Actual
