import Caloric.ActualMatchedRenewalKernels

/-! Projection and support of the actual common physical retry:
both full physical state marginals are dominated by the original
actual continuations/terminals. All matched successor states are
in the actual carriers, have the same true output label and
the same open receiving time. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

variable {E:Type*}[MeasurableSpace E][MeasurableEq E][MeasurableSpace.CountablyGenerated E]

def matchedRecordLeft (v:MatchedRenewalRecord E):(ℝ×E)×Spatial 1:=(v.1,v.2.1)
def matchedRecordRight (v:MatchedRenewalRecord E):(ℝ×E)×Spatial 1:=(v.1,v.2.2)
lemma matchedRecordLeft_measurable:Measurable (matchedRecordLeft (E:=E)):=measurable_fst.prodMk measurable_snd.fst
lemma matchedRecordRight_measurable:Measurable (matchedRecordRight (E:=E)):=measurable_fst.prodMk measurable_snd.snd

def actualUnlabelState (v:(ℝ×E)×Spatial 1):RenewalReleaseState:=(v.1.1,v.2)
lemma actualUnlabelState_measurable:Measurable (actualUnlabelState (E:=E)):=measurable_fst.fst.prodMk measurable_snd

lemma actualAttemptLeft_project {C:Set (Spatial 1)}(hC:IsClosed C){c:Spatial 1 → E}(hc:Measurable c)(w:RenewalPhase)
    (s:MatchedRenewalState):
    Measure.map actualUnlabelState (actualMatchedAttemptLeft C hC c hc w s)=
      actualRenewalAttemptKernel C hC w (matchedRenewalLeft s):=by
  unfold actualMatchedAttemptLeft
  rw [Kernel.map_apply _ (actualAttemptMarkedLocation_measurable hc),Kernel.comap_apply,
    Measure.map_map actualUnlabelState_measurable (actualAttemptMarkedLocation_measurable hc)]
  rw [show actualUnlabelState∘actualAttemptMarkedLocation c=id from rfl,Measure.map_id]

lemma actualAttemptRight_project {D:Set (Spatial 1)}(hD:IsClosed D){d:Spatial 1 → E}(hd:Measurable d)(w:RenewalPhase)
    (s:MatchedRenewalState):
    Measure.map actualUnlabelState (actualMatchedAttemptRight D hD d hd w s)=
      actualRenewalAttemptKernel D hD w (matchedRenewalRight s):=by
  unfold actualMatchedAttemptRight
  rw [Kernel.map_apply _ (actualAttemptMarkedLocation_measurable hd),Kernel.comap_apply,
    Measure.map_map actualUnlabelState_measurable (actualAttemptMarkedLocation_measurable hd)]
  rw [show actualUnlabelState∘actualAttemptMarkedLocation d=id from rfl,Measure.map_id]

/-- Measure restriction by a measurable receiving gate commutes
with a measurable common-trajectory projection, preserving genuine
measure domination. -/
theorem actual_map_restrict_domination {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {f:X → Y}(hf:Measurable f){μ:Measure X}{ν:Measure Y}(h:Measure.map f μ≤ν)
    {A:Set Y}(hA:MeasurableSet A):Measure.map f (μ.restrict (f⁻¹'A))≤ν.restrict A:=by
  rw [←Measure.restrict_map hf hA]
  exact Measure.restrict_mono le_rfl h

lemma actual_matched_full_left {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState):
    Measure.map (matchedRenewalLeft∘matchedRecordState) (actualMatchedAttempt C D hC hD c d hc hd w s)≤
      actualRenewalAttemptKernel C hC w (matchedRenewalLeft s):=by
  let μ:=actualMatchedAttempt C D hC hD c d hc hd w s
  have h:=actualMatchedLocationKernel_left (actualMatchedAttemptLeft C hC c hc w)
    (actualMatchedAttemptRight D hD d hd w) s
  change Measure.map matchedRecordLeft μ≤actualMatchedAttemptLeft C hC c hc w s at h
  rw [show matchedRenewalLeft∘matchedRecordState (E:=E)=actualUnlabelState∘matchedRecordLeft from rfl,
    ←Measure.map_map actualUnlabelState_measurable matchedRecordLeft_measurable,
    ←actualAttemptLeft_project hC hc w s]
  exact Measure.map_mono h actualUnlabelState_measurable

lemma actual_matched_full_right {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState):
    Measure.map (matchedRenewalRight∘matchedRecordState) (actualMatchedAttempt C D hC hD c d hc hd w s)≤
      actualRenewalAttemptKernel D hD w (matchedRenewalRight s):=by
  let μ:=actualMatchedAttempt C D hC hD c d hc hd w s
  have h:=actualMatchedLocationKernel_right (actualMatchedAttemptLeft C hC c hc w)
    (actualMatchedAttemptRight D hD d hd w) s
  change Measure.map matchedRecordRight μ≤actualMatchedAttemptRight D hD d hd w s at h
  rw [show matchedRenewalRight∘matchedRecordState (E:=E)=actualUnlabelState∘matchedRecordRight from rfl,
    ←Measure.map_map actualUnlabelState_measurable matchedRecordRight_measurable,
    ←actualAttemptRight_project hD hd w s]
  exact Measure.map_mono h actualUnlabelState_measurable

theorem actual_matched_retry_left {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hCn:C.Nonempty){c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState):
    Measure.map matchedRenewalLeft (actualMatchedRetry C D hC hD c d hc hd w s)≤
      renewalCompactReleaseKernel C hC w (matchedRenewalLeft s):=by
  by_cases hs:s∈matchedRenewalValid C D c d w
  · have hLive:matchedRenewalLeft s∈renewalReleaseLive C w:=⟨hs.1,hs.2.2.2⟩
    let O:Set RenewalReleaseState:={v|renewalActualOpenAt v.1 w}
    have hO:MeasurableSet O:=(measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable
    let f:=matchedRenewalLeft∘matchedRecordState (E:=E)
    have hf:Measurable f:=matchedRenewalLeft_measurable.comp matchedRecordState_measurable
    rw [actualMatchedRetry_at_valid hC hD hc hd w s hs,
      Measure.map_map matchedRenewalLeft_measurable matchedRecordState_measurable,
      actualRenewalAttemptKernel_continue hC hCn w _ hLive]
    change Measure.map f ((actualMatchedAttempt C D hC hD c d hc hd w s).restrict (f⁻¹'O))≤_
    exact actual_map_restrict_domination hf (actual_matched_full_left hC hD hc hd w s) hO
  · rw [actualMatchedRetry_at_invalid hC hD hc hd w s hs,Measure.map_zero]
    exact bot_le

theorem actual_matched_retry_right {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hDn:D.Nonempty){c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState):
    Measure.map matchedRenewalRight (actualMatchedRetry C D hC hD c d hc hd w s)≤
      renewalCompactReleaseKernel D hD w (matchedRenewalRight s):=by
  by_cases hs:s∈matchedRenewalValid C D c d w
  · have hLive:matchedRenewalRight s∈renewalReleaseLive D w:=⟨hs.2.1,hs.2.2.2⟩
    let O:Set RenewalReleaseState:={v|renewalActualOpenAt v.1 w}
    have hO:MeasurableSet O:=(measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable
    let f:=matchedRenewalRight∘matchedRecordState (E:=E)
    have hf:Measurable f:=matchedRenewalRight_measurable.comp matchedRecordState_measurable
    rw [actualMatchedRetry_at_valid hC hD hc hd w s hs,
      Measure.map_map matchedRenewalRight_measurable matchedRecordState_measurable,
      actualRenewalAttemptKernel_continue hD hDn w _ hLive]
    change Measure.map f ((actualMatchedAttempt C D hC hD c d hc hd w s).restrict (f⁻¹'O))≤_
    exact actual_map_restrict_domination hf (actual_matched_full_right hC hD hc hd w s) hO
  · rw [actualMatchedRetry_at_invalid hC hD hc hd w s hs,Measure.map_zero]
    exact bot_le

def actualMarkedTerminalKernel (C:Set (Spatial 1))(hC:IsClosed C)(c:Spatial 1 → E)(hc:Measurable c)(w:RenewalPhase):
    Kernel RenewalReleaseState (ℝ×E):=(renewalCompactTerminalKernel C hC w).map (actualAttemptMark c)

instance actualMarkedTerminalKernel_finite (C:Set (Spatial 1))(hC:IsClosed C)(c:Spatial 1 → E)(hc:Measurable c)(w:RenewalPhase):
    IsFiniteKernel (actualMarkedTerminalKernel C hC c hc w):=by unfold actualMarkedTerminalKernel;infer_instance

/-- Both original actual terminal mark laws dominate the same common
terminal mark, by restriction of the true common marked-location
marginal to the actual closed time gate. -/
theorem actual_matched_terminal_left {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hCn:C.Nonempty){c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState):
    actualMatchedTerminal C D hC hD c d hc hd w s≤actualMarkedTerminalKernel C hC c hc w (matchedRenewalLeft s):=by
  by_cases hs:s∈matchedRenewalValid C D c d w
  · have hLive:matchedRenewalLeft s∈renewalReleaseLive C w:=⟨hs.1,hs.2.2.2⟩
    let O:Set (ℝ×E):={v|¬renewalActualOpenAt v.1 w}
    have hO:MeasurableSet O:=((measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable).compl
    have h:=actualMatchedLocationKernel_left (actualMatchedAttemptLeft C hC c hc w) (actualMatchedAttemptRight D hD d hd w) s
    let M:=actualMatchedAttempt C D hC hD c d hc hd w s
    change Measure.map matchedRecordLeft M≤actualMatchedAttemptLeft C hC c hc w s at h
    have hMark:Measure.map Prod.fst M≤Measure.map (actualAttemptMark c)
        (actualRenewalAttemptKernel C hC w (matchedRenewalLeft s)):=by
      rw [←show Prod.fst∘matchedRecordLeft=Prod.fst from rfl,
        ←Measure.map_map measurable_fst matchedRecordLeft_measurable,←actualMatchedAttemptLeft_fst hC c hc w s,
        Kernel.fst_apply]
      exact Measure.map_mono h measurable_fst
    rw [actualMatchedTerminal_at_valid hC hD hc hd w s hs]
    unfold actualMarkedTerminalKernel
    rw [Kernel.map_apply _ (actualAttemptMark_measurable hc),
      actualRenewalAttemptKernel_terminal hC hCn w _ hLive]
    change Measure.map Prod.fst (M.restrict (Prod.fst⁻¹'O))≤
      Measure.map (actualAttemptMark c) ((actualRenewalAttemptKernel C hC w (matchedRenewalLeft s)).restrict
        ((actualAttemptMark c)⁻¹'O))
    rw [←Measure.restrict_map (actualAttemptMark_measurable hc) hO]
    exact actual_map_restrict_domination measurable_fst hMark hO
  · rw [actualMatchedTerminal_at_invalid hC hD hc hd w s hs];exact bot_le

theorem actual_matched_terminal_right {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    (hDn:D.Nonempty){c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState):
    actualMatchedTerminal C D hC hD c d hc hd w s≤actualMarkedTerminalKernel D hD d hd w (matchedRenewalRight s):=by
  by_cases hs:s∈matchedRenewalValid C D c d w
  · have hLive:matchedRenewalRight s∈renewalReleaseLive D w:=⟨hs.2.1,hs.2.2.2⟩
    let O:Set (ℝ×E):={v|¬renewalActualOpenAt v.1 w}
    have hO:MeasurableSet O:=((measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable).compl
    have h:=actualMatchedLocationKernel_right (actualMatchedAttemptLeft C hC c hc w) (actualMatchedAttemptRight D hD d hd w) s
    let M:=actualMatchedAttempt C D hC hD c d hc hd w s
    change Measure.map matchedRecordRight M≤actualMatchedAttemptRight D hD d hd w s at h
    have hMark:Measure.map Prod.fst M≤Measure.map (actualAttemptMark d)
        (actualRenewalAttemptKernel D hD w (matchedRenewalRight s)):=by
      rw [←show Prod.fst∘matchedRecordRight=Prod.fst from rfl,
        ←Measure.map_map measurable_fst matchedRecordRight_measurable,←actualMatchedAttemptRight_fst hD d hd w s,
        Kernel.fst_apply]
      exact Measure.map_mono h measurable_fst
    rw [actualMatchedTerminal_at_valid hC hD hc hd w s hs]
    unfold actualMarkedTerminalKernel
    rw [Kernel.map_apply _ (actualAttemptMark_measurable hd),
      actualRenewalAttemptKernel_terminal hD hDn w _ hLive]
    change Measure.map Prod.fst (M.restrict (Prod.fst⁻¹'O))≤
      Measure.map (actualAttemptMark d) ((actualRenewalAttemptKernel D hD w (matchedRenewalRight s)).restrict
        ((actualAttemptMark d)⁻¹'O))
    rw [←Measure.restrict_map (actualAttemptMark_measurable hd) hO]
    exact actual_map_restrict_domination measurable_fst hMark hO
  · rw [actualMatchedTerminal_at_invalid hC hD hc hd w s hs];exact bot_le

end Caloric.Actual
