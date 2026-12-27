import Caloric.ActualRenewalAttemptMark
import Caloric.ActualMatchedReleaseTV

/-! Literal actual coupled renewal attempt. Project the two true
physical next-state laws to a common time+label mark, use their
verified measurable common-mark coupling, retain the two actual
conditional locations, and apply the identical physical next-time
open/closed gate. No independence of successive releases is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

abbrev MatchedRenewalState:=ℝ×(Spatial 1×Spatial 1)
abbrev MatchedRenewalRecord (E:Type*):=(ℝ×E)×(Spatial 1×Spatial 1)

def matchedRenewalLeft (s:MatchedRenewalState):RenewalReleaseState:=(s.1,s.2.1)
def matchedRenewalRight (s:MatchedRenewalState):RenewalReleaseState:=(s.1,s.2.2)
lemma matchedRenewalLeft_measurable:Measurable matchedRenewalLeft:=measurable_fst.prodMk measurable_snd.fst
lemma matchedRenewalRight_measurable:Measurable matchedRenewalRight:=measurable_fst.prodMk measurable_snd.snd

variable {E:Type*}[MeasurableSpace E][MeasurableEq E][MeasurableSpace.CountablyGenerated E]

instance actualRealMarkMeasurableEq : MeasurableEq (ℝ×E):=by
  constructor
  change MeasurableSet {v:(ℝ×E)×(ℝ×E)|v.1=v.2}
  have h:{v:(ℝ×E)×(ℝ×E)|v.1=v.2}=
    {v:(ℝ×E)×(ℝ×E)|v.1.1=v.2.1}∩{v:(ℝ×E)×(ℝ×E)|v.1.2=v.2.2}:=by
    ext v
    exact ⟨fun hv=>⟨congrArg Prod.fst hv,congrArg Prod.snd hv⟩,fun hv=>Prod.ext hv.1 hv.2⟩
  rw [h]
  exact (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
    (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)

def matchedRecordState (v:MatchedRenewalRecord E):MatchedRenewalState:=(v.1.1,v.2)
lemma matchedRecordState_measurable:Measurable (matchedRecordState (E:=E)):=measurable_fst.fst.prodMk measurable_snd

def matchedRenewalValid (C D:Set (Spatial 1))(c d:Spatial 1 → E)(w:RenewalPhase):Set MatchedRenewalState:=
  {s|s.2.1∈C ∧ s.2.2∈D ∧ c s.2.1=d s.2.2 ∧ renewalActualOpenAt s.1 w}
lemma matchedRenewalValid_measurable {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase):
    MeasurableSet (matchedRenewalValid C D c d w):=
  (measurable_snd.fst hC.measurableSet).inter ((measurable_snd.snd hD.measurableSet).inter
    ((measurableSet_eq_fun (hc.comp measurable_snd.fst) (hd.comp measurable_snd.snd)).inter
      ((measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable)))

def actualMatchedAttemptLeft (C:Set (Spatial 1))(hC:IsClosed C)(c:Spatial 1 → E)(hc:Measurable c)(w:RenewalPhase):
    Kernel MatchedRenewalState ((ℝ×E)×Spatial 1):=
  ((actualRenewalAttemptKernel C hC w).comap matchedRenewalLeft matchedRenewalLeft_measurable).map (actualAttemptMarkedLocation c)
def actualMatchedAttemptRight (D:Set (Spatial 1))(hD:IsClosed D)(d:Spatial 1 → E)(hd:Measurable d)(w:RenewalPhase):
    Kernel MatchedRenewalState ((ℝ×E)×Spatial 1):=
  ((actualRenewalAttemptKernel D hD w).comap matchedRenewalRight matchedRenewalRight_measurable).map (actualAttemptMarkedLocation d)

instance actualMatchedAttemptLeft_markov (C:Set (Spatial 1))(hC:IsClosed C)(c:Spatial 1 → E)(hc:Measurable c)(w:RenewalPhase):
    IsMarkovKernel (actualMatchedAttemptLeft C hC c hc w):=by
  let K:Kernel MatchedRenewalState RenewalReleaseState:=(actualRenewalAttemptKernel C hC w).comap matchedRenewalLeft matchedRenewalLeft_measurable
  letI:IsMarkovKernel K:=Kernel.IsMarkovKernel.comap _ matchedRenewalLeft_measurable
  exact Kernel.IsMarkovKernel.map K (actualAttemptMarkedLocation_measurable hc)
instance actualMatchedAttemptRight_markov (D:Set (Spatial 1))(hD:IsClosed D)(d:Spatial 1 → E)(hd:Measurable d)(w:RenewalPhase):
    IsMarkovKernel (actualMatchedAttemptRight D hD d hd w):=by
  let K:Kernel MatchedRenewalState RenewalReleaseState:=(actualRenewalAttemptKernel D hD w).comap matchedRenewalRight matchedRenewalRight_measurable
  letI:IsMarkovKernel K:=Kernel.IsMarkovKernel.comap _ matchedRenewalRight_measurable
  exact Kernel.IsMarkovKernel.map K (actualAttemptMarkedLocation_measurable hd)

def actualMatchedAttempt (C D:Set (Spatial 1))(hC:IsClosed C)(hD:IsClosed D)
    (c d:Spatial 1 → E)(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase):
    Kernel MatchedRenewalState (MatchedRenewalRecord E):=
  actualMatchedLocationKernel (actualMatchedAttemptLeft C hC c hc w) (actualMatchedAttemptRight D hD d hd w)

instance actualMatchedAttempt_finite (C D:Set (Spatial 1))(hC:IsClosed C)(hD:IsClosed D)
    (c d:Spatial 1 → E)(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase):
    IsFiniteKernel (actualMatchedAttempt C D hC hD c d hc hd w):=by unfold actualMatchedAttempt;infer_instance

lemma actualMatchedAttemptLeft_fst {C:Set (Spatial 1)}(hC:IsClosed C)(c:Spatial 1 → E)(hc:Measurable c)(w:RenewalPhase)
    (s:MatchedRenewalState):
    (actualMatchedAttemptLeft C hC c hc w).fst s=
      Measure.map (actualAttemptMark c) (actualRenewalAttemptKernel C hC w (matchedRenewalLeft s)):=by
  unfold actualMatchedAttemptLeft
  rw [Kernel.fst_apply,Kernel.map_apply _ (actualAttemptMarkedLocation_measurable hc),Kernel.comap_apply,
    Measure.map_map measurable_fst (actualAttemptMarkedLocation_measurable hc)]
  rfl

lemma actualMatchedAttemptRight_fst {D:Set (Spatial 1)}(hD:IsClosed D)(d:Spatial 1 → E)(hd:Measurable d)(w:RenewalPhase)
    (s:MatchedRenewalState):
    (actualMatchedAttemptRight D hD d hd w).fst s=
      Measure.map (actualAttemptMark d) (actualRenewalAttemptKernel D hD w (matchedRenewalRight s)):=by
  unfold actualMatchedAttemptRight
  rw [Kernel.fst_apply,Kernel.map_apply _ (actualAttemptMarkedLocation_measurable hd),Kernel.comap_apply,
    Measure.map_map measurable_fst (actualAttemptMarkedLocation_measurable hd)]
  rfl

def matchedRecordOpen (w:RenewalPhase):Set (MatchedRenewalRecord E):=
    {v|renewalActualOpenAt v.1.1 w}
lemma matchedRecordOpen_measurable (w:RenewalPhase):MeasurableSet (matchedRecordOpen (E:=E) w):=
  ((measurable_fst.fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable)

def actualMatchedRetryEvent (C D:Set (Spatial 1))(c d:Spatial 1 → E)(w:RenewalPhase):
    Set (MatchedRenewalState×MatchedRenewalRecord E):=
  matchedRenewalValid C D c d w×ˢ matchedRecordOpen w

def actualMatchedTerminalEvent (C D:Set (Spatial 1))(c d:Spatial 1 → E)(w:RenewalPhase):
    Set (MatchedRenewalState×MatchedRenewalRecord E):=
  matchedRenewalValid C D c d w×ˢ (matchedRecordOpen w)ᶜ

def actualMatchedRetry (C D:Set (Spatial 1))(hC:IsClosed C)(hD:IsClosed D)
    (c d:Spatial 1 → E)(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase):
    Kernel MatchedRenewalState MatchedRenewalState:=
  Kernel.piecewise (matchedRenewalValid_measurable hC hD hc hd w)
    (((actualMatchedAttempt C D hC hD c d hc hd w).restrict (matchedRecordOpen_measurable w)).map matchedRecordState) 0

def actualMatchedTerminal (C D:Set (Spatial 1))(hC:IsClosed C)(hD:IsClosed D)
    (c d:Spatial 1 → E)(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase):
    Kernel MatchedRenewalState (ℝ×E):=
  Kernel.piecewise (matchedRenewalValid_measurable hC hD hc hd w)
    (((actualMatchedAttempt C D hC hD c d hc hd w).restrict (matchedRecordOpen_measurable w).compl).map Prod.fst) 0

instance actualMatchedRetry_finite (C D:Set (Spatial 1))(hC:IsClosed C)(hD:IsClosed D)
    (c d:Spatial 1 → E)(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase):
    IsFiniteKernel (actualMatchedRetry C D hC hD c d hc hd w):=by unfold actualMatchedRetry;infer_instance
instance actualMatchedTerminal_finite (C D:Set (Spatial 1))(hC:IsClosed C)(hD:IsClosed D)
    (c d:Spatial 1 → E)(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase):
    IsFiniteKernel (actualMatchedTerminal C D hC hD c d hc hd w):=by unfold actualMatchedTerminal;infer_instance

theorem actualMatchedRetry_at_valid {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState)
    (hs:s∈matchedRenewalValid C D c d w):
    actualMatchedRetry C D hC hD c d hc hd w s=
      Measure.map matchedRecordState ((actualMatchedAttempt C D hC hD c d hc hd w s).restrict (matchedRecordOpen w)):=by
  unfold actualMatchedRetry
  rw [Kernel.piecewise_apply,if_pos hs,Kernel.map_apply _ matchedRecordState_measurable,Kernel.restrict_apply]

theorem actualMatchedRetry_at_invalid {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState)
    (hs:s∉matchedRenewalValid C D c d w):
    actualMatchedRetry C D hC hD c d hc hd w s=0:=by
  unfold actualMatchedRetry
  rw [Kernel.piecewise_apply,if_neg hs,Kernel.zero_apply]

theorem actualMatchedTerminal_at_valid {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState)
    (hs:s∈matchedRenewalValid C D c d w):
    actualMatchedTerminal C D hC hD c d hc hd w s=
      Measure.map Prod.fst ((actualMatchedAttempt C D hC hD c d hc hd w s).restrict (matchedRecordOpen w)ᶜ):=by
  unfold actualMatchedTerminal
  rw [Kernel.piecewise_apply,if_pos hs,Kernel.map_apply _ measurable_fst,Kernel.restrict_apply]

theorem actualMatchedTerminal_at_invalid {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState)
    (hs:s∉matchedRenewalValid C D c d w):
    actualMatchedTerminal C D hC hD c d hc hd w s=0:=by
  unfold actualMatchedTerminal
  rw [Kernel.piecewise_apply,if_neg hs,Kernel.zero_apply]

/-- Precisely the same actual common attempt's two receiving gates
partition its mass. Thus the one-step common loss is half the actual
TV between the two full physical time/label marks. -/
theorem actual_matched_attempt_mass_loss {C D:Set (Spatial 1)}(hC:IsClosed C)(hD:IsClosed D)
    {c d:Spatial 1 → E}(hc:Measurable c)(hd:Measurable d)(w:RenewalPhase)(s:MatchedRenewalState)
    (hs:s∈matchedRenewalValid C D c d w):
    2*matchedReleaseLoss (actualMatchedRetry C D hC hD c d hc hd w)
      (actualMatchedTerminal C D hC hD c d hc hd w) s=
      signedMeasureTV (Measure.map (actualAttemptMark c) (actualRenewalAttemptKernel C hC w (matchedRenewalLeft s)))
        (Measure.map (actualAttemptMark d) (actualRenewalAttemptKernel D hD w (matchedRenewalRight s))) := by
  let K:=actualMatchedAttempt C D hC hD c d hc hd w
  have hMass:actualMatchedRetry C D hC hD c d hc hd w s univ+
      actualMatchedTerminal C D hC hD c d hc hd w s univ=K s univ:=by
    rw [actualMatchedRetry_at_valid hC hD hc hd w s hs,actualMatchedTerminal_at_valid hC hD hc hd w s hs,
      Measure.map_apply matchedRecordState_measurable MeasurableSet.univ,
      Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,preimage_univ,
      ←Measure.add_apply,Measure.restrict_add_restrict_compl (matchedRecordOpen_measurable w)]
  unfold matchedReleaseLoss
  rw [hMass]
  have h:=actualMatchedLocationKernel_defect (actualMatchedAttemptLeft C hC c hc w)
    (actualMatchedAttemptRight D hD d hd w) s
  rw [signedMeasureTV_congr (actualMatchedAttemptLeft_fst hC c hc w s)
    (actualMatchedAttemptRight_fst hD d hd w s)] at h
  simpa only [K,actualMatchedAttempt] using h

end Caloric.Actual
