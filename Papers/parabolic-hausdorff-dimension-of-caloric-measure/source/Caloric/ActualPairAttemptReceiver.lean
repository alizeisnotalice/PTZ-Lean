import Caloric.ActualPairPhaseState

/-! Every actual retry or terminal subkernel at a two-point open state
has the literal labelled static first-attempt density at its physical
closure age, with the next-window gate. This proves the identification
between the continuous-path kernel and the release density recurrence. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def pairAttemptGate (live:Bool) (w:RenewalPhase) (j:ℤ) (r:ℝ) : Prop :=
  if live=true then renewalActualOpenAt (renewalOnset w j+1+r) w
  else ¬renewalActualOpenAt (renewalOnset w j+1+r) w

lemma pairAttemptGate_measurable (live:Bool) (w:RenewalPhase) (j:ℤ) :
    MeasurableSet {r:ℝ|pairAttemptGate live w j r} := by
  have h : MeasurableSet {r:ℝ|renewalActualOpenAt (renewalOnset w j+1+r) w} :=
    ((measurable_const.add measurable_id).prodMk measurable_const) renewalActualOpenAt_joint_measurable
  cases live
  · exact h.compl
  · exact h

def pairAttemptTransport (live:Bool) (w:RenewalPhase) (j:ℤ) (origin:Bool) (h:ℝ)
    (dest:Bool) : Measure RenewalReleaseState :=
  Measure.map (pairAgeState w j dest)
    ((volume.withDensity (pairLabelAttempt dest origin h)).restrict {r|pairAttemptGate live w j r})

lemma physical_pair_attempt_density_law {h:ℝ} (hh:0<h) (origin dest:Bool) :
    volume.withDensity (pairLabelAttempt dest origin h)=
      actualReleaseAttemptLaw pairLeftPoint pairRightPoint (pairPointCoord dest) (pairPointCoord origin) h.toNNReal := by
  have h0:0<h.toNNReal:=Real.toNNReal_pos.mpr hh
  have hOrder:=pair_points_order
  cases origin <;> cases dest
  · unfold pairLabelAttempt pairPointCoord pairStay
    simpa only [if_pos rfl,if_true] using actual_releaseRightDensityLeb_law hOrder h0
  · unfold pairLabelAttempt pairPointCoord pairCross
    simpa only [if_neg (by decide : true≠false),if_pos rfl,if_true] using actual_releaseLeftDensityLeb_law hOrder h0
  · have he : pairLabelAttempt false true h=releaseRightDensityLeb pairLeftPoint pairRightPoint pairLeftPoint h.toNNReal := by
      funext r
      unfold pairLabelAttempt
      simp only [if_neg (by decide : false≠true)]
      exact (pair_left_start_cross h r).symm
    rw [he]
    exact actual_releaseRightDensityLeb_law hOrder h0
  · have he : pairLabelAttempt true true h=releaseLeftDensityLeb pairLeftPoint pairRightPoint pairLeftPoint h.toNNReal := by
      funext r
      unfold pairLabelAttempt
      simp only [if_pos rfl,if_true]
      exact (pair_left_start_stay h r).symm
    rw [he]
    exact actual_releaseLeftDensityLeb_law hOrder h0

def pairPhysicalEvent (live:Bool) (w:RenewalPhase) (s:RenewalReleaseState) (p:SpatialPath 1) : Prop :=
  if live=true then (s,p)∈renewalStateContinue physicalPair w
  else (s,p)∈renewalTerminalEvent physicalPair w

lemma pairPhysicalKernel_apply (live:Bool) (w:RenewalPhase) (s:RenewalReleaseState)
    {B:Set RenewalReleaseState} (hB:MeasurableSet B) :
    (if live=true then renewalCompactReleaseKernel physicalPair physicalPair_closed w s
      else renewalCompactTerminalKernel physicalPair physicalPair_closed w s) B =
      (wienerMeasure 1) {p|pairPhysicalEvent live w s p∧renewalStateNext physicalPair w (s,p)∈B} := by
  cases live
  · exact renewalCompactTerminalKernel_apply physicalPair_closed w s hB
  · exact renewalCompactReleaseKernel_apply physicalPair_closed w s hB

/-- Exact labelled stage law, including every release residual h>0,
every actual fixed clock phase and either endpoint. -/
theorem actual_pair_attempt_transport (live:Bool) (w:RenewalPhase) (j:ℤ) (origin:Bool)
    {h:ℝ} (hh:h∈Ioo (0:ℝ) 1) :
    (if live=true then renewalCompactReleaseKernel physicalPair physicalPair_closed w (pairOpenState w j origin h)
      else renewalCompactTerminalKernel physicalPair physicalPair_closed w (pairOpenState w j origin h))=
      pairAttemptTransport live w j origin h false+pairAttemptTransport live w j origin h true := by
  let s:=pairOpenState w j origin h
  let P:=wienerMeasure 1
  let F:=releaseFrame (pairPointCoord origin) h.toNNReal
  let T (p:SpatialPath 1):=releaseJointTime pairLeftPoint pairRightPoint (F p)
  let E (p:SpatialPath 1):=releaseJointEnd pairLeftPoint pairRightPoint (F p)
  have hF:=releaseFrame_measurable (pairPointCoord origin) h.toNNReal
  have hT:Measurable T := (releaseJointTime_measurable _ _).comp hF
  have hE:Measurable E := (releaseJointEnd_measurable _ _).comp hF
  have hS : s∈renewalReleaseLive physicalPair w:=pair_openState_live w j origin hh
  have hTime (p:SpatialPath 1):renewalStateStaticReturn physicalPair w (s,p)=T p :=
    pair_staticReturn_releaseFrame w j origin hh p
  have hNextTime (p:SpatialPath 1):(renewalStateNext physicalPair w (s,p)).1=
      renewalOnset w j+1+(T p).toReal:=pair_stateNext_time w j origin hh p
  have hNextCoord (p:SpatialPath 1):(renewalStateNext physicalPair w (s,p)).2 0=E p :=
    pair_stateNext_coord w j origin hh p
  have hEndpoint (p:SpatialPath 1) (hFinite:T p≠⊤) :
      (renewalStateNext physicalPair w (s,p)).2∈physicalPair := by
    apply renewalCompactReturnTime_at_C physicalPair_closed _ _
    change renewalStateStaticReturn physicalPair w (s,p)≠⊤
    rw [hTime];exact hFinite
  have hNext (p:SpatialPath 1) (dest:Bool) (he:E p=pairPointCoord dest) :
      renewalStateNext physicalPair w (s,p)=pairAgeState w j dest (T p).toReal := by
    apply Prod.ext
    · exact hNextTime p
    · rw [←linePoint_injective ((renewalStateNext physicalPair w (s,p)).2),hNextCoord,he]
      rfl
  have hLive (p:SpatialPath 1) :
      pairPhysicalEvent live w s p↔T p≠⊤∧pairAttemptGate live w j (T p).toReal := by
    cases live
    · unfold pairPhysicalEvent renewalTerminalEvent pairAttemptGate
      simp only [if_neg (by decide : false≠true)]
      simp only [mem_setOf_eq,Prod.fst]
      rw [hTime,hNextTime]
      tauto
    · unfold pairPhysicalEvent renewalStateContinue pairAttemptGate
      simp only [if_pos rfl,if_true]
      simp only [mem_setOf_eq,Prod.fst]
      rw [hTime,hNextTime]
      tauto
  ext B hB
  rw [pairPhysicalKernel_apply live w s hB,Measure.add_apply]
  let V (dest:Bool) := {p:SpatialPath 1|T p≠⊤∧E p=pairPointCoord dest ∧
    pairAttemptGate live w j (T p).toReal∧pairAgeState w j dest (T p).toReal∈B}
  have hV (dest:Bool):MeasurableSet (V dest) :=
    (measurableSet_eq_fun hT measurable_const).compl.inter ((measurableSet_eq_fun hE measurable_const).inter
      (((ENNReal.measurable_toReal.comp hT) (pairAttemptGate_measurable live w j)).inter
        ((pairAgeState_measurable w j dest).comp (ENNReal.measurable_toReal.comp hT) hB)))
  have hD : Disjoint (V false) (V true) := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hSame := hp.2.1.symm.trans hq.2.1
    change pairRightPoint=pairLeftPoint at hSame
    exact pair_points_order.ne hSame.symm
  have hU : {p|pairPhysicalEvent live w s p∧renewalStateNext physicalPair w (s,p)∈B}=V false∪V true := by
    ext p
    simp only [mem_setOf_eq,mem_union,V,hLive]
    constructor
    · rintro ⟨⟨hFin,hGate⟩,hOut⟩
      have hTwo (x:Spatial 1)(hx:x∈physicalPair):x=pairPoint false∨x=pairPoint true:=by
        rw [physicalPair_is_two] at hx
        simpa using hx
      rcases hTwo _ (hEndpoint p hFin) with he|he
      · left
        have hCoord : E p=pairPointCoord false := by
          rw [←hNextCoord,he,pairPoint_coord]
        exact ⟨hFin,hCoord,hGate,hNext p false hCoord ▸ hOut⟩
      · right
        have hCoord : E p=pairPointCoord true := by
          rw [←hNextCoord,he,pairPoint_coord]
        exact ⟨hFin,hCoord,hGate,hNext p true hCoord ▸ hOut⟩
    · rintro (⟨hFin,hCoord,hGate,hOut⟩|⟨hFin,hCoord,hGate,hOut⟩)
      · exact ⟨⟨hFin,hGate⟩,(hNext p false hCoord).symm ▸ hOut⟩
      · exact ⟨⟨hFin,hGate⟩,(hNext p true hCoord).symm ▸ hOut⟩
  rw [hU,measure_union hD (hV true)]
  have hEach (dest:Bool) : pairAttemptTransport live w j origin h dest B=P (V dest) := by
    unfold pairAttemptTransport
    rw [physical_pair_attempt_density_law hh.1,actual_releaseAttempt_same_path,
      Measure.map_apply (pairAgeState_measurable w j dest) hB,
      Measure.restrict_apply ((pairAgeState_measurable w j dest) hB)]
    let W:=pairAgeState w j dest ⁻¹' B∩{r|pairAttemptGate live w j r}
    have hW:MeasurableSet W:=((pairAgeState_measurable w j dest) hB).inter (pairAttemptGate_measurable live w j)
    have hTr:Measurable (fun p:SpatialPath 1=>(T p).toReal):=ENNReal.measurable_toReal.comp hT
    change Measure.map (fun p:SpatialPath 1=>(T p).toReal) (P.restrict {p|T p≠⊤∧E p=pairPointCoord dest}) W=P (V dest)
    rw [Measure.map_apply hTr hW,Measure.restrict_apply (hTr hW)]
    congr 1
    ext p
    simp only [V,W,mem_inter_iff,mem_preimage,mem_setOf_eq]
    tauto
  rw [hEach false,hEach true]

end Caloric.Actual
