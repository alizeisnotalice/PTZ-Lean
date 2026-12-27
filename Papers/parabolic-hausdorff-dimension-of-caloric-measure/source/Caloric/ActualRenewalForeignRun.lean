import Caloric.ActualRenewalForeignLeg

/-! Physical premature full accepted-contact event, controlled by
its true first-leg mismatch and selected reference continuation.
No independent retry assumption, and no clocks ignored. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function

lemma renewalStatic_enlarge {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase)(z:RenewalReleaseSample):
    renewalStateStaticReturn (A∪F) w z≤renewalStateStaticReturn A w z:=by
  exact exitTime_mono_domain (renewalCompactReturnDomain_open (hA.union hF))
    (renewalCompactReturnDomain_open hA) (fun p hp h=>hp (Or.inl h)) _ _

lemma renewalAccepted_enlarge {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase)(z:RenewalReleaseSample):
    renewalAcceptedRunTime (A∪F) w z≤renewalAcceptedRunTime A w z:=by
  apply exitTime_mono_domain (renewalAcceptedDomain_open (hA.union hF) w)
    (renewalAcceptedDomain_open hA w) _ _ _
  intro p hp
  exact hp.imp (fun h hx=>h (Or.inl hx)) id

def renewalForeignRunBad (A F:Set (Spatial 1))(w:RenewalPhase)(z:RenewalReleaseSample):ℝ≥0∞:=
  {z|z.1∈renewalReleaseLive A w∧renewalAcceptedRunTime (A∪F) w z<renewalAcceptedRunTime A w z}.indicator
    (fun _=>1) z

def renewalForeignLegBad (A F:Set (Spatial 1))(w:RenewalPhase)(z:RenewalReleaseSample):ℝ≥0∞:=
  {z|z.1∈renewalReleaseLive A w∧renewalStateStaticReturn (A∪F) w z<renewalStateStaticReturn A w z}.indicator
    (fun _=>1) z

lemma renewalForeignRunBad_measurable {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)(w:RenewalPhase):
    Measurable (renewalForeignRunBad A F w):=by
  apply measurable_const.indicator
  exact (measurable_fst (renewalReleaseLive_measurable hA w)).inter
    (measurableSet_lt (renewalAcceptedRunTime_measurable (hA.union hF) w) (renewalAcceptedRunTime_measurable hA w))

lemma renewalForeignLegBad_measurable {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)(w:RenewalPhase):
    Measurable (renewalForeignLegBad A F w):=by
  apply measurable_const.indicator
  exact (measurable_fst (renewalReleaseLive_measurable hA w)).inter
    (measurableSet_lt (renewalStateStaticReturn_measurable (hA.union hF) w) (renewalStateStaticReturn_measurable hA w))

lemma renewalForeignRunBad_le_one (A F:Set (Spatial 1))(w:RenewalPhase)(z:RenewalReleaseSample):
    renewalForeignRunBad A F w z≤1:=by
  classical
  unfold renewalForeignRunBad
  by_cases h:z.1∈renewalReleaseLive A w∧renewalAcceptedRunTime (A∪F) w z<renewalAcceptedRunTime A w z <;> simp [h]

/-- A strict full prematurity not already seen in the true first
static leg must occur in a live restarted reference trajectory.
The two future paths and next physical states are exactly equal
when the static times agree. -/
theorem renewal_foreign_run_bad_split {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase)(z:RenewalReleaseSample):renewalForeignRunBad A F w z≤renewalForeignLegBad A F w z+
      (renewalStateContinue A w).indicator (renewalForeignRunBad A F w∘renewalStateFutureFrame A w) z:=by
  classical
  by_cases hLive:z.1∈renewalReleaseLive A w
  · by_cases hBad:renewalAcceptedRunTime (A∪F) w z<renewalAcceptedRunTime A w z
    · have hL:renewalForeignRunBad A F w z=1:=by simp [renewalForeignRunBad,hLive,hBad]
      rw [hL]
      by_cases hLeg:renewalStateStaticReturn (A∪F) w z<renewalStateStaticReturn A w z
      · have h1:renewalForeignLegBad A F w z=1:=by simp [renewalForeignLegBad,hLive,hLeg]
        rw [h1];exact le_self_add
      · have hEq:renewalStateStaticReturn (A∪F) w z=renewalStateStaticReturn A w z:=
          le_antisymm (renewalStatic_enlarge hA hF w z) (le_of_not_gt hLeg)
        have hLive':z.1∈renewalReleaseLive (A∪F) w:=⟨Or.inl hLive.1,hLive.2⟩
        have hFin:renewalStateStaticReturn A w z≠⊤:=by
          intro ht
          have hU:renewalAcceptedRunTime (A∪F) w z=⊤:=renewalAcceptedRun_top_of_static_top
            (hA.union hF) hLive' (hEq.trans ht)
          rw [hU] at hBad;exact not_top_lt hBad
        have hFin':renewalStateStaticReturn (A∪F) w z≠⊤:=by rw [hEq];exact hFin
        have hN:renewalStateNext (A∪F) w z=renewalStateNext A w z:=by unfold renewalStateNext;rw [hEq]
        have hP:renewalStateFuture (A∪F) w z=renewalStateFuture A w z:=by unfold renewalStateFuture;rw [hEq]
        have hRestart:renewalAcceptedRunTime (A∪F) w (renewalStateFutureFrame A w z)<
            renewalAcceptedRunTime A w (renewalStateFutureFrame A w z):=by
          rw [renewalAcceptedRun_split (hA.union hF) hLive' hFin',renewalAcceptedRun_split hA hLive hFin,hEq,hN,hP] at hBad
          apply lt_of_not_ge
          intro hn
          change renewalAcceptedRunTime A w (renewalStateNext A w z,renewalStateFuture A w z)≤
            renewalAcceptedRunTime (A∪F) w (renewalStateNext A w z,renewalStateFuture A w z) at hn
          exact not_lt_of_ge (add_le_add le_rfl hn) hBad
        have hOpen:renewalActualOpenAt (renewalStateNext A w z).1 w:=by
          by_contra hClosed
          have hZero:renewalAcceptedRunTime A w (renewalStateFutureFrame A w z)=0:=
            (renewalAcceptedRecord_closed_next hA hFin hClosed).1
          rw [hZero] at hRestart;exact not_lt_of_ge zero_le hRestart
        have hCont:z∈renewalStateContinue A w:=⟨hLive,hFin,hOpen⟩
        have hLiveNext:(renewalStateFutureFrame A w z).1∈renewalReleaseLive A w:=
          renewalStateContinue_next_live hA hCont
        have hOne:renewalForeignRunBad A F w (renewalStateFutureFrame A w z)=1:=by
          simp [renewalForeignRunBad,hLiveNext,hRestart]
        rw [indicator_of_mem hCont,Function.comp_apply,hOne]
        exact le_add_self
    · simp [renewalForeignRunBad,hLive,hBad]
  · simp [renewalForeignRunBad,hLive]

end Caloric.Actual
