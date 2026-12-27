import Caloric.ActualRenewalRestrictedSibling
import Caloric.ActualRenewalIsolatedOpenTest

/-! Actual normalized single-clock restricted sibling pointwise
test. Compare the same path's true first finite exit and contact
of the two singleton carrier, with the exact physical open gate
on the initial time; no artificial time-diagonal hit in L7. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

def renewalRestrictedSiblingOld0:ClockOld 0:=fun j=>Fin.elim0 j

def renewalRestrictedSiblingInput (s:ℝ)(b:Bool):RestrictedListInput 0 Bool:=
  (renewalRestrictedSiblingOld0,s,b)

def renewalRestrictedSiblingIn {n k:ℕ}(d:ℝ≥0)(z:RenewalSiblingFamily n k)(v:RestrictedListInput 0 Bool):
    RenewalOldInput n×(Fin (k+1)→Bool):=
  ((z.1,(d:ℝ)*v.2.1),actualCantorChild z.2 v.2.2)

def renewalRestrictedSiblingOut {n k:ℕ}(d:ℝ≥0)(z:RenewalSiblingFamily n k)(v:RestrictedListOutput 0 Bool):
    RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool)):=
  renewalSiblingOutput (z,v.1.2) ((d:ℝ)*v.2.1) v.2.2

theorem renewalRestrictedSiblingIn_measurable {n k:ℕ}(d:ℝ≥0):
    Measurable (fun z:RenewalSiblingFamily n k×RestrictedListInput 0 Bool=>
      renewalRestrictedSiblingIn d z.1 z.2):=by
  have hC:Measurable (fun v:(Fin k→Bool)×Bool=>actualCantorChild v.1 v.2):=measurable_of_countable _
  exact (measurable_fst.fst.prodMk (measurable_const.mul measurable_snd.snd.fst)).prodMk
    (hC.comp (measurable_fst.snd.prodMk measurable_snd.snd.snd))

theorem renewalRestrictedSiblingOut_measurable {n k:ℕ}(d:ℝ≥0):
    Measurable (fun z:RenewalSiblingFamily n k×RestrictedListOutput 0 Bool=>
      renewalRestrictedSiblingOut d z.1 z.2):=
  renewalSiblingOutput_measurable.comp ((measurable_fst.prodMk measurable_snd.fst.snd).prodMk
    ((measurable_const.mul measurable_snd.snd.fst).prodMk measurable_snd.snd.snd))

/-- Measurable time-label test at the original old input state with
only the physical newborn clock open. The restricted sample uses
the same initial representative, same true first exit and the
same physical path, up to the label map. -/
theorem renewalIsolatedOpenTest_restricted_point {n k B:ℕ}(hB:0<B){d:ℝ≥0}(hd:0<d)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (H:RenewalComparisonJointType n k→ℝ≥0∞)(hH:Measurable H)
    (z:RenewalSiblingFamily n k)(s:ℝ)(b:Bool)(w:RenewalPhase):
    let G:=renewalRestrictedSibling hρ (by linarith:ρ<1) z.2
    let i:=renewalRestrictedSiblingInput s b
    let x:=actualNormalizedCantorRep ρ (actualCantorChild z.2 b)
    renewalIsolatedOpenTest d ρ H (((z.1,(d:ℝ)*s),actualCantorChild z.2 b),w)=
      ∫⁻p,if (((i,w),x),p)∈restrictedSampleLive G B then
        H (renewalRestrictedSiblingOut d z (restrictedSampleOutput G B (((i,w),x),p)),
          renewalRestrictedSiblingIn d z i) else 0∂wienerMeasure 1:=by
  intro G i x
  let e:=actualCantorChild z.2 b
  let A:=actualNormalizedSibling ρ e
  let Ω:=renewalAcceptedDomain A w
  have hA:IsClosed A:=(actualNormalizedSibling_compact ρ e).isClosed
  have hLabel:=actualSpatialLabel_measurable (k:=k+1) hρ hρ3
  have hdR:0<(d:ℝ):=hd
  let Q:ℝ×(Fin (k+1)→Bool)→ℝ≥0∞:=fun y=>
    H ((renewalInsertClock (Fin.last n) z.1 w,(d:ℝ)*y.1,y.2),((z.1,(d:ℝ)*s),e))
  have hQ:Measurable Q:=hH.comp
    ((measurable_const.prodMk ((measurable_const.mul measurable_fst).prodMk measurable_snd)).prodMk measurable_const)
  let F:RenewalReleaseState→ℝ≥0∞:=Q∘renewalStateLabelRecord (actualSpatialLabel ρ)
  have hF:Measurable F:=hQ.comp (renewalStateLabelRecord_measurable _ hLabel)
  have hC:G.carrier=A:=renewalRestrictedSibling_carrier hρ (by linarith) z.2 b
  let y:RenewalReleaseState:=(s,x)
  have hDiv:(d:ℝ)*s/(d:ℝ)=s:=by field_simp [hdR.ne']
  have hOpen:((((z.1,(d:ℝ)*s),e),w):RenewalSiblingOldPhase n k)∈renewalIsolatedSimpleOpen d↔renewalActualOpenAt s w:=by
    change renewalActualOpenAt ((d:ℝ)*s/(d:ℝ)) w↔_
    rw [hDiv]
  have hD:actualListDomain G.carrier (normalizedListLength B 1) (normalizedListOnset B 1)
      (listPhaseAssembly (renewalRestrictedSiblingOld0,w))=Ω:=by
    rw [actualNormalizedSingleClock_domain B hB G.carrier,hC]
  have hExit(p:SpatialPath 1):restrictedSampleExit G B (((i,w),x),p)=renewalAcceptedRunTime A w (y,p):=by
    change exitTime .forward (actualListDomain G.carrier (normalizedListLength B 1)
      (normalizedListOnset B 1) (listPhaseAssembly (renewalRestrictedSiblingOld0,w))) (renewalStateST y) p=_
    rw [hD]
    rfl
  have hContact(p:SpatialPath 1):restrictedSampleContact G B (((i,w),x),p)=exitPoint .forward Ω (renewalStateST y) p:=by
    change exitPoint .forward (actualListDomain G.carrier (normalizedListLength B 1)
      (normalizedListOnset B 1) (listPhaseAssembly (renewalRestrictedSiblingOld0,w))) (renewalStateST y) p=_
    rw [hD]
  have hLive(p:SpatialPath 1):(((i,w),x),p)∈restrictedSampleLive G B↔
      renewalActualOpenAt s w∧renewalAcceptedRunTime A w (y,p)≠⊤:=by
    change renewalActualOpenAt s w∧restrictedSampleExit G B (((i,w),x),p)≠⊤↔_
    rw [hExit]
  unfold renewalIsolatedOpenTest
  by_cases ho:renewalActualOpenAt s w
  · rw [if_pos (hOpen.mpr ho)]
    change (∫⁻v,Q v∂actualNormalizedIsolatedOutput ρ ((e,((d:ℝ)*s/(d:ℝ),0)),w))=_
    rw [hDiv]
    unfold actualNormalizedIsolatedOutput
    rw [renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ hLabel]
    rw [lintegral_map hQ (renewalStateLabelRecord_measurable _ hLabel)]
    change (∫⁻v,F v∂renewalAcceptedStateKernel hA (w,y))=_
    rw [renewalAcceptedStateKernel_apply hA w y]
    let P:SpatialPath 1→RenewalReleaseState:=fun p=>renewalAcceptedRecord A w (y,p)
    have hP:Measurable P:=(renewalAcceptedRecord_measurable hA w).comp (measurable_const.prodMk measurable_id)
    have hτ:Measurable (fun p:SpatialPath 1=>renewalAcceptedRunTime A w (y,p)):=
      (renewalAcceptedRunTime_measurable hA w).comp (measurable_const.prodMk measurable_id)
    have hSet:MeasurableSet {p:SpatialPath 1|renewalAcceptedRunTime A w (y,p)≠⊤}:=
      (measurableSet_eq_fun hτ measurable_const).compl
    rw [lintegral_map hF hP,←lintegral_indicator hSet]
    apply lintegral_congr
    intro p
    by_cases hf:renewalAcceptedRunTime A w (y,p)≠⊤
    · have hL:= (hLive p).mpr ⟨ho,hf⟩
      rw [if_pos hL,indicator_of_mem hf]
      have hHit:(exitPoint .forward Ω (renewalStateST y) p).1∈A:=by
        have ht:exitTime .forward Ω (renewalStateST y) p≠⊤:=hf
        have h:= (exitTime_isLeast (renewalAcceptedDomain_open hA w) ht).1
        change exitPoint .forward Ω (renewalStateST y) p∉Ω at h
        exact not_not.mp (not_or.mp h).1
      have hL':(exitPoint .forward Ω (renewalStateST y) p).1∈G.carrier:=by rwa [hC]
      have hl:=renewalRestrictedSibling_label hρ hρ3 z.2 _ hL'
      let T:=exitPoint .forward Ω (renewalStateST y) p
      have hTime:timeValue T.2=s+(renewalAcceptedRunTime A w (y,p)).toReal:=by
        unfold T exitPoint trajectory clockTime renewalStateST
        rw [timeValue_make,timeValue_make]
        rfl
      change H ((renewalInsertClock (Fin.last n) z.1 w,(d:ℝ)*timeValue T.2,actualSpatialLabel ρ T.1),((z.1,(d:ℝ)*s),e))=_
      unfold renewalRestrictedSiblingOut renewalRestrictedSiblingIn renewalSiblingOutput restrictedSampleOutput
      change _=H ((renewalInsertClock (Fin.last n) z.1 w,
        (d:ℝ)*(s+(restrictedSampleExit G B (((i,w),x),p)).toReal),
        actualCantorChild z.2 (G.outputLabel (restrictedSampleContact G B (((i,w),x),p)).1)),
        ((z.1,(d:ℝ)*s),e))
      rw [hExit,hContact,hTime,hl]
    · have hN:(((i,w),x),p)∉restrictedSampleLive G B:=fun h=>
        hf ((hLive p).mp h).2
      rw [if_neg hN,indicator_of_notMem hf]
  · rw [if_neg (fun h=>ho (hOpen.mp h))]
    symm
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ (fun p=>if_neg (fun h=>ho ((hLive p).mp h).1))

end Caloric.Actual
