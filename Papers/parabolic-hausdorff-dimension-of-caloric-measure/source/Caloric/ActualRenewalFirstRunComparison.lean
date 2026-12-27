import Caloric.ActualRenewalComparisonSampling
import Caloric.ActualRenewalAnalyticReport
import Caloric.ActualRenewalFiniteTailKernelTest
import Caloric.ActualRecordedKernelJoint

/-! Physical newest-run to compact normalized comparison law.
This is an equality of actual finite state/output measures:
including the instant closed part and actual arbitrary sampled
location. No assumption of an abstract comparison kernel.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

theorem renewalLastTail_normalized_domain {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1)):
    let d:=renewalYoungestLength B a n
    actualParabolicNormalizedDomain d (renewalTailDomain B a w C n)=
      renewalAcceptedDomain (renewalNormalizedCarrier d C) (w (Fin.last n)):=by
  intro d
  have hd:0<(d:ℝ):=renewalYoungestLength_pos hB ha n
  have hLen:(d:ℝ)=renewalListScale B a n:=renewalYoungestLength_coe hB ha n
  ext z
  have h:actualParabolicDenormalize d z∉renewalTailDomain B a w C n↔
      z∉renewalAcceptedDomain (renewalNormalizedCarrier d C) (w (Fin.last n)):=by
    rw [renewalTailDomain_notMem_iff hB ha]
    change (√(d:ℝ)•z.1∈C∧
      ∀i:Fin (n+1),n ≤ i.val→
        ¬renewalActualOpenAt (timeValue (timeMake ((d:ℝ)*timeValue z.2))/renewalListScale B a i.val) (w i))
      ↔ ¬(√(d:ℝ)•z.1∉C∨renewalActualOpenAt (timeValue z.2) (w (Fin.last n)))
    rw [timeValue_make,not_or,not_not]
    have hTime:((d:ℝ)*timeValue z.2)/renewalListScale B a n=timeValue z.2:=by
      rw [←hLen];field_simp [hd.ne']
    constructor
    · rintro ⟨hx,hX⟩
      exact ⟨hx,by have hE:=hX (Fin.last n) (by simp);rwa [Fin.val_last,hTime] at hE⟩
    · rintro ⟨hx,hClosed⟩
      refine ⟨hx,?_⟩
      intro i hi
      have he:i=Fin.last n:=Fin.ext (by have:=i.isLt;simp only [Fin.val_last];omega)
      subst i
      rw [Fin.val_last,hTime]
      exact hClosed
  simpa only [actualParabolicNormalizedDomain,mem_preimage,not_not] using not_congr h

theorem actualNormalizedCompactOutput_physical {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsClosed C)
    (hNorm:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ (k+1))
    (e:Fin (k+1)→Bool)(s:RenewalReleaseState)
    (hx:(renewalNormalizedState (renewalYoungestLength B a n) s).2∈actualSpatialGroup ρ e):
    let d:=renewalYoungestLength B a n
    Measure.map (fun z=>(timeValue z.2/(d:ℝ),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•z.1)))
      (actualPhysicalHitKernel (renewalTailDomain_open B a w hC n) (renewalStateST s))=
      actualNormalizedCompactOutput hρ (by linarith)
        ((e,renewalNormalizedState d s),w (Fin.last n)):=by
  intro d
  let A:=actualRescaledCantor ρ (k+1)
  let I:=Fin (k+1)→Bool
  let p:=w (Fin.last n)
  let ss:=renewalNormalizedState d s
  have hρ1:ρ<1:=by linarith
  have hA:IsClosed A:=(actualRescaledCantor_compact hρ hρ1).isClosed
  have hd:=renewalYoungestLength_pos hB ha n
  let R:SpaceTime 1→ℝ×I:=fun z=>(timeValue z.2,actualSpatialLabel ρ z.1)
  have hR:Measurable R:=(continuous_timeValue.measurable.comp measurable_snd).prodMk
    ((actualSpatialLabel_measurable hρ hρ3).comp measurable_fst)
  have hPhys:Measurable (actualParabolicNormalize (n:=1) d):=(actualParabolicNormalize_continuous d).measurable
  have hRcomp:R∘actualParabolicNormalize d=
      (fun z:SpaceTime 1=>(timeValue z.2/(d:ℝ),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•z.1))):=by
    funext z
    simp [R,actualParabolicNormalize,timeValue_make]
  rw [←hRcomp,←Measure.map_map hR hPhys]
  have hScale:=actualPhysicalHitKernel_parabolic_scale hd (renewalTailDomain_open B a w hC n) (renewalStateST s)
  rw [hScale]
  have hdEq:actualParabolicNormalizedDomain d (renewalTailDomain B a w C n)=renewalAcceptedDomain A p:=
    (renewalLastTail_normalized_domain hB ha w C).trans (congrArg (fun x=>renewalAcceptedDomain x p) hNorm)
  have hk (U V:Set (SpaceTime 1))(hU:IsOpen U)(hV:IsOpen V)(hUV:U=V)(z:SpaceTime 1):
      actualPhysicalHitKernel hU z=actualPhysicalHitKernel hV z:=by subst V;rfl
  rw [hk _ _ _ (renewalAcceptedDomain_open hA p) hdEq]
  have hStart:actualParabolicNormalize d (renewalStateST s)=renewalStateST ss:=by
    simp [actualParabolicNormalize,renewalStateST,ss,renewalNormalizedState,timeValue_make]
  rw [hStart,←renewalAcceptedStateKernel_physical_hit hA p ss,
    Measure.map_map hR renewalStateST_measurable]
  have hReport:R∘renewalStateST=renewalStateLabelRecord (actualSpatialLabel (k:=k+1) ρ):=by
    funext z
    simp [R,renewalStateST,renewalStateLabelRecord,timeValue_make]
  rw [hReport]
  have hClamp:actualNormalizedCompactStart ρ e ss=ss:=by
    change (ss.1,actualNormalizedGroupClamp ρ e ss.2)=ss
    rw [actualNormalizedGroupClamp,if_pos hx]
  unfold actualNormalizedCompactOutput
  rw [renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ (actualSpatialLabel_measurable hρ hρ3)]
  change _=Measure.map _ (renewalAcceptedStateKernel hA (p,actualNormalizedCompactStart ρ e ss))
  rw [hClamp]

end Caloric.Actual
