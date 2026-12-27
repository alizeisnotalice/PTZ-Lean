import Caloric.ActualRenewalAnalyticReport
import Caloric.ActualClockTimeReference
import Caloric.ActualRenewalNormalizedListBridge
import Caloric.ActualListNormalizedPhysicalIdentity

/-! The actual fixed physical renewal tail corresponds to the
primary normalized analytic L7 fixed physical joint, with the
same input OLD-clock record and complete output clock record.
All coordinate changes include the exact single time Jacobian.
The normalized-carrier equality is separately proved in
ActualRenewalPhysicalCantor. Source-only until primary compiled. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

/-- The retained active clock list reconstructed from the old
active list plus newest equals the exact Fin.lastCases list
used by the primary normalized analytic operator. -/
theorem renewalFullClock_analyticTail {n m:ℕ}(hm:m≤n)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w:RenewalPhase):
    (fun j:Fin (n-m+1)=>renewalTailClocks m (renewalNormalizedFullClock hm p g w)
      ⟨j.val,by have:=j.isLt;omega⟩)=listPhaseAssembly (g,w):=by
  funext j
  have he:=renewalTailClocks_join hm (p,renewalExtendActiveTail hm g w)
  change renewalTailClocks m (renewalPrefixTailJoin hm (p,renewalExtendActiveTail hm g w))
    ⟨j.val,by have:=j.isLt;omega⟩=_
  rw [he]
  unfold renewalExtendActiveTail listPhaseAssembly
  induction j using Fin.lastCases with
  | last =>
      have h:¬(n-m<n-m):=by omega
      simp [h]
  | cast i =>
      have h:i.val<n-m:=i.isLt
      simp [h]

/-- Fixed prefix/old retained tail/newest and fixed child label:
the true normalized physical hit law is precisely the one
used in the primary analytic L7 single-label integral. -/
theorem renewalFixedAnalyticTail_integral {n m B k:ℕ}(hm:m≤n)(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hK:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hCarrier:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ k)
    (x₀:CantorLabel k→ℝ)(p:RenewalFamily m)(g:RenewalFamily (n-m))
    (w w₀:RenewalPhase)(i:CantorLabel k)
    (H:(RenewalFamily (n+1)×(ℝ×CantorLabel k))×(RenewalOldInput n×CantorLabel k)→ℝ≥0∞)
    (hH:Measurable H):
    let d:=renewalYoungestLength B a n
    let W:=renewalNormalizedFullClock hm p g w
    let J:=renewalNormalizedLabelInput hm d K C x₀ p w₀
    let D:=actualListDomain (actualRescaledCantor ρ k)
      (normalizedListLength B (n-m+1)) (normalizedListOnset B (n-m+1)) (listPhaseAssembly (g,w))
    let hD:=actualListDomain_open (actualRescaledCantor_compact (k:=k) hρ (by linarith)).isClosed
      (normalizedListLength B (n-m+1)) (normalizedListOnset B (n-m+1)) (listPhaseAssembly (g,w))
    (∫⁻v,H (renewalAnalyticPhysicalReport ρ d (W,renewalPhysicalToReleaseState v.1),
      renewalOldInputRecord ((W,v.2),i))
      ∂actualPhysicalJointHit (renewalTailDomain_open B a W hC m)
        (volume.restrict (renewalFixedOpenTime B a W)) (renewalFixedSpatialKernel (K i) C (x₀ i) W))=
    (d:ℝ≥0∞)*∫⁻v,H (renewalNormalizedOutMap hm d p ((g,w),timeValue v.1.2,actualSpatialLabel ρ v.1.1),
      renewalNormalizedOldMap hm d p (g,v.2,i))
      ∂actualPhysicalJointHit hD (volume.restrict (renewalUnitOpenTime w)) (listFixedLocation J g i):=by
  intro d W J D hD
  let F:SpaceTime 1×ℝ→ℝ≥0∞:=fun v=>
    H (renewalAnalyticPhysicalReport ρ d (W,renewalPhysicalToReleaseState v.1),
      renewalOldInputRecord ((W,v.2),i))
  have hF:Measurable F:=hH.comp
    (((renewalAnalyticPhysicalReport_measurable hρ hρ3 d).comp
      (measurable_const.prodMk (renewalPhysicalToReleaseState_measurable.comp measurable_fst))).prodMk
      (renewalOldInputRecord_measurable.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_const)))
  let J':=actualScaledLocationKernel d (renewalFixedSpatialKernel (K i) C (x₀ i) W)
  let g':RenewalFamily (n-m+1):=fun j=>renewalTailClocks m W ⟨j.val,by have:=j.isLt;omega⟩
  let hD':=renewalTailDomain_open B ((B:ℝ≥0)^(n-m)) g' (renewalNormalizedCarrier_closed d hC) 0
  have hg':g'=listPhaseAssembly (g,w):=renewalFullClock_analyticTail hm p g w
  have hLast:g' (Fin.last (n-m))=w:=by rw [hg'];simp [listPhaseAssembly]
  have hDomain:renewalTailDomain B ((B:ℝ≥0)^(n-m)) g' (renewalNormalizedCarrier d C) 0=D:=by
    rw [hCarrier,hg']
    exact (normalizedListDomain_eq_renewalTail (l:=n-m) hB (listPhaseAssembly (g,w))
      (actualRescaledCantor ρ k)).symm
  have hJ':J'=listFixedLocation J g i:=by
    ext t S hS
    change J' t S=renewalNormalizedLabelInput hm d K C x₀ p w₀ (g,t,i) S
    exact congrArg (fun ν:Measure (Spatial 1)=>ν S)
      (renewalNormalizedSpatialInput_actual hm d (K i) (hK i) hC.measurableSet (x₀ i) p g w₀ w t).symm
  have hPhys:actualPhysicalJointHit hD'
      (volume.restrict (renewalUnitOpenTime (g' (Fin.last (n-m))))) J'=
    actualPhysicalJointHit hD (volume.restrict (renewalUnitOpenTime w)) (listFixedLocation J g i):=by
    rw [hLast,hJ']
    exact actualPhysicalJointHit_congr_domain hD' hD hDomain _ _
  have hd:=renewalYoungestLength_pos hB ha n
  have hS:√(d:ℝ)≠0:=ne_of_gt (sqrt_pos.2 hd)
  change (∫⁻v,F v∂actualPhysicalJointHit (renewalTailDomain_open B a W hC m)
      (volume.restrict (renewalFixedOpenTime B a W)) (renewalFixedSpatialKernel (K i) C (x₀ i) W))=_
  calc
    _=(d:ℝ≥0∞)*∫⁻v,F (actualParabolicDenormalize d v.1,(d:ℝ)*v.2)
      ∂actualPhysicalJointHit hD'
        (volume.restrict (renewalUnitOpenTime (g' (Fin.last (n-m))))) J':=
      renewalFixedLiveTail_normalized_integral hB ha (K i) hC (x₀ i) W hm F hF
    _=_:=by
      rw [hPhys]
      congr 1
      apply lintegral_congr
      intro v
      unfold F renewalAnalyticPhysicalReport renewalPhysicalToReleaseState
        actualParabolicDenormalize renewalNormalizedOutMap renewalOldInputRecord renewalNormalizedOldMap
      simp only [timeValue_make,smul_smul,inv_mul_cancel₀ hS,one_smul]
      rw [renewalOldPrefixJoin_agrees hm p g w]

end Caloric.Actual
