import Caloric.ActualRenewalComparisonSupport

/-! Exact physical first-run joint equals the normalized compact
comparison joint on old data, independent newest phase, and true
sampled location. Includes closed-start atoms and arbitrary
measurable nonnegative tests of both input and output records.
No energy estimate or TV premise in this equality. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

theorem renewalComparisonCompactJoint_test {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hInd:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hNorm:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ (k+1))
    (x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)(hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hGroup:∀i x,x∈G i→(√(renewalYoungestLength B a n:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i)
    (H:(RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool)))×(RenewalOldInput n×(Fin (k+1)→Bool))→ℝ≥0∞)
    (hH:Measurable H):
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k+1) ρ d
    let T:=actualJointInputMap (renewalAggregateJointFirstRun (B:=B) a K C x₀ L) renewalOldInputRecord
    let V:=actualRecordedKernelJoint (renewalComparisonSampleLaw n k)
      (renewalComparisonCompactKernel d hρ (by linarith) K hC x₀ w₀)
      (renewalComparisonOutRecord d) renewalComparisonInRecord
    (∫⁻z,H z∂T)=(∫⁻z,H z∂V):=by
  classical
  intro d L T V
  let I:=Fin (k+1)→Bool
  let O:=RenewalFamily (n+1)×(ℝ×I)
  let J:=RenewalOldInput n×I
  have hρ1:ρ<1:=by linarith
  have hd:0<(d:ℝ):=renewalYoungestLength_pos hB ha n
  have hL:Measurable L:=renewalAnalyticPhysicalReport_measurable hρ hρ3 d
  let A:O×(RenewalIncomingParam n×I)→O×J:=fun v=>(v.1,renewalOldInputRecord v.2)
  have hA:Measurable A:=measurable_fst.prodMk (renewalOldInputRecord_measurable.comp measurable_snd)
  let F:RenewalExperiment n×I→ℝ≥0∞:=fun v=>
    if v.1∈renewalExperimentFiniteTail B a (K v.2) C (x₀ v.2) n then
      H (L (renewalExperimentRecord B a (K v.2) C (x₀ v.2) n v.1),renewalOldInputRecord (renewalExperimentParam v.1,v.2))
    else 0
  have hF:Measurable F:=by
    apply measurable_from_prod_countable_left
    intro i
    have hR:Measurable (fun v:RenewalExperiment n=>
      (L (renewalExperimentRecord B a (K i) C (x₀ i) n v),renewalOldInputRecord (renewalExperimentParam v,i))):=
      (hL.comp (renewalExperimentRecord_measurable hB ha (K i) hC (x₀ i) n)).prodMk
      (renewalOldInputRecord_measurable.comp ((renewalExperimentParam_measurable n).prodMk measurable_const))
    exact Measurable.ite (renewalExperimentFiniteTail_measurable hB ha (K i) hC (x₀ i) n)
      (hH.comp hR) measurable_const
  have hTest:(∫⁻z,H z∂T)=∑'i:I,∫⁻v,F (v,i)∂renewalExperimentLaw n:=by
    change (∫⁻z,H z∂Measure.map A (renewalAggregateJointFirstRun (B:=B) a K C x₀ L))=_
    rw [lintegral_map hH hA]
    unfold renewalAggregateJointFirstRun
    rw [lintegral_sum_measure]
    congr 1
    funext i
    let E:=renewalExperimentFiniteTail B a (K i) C (x₀ i) n
    let P:RenewalExperiment n→O×(RenewalIncomingParam n×I):=
      fun v=>(L (renewalExperimentRecord B a (K i) C (x₀ i) n v),(renewalExperimentParam v,i))
    have hP:Measurable P:=(hL.comp (renewalExperimentRecord_measurable hB ha (K i) hC (x₀ i) n)).prodMk
      ((renewalExperimentParam_measurable n).prodMk measurable_const)
    have hE:=renewalExperimentFiniteTail_measurable hB ha (K i) hC (x₀ i) n
    change (∫⁻z,H (A z)∂Measure.map P ((renewalExperimentLaw n).restrict E))=_
    have hm:Measurable (fun z=>H (A z)):=hH.comp hA
    rw [lintegral_map hm hP,←lintegral_indicator hE]
    apply lintegral_congr
    intro v
    by_cases hv:v∈E
    · rw [indicator_of_mem hv]
      change _=if v∈E then _ else _
      rw [if_pos hv]
    · rw [indicator_of_notMem hv]
      change _=if v∈E then _ else _
      rw [if_neg hv]
  rw [hTest,renewalComparison_experiment_lintegral F hF]
  change _=∫⁻z,H z∂actualRecordedKernelJoint (renewalComparisonSampleLaw n k)
    (renewalComparisonCompactKernel d hρ hρ1 K hC x₀ w₀) (renewalComparisonOutRecord d) renewalComparisonInRecord
  rw [actualRecordedKernelJoint_test _ _ _ _ (renewalComparisonOutRecord_measurable d) renewalComparisonInRecord_measurable _ hH]
  have hGood:=renewalComparisonSample_group_ae d K hC x₀ w₀ hρ hρ1 G hG hGC hKS hGroup
  apply lintegral_congr_ae
  filter_upwards [hGood] with v hv
  let i:=v.1.1.2
  let t:=v.1.1.1.2
  let w:RenewalFamily (n+1):=(renewalComparisonParam v).1.1
  let x:=renewalScalarPoint (renewalComparisonRawScalar K C x₀ w₀ v.1)
  let s:RenewalReleaseState:=(t,x)
  let z:SpaceTime 1:=renewalStateST s
  let D:=renewalTailDomain B a w C n
  have hw:w (Fin.last n)=v.2:=renewalRestoreInput_newest v.1.1 v.2
  have hRaw:renewalScalarPoint (renewalKernelGroupQuantile (K i) (renewalScalarCarrier C) (x₀ i) ((w,t),v.1.2))=x:=by
    exact congrArg renewalScalarPoint (renewalComparisonRawScalar_independent K hInd C x₀ v.2 w₀ v.1)
  have hState:renewalComparisonSampleState d K C x₀ w₀ v=((i,renewalNormalizedState d s),w (Fin.last n)):=by
    change ((i,renewalNormalizedState d s),v.2)=_
    rw [hw]
  have hx:(renewalNormalizedState d s).2∈actualSpatialGroup ρ i:=hv
  have hOld:renewalOldInputRecord (renewalComparisonParam v)=renewalComparisonInRecord v:=
    renewalRestoreInput_project v.1.1 v.2
  have hKern:=actualNormalizedCompactOutput_physical hB ha hρ hρ3 w hC hNorm i s hx
  let N:SpaceTime 1→ℝ×I:=fun y=>(timeValue y.2/(d:ℝ),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•y.1))
  have hSm:Measurable (fun y:SpaceTime 1=>(√(d:ℝ))⁻¹•y.1):=(continuous_id.const_smul ((√(d:ℝ))⁻¹)).measurable.comp measurable_fst
  have hN:Measurable N:=((continuous_timeValue.measurable.comp measurable_snd).div_const _).prodMk
    ((actualSpatialLabel_measurable hρ hρ3).comp hSm)
  change Measure.map N (actualPhysicalHitKernel (renewalTailDomain_open B a w hC n) z)=_ at hKern
  have hKern':renewalComparisonCompactKernel d hρ hρ1 K hC x₀ w₀ v=
      Measure.map N (actualPhysicalHitKernel (renewalTailDomain_open B a w hC n) z):=by
    change actualNormalizedCompactOutput hρ hρ1 (renewalComparisonSampleState d K C x₀ w₀ v)=_
    rw [hState]
    exact hKern.symm
  rw [hKern']
  let U:ℝ×I→ℝ≥0∞:=fun y=>H (renewalComparisonOutRecord d (v,y),renewalComparisonInRecord v)
  have hU:Measurable U:=hH.comp (((renewalComparisonOutRecord_measurable d).comp
    (measurable_const.prodMk measurable_id)).prodMk measurable_const)
  change _=∫⁻y,U y∂Measure.map N (actualPhysicalHitKernel (renewalTailDomain_open B a w hC n) z)
  rw [lintegral_map hU hN]
  have hUN:Measurable (fun y=>U (N y)):=hU.comp hN
  rw [actualPhysicalHitKernel_test _ _ _ hUN]
  apply lintegral_congr
  intro p
  let e:RenewalExperiment n:=(w,t,v.1.2,p)
  have hRest:renewalComparisonRestoreExperiment (v,p)=(e,i):=rfl
  have hTau:renewalExperimentElapsed B a (K i) C (x₀ i) n e=exitTime .forward D z p:=by
    unfold renewalExperimentElapsed renewalTailRunTime
    change exitTime .forward D
      (renewalScalarPoint (renewalKernelGroupQuantile (K i) (renewalScalarCarrier C) (x₀ i) ((w,t),v.1.2)),timeMake t) p=_
    rw [hRaw]
    rfl
  rw [hRest]
  by_cases h:exitTime .forward D z p≠⊤
  · have hFIn:e∈renewalExperimentFiniteTail B a (K i) C (x₀ i) n:=by change renewalExperimentElapsed B a (K i) C (x₀ i) n e≠⊤;rwa [hTau]
    change (if e∈renewalExperimentFiniteTail B a (K i) C (x₀ i) n then _ else _)=_
    rw [if_pos hFIn,if_pos h]
    have hRecord:=renewalExperimentRecord_physical B a (K i) C (x₀ i) n e
    change renewalReportPhysicalState (renewalExperimentRecord B a (K i) C (x₀ i) n e).2=
      actualPhysicalExitRecord D ((renewalScalarPoint
        (renewalKernelGroupQuantile (K i) (renewalScalarCarrier C) (x₀ i) ((w,t),v.1.2)),timeMake t),p) at hRecord
    rw [hRaw] at hRecord
    change _=actualPhysicalExitRecord D (z,p) at hRecord
    have hStateEq:(timeValue (actualPhysicalExitRecord D (z,p)).2,(actualPhysicalExitRecord D (z,p)).1)=
        (renewalExperimentRecord B a (K i) C (x₀ i) n e).2:=by
      rw [←hRecord]
      simp [renewalReportPhysicalState]
    have hOut:renewalComparisonOutRecord d (v,N (actualPhysicalExitRecord D (z,p)))=
        L (renewalExperimentRecord B a (K i) C (x₀ i) n e):=by
      let y:=actualPhysicalExitRecord D (z,p)
      change (w,(d:ℝ)*(timeValue y.2/(d:ℝ)),actualSpatialLabel ρ ((√(d:ℝ))⁻¹•y.1))=_
      rw [show (d:ℝ)*(timeValue y.2/(d:ℝ))=timeValue y.2 by field_simp [hd.ne']]
      have he:L (w,(timeValue y.2,y.1))=L (renewalExperimentRecord B a (K i) C (x₀ i) n e):=by
        rw [hStateEq]
        rfl
      exact he
    have hIn:renewalOldInputRecord (renewalExperimentParam e,i)=renewalComparisonInRecord v:=hOld
    change H (L (renewalExperimentRecord B a (K i) C (x₀ i) n e),renewalOldInputRecord (renewalExperimentParam e,i))=
      U (N (actualPhysicalExitRecord D (z,p)))
    unfold U
    rw [hOut,hIn]
  · have hFNot:e∉renewalExperimentFiniteTail B a (K i) C (x₀ i) n:=by
      change ¬renewalExperimentElapsed B a (K i) C (x₀ i) n e≠⊤
      rwa [hTau]
    change (if e∈renewalExperimentFiniteTail B a (K i) C (x₀ i) n then _ else _)=_
    rw [if_neg hFNot,if_neg h]

theorem renewalComparisonCompactJoint_eq {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hInd:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hNorm:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ (k+1))
    (x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)(hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hGroup:∀i x,x∈G i→(√(renewalYoungestLength B a n:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i)
:
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k+1) ρ d
    actualJointInputMap (renewalAggregateJointFirstRun (B:=B) a K C x₀ L) renewalOldInputRecord=
      actualRecordedKernelJoint (renewalComparisonSampleLaw n k)
        (renewalComparisonCompactKernel d hρ (by linarith) K hC x₀ w₀)
        (renewalComparisonOutRecord d) renewalComparisonInRecord:=by
  intro d L
  ext S hS
  let H:=S.indicator (fun _=>(1:ℝ≥0∞))
  have hH:Measurable H:=measurable_const.indicator hS
  have h:=renewalComparisonCompactJoint_test hB ha hρ hρ3 K hInd hC hNorm x₀ w₀ G hG hGC hKS hGroup H hH
  dsimp only at h
  unfold H at h
  rw [lintegral_indicator hS,lintegral_indicator hS,lintegral_const,lintegral_const,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,one_mul,one_mul] at h
  exact h

end Caloric.Actual
