import Caloric.ActualRenewalStaticBase

/-! True stage-zero group restoration using the canonical left
density and conditional location law, followed by the actual
single newest-clock Wiener first-hit experiment. There are zero
older clock coordinates; hence older closed support is vacuous,
not an extra condition on a phantom independent clock. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1050000

theorem actualStaticPrevious_state_law {B:ℕ}{a:ℝ≥0}
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(hGC:G⊆renewalScalarCarrier C){x₀:ℝ}(hx₀:x₀∈G)
    (w:RenewalFamily 1)(hAC:(actualStaticBaseScalar hC η).fst≪(volume:Measure ℝ)):
    let r:Fin 1→ℝ:=fun i=>renewalListScale B a i.val
    let κ:=actualStaticBaseGrouped hC η G
    let f:=renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    let X:ℝ×ℝ→SpaceTime 1:=fun v=>renewalReportLift
      (v.1,renewalKernelGroupQuantile K (renewalScalarCarrier C) x₀ ((w,v.1),v.2))
    Measure.map X ((volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform)=
      Measure.map renewalReportLift (κ (renewalForgetNewest w)):=by
  intro r κ f K X
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  let μ:=volume.withDensity (fun t=>f (w,t))
  let C':Set ℝ:=renewalScalarCarrier C
  have hC':MeasurableSet C':=renewalScalarCarrier_measurable hC.measurableSet
  have hS:∀t,K (w,t) Gᶜ=0:=by
    intro t
    have h1:K (w,t) G=1:=by
      change renewalOlderLocationKernel κ G x₀ (w,t) G=1
      rw [renewalOlderLocationKernel,Kernel.comap_apply]
      exact renewalGroupLocation_support κ hG hx₀ _
    rw [measure_compl hG (by finiteness),h1,measure_univ,tsub_self]
  have hS':∀t,K (w,t) C'ᶜ=0:=fun t=>
    measure_mono_null (compl_subset_compl.mpr hGC) (hS t)
  let Q:ℝ×ℝ→ℝ×ℝ:=fun v=>(v.1,renewalKernelGroupQuantile K C' x₀ ((w,v.1),v.2))
  have hQ:Measurable Q:=measurable_fst.prodMk
    ((renewalKernelGroupQuantile_measurable K hC' x₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hν:(κ (renewalForgetNewest w)).fst≪(volume:Measure ℝ):=
    actualStaticBaseGrouped_time_ac hC η hAC G (renewalForgetNewest w)
  have hClosed:∀ᵐt∂(κ (renewalForgetNewest w)).fst,renewalOlderAllClosed r (w,t):=by
    apply ae_of_all _
    intro t i
    exact Fin.elim0 i
  change Measure.map (renewalReportLift∘Q) (μ.prod renewalUnitUniform)=_
  rw [←Measure.map_map renewalReportLift_measurable hQ]
  have hEq:=renewalKernelGroupQuantile_joint_carrier K w μ hC' hG x₀ hS' hS
  rw [show Measure.map Q (μ.prod renewalUnitUniform)=
      Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2)))
        (μ.prod renewalUnitUniform) from hEq]
  rw [renewalOlderInput_joint_law r κ w hν hClosed hG hx₀
    (actualStaticBaseGrouped_support hC η hG (renewalForgetNewest w))]

theorem actualStaticPrevious_experiment_bind {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(hGC:G⊆renewalScalarCarrier C){x₀:ℝ}(hx₀:x₀∈G)
    (w:RenewalFamily 1)(hAC:(actualStaticBaseScalar hC η).fst≪(volume:Measure ℝ)):
    let r:Fin 1→ℝ:=fun i=>renewalListScale B a i.val
    let κ:=actualStaticBaseGrouped hC η G
    let f:=renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    renewalFixedExperimentOutput B a K C x₀ f w=
      Measure.map (renewalPhysicalReport renewalScalarReportCoord)
      (((actualStaticBaseHit hC η).restrict {z|renewalScalarReportCoord z.1∈G}).bind
        (actualPhysicalHitKernel (renewalTailDomain_open B a w hC 0))):=by
  intro r κ f K
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  let V:(ℝ×ℝ)×SpatialPath 1→RenewalExperiment 0:=fun v=>(w,v.1.1,v.1.2,v.2)
  let E:Set ((ℝ×ℝ)×SpatialPath 1):={v|renewalExperimentElapsed B a K C x₀ 0 (V v)≠⊤}
  let μ:Measure (ℝ×ℝ):=(volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform
  let Ω:=renewalTailDomain B a w C 0
  let hΩ:=renewalTailDomain_open B a w hC 0
  change Measure.map (renewalExperimentScalarReport B a K C x₀∘V)
    ((μ.prod (wienerMeasure 1)).restrict E)=_
  let C':Set ℝ:=renewalScalarCarrier C
  let X:ℝ×ℝ→SpaceTime 1:=fun v=>renewalReportLift
    (v.1,renewalKernelGroupQuantile K C' x₀ ((w,v.1),v.2))
  have hC':MeasurableSet C':=renewalScalarCarrier_measurable hC.measurableSet
  have hX:Measurable X:=renewalReportLift_measurable.comp (measurable_fst.prodMk
    ((renewalKernelGroupQuantile_measurable K hC' x₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  let Q:(ℝ×ℝ)×SpatialPath 1→PhysicalExitInput 1:=fun v=>(X v.1,v.2)
  have hQ:Measurable Q:=(hX.comp measurable_fst).prodMk measurable_snd
  have hGate:E=Q ⁻¹' actualPhysicalExitSuccess Ω:=by
    ext v
    rfl
  have hRec:renewalExperimentScalarReport B a K C x₀∘V=
    renewalPhysicalReport renewalScalarReportCoord∘(actualPhysicalExitRecord Ω∘Q):=by
    funext v
    apply Prod.ext
    · let τ:=renewalExperimentElapsed B a K C x₀ 0 (V v)
      have hT:exitTime .forward Ω (X v.1) v.2=τ:=rfl
      have hTime:timeValue (X v.1).2=v.1.1:=by simp [X,renewalReportLift,timeValue_make]
      change v.1.1+τ.toReal=
        timeValue (trajectory .forward (X v.1) v.2 (exitTime .forward Ω (X v.1) v.2).toNNReal).2
      rw [hT]
      simp [trajectory,clockTime,timeValue_make,hTime]
      rfl
    · rfl
  have hState:Measure.map X μ=Measure.map renewalReportLift (κ (renewalForgetNewest w)):=
    actualStaticPrevious_state_law hC η hG hGC hx₀ w hAC
  have hPhys:Measure.map renewalReportLift (κ (renewalForgetNewest w))=
      (actualStaticBaseHit hC η).restrict {z|renewalScalarReportCoord z.1∈G}:=
    actualStaticBaseGrouped_physical hC η hG (renewalForgetNewest w)
  have hPMeas:=renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable
  rw [hGate,hRec,←Measure.map_map hPMeas ((actualPhysicalExitRecord_measurable hΩ).comp hQ),
    ←actualSampledPhysicalHit_bind μ X hX hΩ,hState,hPhys]

theorem actualStaticPrevious_experiment_sum {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w:RenewalFamily 1)
    {I:Type*}[Countable I](G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i)
    (hGC:∀i,G i⊆renewalScalarCarrier C)(x₀:I→ℝ)(hx₀:∀i,x₀ i∈G i)
    (hAC:(actualStaticBaseScalar hC.isClosed η).fst≪(volume:Measure ℝ)):
    let r:Fin 1→ℝ:=fun i=>renewalListScale B a i.val
    let κ(j:I):=actualStaticBaseGrouped hC.isClosed η (G j)
    let f(j:I):=renewalOlderInputDensity r (κ j)
    let K(j:I):=renewalOlderLocationKernel (κ j) (G j) (x₀ j)
    Measure.sum (fun i=>renewalFixedExperimentOutput B a (K i) C (x₀ i) (f i) w)=
      renewalMixedHitKernel hB ha hC.isClosed 0 renewalScalarReportCoord η w:=by
  intro r κ f K
  let Ω:=renewalTailDomain B a w C 0
  let hΩ:=renewalTailDomain_open B a w hC.isClosed 0
  have he:∀i,renewalFixedExperimentOutput B a (K i) C (x₀ i) (f i) w=
      Measure.map (renewalPhysicalReport renewalScalarReportCoord)
        (((actualStaticBaseHit hC.isClosed η).restrict {z|renewalScalarReportCoord z.1∈G i}).bind
          (actualPhysicalHitKernel hΩ)):=fun i=>
    actualStaticPrevious_experiment_bind hB ha hC.isClosed η (hG i) (hGC i) (hx₀ i) w hAC
  simp_rw [he]
  let L:SpaceTime 1→ℝ:=renewalScalarReportCoord∘Prod.fst
  let E(i:I):Set (SpaceTime 1):=L ⁻¹' G i
  have hL:Measurable L:=renewalScalarReportCoord_measurable.comp measurable_fst
  have hE:∀i,MeasurableSet (E i):=fun i=>hL (hG i)
  have hGet:Pairwise (Disjoint on E):=fun i j hij=>Disjoint.preimage _ (hDis hij)
  have hSupp:=actualStaticBaseHit_support hC.isClosed η
  have hCov:∀ᵐz∂actualStaticBaseHit hC.isClosed η,z∈⋃i,E i:=by
    filter_upwards [hSupp] with z hz
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (hCover (renewalScalarReportCoord_mem_carrier hz))
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  calc
    _=Measure.map (renewalPhysicalReport renewalScalarReportCoord)
      ((actualStaticBaseHit hC.isClosed η).bind (actualPhysicalHitKernel hΩ)):=
      actualGroupedPhysical_bind_sum _ E hE hGet hCov (actualPhysicalHitKernel hΩ) _
        (renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable)
    _=_:=actualStaticBase_to_firstLevel hB ha hC hCn η w

end Caloric.Actual
