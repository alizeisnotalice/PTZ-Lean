import Caloric.ActualRenewalNestedList

/-! Genuine sampled continuation after the previous contact.
Changing the conditional uniform retraction from a subgroup to a
larger carrier of the same probability law does not alter its
joint law with time. An actual pre-hit grouped time/location
distribution is thereby restored as physical states. The new
full-list Brownian experiment from this state is exactly the
actual next physical hit bind, on the finite carrier. This
provides the manuscript's actual Prop2 transition, not a proxy.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1050000

/-- Carrier change is a genuine probability-law identity even for
singular conditional locations, jointly with the input time. -/
theorem renewalKernelGroupQuantile_joint_carrier {W:Type*}[MeasurableSpace W]
    (κ:Kernel (W×ℝ) ℝ)[IsMarkovKernel κ](w:W)(μ:Measure ℝ)
    {G G':Set ℝ}(hG:MeasurableSet G)(hG':MeasurableSet G')(x₀:ℝ)
    (hS:∀t,κ (w,t) Gᶜ=0)(hS':∀t,κ (w,t) G'ᶜ=0):
    Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile κ G x₀ ((w,v.1),v.2)))
        (μ.prod renewalUnitUniform)=
    Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile κ G' x₀ ((w,v.1),v.2)))
        (μ.prod renewalUnitUniform):=by
  let Q (S:Set ℝ):ℝ×ℝ→ℝ×ℝ:=fun v=>
    (v.1,renewalKernelGroupQuantile κ S x₀ ((w,v.1),v.2))
  have hQ (S:Set ℝ)(hS:MeasurableSet S):Measurable (Q S):=measurable_fst.prodMk
    ((renewalKernelGroupQuantile_measurable κ hS x₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  change Measure.map (Q G) (μ.prod renewalUnitUniform)=Measure.map (Q G') (μ.prod renewalUnitUniform)
  ext A hA
  rw [Measure.map_apply (hQ G hG) hA,Measure.map_apply (hQ G' hG') hA,
    Measure.prod_apply ((hQ G hG) hA),Measure.prod_apply ((hQ G' hG') hA)]
  apply lintegral_congr
  intro t
  have hB:MeasurableSet (Prod.mk t ⁻¹' A):=(measurable_const.prodMk measurable_id) hA
  have hLaw (S:Set ℝ)(hS₀:MeasurableSet S)(hs:κ (w,t) Sᶜ=0):
      renewalUnitUniform (Prod.mk t ⁻¹' Q S ⁻¹' A)=κ (w,t) (Prod.mk t ⁻¹' A):=by
    have hF:Measurable (fun u=>renewalKernelGroupQuantile κ S x₀ ((w,t),u)):=
      (renewalKernelGroupQuantile_measurable κ hS₀ x₀).comp (measurable_const.prodMk measurable_id)
    have hEq:=congrArg (fun ν:Measure ℝ=>ν (Prod.mk t ⁻¹' A))
      (renewalKernelGroupQuantile_law κ hS₀ x₀ (w,t) hs)
    rw [Measure.map_apply hF hB] at hEq
    exact hEq
  exact (hLaw G hG (hS t)).trans (hLaw G' hG' (hS' t)).symm

def renewalReportLift (v:ℝ×ℝ):SpaceTime 1:=(renewalScalarPoint v.2,timeMake v.1)
theorem renewalReportLift_measurable:Measurable renewalReportLift:=
  (renewalScalarPoint_continuous.measurable.comp measurable_snd).prodMk
    (continuous_timeMake.measurable.comp measurable_fst)

def renewalScalarReportCoord (x:Spatial 1):ℝ:=x 0
theorem renewalScalarReportCoord_measurable:Measurable renewalScalarReportCoord:=
  (PiLp.continuous_apply 2 _ 0).measurable

theorem renewalReportLift_report_inverse:
    renewalReportLift∘renewalPhysicalReport renewalScalarReportCoord=id:=by
  funext z
  apply Prod.ext
  · ext j
    fin_cases j
    rfl
  · simp [renewalReportLift,renewalPhysicalReport]

/-- Actual restored incoming physical state from a larger
carrier C containing the conditioned subgroup G. The location
sampler is exactly that used in the Lemma9 experiment. -/
theorem renewalMixedPrevious_state_law {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (L:Spatial 1→ℝ)(hL:Measurable L)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(hGC:G⊆renewalScalarCarrier C){x₀:ℝ}(hx₀:x₀∈G)
    (w:RenewalFamily (n+2))
    (hAC:(renewalMixedHitKernel hB ha hC 0 L η (renewalForgetNewest w)).fst≪(volume:Measure ℝ)):
    let r:Fin (n+2)→ℝ:=fun i=>renewalListScale B a i.val
    let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 L η hG
    let f:=renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
    let X:ℝ×ℝ→SpaceTime 1:=fun v=>
      renewalReportLift (v.1,renewalKernelGroupQuantile K (renewalScalarCarrier C) x₀ ((w,v.1),v.2))
    Measure.map X ((volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform)=
      Measure.map renewalReportLift (κ (renewalForgetNewest w)):=by
  intro r κ f K
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  intro X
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
  change Measure.map (renewalReportLift∘Q) (μ.prod renewalUnitUniform)=_
  rw [←Measure.map_map renewalReportLift_measurable hQ]
  have hEq:=renewalKernelGroupQuantile_joint_carrier K w μ hC' hG x₀ hS' hS
  rw [show Measure.map Q (μ.prod renewalUnitUniform)=
      Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2)))
        (μ.prod renewalUnitUniform) from hEq]
  rw [renewalMixedPrevious_joint_law hB ha hC L hL η hG hx₀ w hAC]

/-- Any physical state sampled by a measurable map X and fresh
path independent of that sample has exact hit kernel bind law,
with true finite hit carrier. -/
theorem actualSampledPhysicalHit_bind {A:Type*}[MeasurableSpace A]{n:ℕ}
    (μ:Measure A)(X:A→SpaceTime n)(hX:Measurable X)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    let Q:A×SpatialPath n→PhysicalExitInput n:=fun v=>(X v.1,v.2)
    (Measure.map X μ).bind (actualPhysicalHitKernel hΩ)=
      Measure.map (actualPhysicalExitRecord Ω∘Q)
        ((μ.prod (wienerMeasure n)).restrict (Q ⁻¹' actualPhysicalExitSuccess Ω)):=by
  intro Q
  have hQ:Measurable Q:=(hX.comp measurable_fst).prodMk measurable_snd
  have hMap:Measure.map Q (μ.prod (wienerMeasure n))=(Measure.map X μ).prod (wienerMeasure n):=by
    change Measure.map (Prod.map X id) (μ.prod (wienerMeasure n))=_
    rw [←Measure.map_prod_map μ (wienerMeasure n) hX measurable_id,Measure.map_id]
  rw [actualPhysicalHitKernel_bind_map hΩ,←hMap,
    Measure.restrict_map hQ (actualPhysicalExitSuccess_measurable hΩ),
    Measure.map_map (actualPhysicalExitRecord_measurable hΩ) hQ]

/-- Previous group-restricted *physical* hitting measure is exactly
the lifted previous report. Scalar reporting is invertible in
the original one-dimensional physical space. -/
theorem renewalMixedPrevious_group_physical {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(g:RenewalFamily (n+1)):
    let D:=renewalTailDomain B a g C 0
    let hD:=renewalTailDomain_open B a g hC 0
    Measure.map renewalReportLift
      (renewalMixedGroupedHitKernel hB ha hC 0 renewalScalarReportCoord η hG g)=
      (η.bind (actualPhysicalHitKernel hD)).restrict {z|renewalScalarReportCoord z.1∈G}:=by
  intro D hD
  let Q:=renewalPhysicalReport renewalScalarReportCoord
  have hQ:=renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable
  rw [renewalMixedGroupedHitKernel,Kernel.restrict_apply,
    renewalMixedHitKernel_physical_bind hB ha hC 0 renewalScalarReportCoord
      renewalScalarReportCoord_measurable η g]
  change Measure.map renewalReportLift ((Measure.map Q (η.bind (actualPhysicalHitKernel hD))).restrict (univ×ˢ G))=_
  rw [Measure.restrict_map hQ (MeasurableSet.univ.prod hG),
    Measure.map_map renewalReportLift_measurable hQ,
    renewalReportLift_report_inverse,Measure.map_id]
  congr 1
  ext z
  simp [Q,renewalPhysicalReport]

/-- This is the actual terminal time/location projection of the
same finite-list experiment used to define Lemma9's correction
subkernels. -/
def renewalExperimentScalarReport {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)
    (v:RenewalExperiment n):ℝ×ℝ:=
  let H:=renewalExperimentRecord B a K C x₀ 0 v
  (H.2.1,renewalScalarReportCoord H.2.2)

theorem renewalExperimentScalarReport_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ):
    Measurable (renewalExperimentScalarReport B a K C x₀):=
  let h:=renewalExperimentRecord_measurable hB ha K hC x₀ 0
  h.snd.fst.prodMk (renewalScalarReportCoord_measurable.comp h.snd.snd)

/-- Exact original grouped previous physical law retained and then
continued by an actual independent Wiener path, versus the
conditional-location experiment with true adapted time density.
The equality is of the full reported finite output measure, not
merely mass or an upper bound. Per fixed clock environment, only
AC of the actual previous unrestricted time marginal is needed. -/
theorem renewalMixedPrevious_experiment_bind {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(hGC:G⊆renewalScalarCarrier C){x₀:ℝ}(hx₀:x₀∈G)
    (w:RenewalFamily (n+2))
    (hAC:(renewalMixedHitKernel hB ha hC 0 renewalScalarReportCoord η
      (renewalForgetNewest w)).fst≪(volume:Measure ℝ)):
    let r:Fin (n+2)→ℝ:=fun i=>renewalListScale B a i.val
    let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 renewalScalarReportCoord η hG
    let f:=renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
    let V:(ℝ×ℝ)×SpatialPath 1→ RenewalExperiment (n+1):=fun v=>(w,v.1.1,v.1.2,v.2)
    let E:Set ((ℝ×ℝ)×SpatialPath 1):={v|renewalExperimentElapsed B a K C x₀ 0 (V v)≠⊤}
    let μ:Measure (ℝ×ℝ):=(volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform
    let D:=renewalTailDomain B a (renewalForgetNewest w) C 0
    let Ω:=renewalTailDomain B a w C 0
    let hD:=renewalTailDomain_open B a (renewalForgetNewest w) hC 0
    let hΩ:=renewalTailDomain_open B a w hC 0
    Measure.map (renewalExperimentScalarReport B a K C x₀∘V)
        ((μ.prod (wienerMeasure 1)).restrict E)=
      Measure.map (renewalPhysicalReport renewalScalarReportCoord)
       (((η.bind (actualPhysicalHitKernel hD)).restrict
            {z|renewalScalarReportCoord z.1∈G}).bind (actualPhysicalHitKernel hΩ)):=by
  intro r κ f K
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  intro V E μ D Ω hD hΩ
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
    renewalMixedPrevious_state_law hB ha hC renewalScalarReportCoord
      renewalScalarReportCoord_measurable η hG hGC hx₀ w hAC
  have hPhys:Measure.map renewalReportLift (κ (renewalForgetNewest w))=
      (η.bind (actualPhysicalHitKernel hD)).restrict {z|renewalScalarReportCoord z.1∈G}:=
    renewalMixedPrevious_group_physical hB ha hC η hG (renewalForgetNewest w)
  have hPMeas:=renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable
  rw [hGate,hRec,←Measure.map_map hPMeas ((actualPhysicalExitRecord_measurable hΩ).comp hQ),
    ←actualSampledPhysicalHit_bind μ X hX hΩ,hState,hPhys]

end Caloric.Actual
