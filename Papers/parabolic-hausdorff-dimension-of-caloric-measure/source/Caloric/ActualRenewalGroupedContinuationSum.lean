import Caloric.ActualRenewalSampledContinuation

/-! Exact original group partition sum of previous-to-new physical
hit kernels. The previous true contact measure is carried by the
actual closed spatial C. Disjoint measurable group restrictions
therefore sum to the full previous law; binding the genuine
next-list physical first-hit kernel and mapping the true report
commute with this sum. The literal conditional-location experiment
for each group has exactly that contribution (for each older
environment with AC time marginal). No analytic contraction or
upper kernel bound is assumed. Source-only until kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

 
/-- Actual finite physical exits have spatial location in C when
every point outside the domain has its spatial location in C. -/
theorem actualPhysicalHitKernel_spatial_support {n:ℕ}{D:Set (SpaceTime n)}
    (hD:IsOpen D){C:Set (Spatial n)}(hC:MeasurableSet C)
    (hIn:∀z∉D,z.1∈C)(η:Measure (SpaceTime n)):
    ∀ᵐz∂(η.bind (actualPhysicalHitKernel hD)),z.1∈C:=by
  let A:Set (SpaceTime n):={z|z.1∈C}
  have hA:MeasurableSet A:=measurable_fst hC
  apply ae_iff.mpr
  change (η.bind (actualPhysicalHitKernel hD)) Aᶜ=0
  rw [Measure.bind_apply hA.compl (Kernel.measurable _).aemeasurable]
  have hZero:∀z,actualPhysicalHitKernel hD z Aᶜ=0:=by
    intro z
    rw [actualPhysicalHitKernel_apply hD z hA.compl]
    have he:{p:SpatialPath n|exitTime .forward D z p≠⊤∧
        actualPhysicalExitRecord D (z,p)∈Aᶜ}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      let T:ℝ≥0:=(exitTime .forward D z p).toNNReal
      have hFin:exitTime .forward D z p≠⊤:=hp.1
      have hHit:trajectory .forward z p T∉D:=(exitTime_isLeast hD hFin).1
      exact hp.2 (hIn _ hHit)
    rw [he,measure_empty]
  simp_rw [hZero,lintegral_zero]

/-- Countable disjoint measurable physical groups covering the
previous actual law. Binding an actual finite kernel and
reporting by a measurable map preserve the exact sum. -/
theorem actualGroupedPhysical_bind_sum {A T Y I:Type*}
    [MeasurableSpace A][MeasurableSpace T][MeasurableSpace Y][Countable I]
    (μ:Measure A)(E:I→Set A)(hE:∀i,MeasurableSet (E i))
    (hDis:Pairwise (Disjoint on E))(hCover:∀ᵐz∂μ,z∈⋃i,E i)
    (K:Kernel A T)(Q:T→Y)(hQ:Measurable Q):
    Measure.sum (fun i=>Measure.map Q ((μ.restrict (E i)).bind K))=
      Measure.map Q (μ.bind K):=by
  have hPart:Measure.sum (fun i=>μ.restrict (E i))=μ:=by
    rw [←Measure.restrict_iUnion hDis hE,Measure.restrict_eq_self_of_ae_mem hCover]
  calc
    _=Measure.map Q (Measure.sum (fun i=>(μ.restrict (E i)).bind K)):=
      (Measure.map_sum hQ.aemeasurable).symm
    _=Measure.map Q ((Measure.sum (fun i=>μ.restrict (E i))).bind K):=by
      rw [Measure.bind_sum _ _ (Kernel.measurable K).aemeasurable]
    _=_:=by rw [hPart]

/-- Scalar coordinate of a point in the true one-dimensional
spatial carrier belongs to its actual scalar group carrier. -/
theorem renewalScalarReportCoord_mem_carrier {C:Set (Spatial 1)}
    {x:Spatial 1}(hx:x∈C):renewalScalarReportCoord x∈renewalScalarCarrier C:=by
  have H:=congrArg Prod.fst (congrFun renewalReportLift_report_inverse (x,timeMake 0))
  change renewalScalarPoint (renewalScalarReportCoord x)=x at H
  change renewalScalarPoint (renewalScalarReportCoord x)∈C
  rwa [H]

/-- Exact groupwise physical previous-hit restrictions followed
by genuine new-list hit bind sum to the actual mixed current
time/location hit law. The cover may be countable; finite
canonical Cantor label families are a special case. -/
theorem renewalMixedNextHit_group_sum {n M:ℕ}(hM:16 ≤ M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w:RenewalFamily (n+2))
    {I:Type*}[Countable I](G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i):
    let hB:0<2*M:=by omega
    let D:=renewalTailDomain (2*M) a (renewalForgetNewest w) C 0
    let Ω:=renewalTailDomain (2*M) a w C 0
    let hD:=renewalTailDomain_open (2*M) a (renewalForgetNewest w) hC.isClosed 0
    let hΩ:=renewalTailDomain_open (2*M) a w hC.isClosed 0
    let μ:=η.bind (actualPhysicalHitKernel hD)
    let Q:=renewalPhysicalReport renewalScalarReportCoord
    Measure.sum (fun i=>Measure.map Q
      ((μ.restrict {z|renewalScalarReportCoord z.1∈G i}).bind (actualPhysicalHitKernel hΩ)))=
      renewalMixedHitKernel hB ha hC.isClosed 0 renewalScalarReportCoord η w:=by
  intro hB D Ω hD hΩ μ Q
  let L:SpaceTime 1→ℝ:=renewalScalarReportCoord∘Prod.fst
  have hL:Measurable L:=renewalScalarReportCoord_measurable.comp measurable_fst
  let E (i:I):Set (SpaceTime 1):=L ⁻¹' G i
  have hE:∀i,MeasurableSet (E i):=fun i=>hL (hG i)
  have hGet:Pairwise (Disjoint on E):=fun i j hij=>Disjoint.preimage _ (hDis hij)
  have hSupp:∀ᵐz∂μ,z.1∈C:=
    actualPhysicalHitKernel_spatial_support hD hC.measurableSet
      (renewalTailDomain_outside_C hB ha (renewalForgetNewest w) C 0) η
  have hCov:∀ᵐz∂μ,z∈⋃i,E i:=by
    filter_upwards [hSupp] with z hz
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp (hCover (renewalScalarReportCoord_mem_carrier hz))
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  calc
    _=Measure.map Q (μ.bind (actualPhysicalHitKernel hΩ)):=
      actualGroupedPhysical_bind_sum μ E hE hGet hCov (actualPhysicalHitKernel hΩ) Q
        (renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable)
    _=_:=(renewalMixedNextHit_restarted hM ha hC hCn renewalScalarReportCoord
      renewalScalarReportCoord_measurable η w).symm

/-- Exact single grouped incoming density experiment, on true
finite next-hit carrier. It uses the canonical conditional
sampler and the initially adapted older input data. -/
def renewalMixedGroupExperimentOutput {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)(w:RenewalFamily (n+2)):
    Measure (ℝ×ℝ):=
  let r:Fin (n+2)→ℝ:=fun i=>renewalListScale B a i.val
  let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 renewalScalarReportCoord η hG
  let f:=renewalOlderInputDensity r κ
  let K:=renewalOlderLocationKernel κ G x₀
  let V:(ℝ×ℝ)×SpatialPath 1→RenewalExperiment (n+1):=fun v=>(w,v.1.1,v.1.2,v.2)
  let E:Set ((ℝ×ℝ)×SpatialPath 1):={v|renewalExperimentElapsed B a K C x₀ 0 (V v)≠⊤}
  let μ:Measure (ℝ×ℝ):=(volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform
  Measure.map (renewalExperimentScalarReport B a K C x₀∘V)
    ((μ.prod (wienerMeasure 1)).restrict E)

/-- Literal grouped conditional-location experiments sum to the
actual next mixed hit, for every old-clock environment where the
previous actual time marginal is AC. This is the exact source
measure transition before Lemma6/Lemma7/Lemma9 analytic norm
bounds are combined. -/
theorem renewalMixedGroupExperimentOutput_sum {n M:ℕ}(hM:16 ≤ M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w:RenewalFamily (n+2))
    {I:Type*}[Countable I](G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i)
    (hGC:∀i,G i⊆renewalScalarCarrier C)(x₀:I→ℝ)(hx₀:∀i,x₀ i∈G i)
    (hAC:(renewalMixedHitKernel (by omega:0<2*M) ha hC.isClosed 0 renewalScalarReportCoord η
      (renewalForgetNewest w)).fst≪(volume:Measure ℝ)):
    Measure.sum (fun i=>renewalMixedGroupExperimentOutput (by omega:0<2*M) ha hC.isClosed η
      (hG i) (x₀ i) w)=
      renewalMixedHitKernel (by omega:0<2*M) ha hC.isClosed 0 renewalScalarReportCoord η w:=by
  have hB:0<2*M:=by omega
  let D:=renewalTailDomain (2*M) a (renewalForgetNewest w) C 0
  let Ω:=renewalTailDomain (2*M) a w C 0
  let hD:=renewalTailDomain_open (2*M) a (renewalForgetNewest w) hC.isClosed 0
  let hΩ:=renewalTailDomain_open (2*M) a w hC.isClosed 0
  have he:∀i,renewalMixedGroupExperimentOutput hB ha hC.isClosed η (hG i) (x₀ i) w=
      Measure.map (renewalPhysicalReport renewalScalarReportCoord)
        (((η.bind (actualPhysicalHitKernel hD)).restrict
          {z|renewalScalarReportCoord z.1∈G i}).bind (actualPhysicalHitKernel hΩ)):=fun i=>
    renewalMixedPrevious_experiment_bind hB ha hC.isClosed η (hG i) (hGC i) (hx₀ i) w hAC
  simp_rw [he]
  exact renewalMixedNextHit_group_sum hM ha hC hCn η w G hG hDis hCover

end Caloric.Actual
