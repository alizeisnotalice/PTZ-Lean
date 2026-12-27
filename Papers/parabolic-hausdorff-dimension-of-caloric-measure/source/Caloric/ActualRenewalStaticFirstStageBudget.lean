import Caloric.ActualRenewalStaticBaseContinuation

/-! Literal original first inductive step k=1: the previous law
is true D0 static-C contact from the finite entrance distribution,
not the one-clock current law with an extra arbitrary phase. Its
only terminal list is the newest run. The same positive first-run
transport as for all later steps bounds the actual new labelled
measure without any earlier correction. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000
variable {I E:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I][MeasurableSpace E]

theorem actualStaticFirst_terminal_group_integral {M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (H:RenewalScalarOutput 0→ℝ≥0∞)(hH:Measurable H):
    let r:Fin 1→ℝ:=fun i=>renewalListScale (2*M) a i.val
    let κ:=actualStaticBaseGrouped hC.isClosed η G
    let f:=renewalOlderInputDensity r κ
    let K:=renewalOlderLocationKernel κ G x₀
    (∫⁻z,H z∂Measure.map renewalEnvironmentScalarReport
      (renewalActualFinalSubmeasure (B:=2*M) a K C x₀ (Fin.last 0) f))=
      ∫⁻w,∫⁻z,H (w,z)∂renewalFixedExperimentOutput (2*M) a K C x₀ f w
        ∂renewalEnvironment 1:=by
  intro r κ f K
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  have hf:Measurable f:=renewalOlderInputDensity_measurable r κ
  have h:=renewalFinalReport_group_integral hM ha K hC hCn x₀ f hf H hH
  rw [Measure.sum_fintype,Fin.sum_univ_one] at h
  exact h

theorem actualStaticFirst_terminal_pool {M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i)
    (hGC:∀i,G i⊆renewalScalarCarrier C)(x₀:I→ℝ)(hx₀:∀i,x₀ i∈G i)
    (hAC:(actualStaticBaseScalar hC.isClosed η).fst≪(volume:Measure ℝ)):
    let r:Fin 1→ℝ:=fun i=>renewalListScale (2*M) a i.val
    let κ(j:I):=actualStaticBaseGrouped hC.isClosed η (G j)
    let K(j:I):=renewalOlderLocationKernel (κ j) (G j) (x₀ j)
    let f(j:I):=renewalOlderInputDensity r (κ j)
    Measure.sum (fun j:I=>Measure.map renewalEnvironmentScalarReport
      (renewalActualFinalSubmeasure (B:=2*M) a (K j) C (x₀ j) (Fin.last 0) (f j)))=
      (renewalEnvironment 1)⊗ₘrenewalMixedHitKernel (n:=0) (by omega:0<2*M) ha hC.isClosed 0
        renewalScalarReportCoord η:=by
  intro r κ K f
  have hB:0<2*M:=by omega
  letI(j:I):IsMarkovKernel (K j):=renewalOlderLocationKernel_markov (κ j) (G j) (hG j) (x₀ j)
  have hf(j:I):Measurable (f j):=renewalOlderInputDensity_measurable r (κ j)
  apply Measure.ext_of_lintegral
  intro H hH
  let Q(j:I)(w:RenewalFamily 1):ℝ≥0∞:=∫⁻z,H (w,z)∂renewalFixedExperimentOutput (2*M) a (K j) C (x₀ j) (f j) w
  have hQ(j:I):Measurable (Q j):=
    renewalFixedExperimentOutput_integral_measurable hB ha (K j) hC.isClosed (x₀ j) (f j) (hf j) H hH
  rw [lintegral_sum_measure,Measure.lintegral_compProd hH]
  calc
    _=∑'j,∫⁻w,Q j w∂renewalEnvironment 1:=by
      congr 1
      funext j
      exact actualStaticFirst_terminal_group_integral hM ha hC hCn η (hG j) (x₀ j) H hH
    _=∫⁻w,∑'j,Q j w∂renewalEnvironment 1:=(lintegral_tsum (fun j=>(hQ j).aemeasurable)).symm
    _=_:=by
      apply lintegral_congr
      intro w
      unfold Q
      rw [←lintegral_sum_measure]
      rw [actualStaticPrevious_experiment_sum hB ha hC hCn η w G hG hDis hCover hGC x₀ hx₀ hAC]

theorem actualStaticFirst_stage_budget {M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i)
    (hGC:∀i,G i⊆renewalScalarCarrier C)(x₀:I→ℝ)(hx₀:∀i,x₀ i∈G i)
    (hAC:(actualStaticBaseScalar hC.isClosed η).fst≪(volume:Measure ℝ))
    (label:ℝ→E)(hl:Measurable label):
    let r:Fin 1→ℝ:=fun i=>renewalListScale (2*M) a i.val
    let κ(j:I):=actualStaticBaseGrouped hC.isClosed η (G j)
    let K(j:I):=renewalOlderLocationKernel (κ j) (G j) (x₀ j)
    let f:RenewalIncomingParam 0×I→ℝ≥0∞:=fun v=>renewalOlderInputDensity r (κ v.2) v.1
    let L:RenewalFamily 1×RenewalReleaseState→RenewalFamily 1×(ℝ×E):=
      fun v=>(v.1,v.2.1,label (renewalScalarReportCoord v.2.2))
    (renewalEnvironment 1)⊗ₘactualLocationLabelKernel
      (renewalMixedHitKernel (n:=0) (by omega:0<2*M) ha hC.isClosed 0 renewalScalarReportCoord η) label≤
    Measure.map Prod.fst ((renewalAggregateJointFirstRun (B:=2*M) a K C x₀ L).withDensity (f∘Prod.snd)):=by
  intro r κ K f L
  have hB:0<2*M:=by omega
  letI(j:I):IsMarkovKernel (K j):=renewalOlderLocationKernel_markov (κ j) (G j) (hG j) (x₀ j)
  have hf:Measurable f:=by
    apply measurable_from_prod_countable_left
    intro j
    exact renewalOlderInputDensity_measurable r (κ j)
  let Q:RenewalScalarOutput 0→RenewalFamily 1×(ℝ×E):=fun v=>(v.1,v.2.1,label v.2.2)
  have hQ:Measurable Q:=measurable_fst.prodMk (measurable_snd.fst.prodMk (hl.comp measurable_snd.snd))
  have hL:Measurable L:=hQ.comp renewalEnvironmentScalarReport_measurable
  have hMap:Measurable (fun z:ℝ×ℝ=>(z.1,label z.2)):=measurable_fst.prodMk (hl.comp measurable_snd)
  have hPool:=congrArg (Measure.map Q)
    (actualStaticFirst_terminal_pool hM ha hC hCn η G hG hDis hCover hGC x₀ hx₀ hAC)
  rw [Measure.map_sum hQ.aemeasurable] at hPool
  simp_rw [Measure.map_map hQ renewalEnvironmentScalarReport_measurable] at hPool
  change Measure.sum (fun j=>Measure.map L (renewalActualFinalSubmeasure (B:=2*M) a (K j) C (x₀ j)
      (Fin.last 0) (fun v=>f (v,j))))=Measure.map Q
        ((renewalEnvironment 1)⊗ₘrenewalMixedHitKernel (n:=0) hB ha hC.isClosed 0 renewalScalarReportCoord η) at hPool
  change _=Measure.map (Prod.map id (fun z:ℝ×ℝ=>(z.1,label z.2))) _ at hPool
  rw [←Measure.compProd_map hMap] at hPool
  change _=(renewalEnvironment 1)⊗ₘactualLocationLabelKernel
    (renewalMixedHitKernel (n:=0) hB ha hC.isClosed 0 renewalScalarReportCoord η) label at hPool
  rw [←hPool]
  exact renewalAggregateLastTerminal_le_firstRun hB ha K hC.isClosed x₀ L hL f hf

end Caloric.Actual
