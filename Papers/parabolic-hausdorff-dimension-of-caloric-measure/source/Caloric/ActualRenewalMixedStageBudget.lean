import Caloric.ActualRenewalTerminalBudget

/-! Actual application of the source terminal measure upper bound
to the genuine finite entrance hit, not an abstract input law.
All old closure and Borel conditional hypotheses arise from the
already verified causal previous-hit construction. The exact
new-stage labelled time measure is bounded by true full newest
run plus the SAME positive physical correction joints. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1400000
variable {I E:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I][MeasurableSpace E]

theorem renewalMixed_actual_stage_budget {n M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i)
    (hGC:∀i,G i⊆renewalScalarCarrier C)(x₀:I→ℝ)(hx₀:∀i,x₀ i∈G i)
    (hAC:∀ᵐw∂renewalEnvironment (n+1),
      (renewalMixedHitKernel (by omega:0<2*M) ha hC.isClosed 0 renewalScalarReportCoord η w).fst
        ≪(volume:Measure ℝ))
    (label:ℝ→E)(hl:Measurable label):
    let B:=2*M
    let hB:0<B:=by omega
    let r:Fin (n+2)→ℝ:=fun i=>renewalListScale B a i.val
    let κ(j:I):=renewalMixedGroupedHitKernel (n:=n) hB ha hC.isClosed 0 renewalScalarReportCoord η (hG j)
    let K(j:I):=renewalOlderLocationKernel (κ j) (G j) (x₀ j)
    let f:RenewalIncomingParam (n+1)×I→ℝ≥0∞:=fun v=>renewalOlderInputDensity r (κ v.2) v.1
    let L:RenewalFamily (n+2)×RenewalReleaseState→RenewalFamily (n+2)×(ℝ×E):=
      fun v=>(v.1,(v.2.1,label (renewalScalarReportCoord v.2.2)))
    (renewalEnvironment (n+2))⊗ₘactualLocationLabelKernel
      (renewalMixedHitKernel hB ha hC.isClosed 0 renewalScalarReportCoord η) label≤
    Measure.map Prod.fst ((renewalAggregateJointFirstRun (B:=B) a K C x₀ L).withDensity (f∘Prod.snd))+
      Measure.sum (fun i:Fin (n+1)=>Measure.map Prod.fst
        ((renewalAggregateJointCorrection (B:=B) a K C x₀ i.castSucc L).withDensity (f∘Prod.snd))):=by
  intro B hB r κ K f L
  let Q:RenewalScalarOutput (n+1)→RenewalFamily (n+2)×(ℝ×E):=
    fun v=>(v.1,(v.2.1,label v.2.2))
  have hQ:Measurable Q:=measurable_fst.prodMk (measurable_snd.fst.prodMk (hl.comp measurable_snd.snd))
  have hL:Measurable L:=hQ.comp renewalEnvironmentScalarReport_measurable
  letI(j:I):IsMarkovKernel (K j):=renewalOlderLocationKernel_markov (κ j) (G j) (hG j) (x₀ j)
  have hf:Measurable f:=by
    apply measurable_from_prod_countable_left
    intro j
    exact renewalOlderInputDensity_measurable r (κ j)
  have hOlder:∀(j:I)(w:RenewalFamily (n+2))(t:ℝ)(l:Fin (n+2)),l.val<n+1 → 
      renewalActualOpenAt (t/r l) (w l)→f ((w,t),j)=0:=by
    intro j
    exact renewalOlderInputDensity_closed r (κ j)
  have hx:∀j,renewalScalarPoint (x₀ j)∈C:=fun j=>hGC j (hx₀ j)
  have hPool:=renewalMixedTerminalReport_global_label_sum hM ha hC hCn η G hG hDis hCover hGC x₀ hx₀ hAC label hl
  have hMap(j:I)(i:Fin (n+2)):
      Measure.map Q (renewalMixedTerminalReportMeasure hB ha hC.isClosed η (hG j) (x₀ j) i)=
        Measure.map L (renewalActualFinalSubmeasure (B:=B) a (K j) C (x₀ j) i
          (fun v=>f (v,j))):=by
    unfold renewalMixedTerminalReportMeasure
    rw [Measure.map_map hQ renewalEnvironmentScalarReport_measurable]
    rfl
  change Measure.sum (fun j:I=>Measure.sum (fun i:Fin (n+2)=>Measure.map Q
    (renewalMixedTerminalReportMeasure hB ha hC.isClosed η (hG j) (x₀ j) i)))=_ at hPool
  simp_rw [hMap] at hPool
  rw [←hPool]
  exact renewalAggregateTerminal_le_first_and_corrections hB ha K hC.isClosed x₀ hx L hL f hf hOlder

end Caloric.Actual
