import Caloric.ActualRenewalGroupOutputFubini
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Exact global source next-stage joint output equals the sum of
all actual child-group conditional-location experiments and all
actual final-list subkernels. In particular it retains original
clock environment, true hit time and actual terminal label.
This is the measure-level assembly before the analytic
contraction budget. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def renewalMixedTerminalReportMeasure {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)(i:Fin (n+2)):Measure (RenewalScalarOutput (n+1)):=
  let r:Fin (n+2)→ℝ:=fun j=>renewalListScale B a j.val
  let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 renewalScalarReportCoord η hG
  let f:=renewalOlderInputDensity r κ
  let K:=renewalOlderLocationKernel κ G x₀
  Measure.map renewalEnvironmentScalarReport
    (renewalActualFinalSubmeasure (B:=B) a K C x₀ i f)

theorem renewalMixedTerminalReport_group_integral {n M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (H:RenewalScalarOutput (n+1)→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂Measure.sum (fun i:Fin (n+2)=>renewalMixedTerminalReportMeasure
      (by omega:0<2*M) ha hC.isClosed η hG x₀ i))=
      ∫⁻w,(∫⁻z,H (w,z)∂renewalMixedGroupExperimentOutput (by omega:0<2*M)
        ha hC.isClosed η hG x₀ w)∂renewalEnvironment (n+2):=by
  have hB:0<2*M:=by omega
  let r:Fin (n+2)→ℝ:=fun j=>renewalListScale (2*M) a j.val
  let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC.isClosed 0 renewalScalarReportCoord η hG
  let f:=renewalOlderInputDensity r κ
  let K:=renewalOlderLocationKernel κ G x₀
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  have hf:Measurable f:=renewalOlderInputDensity_measurable r κ
  exact renewalFinalReport_group_integral hM ha K hC hCn x₀ f hf H hH

theorem renewalMixedGroupExperimentOutput_integral_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (H:RenewalScalarOutput (n+1)→ℝ≥0∞)(hH:Measurable H):
    Measurable (fun w=>∫⁻z,H (w,z)∂renewalMixedGroupExperimentOutput hB ha hC η hG x₀ w):=by
  let r:Fin (n+2)→ℝ:=fun j=>renewalListScale B a j.val
  let κ:=renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 renewalScalarReportCoord η hG
  let f:=renewalOlderInputDensity r κ
  let K:=renewalOlderLocationKernel κ G x₀
  letI:IsMarkovKernel K:=renewalOlderLocationKernel_markov κ G hG x₀
  have hf:Measurable f:=renewalOlderInputDensity_measurable r κ
  exact renewalFixedExperimentOutput_integral_measurable hB ha K hC x₀ f hf H hH

/-- Complete actual terminal output pooling over child spatial
groups and strictly decreasing-list terminal indices. The true
new-stage fixed-environment hit kernel appears on the RHS, with
the real full clock environment. Good old-clock AC can be an
a.e. condition, not a pointwise hypothesis on all clocks. -/
theorem renewalMixedTerminalReport_global_sum {n M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {I:Type*}[Countable I](G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i)
    (hGC:∀i,G i⊆renewalScalarCarrier C)(x₀:I→ℝ)(hx₀:∀i,x₀ i∈G i)
    (hAC:∀ᵐw∂renewalEnvironment (n+1),
      (renewalMixedHitKernel (by omega:0<2*M) ha hC.isClosed 0 renewalScalarReportCoord η w).fst
        ≪(volume:Measure ℝ)):
    Measure.sum (fun j:I=>Measure.sum (fun i:Fin (n+2)=>renewalMixedTerminalReportMeasure
      (by omega:0<2*M) ha hC.isClosed η (hG j) (x₀ j) i))=
      (renewalEnvironment (n+2))⊗ₘrenewalMixedHitKernel (by omega:0<2*M) ha hC.isClosed 0
        renewalScalarReportCoord η:=by
  have hB:0<2*M:=by omega
  let μ:=renewalEnvironment (n+2)
  let J:=renewalMixedHitKernel (n:=n+1) hB ha hC.isClosed 0 renewalScalarReportCoord η
  let κ:=renewalMixedHitKernel (n:=n) hB ha hC.isClosed 0 renewalScalarReportCoord η
  let Q(j:I)(w:RenewalFamily (n+2)):=renewalMixedGroupExperimentOutput hB ha hC.isClosed η (hG j) (x₀ j) w
  have hForget:=renewalForgetNewest_measurePreserving (n+1)
  have hGood:∀ᵐw∂μ,(κ (renewalForgetNewest w)).fst≪(volume:Measure ℝ):=
    ae_of_ae_map hForget.measurable.aemeasurable (hForget.map_eq.symm ▸ hAC)
  apply Measure.ext_of_lintegral
  intro H hH
  let Hsum(j:I)(w:RenewalFamily (n+2)):=∫⁻z,H (w,z)∂Q j w
  have hM'(j:I):Measurable (Hsum j):=
    renewalMixedGroupExperimentOutput_integral_measurable hB ha hC.isClosed η (hG j) (x₀ j) H hH
  rw [lintegral_sum_measure,Measure.lintegral_compProd hH]
  calc
    _=∑'j,∫⁻w,Hsum j w∂μ:=by
      congr 1
      funext j
      exact renewalMixedTerminalReport_group_integral hM ha hC hCn η (hG j) (x₀ j) H hH
    _=∫⁻w,∑'j,Hsum j w∂μ:=(lintegral_tsum (fun j=>(hM' j).aemeasurable)).symm
    _=_:=by
      apply lintegral_congr_ae
      filter_upwards [hGood] with w hw
      change (∑'j,∫⁻z,H (w,z)∂Q j w)=∫⁻z,H (w,z)∂J w
      rw [←lintegral_sum_measure]
      have he:Measure.sum (fun j=>Q j w)=J w:=
        renewalMixedGroupExperimentOutput_sum hM ha hC hCn η w G hG hDis hCover hGC x₀ hx₀ hw
      rw [he]

/-- The pooled measure with the desired output child labels is
literally the genuine next-stage marginal kernel on physical
clock×time×count. This is the exact target of the global
q-contraction estimate. -/
theorem renewalMixedTerminalReport_global_label_sum {n M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {I:Type*}[Countable I](G:I→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hDis:Pairwise (Disjoint on G))(hCover:renewalScalarCarrier C⊆⋃i,G i)
    (hGC:∀i,G i⊆renewalScalarCarrier C)(x₀:I→ℝ)(hx₀:∀i,x₀ i∈G i)
    (hAC:∀ᵐw∂renewalEnvironment (n+1),
      (renewalMixedHitKernel (by omega:0<2*M) ha hC.isClosed 0 renewalScalarReportCoord η w).fst
        ≪(volume:Measure ℝ))
    {E:Type*}[MeasurableSpace E](label:ℝ→E)(hl:Measurable label):
    let L:RenewalScalarOutput (n+1)→RenewalFamily (n+2)×(ℝ×E):=fun v=>(v.1,(v.2.1,label v.2.2))
    Measure.sum (fun j:I=>Measure.sum (fun i:Fin (n+2)=>Measure.map L
      (renewalMixedTerminalReportMeasure (by omega:0<2*M) ha hC.isClosed η (hG j) (x₀ j) i)))=
    (renewalEnvironment (n+2))⊗ₘactualLocationLabelKernel
      (renewalMixedHitKernel (by omega:0<2*M) ha hC.isClosed 0 renewalScalarReportCoord η) label:=by
  intro L
  have hL:Measurable L:=measurable_fst.prodMk (measurable_snd.fst.prodMk (hl.comp measurable_snd.snd))
  have hMap:Measurable (fun z:ℝ×ℝ=>(z.1,label z.2)):=measurable_fst.prodMk (hl.comp measurable_snd)
  simp_rw [←Measure.map_sum hL.aemeasurable]
  rw [renewalMixedTerminalReport_global_sum hM ha hC hCn η G hG hDis hCover hGC x₀ hx₀ hAC]
  exact (Measure.compProd_map hMap).symm

end Caloric.Actual
