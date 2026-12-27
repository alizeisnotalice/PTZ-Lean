import Caloric.ActualRenewalMixedLabelInput

/-! True fixed-environment actual conditional-location experiment
output and its full clock-augmented joint report measure. The
two match by literal Fubini of the actual sampled time, uniform
and Wiener path, including the correct weighted input and finite
output carrier. All terminal list outputs sum to this same
physical report law, not just a mass estimate. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

abbrev RenewalScalarOutput (n:ℕ):=RenewalFamily (n+1)×(ℝ×ℝ)

def renewalEnvironmentScalarReport {n:ℕ}(v:RenewalFamily (n+1)×RenewalReleaseState):
    RenewalScalarOutput n:=(v.1,(v.2.1,renewalScalarReportCoord v.2.2))

theorem renewalEnvironmentScalarReport_measurable {n:ℕ}:
    Measurable (renewalEnvironmentScalarReport (n:=n)):=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (renewalScalarReportCoord_measurable.comp measurable_snd.snd))

def renewalFixedExperimentOutput {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)
    (f:RenewalIncomingParam n→ℝ≥0∞)(w:RenewalFamily (n+1)):Measure (ℝ×ℝ):=
  let V:(ℝ×ℝ)×SpatialPath 1→RenewalExperiment n:=fun v=>(w,v.1.1,v.1.2,v.2)
  let E:Set ((ℝ×ℝ)×SpatialPath 1):={v|renewalExperimentElapsed B a K C x₀ 0 (V v)≠⊤}
  let μ:Measure (ℝ×ℝ):=(volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform
  Measure.map (renewalExperimentScalarReport B a K C x₀∘V) ((μ.prod (wienerMeasure 1)).restrict E)

def renewalFiniteReportTest {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (K:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)
    (H:RenewalScalarOutput n→ℝ≥0∞)(v:RenewalExperiment n):ℝ≥0∞:=
  if renewalExperimentElapsed B a K C x₀ 0 v≠⊤ then
    H (v.1,renewalExperimentScalarReport B a K C x₀ v) else 0

theorem renewalFiniteReportTest_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    {H:RenewalScalarOutput n→ℝ≥0∞}(hH:Measurable H):
    Measurable (renewalFiniteReportTest B a K C x₀ H):=
  Measurable.ite (measurableSet_eq_fun
    (renewalExperimentElapsed_measurable hB ha K hC x₀ 0) measurable_const).compl
    (hH.comp (measurable_fst.prodMk (renewalExperimentScalarReport_measurable hB ha K hC x₀)))
    measurable_const

/-- True integral over the fixed environment output is the
weighted original sample integral. No finite-norm premise. -/
theorem renewalFixedExperimentOutput_integral {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)(w:RenewalFamily (n+1))
    (H:RenewalScalarOutput n→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H (w,z)∂renewalFixedExperimentOutput B a K C x₀ f w)=
      ∫⁻t,∫⁻u,∫⁻p,f (w,t)*renewalFiniteReportTest B a K C x₀ H (w,t,u,p)
        ∂wienerMeasure 1∂renewalUnitUniform∂(volume:Measure ℝ):=by
  let V:(ℝ×ℝ)×SpatialPath 1→RenewalExperiment n:=fun v=>(w,v.1.1,v.1.2,v.2)
  let E:Set ((ℝ×ℝ)×SpatialPath 1):={v|renewalExperimentElapsed B a K C x₀ 0 (V v)≠⊤}
  let μ:Measure ℝ:=volume.withDensity (fun t=>f (w,t))
  let U:=renewalUnitUniform
  let P:=wienerMeasure 1
  let Q:=renewalFiniteReportTest B a K C x₀ H
  let R:=renewalExperimentScalarReport B a K C x₀
  have hV:Measurable V:=measurable_const.prodMk
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hE:MeasurableSet E:=(measurableSet_eq_fun
    ((renewalExperimentElapsed_measurable hB ha K hC x₀ 0).comp hV) measurable_const).compl
  have hR:Measurable R:=renewalExperimentScalarReport_measurable hB ha K hC x₀
  have hQ:Measurable Q:=renewalFiniteReportTest_measurable hB ha K hC x₀ hH
  have hF:Measurable (fun z:ℝ×ℝ=>H (w,z)):=hH.comp (measurable_const.prodMk measurable_id)
  change (∫⁻z,H (w,z)∂Measure.map (R∘V) (((μ.prod U).prod P).restrict E))=_
  rw [lintegral_map hF (hR.comp hV),←lintegral_indicator hE]
  have he:(E.indicator (fun v=>H (w,(R∘V) v)))=Q∘V:=by
    funext v
    by_cases h:v∈E
    · rw [indicator_of_mem h]
      exact (if_pos h).symm
    · rw [indicator_of_notMem h]
      exact (if_neg h).symm
  rw [he]
  let A:ℝ×ℝ→ℝ≥0∞:=fun v=>∫⁻p,Q (w,v.1,v.2,p)∂P
  have hA:Measurable A:=(hQ.comp hV).lintegral_prod_right'
  rw [lintegral_prod _ (hQ.comp hV).aemeasurable]
  change (∫⁻v,A v∂μ.prod U)=_
  rw [lintegral_prod _ hA.aemeasurable]
  let B':ℝ→ℝ≥0∞:=fun t=>∫⁻u,A (t,u)∂U
  have hB':Measurable B':=hA.lintegral_prod_right'
  have hf':Measurable (fun t:ℝ=>f (w,t)):=hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻t,B' t∂μ)=_
  unfold μ
  rw [lintegral_withDensity_eq_lintegral_mul _ hf' hB']
  apply lintegral_congr
  intro t
  have hA':Measurable (fun u=>A (t,u)):=hA.comp (measurable_const.prodMk measurable_id)
  change f (w,t)*(∫⁻u,A (t,u)∂U)=_
  rw [←lintegral_const_mul _ hA']
  apply lintegral_congr
  intro u
  have hP':Measurable (fun p:SpatialPath 1=>Q (w,t,u,p)):=hQ.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  change f (w,t)*(∫⁻p,Q (w,t,u,p)∂P)=_
  rw [←lintegral_const_mul _ hP']

theorem renewalFixedExperimentOutput_integral_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (H:RenewalScalarOutput n→ℝ≥0∞)(hH:Measurable H):
    Measurable (fun w=>∫⁻z,H (w,z)∂renewalFixedExperimentOutput B a K C x₀ f w):=by
  let Q:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)*
    renewalFiniteReportTest B a K C x₀ H v
  have hQ:Measurable Q:=(hf.comp (renewalExperimentParam_measurable n)).mul
    (renewalFiniteReportTest_measurable hB ha K hC x₀ hH)
  have he:(fun w=>∫⁻z,H (w,z)∂renewalFixedExperimentOutput B a K C x₀ f w)=
    (fun w=>∫⁻e,Q (w,e)∂renewalInputExternalLaw):=by
    funext w
    rw [renewalFixedExperimentOutput_integral hB ha K hC x₀ f hf w H hH]
    have hW:Measurable (fun e:RenewalInputExternal=>Q (w,e)):=hQ.comp (measurable_const.prodMk measurable_id)
    rw [renewalInputExternalLaw,lintegral_prod _ hW.aemeasurable]
    apply lintegral_congr
    intro t
    have hT:Measurable (fun e:ℝ×SpatialPath 1=>Q (w,t,e)):=
      hW.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_prod _ hT.aemeasurable).symm
  rw [he]
  exact hQ.lintegral_prod_right'

/-- Actual terminal finite-list submeasures pooled, projected to
environment/time/location. Its integral equals that of the
fixed-environment physical output integrated over actual clocks. -/
theorem renewalFinalReport_group_integral {n M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    (K:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel K]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (H:RenewalScalarOutput n→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂Measure.sum (fun i:Fin (n+1)=>Measure.map renewalEnvironmentScalarReport
      (renewalActualFinalSubmeasure (B:=2*M) a K C x₀ i f)))=
    ∫⁻w,(∫⁻z,H (w,z)∂renewalFixedExperimentOutput (2*M) a K C x₀ f w)∂renewalEnvironment (n+1):=by
  let B:=2*M
  let ν:=renewalWeightedExperiment f
  let R:=renewalExperimentRecord B a K C x₀ 0
  let Q:=renewalFiniteReportTest B a K C x₀ H
  have hB:0<B:=by unfold B;omega
  have hR:Measurable R:=renewalExperimentRecord_measurable hB ha K hC.isClosed x₀ 0
  have hQ:Measurable Q:=renewalFiniteReportTest_measurable hB ha K hC.isClosed x₀ hH
  have hP:Measurable (renewalEnvironmentScalarReport (n:=n)):=renewalEnvironmentScalarReport_measurable
  rw [←Measure.map_sum hP.aemeasurable,renewalActualFinalSubmeasure_sum hM ha K hC hCn x₀ f,
    Measure.map_map hP hR,lintegral_map hH (hP.comp hR)]
  have hFinite:∀ᵐv∂ν,v∈renewalExperimentAllFinite (B:=B) a K C x₀:=
    (withDensity_absolutelyContinuous _ _).ae_le (renewalExperimentAllFinite_ae hM ha K hC hCn x₀)
  change (∫⁻v,H ((renewalEnvironmentScalarReport∘R) v)∂ν)=_
  have hEq:(fun v=>H ((renewalEnvironmentScalarReport∘R) v))=ᵐ[ν]Q:=by
    filter_upwards [hFinite] with v hv
    have h0:renewalExperimentElapsed B a K C x₀ 0 v≠⊤:=hv 0
    exact (if_pos h0).symm
  rw [lintegral_congr_ae hEq]
  change (∫⁻v,Q v∂(renewalExperimentLaw n).withDensity (f∘renewalExperimentParam))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp (renewalExperimentParam_measurable n)) hQ]
  let J:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)*Q v
  have hJ:Measurable J:=(hf.comp (renewalExperimentParam_measurable n)).mul hQ
  change (∫⁻v,J v∂renewalExperimentLaw n)=_
  rw [renewal_experiment_Fubini J hJ]
  apply lintegral_congr
  intro w
  exact (renewalFixedExperimentOutput_integral hB ha K hC.isClosed x₀ f hf w H hH).symm

end Caloric.Actual
