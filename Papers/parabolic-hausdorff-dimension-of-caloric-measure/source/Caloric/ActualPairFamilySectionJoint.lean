import Caloric.ActualPairFamilySectionMeasurable

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000
variable {W:Type*}[MeasurableSpace W]

theorem pairFamilyConditional_global_test (μ:Measure W)(origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)(H:W×PairOutput→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂actualFamilyWeightedOutput μ (pairGlobalJoint origin dest) f)=
      ∫⁻w,∫⁻v,∫⁻t,H (w,(v,t))∂pairFamilyConditional origin dest f (w,v)
        ∂renewalClockMeasure∂μ:=by
  letI:SFinite (pairGlobalJoint origin dest):=by unfold pairGlobalJoint;infer_instance
  rw [actualFamilyWeightedOutput_test μ _ f hf H hH]
  apply lintegral_congr
  intro w
  let F:PairOutput→ℝ≥0∞:=fun y=>H (w,y)
  let G:PairOutput×ℝ→ℝ≥0∞:=fun z=>f (w,z.2)
  have hF:Measurable F:=hH.comp (measurable_const.prodMk measurable_id)
  have hG:Measurable G:=hf.comp (measurable_const.prodMk measurable_snd)
  change (∫⁻y,F y∂Measure.map Prod.fst ((pairGlobalJoint origin dest).withDensity G))=_
  rw [lintegral_map hF measurable_fst]
  have hF':Measurable (fun z:PairOutput×ℝ=>F z.1):=hF.comp measurable_fst
  change (∫⁻z,(fun a:PairOutput×ℝ=>F a.1) z∂(pairGlobalJoint origin dest).withDensity G)=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hG hF',pairGlobalJoint_integral origin dest (hG.mul hF')]
  apply lintegral_congr
  intro v
  let J:ℝ→ℝ≥0∞:=fun t=>H (w,(v,t))
  have hJ:Measurable J:=hF.comp (measurable_const.prodMk measurable_id)
  exact (pairFamilyConditional_test origin dest hf (w,v) hJ).symm

theorem pairFamilyConditional_rect (μ:Measure W)(origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)
    (D:Set (W×RenewalPhase))(hD:MeasurableSet D)(E:Set ℝ)(hE:MeasurableSet E):
    (∫⁻z in D,pairFamilyConditional origin dest f z E∂μ.prod renewalClockMeasure)=
      ∫⁻v,D.indicator (fun _=>1) (v.1,v.2.1)*E.indicator (fun _=>1) v.2.2
        ∂actualFamilyWeightedOutput μ (pairGlobalJoint origin dest) f:=by
  let H:W×PairOutput→ℝ≥0∞:=fun v=>D.indicator (fun _=>1) (v.1,v.2.1)*E.indicator (fun _=>1) v.2.2
  have hH:Measurable H:=((measurable_const.indicator hD).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((measurable_const.indicator hE).comp measurable_snd.snd)
  change _=∫⁻v,H v∂actualFamilyWeightedOutput μ _ f
  rw [pairFamilyConditional_global_test μ origin dest hf H hH,←lintegral_indicator hD]
  let F:(W×RenewalPhase)→ℝ≥0∞:=fun z=>pairFamilyConditional origin dest f z E
  have hF:Measurable F:=pairFamilyConditional_sectionMeasurable origin dest hf E hE
  change (∫⁻z,D.indicator F z∂μ.prod renewalClockMeasure)=_
  rw [lintegral_prod _ (hF.indicator hD).aemeasurable]
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro v
  change D.indicator F (w,v)=∫⁻t,H (w,(v,t))∂pairFamilyConditional origin dest f (w,v)
  by_cases h:(w,v)∈D
  · simp only [Set.indicator_of_mem h,H,one_mul]
    exact (lintegral_indicator_one hE).symm
  · simp [Set.indicator_of_notMem h,H]

end Caloric.Actual
