import Caloric.ActualRenewalComparisonJointKernel

/-! Exact actual experiment product reassembly. All finite labels
are counted, and newest phase moved from the old incoming
parameter into a fresh independent factor; the original
entire Wiener path remains independent, not replaced with
a path depending on the new phase. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

abbrev RenewalComparisonFullExperiment (n k:ℕ):=RenewalComparisonSample n k×SpatialPath 1

def renewalComparisonRestoreExperiment {n k:ℕ}(v:RenewalComparisonFullExperiment n k):
    RenewalExperiment n×(Fin (k+1)→Bool):=
  (((renewalComparisonParam v.1).1.1,(renewalComparisonParam v.1).1.2,v.1.1.2,v.2),
    (renewalComparisonParam v.1).2)

theorem renewalComparisonRestoreExperiment_measurable {n k:ℕ}:
    Measurable (renewalComparisonRestoreExperiment (n:=n) (k:=k)):=
  (((renewalComparisonParam_measurable.comp measurable_fst).fst.fst).prodMk
    (((renewalComparisonParam_measurable.comp measurable_fst).fst.snd).prodMk
      (measurable_fst.fst.snd.prodMk measurable_snd))).prodMk
    ((renewalComparisonParam_measurable.comp measurable_fst).snd)

/-- Exact reordering of the actual finite-clock experiment,
retaining original label, old time, sampled uniform and path. -/
theorem renewalComparison_experiment_lintegral {n k:ℕ}
    (F:RenewalExperiment n×(Fin (k+1)→Bool)→ℝ≥0∞)(hF:Measurable F):
    (∑'i:Fin (k+1)→Bool,∫⁻v,F (v,i)∂renewalExperimentLaw n)=
      ∫⁻z,∫⁻p,F (renewalComparisonRestoreExperiment (z,p))
        ∂wienerMeasure 1∂renewalComparisonSampleLaw n k:=by
  letI:SigmaFinite (renewalParameterLaw n):=by unfold renewalParameterLaw;infer_instance
  let I:=Fin (k+1)→Bool
  let P:=wienerMeasure 1
  let U:=renewalUnitUniform
  let E:=renewalEnvironment (n+1)
  let T:Measure ℝ:=volume
  let V:((RenewalIncomingParam n×I)×ℝ)×SpatialPath 1→ℝ≥0∞:=
    fun v=>F ((v.1.1.1.1,v.1.1.1.2,v.1.2,v.2),v.1.1.2)
  have hV:Measurable V:=hF.comp
    ((measurable_fst.fst.fst.fst.prodMk (measurable_fst.fst.fst.snd.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).prodMk measurable_fst.fst.snd)
  let Q:(RenewalIncomingParam n×I)×ℝ→ℝ≥0∞:=fun x=>∫⁻p,V (x,p)∂P
  have hQ:Measurable Q:=hV.lintegral_prod_right'
  let A:RenewalIncomingParam n×I→ℝ≥0∞:=fun x=>∫⁻u,Q (x,u)∂U
  have hA:Measurable A:=hQ.lintegral_prod_right'
  have hSum:(∑'i:I,∫⁻v,F (v,i)∂renewalExperimentLaw n)=
      ∫⁻x,A x∂((renewalParameterLaw n).prod (Measure.count:Measure I)):=by
    rw [lintegral_prod_symm' _ hA,lintegral_count]
    congr 1
    funext i
    have hFi:Measurable (fun v:RenewalExperiment n=>F (v,i)):=hF.comp (measurable_id.prodMk measurable_const)
    have hAi:Measurable (fun z:RenewalIncomingParam n=>A (z,i)):=hA.comp (measurable_id.prodMk measurable_const)
    rw [renewalExperimentLaw,renewalParameterLaw,lintegral_prod _ hFi.aemeasurable,lintegral_prod _ hAi.aemeasurable]
    apply lintegral_congr
    intro w
    have hw:Measurable (fun e:RenewalInputExternal=>F ((w,e),i)):=
      hFi.comp (measurable_const.prodMk measurable_id)
    rw [renewalInputExternalLaw,lintegral_prod _ hw.aemeasurable]
    apply lintegral_congr
    intro t
    have ht:Measurable (fun e:ℝ×SpatialPath 1=>F ((w,t,e),i)):=
      hw.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ ht.aemeasurable]
  rw [hSum,renewalRestoreInput_lintegral A hA]
  let R:Measure (RenewalOldInput n×I):=(renewalOldParameterLaw n).prod Measure.count
  let C:=renewalClockMeasure
  let Z:((RenewalOldInput n×I)×RenewalPhase)×ℝ→ℝ≥0∞:=
    fun v=>Q (renewalRestoreInput v.1,v.2)
  have hZ:Measurable Z:=hQ.comp ((renewalRestoreInput_measurable.comp measurable_fst).prodMk measurable_snd)
  let Z':((RenewalOldInput n×I)×ℝ)×RenewalPhase→ℝ≥0∞:=
    fun v=>Q (renewalRestoreInput (v.1.1,v.2),v.1.2)
  have hZ':Measurable Z':=hQ.comp ((renewalRestoreInput_measurable.comp
    (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  let a:((RenewalOldInput n×I)×RenewalPhase)×ℝ≃ᵐ(RenewalOldInput n×I)×(RenewalPhase×ℝ):=
    MeasurableEquiv.prodAssoc
  let b:((RenewalOldInput n×I)×ℝ)×RenewalPhase≃ᵐ(RenewalOldInput n×I)×(ℝ×RenewalPhase):=
    MeasurableEquiv.prodAssoc
  have ha:MeasurePreserving a ((R.prod C).prod U) (R.prod (C.prod U)):=measurePreserving_prodAssoc R C U
  have hb:MeasurePreserving b ((R.prod U).prod C) (R.prod (U.prod C)):=measurePreserving_prodAssoc R U C
  let A₀:(RenewalOldInput n×I)×(RenewalPhase×ℝ)→ℝ≥0∞:=fun v=>Q (renewalRestoreInput (v.1,v.2.1),v.2.2)
  have hA₀:Measurable A₀:=hQ.comp ((renewalRestoreInput_measurable.comp
    (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  let B₀:(RenewalOldInput n×I)×(ℝ×RenewalPhase)→ℝ≥0∞:=fun v=>Q (renewalRestoreInput (v.1,v.2.2),v.2.1)
  have hB₀:Measurable B₀:=hQ.comp ((renewalRestoreInput_measurable.comp
    (measurable_fst.prodMk measurable_snd.snd)).prodMk measurable_snd.fst)
  calc
    _=∫⁻v,Z v∂(R.prod C).prod U:=by
      rw [lintegral_prod _ hZ.aemeasurable]
    _=∫⁻v,A₀ v∂R.prod (C.prod U):=by
      rw [←ha.map_eq,lintegral_map hA₀ ha.measurable];rfl
    _=∫⁻v,B₀ v∂R.prod (U.prod C):=by
      rw [lintegral_prod _ hA₀.aemeasurable,lintegral_prod _ hB₀.aemeasurable]
      apply lintegral_congr
      intro x
      exact (lintegral_prod_swap (μ:=C) (ν:=U) (fun v=>A₀ (x,v))).symm
    _=∫⁻v,Z' v∂(R.prod U).prod C:=by
      rw [←hb.map_eq,lintegral_map hB₀ hb.measurable];rfl
    _=_:=rfl

end Caloric.Actual
