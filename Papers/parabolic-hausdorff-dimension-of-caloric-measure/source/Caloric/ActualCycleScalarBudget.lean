import Caloric.ActualCycleTaylorBound

/-! The actual scalar Palm-cycle integration and finite-output budget,
with no use of the pending physical contact identification. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function intervalIntegral
set_option maxHeartbeats 600000

lemma pairCycle_lintegral_formula {G:PalmAge→ℝ≥0∞} (hG:Measurable G) :
    (∫⁻p,G p∂pairCycleMeasure)=∫⁻ω,∫⁻r in Ioo 0 (renewalGap ω 0),G (ω,r)∂volume∂renewalPalm := by
  unfold pairCycleMeasure pairAgeProduct
  rw [←lintegral_indicator pairCycleSet_measurable,lintegral_prod _ (hG.indicator pairCycleSet_measurable).aemeasurable]
  apply lintegral_congr
  intro ω
  rw [←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro r
  by_cases h:r∈Ioo 0 (renewalGap ω 0)
  · rw [indicator_of_mem (show (ω,r)∈pairCycleSet from h),indicator_of_mem h]
  · rw [indicator_of_notMem (show (ω,r)∉pairCycleSet from h),indicator_of_notMem h]

lemma pairCycle_output_finite_ae (side:Bool) :
    ∀ᵐp∂pairCycleMeasure,actualPairClosedOutput p.1 0 side p.2≠⊤ := by
  have hA: ∀ᵐp∂pairAgeProduct,0<p.2→actualPairClosedOutput p.1 0 side p.2≠⊤ := by
    unfold pairAgeProduct
    have hM:MeasurableSet {p:PalmAge|0<p.2→actualPairClosedOutput p.1 0 side p.2≠⊤}:=by
      classical
      have he:{p:PalmAge|0<p.2→actualPairClosedOutput p.1 0 side p.2≠⊤}=
          {p:PalmAge|¬0<p.2}∪{p:PalmAge|actualPairClosedOutput p.1 0 side p.2≠⊤}:=by
        ext p;simp only [Set.mem_setOf_eq,Set.mem_union];tauto
      rw [he]
      exact (measurableSet_lt (measurable_const : Measurable (fun _:PalmAge=>(0:ℝ))) measurable_snd).compl.union
        (measurableSet_eq_fun (actualPairClosedOutput_measurable 0 side) measurable_const).compl
    apply (Measure.ae_prod_iff_ae_ae hM).2
    apply ae_of_all
    intro ω
    filter_upwards [actual_closed_output_small_caps] with r hr hPos
    by_cases h:r≤1
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hr hPos ω side).1 h)
    · exact ne_top_of_le_ne_top (by norm_num : (2:ℝ≥0∞)≠∞) (actual_closed_output_late_cap ω side (le_of_not_ge h))
  filter_upwards [ae_mono Measure.restrict_le_self hA,pairCycle_age_AE] with p h hp
  exact h hp.1

/-- True first-age power envelope has exact integral 1024 over the
actual expected cycle. The remaining constant has integral 6·27. -/
lemma pairCycleTaylorEnvelope_integral : Integrable pairCycleTaylorEnvelope pairCycleMeasure ∧
    (∫p,pairCycleTaylorEnvelope p∂pairCycleMeasure)=1024+6*27 := by
  let S:Set PalmAge := {p|p.2∈Ioo (0:ℝ) 1}
  let A(p:PalmAge):ℝ:=128*p.2^(-7/8:ℝ)
  have hS:MeasurableSet S:=measurable_snd measurableSet_Ioo
  have hM:pairCycleMeasure.restrict S=renewalPalm.prod (volume.restrict (Ioo (0:ℝ) 1)) := by
    have hSet:S∩pairCycleSet=(univ:Set RenewalSample)×ˢ Ioo (0:ℝ) 1 := by
      ext p
      change (p.2∈Ioo (0:ℝ) 1∧0<p.2∧p.2<renewalGap p.1 0)↔p.1∈(univ:Set RenewalSample)∧p.2∈Ioo (0:ℝ) 1
      constructor
      · exact fun h=>⟨mem_univ _,h.1⟩
      · intro hp
        refine ⟨hp.2,hp.2.1,?_⟩
        linarith [hp.2.2,renewalGap_ge p.1 0]
    unfold pairCycleMeasure pairAgeProduct
    rw [Measure.restrict_restrict hS,hSet,←Measure.prod_restrict,Measure.restrict_univ]
  have hR:IntegrableOn (fun r:ℝ=>128*r^(-7/8:ℝ)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1)).mp
      (intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -7/8))).const_mul 128
  have hI:Integrable A (pairCycleMeasure.restrict S) := by
    rw [hM]
    exact hR.comp_snd renewalPalm
  have hInd:Integrable (S.indicator A) pairCycleMeasure := (integrable_indicator_iff hS).mpr hI
  have hInt:(∫p,S.indicator A p∂pairCycleMeasure)=1024 := by
    rw [MeasureTheory.integral_indicator hS,hM,integral_prod]
    · simp only [A,MeasureTheory.integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
      rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -7/8))]
      norm_num [Real.zero_rpow]
    · rw [←hM];exact hI
  have hE:pairCycleTaylorEnvelope=(S.indicator A+fun _=>6):=by
    funext p
    change (if p.2∈Ioo (0:ℝ) 1 then 128*p.2^(-7/8:ℝ) else 0)+6=S.indicator A p+6
    by_cases hp:p.2∈Ioo (0:ℝ) 1
    · rw [if_pos hp,indicator_of_mem (show p∈S from hp)] <;> rfl
    · rw [if_neg hp,indicator_of_notMem (show p∉S from hp)]
  rw [hE]
  refine ⟨hInd.add (integrable_const _),?_⟩
  have hAdd:=integral_add hInd (integrable_const (6:ℝ))
  change (∫p,S.indicator A p+6∂pairCycleMeasure)=_ at hAdd
  simp only [Pi.add_apply]
  rw [hAdd,hInt,MeasureTheory.integral_const]
  norm_num [measureReal_def,pairCycleMeasure_total]

end Caloric.Actual
