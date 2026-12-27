import Caloric.ActualRenewalReferenceScale

/-! Generic exact clock measure-preserving and time Jacobian
reference receiver, then concrete actual old/full phase
input/output references for the normalized L7 transport.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

variable {W C I:Type*}[MeasurableSpace W][MeasurableSpace C][MeasurableSpace I]
  [Countable I][MeasurableSingletonClass I]

/-- A measure-preserving clock map and inverse time normalization
have one exact Jacobian d on the clock×time×count reference. -/
theorem actual_clock_time_reference (μ:Measure W)(ν:Measure C)
    (J:W→C)(hJ:MeasurePreserving J μ ν){d:ℝ≥0}(hd:0<d)
    (H:C×(ℝ×I)→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂ν.prod ((volume:Measure ℝ).prod (Measure.count:Measure I)))=
      (d:ℝ≥0∞)*∫⁻z,H (J z.1,(d:ℝ)*z.2.1,z.2.2)
        ∂μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure I)):=by
  let R:Measure (ℝ×I):=(volume:Measure ℝ).prod Measure.count
  let F:C→ℝ≥0∞:=fun c=>∫⁻v,H (c,v)∂R
  have hF:Measurable F:=hH.lintegral_prod_right'
  let T:W×(ℝ×I)→C×(ℝ×I):=fun z=>(J z.1,(d:ℝ)*z.2.1,z.2.2)
  have hT:Measurable T:=(hJ.measurable.comp measurable_fst).prodMk
    ((measurable_const.mul measurable_snd.fst).prodMk measurable_snd.snd)
  let G:W→ℝ≥0∞:=fun w=>∫⁻v,H (T (w,v))∂R
  have hG:Measurable G:=(hH.comp hT).lintegral_prod_right'
  have hPoint(w:W):F (J w)=(d:ℝ≥0∞)*G w:=by
    let P:ℝ×I→ℝ≥0∞:=fun v=>H (J w,v)
    have hP:Measurable P:=hH.comp (measurable_const.prodMk measurable_id)
    let U:ℝ×I→ℝ×I:=fun v=>((d:ℝ)*v.1,v.2)
    have hU:Measurable U:=(measurable_const.mul measurable_fst).prodMk measurable_snd
    let Q:ℝ→ℝ≥0∞:=fun t=>∫⁻i,P (t,i)∂Measure.count
    have hQ:Measurable Q:=hP.lintegral_prod_right'
    change (∫⁻v,P v∂R)=(d:ℝ≥0∞)*∫⁻v,(P∘U) v∂R
    rw [lintegral_prod _ hP.aemeasurable,lintegral_prod _ (hP.comp hU).aemeasurable]
    exact actual_time_denormalize_integral hd Q hQ
  calc
    _=∫⁻c,F c∂ν:=lintegral_prod _ hH.aemeasurable
    _=∫⁻w,F (J w)∂μ:=by
      rw [←hJ.map_eq,lintegral_map hF hJ.measurable]
    _=∫⁻w,(d:ℝ≥0∞)*G w∂μ:=lintegral_congr hPoint
    _=(d:ℝ≥0∞)*∫⁻w,G w∂μ:=lintegral_const_mul _ hG
    _=_:=by
      congr 1
      change (∫⁻w,∫⁻v,(H∘T) (w,v)∂R∂μ)=∫⁻v,(H∘T) v∂μ.prod R
      exact (lintegral_prod _ (hH.comp hT).aemeasurable).symm

/-- True discarded-prefix integration for the old-only input
reference, with exact output labels untouched. -/
theorem renewalNormalizedOld_reference_integral {n m:ℕ}(hm:m≤n){d:ℝ≥0}(hd:0<d)
    (H:RenewalOldInput n×I→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂(renewalOldParameterLaw n).prod (Measure.count:Measure I))=
      (d:ℝ≥0∞)*∫⁻p,∫⁻v,H (renewalNormalizedOldMap hm d p v)∂renewalNormalizedOldReference n m I
        ∂renewalEnvironment m:=by
  let F:RenewalFamily n×(ℝ×I)→ℝ≥0∞:=fun z=>H ((z.1,z.2.1),z.2.2)
  have hF:Measurable F:=hH.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  let μ:Measure (RenewalFamily m×RenewalFamily (n-m)):=
    (renewalEnvironment m).prod (renewalEnvironment (n-m))
  let ν:=renewalEnvironment n
  let J:=renewalOldPrefixJoin hm
  have hJ:MeasurePreserving J μ ν:=renewalOldPrefixJoin_measurePreserving hm
  let R:Measure (ℝ×I):=(volume:Measure ℝ).prod Measure.count
  have hA:MeasurePreserving
      (MeasurableEquiv.prodAssoc:RenewalOldInput n×I≃ᵐRenewalFamily n×(ℝ×I))
      ((renewalOldParameterLaw n).prod (Measure.count:Measure I)) (ν.prod R):=
    measurePreserving_prodAssoc (renewalEnvironment n) (volume:Measure ℝ) (Measure.count:Measure I)
  calc
    _=∫⁻z,F z∂ν.prod R:=by
      rw [←hA.map_eq,lintegral_map hF hA.measurable]
      rfl
    _=(d:ℝ≥0∞)*∫⁻z,F (J z.1,(d:ℝ)*z.2.1,z.2.2)∂μ.prod R:=
      actual_clock_time_reference μ ν J hJ hd F hF
    _=_:=by
      let P:RenewalFamily m×RenewalNormalizedOld n m I→ℝ≥0∞:=fun v=>
        H (renewalNormalizedOldMap hm d v.1 v.2)
      have hP:Measurable P:=hH.comp (renewalNormalizedOldMap_measurable hm d)
      let e:((RenewalFamily m×RenewalFamily (n-m))×(ℝ×I))≃ᵐ
        RenewalFamily m×RenewalNormalizedOld n m I:=MeasurableEquiv.prodAssoc
      have he:MeasurePreserving e (μ.prod R)
        ((renewalEnvironment m).prod (renewalNormalizedOldReference n m I)):=
        measurePreserving_prodAssoc (renewalEnvironment m) (renewalEnvironment (n-m)) R
      letI:SFinite (renewalNormalizedOldReference n m I):=by unfold renewalNormalizedOldReference;infer_instance
      rw [←lintegral_prod _ hP.aemeasurable,←he.map_eq,lintegral_map hP he.measurable]
      rfl

/-- True discarded-prefix integration for full output reference,
including actual newest phase. Same time Jacobian as old input. -/
theorem renewalNormalizedOut_reference_integral {n m:ℕ}(hm:m≤n){d:ℝ≥0}(hd:0<d)
    (H:RenewalFamily (n+1)×(ℝ×I)→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂(renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure I)))=
      (d:ℝ≥0∞)*∫⁻p,∫⁻v,H (renewalNormalizedOutMap hm d p v)∂renewalNormalizedOutReference n m I
        ∂renewalEnvironment m:=by
  let μ:Measure (RenewalFamily m×(RenewalFamily (n-m)×RenewalPhase)):=
    (renewalEnvironment m).prod ((renewalEnvironment (n-m)).prod renewalClockMeasure)
  let ν:=renewalEnvironment (n+1)
  let J:RenewalFamily m×(RenewalFamily (n-m)×RenewalPhase)→RenewalFamily (n+1):=
    fun v=>renewalNormalizedFullClock hm v.1 v.2.1 v.2.2
  have hJ:MeasurePreserving J μ ν:=renewalFullClock_product_measurePreserving hm
  let R:Measure (ℝ×I):=(volume:Measure ℝ).prod Measure.count
  calc
    _=(d:ℝ≥0∞)*∫⁻z,H (J z.1,(d:ℝ)*z.2.1,z.2.2)∂μ.prod R:=
      actual_clock_time_reference μ ν J hJ hd H hH
    _=_:=by
      let P:RenewalFamily m×RenewalNormalizedOut n m I→ℝ≥0∞:=fun v=>
        H (renewalNormalizedOutMap hm d v.1 v.2)
      have hP:Measurable P:=hH.comp (renewalNormalizedOutMap_measurable hm d)
      let e:((RenewalFamily m×(RenewalFamily (n-m)×RenewalPhase))×(ℝ×I))≃ᵐ
        RenewalFamily m×RenewalNormalizedOut n m I:=MeasurableEquiv.prodAssoc
      have he:MeasurePreserving e (μ.prod R)
        ((renewalEnvironment m).prod (renewalNormalizedOutReference n m I)):=
        measurePreserving_prodAssoc (renewalEnvironment m)
          ((renewalEnvironment (n-m)).prod renewalClockMeasure) R
      letI:SFinite (renewalNormalizedOutReference n m I):=by unfold renewalNormalizedOutReference;infer_instance
      rw [←lintegral_prod _ hP.aemeasurable,←he.map_eq,lintegral_map hP he.measurable]
      rfl

end Caloric.Actual
