import Caloric.ActualRenewalRestrictedSiblingTest

/-! Exact original physical input/output references as external
older-clock/parent blocks of true n=0 restricted sibling lists.
The empty active older phase is a probability on a singleton.
Both references obtain the identical d Jacobian. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

theorem actual_empty_clock_lintegral (F:ClockOld 0→ℝ≥0∞):
    (∫⁻w,F w∂oldClockMeasure 0)=F renewalRestrictedSiblingOld0:=by
  have he:F=fun _=>F renewalRestrictedSiblingOld0:=by
    funext w
    exact congrArg F (Subsingleton.elim _ _)
  rw [he,lintegral_const,measure_univ,mul_one]

theorem actual_restricted_zero_input_reference (F:RestrictedListInput 0 Bool→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂restrictedListInputReference 0 Bool)=
      ∫⁻v,F (renewalRestrictedSiblingInput v.1 v.2)∂(volume:Measure ℝ).prod (Measure.count:Measure Bool):=by
  unfold restrictedListInputReference
  rw [lintegral_prod _ hF.aemeasurable,actual_empty_clock_lintegral]
  rfl

theorem actual_restricted_zero_output_reference (F:RestrictedListOutput 0 Bool→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂restrictedListOutputReference 0 Bool)=
      ∫⁻v,F ((renewalRestrictedSiblingOld0,v.1),v.2)∂renewalClockMeasure.prod
        ((volume:Measure ℝ).prod (Measure.count:Measure Bool)):=by
  let V:Measure (ℝ×Bool):=(volume:Measure ℝ).prod Measure.count
  let e:RestrictedListOutput 0 Bool≃ᵐClockOld 0×(RenewalPhase×(ℝ×Bool)):=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e (restrictedListOutputReference 0 Bool)
      ((oldClockMeasure 0).prod (renewalClockMeasure.prod V)):=
    measurePreserving_prodAssoc _ _ _
  let G:ClockOld 0×(RenewalPhase×(ℝ×Bool))→ℝ≥0∞:=F∘e.symm
  have hG:Measurable G:=hF.comp e.symm.measurable
  calc
    _=∫⁻v,G v∂(oldClockMeasure 0).prod (renewalClockMeasure.prod V):=by
      rw [←he.map_eq,lintegral_map hG he.measurable]
      rfl
    _=_:=by rw [lintegral_prod _ hG.aemeasurable,actual_empty_clock_lintegral];rfl

theorem renewalRestrictedSibling_in_reference {n k:ℕ}{d:ℝ≥0}(hd:0<d)
    (F:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin (k+1)→Bool)))=
      (d:ℝ≥0∞)*∫⁻z,∫⁻v,F (renewalRestrictedSiblingIn d z v)
        ∂restrictedListInputReference 0 Bool∂renewalSiblingFamilyMeasure n k:=by
  change (∫⁻z,F z∂((renewalEnvironment n).prod (volume:Measure ℝ)).prod (Measure.count:Measure (Fin (k+1)→Bool)))=_
  rw [actualSiblingRecord_lintegral (renewalEnvironment n) k F hF]
  let μ:=renewalSiblingFamilyMeasure n k
  let V:Measure (ℝ×Bool):=(volume:Measure ℝ).prod Measure.count
  let Q:RenewalSiblingFamily n k×(ℝ×Bool)→ℝ≥0∞:=fun z=>F ((z.1.1,z.2.1),actualCantorChild z.1.2 z.2.2)
  have hC:Measurable (fun v:(Fin k→Bool)×Bool=>actualCantorChild v.1 v.2):=measurable_of_countable _
  have hQ:Measurable Q:=hF.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (hC.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  let T:RenewalSiblingFamily n k×RestrictedListInput 0 Bool→ℝ≥0∞:=
    fun z=>F (renewalRestrictedSiblingIn d z.1 z.2)
  have hT:Measurable T:=hF.comp (renewalRestrictedSiblingIn_measurable d)
  change (∫⁻z,Q z∂μ.prod V)=_
  rw [lintegral_prod _ hQ.aemeasurable,←lintegral_const_mul _ hT.lintegral_prod_right']
  apply lintegral_congr
  intro z
  have hTz:Measurable (fun v:RestrictedListInput 0 Bool=>T (z,v)):=hT.comp (measurable_const.prodMk measurable_id)
  change (∫⁻v,Q (z,v)∂V)=(d:ℝ≥0∞)*∫⁻v,T (z,v)∂restrictedListInputReference 0 Bool
  rw [actual_restricted_zero_input_reference _ hTz]
  exact actual_pair_time_denormalize_lintegral hd _ (hQ.comp (measurable_const.prodMk measurable_id))

theorem renewalRestrictedSibling_out_reference {n k:ℕ}{d:ℝ≥0}(hd:0<d)
    (F:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂(renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure (Fin (k+1)→Bool))))=
      (d:ℝ≥0∞)*∫⁻z,∫⁻v,F (renewalRestrictedSiblingOut d z v)
        ∂restrictedListOutputReference 0 Bool∂renewalSiblingFamilyMeasure n k:=by
  rw [renewalSiblingOutput_lintegral F hF]
  let μ:=renewalSiblingFamilyMeasure n k
  let τ:=renewalClockMeasure
  let V:Measure (ℝ×Bool):=(volume:Measure ℝ).prod Measure.count
  let e:((RenewalSiblingFamily n k×RenewalPhase)×(ℝ×Bool))≃ᵐ
    RenewalSiblingFamily n k×(RenewalPhase×(ℝ×Bool)):=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e ((μ.prod τ).prod V) (μ.prod (τ.prod V)):=
    measurePreserving_prodAssoc μ τ V
  let Q:RenewalSiblingFamily n k×(RenewalPhase×(ℝ×Bool))→ℝ≥0∞:=
    fun z=>F (renewalSiblingOutput (z.1,z.2.1) z.2.2.1 z.2.2.2)
  have hQ:Measurable Q:=(hF.comp renewalSiblingOutput_measurable).comp e.symm.measurable
  let T:RenewalSiblingFamily n k×RestrictedListOutput 0 Bool→ℝ≥0∞:=
    fun z=>F (renewalRestrictedSiblingOut d z.1 z.2)
  have hT:Measurable T:=hF.comp (renewalRestrictedSiblingOut_measurable d)
  calc
    _=∫⁻v,Q v∂μ.prod (τ.prod V):=by rw [←he.map_eq,lintegral_map hQ he.measurable];rfl
    _=_:=by
      rw [lintegral_prod _ hQ.aemeasurable,←lintegral_const_mul _ hT.lintegral_prod_right']
      apply lintegral_congr
      intro z
      have hQz:Measurable (fun v:RenewalPhase×(ℝ×Bool)=>Q (z,v)):=hQ.comp (measurable_const.prodMk measurable_id)
      have hTz:Measurable (fun v:RestrictedListOutput 0 Bool=>T (z,v)):=hT.comp (measurable_const.prodMk measurable_id)
      change (∫⁻v,Q (z,v)∂τ.prod V)=(d:ℝ≥0∞)*∫⁻v,T (z,v)∂restrictedListOutputReference 0 Bool
      rw [actual_restricted_zero_output_reference _ hTz,lintegral_prod _ hQz.aemeasurable]
      let S:RenewalPhase×(ℝ×Bool)→ℝ≥0∞:=fun v=>Q (z,(v.1,(d:ℝ)*v.2.1,v.2.2))
      have hS:Measurable S:=hQz.comp (measurable_fst.prodMk ((measurable_const.mul measurable_snd.fst).prodMk measurable_snd.snd))
      change _=(d:ℝ≥0∞)*∫⁻v,S v∂τ.prod V
      rw [lintegral_prod _ hS.aemeasurable,←lintegral_const_mul _ hS.lintegral_prod_right']
      apply lintegral_congr
      intro w
      exact actual_pair_time_denormalize_lintegral hd _ (hQz.comp (measurable_const.prodMk measurable_id))

end Caloric.Actual
