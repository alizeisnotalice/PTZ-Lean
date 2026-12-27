import Caloric.ActualRenewalOldInputJoint
import Caloric.ActualRenewalReferenceScale

/-! Exact true independent newest phase reassembly on the
complete old clock×time×child input record. The location law
may subsequently be sampled from the old data only. No phase
distribution is lost when passing to literal Lemma8 TV. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000
variable {I:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I]

instance (n:ℕ):SigmaFinite (renewalOldParameterLaw n):=by unfold renewalOldParameterLaw;infer_instance

def renewalRestoreInput {n:ℕ}(v:(RenewalOldInput n×I)×RenewalPhase):RenewalIncomingParam n×I:=
  ((renewalInsertClock (Fin.last n) v.1.1.1 v.2,v.1.1.2),v.1.2)

theorem renewalRestoreInput_measurable {n:ℕ}:Measurable (renewalRestoreInput (n:=n) (I:=I)):=by
  have hW:Measurable (fun v:(RenewalOldInput n×I)×RenewalPhase=>
      renewalInsertClock (Fin.last n) v.1.1.1 v.2):=
    (renewalInsertClock_joint_measurable (Fin.last n)).comp (measurable_snd.prodMk measurable_fst.fst.fst)
  exact (hW.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd

theorem renewalRestoreInput_project {n:ℕ}(x:RenewalOldInput n×I)(w:RenewalPhase):
    renewalOldInputRecord (renewalRestoreInput (x,w))=x:=by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change renewalInsertClock (Fin.last n) x.1.1 w j.castSucc=x.1.1 j
      rw [←Fin.succAbove_last_apply,renewalInsertClock_other]
    · rfl
  · rfl

theorem renewalRestoreInput_newest {n:ℕ}(x:RenewalOldInput n×I)(w:RenewalPhase):
    (renewalRestoreInput (x,w)).1.1 (Fin.last n)=w:=
  renewalInsertClock_same (Fin.last n) _ _

theorem renewalRestoreInput_lintegral {n:ℕ}
    (F:RenewalIncomingParam n×I→ℝ≥0∞)(hF:Measurable F):
    (∫⁻z,F z∂(renewalParameterLaw n).prod (Measure.count:Measure I))=
      ∫⁻v,F (renewalRestoreInput v)∂((renewalOldParameterLaw n).prod (Measure.count:Measure I)).prod renewalClockMeasure:=by
  letI:SigmaFinite (renewalParameterLaw n):=by unfold renewalParameterLaw;infer_instance
  let R:Measure (ℝ×I):=(volume:Measure ℝ).prod Measure.count
  let μ:=renewalEnvironment n
  let ν:=renewalEnvironment (n+1)
  let Q:RenewalFamily (n+1)×(ℝ×I)→ℝ≥0∞:=fun z=>F ((z.1,z.2.1),z.2.2)
  have hQ:Measurable Q:=hF.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  let e:RenewalIncomingParam n×I≃ᵐRenewalFamily (n+1)×(ℝ×I):=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e ((renewalParameterLaw n).prod (Measure.count:Measure I)) (ν.prod R):=
    measurePreserving_prodAssoc ν (volume:Measure ℝ) (Measure.count:Measure I)
  let e₀:RenewalOldInput n×I≃ᵐRenewalFamily n×(ℝ×I):=MeasurableEquiv.prodAssoc
  have he₀:MeasurePreserving e₀ ((renewalOldParameterLaw n).prod (Measure.count:Measure I)) (μ.prod R):=
    measurePreserving_prodAssoc μ (volume:Measure ℝ) (Measure.count:Measure I)
  let H:RenewalPhase×(RenewalFamily n×(ℝ×I))→ℝ≥0∞:=fun z=>
    Q (renewalInsertClock (Fin.last n) z.2.1 z.1,z.2.2)
  have hW:Measurable (fun z:RenewalPhase×(RenewalFamily n×(ℝ×I))=>renewalInsertClock (Fin.last n) z.2.1 z.1):=
    (renewalInsertClock_joint_measurable (Fin.last n)).comp (measurable_fst.prodMk measurable_snd.fst)
  have hH:Measurable H:=hQ.comp (hW.prodMk measurable_snd.snd)
  let V:((RenewalOldInput n×I)×RenewalPhase)→ℝ≥0∞:=fun z=>F (renewalRestoreInput z)
  have hV:Measurable V:=hF.comp renewalRestoreInput_measurable
  calc
    _=∫⁻z,Q z∂ν.prod R:=by rw [←he.map_eq,lintegral_map hQ he.measurable];rfl
    _=∫⁻z,H z∂renewalClockMeasure.prod (μ.prod R):=
      renewal_environment_section_lintegral (Fin.last n) R Q
    _=∫⁻z,H (z.2,z.1)∂(μ.prod R).prod renewalClockMeasure:=by
      exact (lintegral_prod_swap (μ:=renewalClockMeasure) (ν:=μ.prod R) H).symm
    _=_:=by
      let a:((RenewalOldInput n×I)×RenewalPhase)≃ᵐ((RenewalFamily n×(ℝ×I))×RenewalPhase):=
        MeasurableEquiv.prodCongr e₀ (MeasurableEquiv.refl _)
      have ha:MeasurePreserving a (((renewalOldParameterLaw n).prod (Measure.count:Measure I)).prod renewalClockMeasure)
        ((μ.prod R).prod renewalClockMeasure):=he₀.prod (MeasurePreserving.id renewalClockMeasure)
      let U:((RenewalFamily n×(ℝ×I))×RenewalPhase)→ℝ≥0∞:=fun z=>H (z.2,z.1)
      have hU:Measurable U:=hH.comp measurable_swap
      change (∫⁻z,U z∂(μ.prod R).prod renewalClockMeasure)=_
      rw [←ha.map_eq,lintegral_map hU ha.measurable]
      rfl

end Caloric.Actual
