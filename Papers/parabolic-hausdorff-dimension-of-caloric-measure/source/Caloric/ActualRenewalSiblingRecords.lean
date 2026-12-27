import Caloric.ActualSiblingProductShuffle
import Caloric.ActualPhysicalPairFamilyLaw

/-! Genuine product references with old-data parent records and
independent newborn phase, retaining full output time×child.
All permutations preserve counting and Lebesgue measure exactly. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1100000

abbrev RenewalSiblingFamily (n k:ℕ):=RenewalFamily n×(Fin k→Bool)

def renewalSiblingFamilyMeasure (n k:ℕ):Measure (RenewalSiblingFamily n k):=
  (renewalEnvironment n).prod Measure.count

instance (n k:ℕ):SigmaFinite (renewalSiblingFamilyMeasure n k):=by
  unfold renewalSiblingFamilyMeasure
  infer_instance

def renewalSiblingOutput {n k:ℕ}(w:RenewalSiblingFamily n k×RenewalPhase)(t:ℝ)(b:Bool):
    RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool)):=
  (renewalInsertClock (Fin.last n) w.1.1 w.2,t,actualCantorChild w.1.2 b)

theorem renewalSiblingOutput_measurable {n k:ℕ}:
    Measurable (fun z:(RenewalSiblingFamily n k×RenewalPhase)×(ℝ×Bool)=>
      renewalSiblingOutput z.1 z.2.1 z.2.2):=by
  have hC:Measurable (fun v:(Fin k→Bool)×Bool=>actualCantorChild v.1 v.2):=measurable_of_countable _
  have hW:Measurable (fun z:(RenewalSiblingFamily n k×RenewalPhase)×(ℝ×Bool)=>
      renewalInsertClock (Fin.last n) z.1.1.1 z.1.2):=
    (renewalInsertClock_joint_measurable (Fin.last n)).comp (measurable_fst.snd.prodMk measurable_fst.fst.fst)
  exact hW.prodMk (measurable_snd.fst.prodMk (hC.comp (measurable_fst.fst.snd.prodMk measurable_snd.snd)))

theorem renewalSiblingOutput_lintegral {n k:ℕ}
    (H:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞)(hH:Measurable H):
    (∫⁻v,H v∂(renewalEnvironment (n+1)).prod
        ((volume:Measure ℝ).prod (Measure.count:Measure (Fin (k+1)→Bool))))=
      ∫⁻z,H (renewalSiblingOutput z.1 z.2.1 z.2.2)
        ∂((renewalSiblingFamilyMeasure n k).prod renewalClockMeasure).prod
          ((volume:Measure ℝ).prod (Measure.count:Measure Bool)):=by
  let I:=Fin (k+1)→Bool
  let e:RenewalIncomingParam n×I≃ᵐRenewalFamily (n+1)×(ℝ×I):=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e ((renewalParameterLaw n).prod (Measure.count:Measure I))
      ((renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure I))):=
    measurePreserving_prodAssoc (renewalEnvironment (n+1)) volume Measure.count
  rw [←he.map_eq,lintegral_map hH he.measurable]
  change (∫⁻v,(H∘e) v∂(renewalParameterLaw n).prod (Measure.count:Measure I))=_
  rw [renewalRestoreInput_lintegral (H∘e) (hH.comp he.measurable)]
  let F:((RenewalOldInput n×I)×RenewalPhase)→ℝ≥0∞:=fun v=>H (e (renewalRestoreInput v))
  have hF:Measurable F:=(hH.comp he.measurable).comp renewalRestoreInput_measurable
  change (∫⁻v,F v∂_)=_
  exact actualSiblingRecordPhase_lintegral (renewalEnvironment n) renewalClockMeasure k F hF

def renewalSiblingInput {n k:ℕ}
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(b:Bool)
    (z:RenewalSiblingFamily n k×ℝ):ℝ≥0∞:=
  f ((z.1.1,z.2),actualCantorChild z.1.2 b)

theorem renewalSiblingInput_measurable {n k:ℕ}
    {f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞}(hf:Measurable f)(b:Bool):
    Measurable (renewalSiblingInput f b):=
  hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
    ((measurable_of_countable (actualCantorChild · b)).comp measurable_fst.snd))

def renewalIsolatedDensity {n k:ℕ}(d:ℝ≥0)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)
    (v:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):ℝ≥0∞:=
  physicalPairFamilyDensity d (v.2.2 (Fin.last k)) (renewalSiblingInput f false) (renewalSiblingInput f true)
    ((renewalForgetNewest v.1,actualWordParent v.2.2),(v.1 (Fin.last n),v.2.1))

theorem renewalIsolatedDensity_measurable {n k:ℕ}(d:ℝ≥0)
    {f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞}(hf:Measurable f):
    Measurable (renewalIsolatedDensity d f):=by
  let F:=renewalSiblingInput f false
  let G:=renewalSiblingInput f true
  have hM:Measurable (fun v:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))=>
      ((renewalForgetNewest v.1,actualWordParent v.2.2),(v.1 (Fin.last n),v.2.1))):=
    ((renewalForgetNewest_measurable.comp measurable_fst).prodMk
      (actualWordParent_measurable.comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd.fst)
  have hB:Measurable (fun v:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))=>v.2.2 (Fin.last k)):=
    (measurable_pi_apply (Fin.last k)).comp measurable_snd.snd
  have hF(i:Bool):Measurable (physicalPairFamilyDensity d i F G):=
    physicalPairFamilyDensity_measurable d i (renewalSiblingInput_measurable hf false)
      (renewalSiblingInput_measurable hf true)
  unfold renewalIsolatedDensity
  have he:(fun v:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))=>
    physicalPairFamilyDensity d (v.2.2 (Fin.last k)) F G
      ((renewalForgetNewest v.1,actualWordParent v.2.2),(v.1 (Fin.last n),v.2.1)))=
      fun v=>if v.2.2 (Fin.last k)=false then physicalPairFamilyDensity d false F G
      ((renewalForgetNewest v.1,actualWordParent v.2.2),(v.1 (Fin.last n),v.2.1))
      else physicalPairFamilyDensity d true F G
      ((renewalForgetNewest v.1,actualWordParent v.2.2),(v.1 (Fin.last n),v.2.1)):=by
    funext v
    cases h:v.2.2 (Fin.last k)<;>simp [h]
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun hB measurable_const) ((hF false).comp hM) ((hF true).comp hM)

theorem renewalIsolatedDensity_sibling {n k:ℕ}(d:ℝ≥0)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)
    (z:RenewalSiblingFamily n k×RenewalPhase)(t:ℝ)(b:Bool):
    renewalIsolatedDensity d f (renewalSiblingOutput z t b)=
      physicalPairFamilyDensity d b (renewalSiblingInput f false) (renewalSiblingInput f true)
        (z.1,(z.2,t)):=by
  have he:=renewalRestoreInput_project ((z.1.1,t),actualCantorChild z.1.2 b) z.2
  have hW:renewalForgetNewest (renewalInsertClock (Fin.last n) z.1.1 z.2)=z.1.1:=
    congrArg (fun v:RenewalOldInput n×(Fin (k+1)→Bool)=>v.1.1) he
  have hB:=congrArg Prod.snd ((actualBinaryWordSplit k).apply_symm_apply (z.1.2,b))
  have hP:=congrArg Prod.fst ((actualBinaryWordSplit k).apply_symm_apply (z.1.2,b))
  change actualCantorChild z.1.2 b (Fin.last k)=b at hB
  change actualWordParent (actualCantorChild z.1.2 b)=z.1.2 at hP
  change physicalPairFamilyDensity d (actualCantorChild z.1.2 b (Fin.last k))
    (renewalSiblingInput f false) (renewalSiblingInput f true)
    ((renewalForgetNewest (renewalInsertClock (Fin.last n) z.1.1 z.2),actualWordParent (actualCantorChild z.1.2 b)),
      (renewalInsertClock (Fin.last n) z.1.1 z.2 (Fin.last n),t))=_
  rw [hB,hP,hW,renewalInsertClock_same]

end Caloric.Actual
