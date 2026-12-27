import Caloric.ActualPairFamilySection

/-! Factored true fixed-phase test, with no large elaboration
of a nested unknown conditional measure. Source-only after
the immutable family checkpoint; no new compiler held. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000
variable {W:Type*}[MeasurableSpace W]

def pairFamilySectionProj (W:Type*) :((W×RenewalPhase)×PairRunSample)→RenewalPhase×PairRunSample:=
  fun z=>(z.1.2,z.2)

theorem pairFamilySectionProj_measurable:Measurable (pairFamilySectionProj W):=
  measurable_fst.snd.prodMk measurable_snd

def pairFamilySectionInput (W:Type*) :((W×RenewalPhase)×PairRunSample)→W×ℝ:=
  fun z=>(z.1.1,z.2.1)

theorem pairFamilySectionInput_measurable:Measurable (pairFamilySectionInput W):=
  measurable_fst.fst.prodMk measurable_snd.fst

def pairFamilySectionEvent (W:Type*) (origin dest:Bool):Set ((W×RenewalPhase)×PairRunSample):=
  pairFamilySectionProj W ⁻¹' {v:RenewalPhase×PairRunSample|v.2∈pairRunEvent origin dest v.1}

theorem pairFamilySectionEvent_measurable (origin dest:Bool):
    MeasurableSet (pairFamilySectionEvent W origin dest):=
  (pairFamilySectionProj_measurable (W:=W)) (pairRunEvent_joint_measurable origin dest)

def pairFamilySectionResult (origin:Bool):((W×RenewalPhase)×PairRunSample)→ℝ:=
  (fun v:RenewalPhase×PairRunSample=>(pairRunRecord origin v.1 v.2).1) ∘ pairFamilySectionProj W

theorem pairFamilySectionResult_measurable(origin:Bool):
    Measurable (pairFamilySectionResult (W:=W) origin):=
  (pairRunRecord_joint_measurable origin).fst.comp pairFamilySectionProj_measurable

def pairFamilySectionIntegrand (origin dest:Bool)(f:W×ℝ→ℝ≥0∞)
    (H:ℝ→ℝ≥0∞):((W×RenewalPhase)×PairRunSample)→ℝ≥0∞:=
  (pairFamilySectionEvent W origin dest).indicator
    ((f∘pairFamilySectionInput W)*(H∘pairFamilySectionResult origin))

theorem pairFamilySectionIntegrand_measurable (origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f){H:ℝ→ℝ≥0∞}(hH:Measurable H):
    Measurable (pairFamilySectionIntegrand origin dest f H):=
  ((hf.comp pairFamilySectionInput_measurable).mul
    (hH.comp (pairFamilySectionResult_measurable origin))).indicator
      (pairFamilySectionEvent_measurable origin dest)

theorem pairFamilySectionIntegrand_apply (origin dest:Bool)(f:W×ℝ→ℝ≥0∞)
    (H:ℝ→ℝ≥0∞)(v:W×RenewalPhase)(z:PairRunSample):
    pairFamilySectionIntegrand origin dest f H (v,z)=
      if z∈pairRunEvent origin dest v.2 then
        f (v.1,z.1)*H (pairRunRecord origin v.2 z).1 else 0:=by
  unfold pairFamilySectionIntegrand
  rw [Set.indicator_apply]
  rfl

theorem pairFamilySection_integral_formula (origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f){H:ℝ→ℝ≥0∞}(hH:Measurable H)(v:W×RenewalPhase):
    (∫⁻t,H t∂pairFamilyConditional origin dest f v)=
      ∫⁻z,pairFamilySectionIntegrand origin dest f H (v,z)∂(volume.prod (wienerMeasure 1)):=by
  let F:PairRunSample→ℝ≥0∞:=fun z=>pairFamilySectionIntegrand origin dest f H (v,z)
  have hF:Measurable F:=(pairFamilySectionIntegrand_measurable origin dest hf hH).comp
    (measurable_const.prodMk measurable_id)
  change _=∫⁻z,F z∂volume.prod (wienerMeasure 1)
  rw [lintegral_prod _ hF.aemeasurable,pairFamilyConditional_test origin dest hf v hH]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro p
  exact (pairFamilySectionIntegrand_apply origin dest f H v (s,p)).symm

theorem pairFamilySection_eval_formula (origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)(E:Set ℝ)(hE:MeasurableSet E)(v:W×RenewalPhase):
    pairFamilyConditional origin dest f v E=
      ∫⁻z,pairFamilySectionIntegrand origin dest f (E.indicator 1) (v,z)
        ∂(volume.prod (wienerMeasure 1)):=by
  have hH:Measurable (E.indicator (1:ℝ→ℝ≥0∞)):=measurable_const.indicator hE
  exact (lintegral_indicator_one hE).symm.trans
    (pairFamilySection_integral_formula origin dest hf hH v)

end Caloric.Actual
