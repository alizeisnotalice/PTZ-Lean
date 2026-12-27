import Caloric.ActualPairFamilyTransfer

/-! Fixed actual phase physical hit law with one arbitrary
old-data-dependent incoming weight. Includes the closed-start
diagonal component because pairJointContact is the genuine
full physical contact law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1400000
variable {W:Type*}[MeasurableSpace W]

def pairFamilyConditional (origin dest:Bool)(f:W×ℝ→ℝ≥0∞)(v:W×RenewalPhase):Measure ℝ:=
  Measure.map Prod.snd ((pairJointContact origin dest v.2).withDensity (fun z=>f (v.1,z.1)))

theorem pairFamilyConditional_test (origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)(v:W×RenewalPhase)
    {H:ℝ→ℝ≥0∞}(hH:Measurable H):
    (∫⁻t,H t∂pairFamilyConditional origin dest f v)=
      ∫⁻s,∫⁻p,if (s,p)∈pairRunEvent origin dest v.2 then
        f (v.1,s)*H (pairRunRecord origin v.2 (s,p)).1 else 0
        ∂wienerMeasure 1∂volume:=by
  have hf':Measurable (fun z:ℝ×ℝ=>f (v.1,z.1)):=hf.comp (measurable_const.prodMk measurable_fst)
  have hH':Measurable (fun z:ℝ×ℝ=>H z.2):=hH.comp measurable_snd
  unfold pairFamilyConditional
  rw [lintegral_map hH measurable_snd]
  change (∫⁻z,(fun a:ℝ×ℝ=>H a.2) z∂(pairJointContact origin dest v.2).withDensity
    (fun a:ℝ×ℝ=>f (v.1,a.1)))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hf' hH',pairJointContact_integral origin dest _ (hf'.mul hH')]
  rfl

theorem pairFamilyConditional_mass_le (origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)(v:W×RenewalPhase):
    pairFamilyConditional origin dest f v univ≤∫⁻s,f (v.1,s)∂volume:=by
  rw [←lintegral_one]
  have h:=pairFamilyConditional_test origin dest hf v (H:=fun _=>1) measurable_const
  rw [h]
  apply lintegral_mono
  intro s
  calc
    _≤∫⁻p,f (v.1,s)∂wienerMeasure 1:=by
      apply lintegral_mono
      intro p
      change (if (s,p)∈pairRunEvent origin dest v.2 then f (v.1,s)*1 else 0)≤f (v.1,s)
      split <;> simp
    _=_:=by simp

end Caloric.Actual
