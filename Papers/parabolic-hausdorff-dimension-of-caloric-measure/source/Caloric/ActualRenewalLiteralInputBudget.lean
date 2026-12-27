import Caloric.ActualRenewalLiteralParentEnergy

/-! Actual old-coordinate energy of the genuine canonical
physical input child densities and sibling split. Both derive
from the actual previous stage kernel and true carrier labels;
no input norm premise is introduced. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1100000

theorem actualLiteralOldDensity_energy {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3){d:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1))
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)(q:ℝ)
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel hB ha (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst
        ≪(volume:Measure ℝ)):
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let f:=actualLiteralOldDensity (n:=n) (k:=k) hB ha hρ (by linarith) hC η w₀
    let κ:=actualLiteralStageKernel hB ha hC η n
    (∫⁻v,f v^q∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin k→Bool)))=
      ∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d)) w q∂renewalEnvironment n:=by
  intro hC f κ
  let I:=Fin k→Bool
  let G:RenewalFamily n×(ℝ×I)→ℝ≥0∞:=fun z=>f ((z.1,z.2.1),z.2.2)^q
  have hf:Measurable f:=actualLiteralOldDensity_measurable hB ha hρ (by linarith) hC η w₀
  have hG:Measurable G:=(hf.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)).pow_const q
  let e:RenewalOldInput n×I≃ᵐRenewalFamily n×(ℝ×I):=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e ((renewalOldParameterLaw n).prod (Measure.count:Measure I))
    ((renewalEnvironment n).prod ((volume:Measure ℝ).prod Measure.count)):=
      measurePreserving_prodAssoc (renewalEnvironment n) (volume:Measure ℝ) (Measure.count:Measure I)
  calc
    _=∫⁻z,G z∂(renewalEnvironment n).prod ((volume:Measure ℝ).prod Measure.count):=by
      rw [←he.map_eq,lintegral_map hG he.measurable];rfl
    _=_:=by
      rw [lintegral_prod _ hG.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hAC] with w hw
      let F:ℝ×I→ℝ≥0∞:=fun z=>actualLabelTimeDensity
        (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d)) (w,z)^q
      have hF:Measurable F:=((actualLabelTimeDensity_measurable _).comp (measurable_const.prodMk measurable_id)).pow_const q
      have hG':Measurable (fun z:ℝ×I=>G (w,z)):=hG.comp (measurable_const.prodMk measurable_id)
      change (∫⁻z,G (w,z)∂(volume:Measure ℝ).prod Measure.count)=
        ∫⁻z,F z∂(volume:Measure ℝ).prod Measure.count
      rw [lintegral_prod_symm' _ hG',lintegral_prod_symm' _ hF]
      apply lintegral_congr
      intro i
      apply lintegral_congr_ae
      filter_upwards [actualLiteralOldDensity_canonical hB ha hρ hρ3 hd η w₀ w hw i] with t ht
      exact congrArg (fun x:ℝ≥0∞=>x^q) ht

theorem actualLiteralSibling_energy {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3){d D:ℝ≥0}
    (hd:Real.sqrt (d:ℝ)=ρ^(k-1))(hD:Real.sqrt (D:ℝ)=ρ^k)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)(q:ℝ)
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel hB ha (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst
        ≪(volume:Measure ℝ)):
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let f:=actualLiteralOldDensity (n:=n) (k:=k+1) hB ha hρ (by linarith) hC η w₀
    let κ:=actualLiteralStageKernel hB ha hC η n
    (∫⁻v,(f (v.1,actualCantorChild v.2 false)+f (v.1,actualCantorChild v.2 true))^q
      ∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin k→Bool)))=
      ∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d)) w q∂renewalEnvironment n:=by
  intro hC f κ
  let I:=Fin k→Bool
  let G:RenewalFamily n×(ℝ×I)→ℝ≥0∞:=fun z=>
    (f ((z.1,z.2.1),actualCantorChild z.2.2 false)+f ((z.1,z.2.1),actualCantorChild z.2.2 true))^q
  have hf:Measurable f:=actualLiteralOldDensity_measurable hB ha hρ (by linarith) hC η w₀
  have hChild(b:Bool):Measurable (fun z:I=>actualCantorChild z b):=measurable_of_countable _
  have hOne(b:Bool):Measurable (fun z:RenewalFamily n×(ℝ×I)=>
      f ((z.1,z.2.1),actualCantorChild z.2.2 b)):=
    hf.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk ((hChild b).comp measurable_snd.snd))
  have hG:Measurable G:=((hOne false).add (hOne true)).pow_const q
  let e:RenewalOldInput n×I≃ᵐRenewalFamily n×(ℝ×I):=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e ((renewalOldParameterLaw n).prod (Measure.count:Measure I))
    ((renewalEnvironment n).prod ((volume:Measure ℝ).prod Measure.count)):=
      measurePreserving_prodAssoc (renewalEnvironment n) (volume:Measure ℝ) (Measure.count:Measure I)
  calc
    _=∫⁻z,G z∂(renewalEnvironment n).prod ((volume:Measure ℝ).prod Measure.count):=by
      rw [←he.map_eq,lintegral_map hG he.measurable];rfl
    _=_:=by
      rw [lintegral_prod _ hG.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hAC] with w hw
      let F:ℝ×I→ℝ≥0∞:=fun z=>actualLabelTimeDensity
        (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d)) (w,z)^q
      have hF:Measurable F:=((actualLabelTimeDensity_measurable _).comp (measurable_const.prodMk measurable_id)).pow_const q
      have hG':Measurable (fun z:ℝ×I=>G (w,z)):=hG.comp (measurable_const.prodMk measurable_id)
      change (∫⁻z,G (w,z)∂(volume:Measure ℝ).prod Measure.count)=
        ∫⁻z,F z∂(volume:Measure ℝ).prod Measure.count
      rw [lintegral_prod_symm' _ hG',lintegral_prod_symm' _ hF]
      apply lintegral_congr
      intro i
      apply lintegral_congr_ae
      have hS:=actualLiteralStageKernel_support hB ha hC η n
      filter_upwards [actualLiteralOldDensity_canonical hB ha hρ hρ3 (show Real.sqrt (D:ℝ)=ρ^((k+1)-1) by simpa using hD)
          η w₀ w hw (actualCantorChild i false),
        actualLiteralOldDensity_canonical hB ha hρ hρ3 (show Real.sqrt (D:ℝ)=ρ^((k+1)-1) by simpa using hD)
          η w₀ w hw (actualCantorChild i true),
        renewalLiteralParentDensity_sum hρ hρ3 hd hD κ hS w hw i] with t hf₀ hf₁ hParent
      change (f ((w,t),actualCantorChild i false)+f ((w,t),actualCantorChild i true))^q=F (t,i)
      unfold F
      change f ((w,t),actualCantorChild i false)=_ at hf₀
      change f ((w,t),actualCantorChild i true)=_ at hf₁
      rw [hf₀,hf₁,hParent]

theorem actualLiteralChild_energy_le_parent {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3){d D:ℝ≥0}
    (hd:Real.sqrt (d:ℝ)=ρ^(k-1))(hD:Real.sqrt (D:ℝ)=ρ^k)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase){q:ℝ}(hq:1≤q)
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel hB ha (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst
        ≪(volume:Measure ℝ)):
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let f:=actualLiteralOldDensity (n:=n) (k:=k+1) hB ha hρ (by linarith) hC η w₀
    let κ:=actualLiteralStageKernel hB ha hC η n
    (∫⁻v,f v^q∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin (k+1)→Bool)))≤
      ∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d)) w q∂renewalEnvironment n:=by
  intro hC f κ
  rw [actualLiteralOldDensity_energy hB ha hρ hρ3 (show Real.sqrt (D:ℝ)=ρ^((k+1)-1) by simpa using hD) η w₀ q hAC]
  have hS:=actualLiteralStageKernel_support hB ha hC η n
  have hAC':∀ᵐw∂renewalEnvironment n,
      (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k+1) ρ D)).fst w≪(volume:Measure ℝ):=by
    filter_upwards [hAC] with w hw
    rw [actualLocationLabelKernel_time_marginal _ _ (renewalPhysicalCantorLabel_measurable hρ hρ3 D) w,Kernel.fst_apply]
    exact hw
  have h:=actualGroupTimeEnergy_refine_averaged (renewalEnvironment n)
    (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k+1) ρ D)) actualWordParent
    actualWordParent_measurable hAC' hq
  rw [renewalLiteralChildParentKernel hρ hρ3 hd hD κ hS] at h
  exact h

end Caloric.Actual
