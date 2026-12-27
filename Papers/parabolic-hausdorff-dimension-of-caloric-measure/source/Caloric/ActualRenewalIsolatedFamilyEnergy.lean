import Caloric.ActualRenewalIsolatedFamilyIntegral
import Caloric.ActualRenewalLiteralStageDomination
import Caloric.ActualPositiveJointDomination

/-! Original q-energy of the full true isolated comparison in
physical time and all clock/child coordinates, with exactly the
literal sibling gain and no extra scale/count factor. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

theorem renewalIsolatedDensity_energy {n k:ℕ}{d:ℝ≥0}(hd:0<d){θ:ℝ}(hθ0:0<θ)(hθ1:θ≤1/4)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hf:Measurable f):
    (∫⁻z,(renewalIsolatedDensity d f z)^(1+θ)∂(renewalEnvironment (n+1)).prod
      ((volume:Measure ℝ).prod (Measure.count:Measure (Fin (k+1)→Bool))))≤
    ENNReal.ofReal (1-literalPairGain θ*θ/27)*
      (∫⁻v,(f (v.1,actualCantorChild v.2 false)+f (v.1,actualCantorChild v.2 true))^(1+θ)
        ∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin k→Bool))):=by
  let μ:=renewalSiblingFamilyMeasure n k
  let F:=renewalSiblingInput f false
  let G:=renewalSiblingInput f true
  have hF:Measurable F:=renewalSiblingInput_measurable hf false
  have hG:Measurable G:=renewalSiblingInput_measurable hf true
  let q:ℝ:=1+θ
  let S(b:Bool):RenewalSiblingFamily n k×PairOutput→ℝ≥0∞:=fun z=>
    (physicalPairFamilyDensity d b F G z)^q
  have hS(b:Bool):Measurable (S b):=(physicalPairFamilyDensity_measurable d b hF hG).pow_const q
  let R:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞:=fun z=>
    (renewalIsolatedDensity d f z)^q
  have hR:Measurable R:=(renewalIsolatedDensity_measurable d hf).pow_const q
  change (∫⁻z,R z∂_ )≤_
  rw [renewalSiblingOutput_lintegral R hR]
  let Q:((RenewalSiblingFamily n k×RenewalPhase)×(ℝ×Bool))→ℝ≥0∞:=fun z=>
    R (renewalSiblingOutput z.1 z.2.1 z.2.2)
  have hQ:Measurable Q:=hR.comp renewalSiblingOutput_measurable
  let Z:((RenewalSiblingFamily n k×RenewalPhase)×ℝ)→ℝ≥0∞:=fun z=>
    S false (z.1.1,(z.1.2,z.2))+S true (z.1.1,(z.1.2,z.2))
  let e:((RenewalSiblingFamily n k×RenewalPhase)×ℝ)≃ᵐ
    RenewalSiblingFamily n k×(RenewalPhase×ℝ):=MeasurableEquiv.prodAssoc
  have he:MeasurePreserving e ((μ.prod renewalClockMeasure).prod (volume:Measure ℝ))
      (μ.prod pairOutputReference):=measurePreserving_prodAssoc μ renewalClockMeasure volume
  have hZ:Measurable Z:=((hS false).add (hS true)).comp he.measurable
  have hL:(∫⁻z,Q z∂(μ.prod renewalClockMeasure).prod ((volume:Measure ℝ).prod (Measure.count:Measure Bool)))=
      ∫⁻z,S false z+S true z∂μ.prod pairOutputReference:=by
    have hs:Measurable (fun z:RenewalSiblingFamily n k×PairOutput=>S false z+S true z):=(hS false).add (hS true)
    rw [←he.map_eq,lintegral_map hs he.measurable]
    change _=∫⁻z,Z z∂(μ.prod renewalClockMeasure).prod (volume:Measure ℝ)
    rw [lintegral_prod _ hQ.aemeasurable,lintegral_prod _ hZ.aemeasurable]
    apply lintegral_congr
    intro z
    let Q':ℝ×Bool→ℝ≥0∞:=fun v=>Q (z,v)
    have hQ':Measurable Q':=hQ.comp (measurable_const.prodMk measurable_id)
    change (∫⁻v,Q' v∂(volume:Measure ℝ).prod (Measure.count:Measure Bool))=
      ∫⁻t,Z (z,t)∂volume
    rw [lintegral_prod _ hQ'.aemeasurable]
    apply lintegral_congr
    intro t
    rw [lintegral_count,tsum_fintype,Fintype.sum_bool]
    change (renewalIsolatedDensity d f (renewalSiblingOutput z t true))^q+
      (renewalIsolatedDensity d f (renewalSiblingOutput z t false))^q=_
    rw [renewalIsolatedDensity_sibling,renewalIsolatedDensity_sibling]
    exact add_comm _ _
  change (∫⁻z,Q z∂(μ.prod renewalClockMeasure).prod ((volume:Measure ℝ).prod Measure.count))≤_
  rw [hL]
  have hInput:(∫⁻z,(F z+G z)^q∂μ.prod (volume:Measure ℝ))=
      ∫⁻v,(f (v.1,actualCantorChild v.2 false)+f (v.1,actualCantorChild v.2 true))^q
        ∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin k→Bool)):=by
    let U:RenewalSiblingFamily n k×ℝ→ℝ≥0∞:=fun z=>(F z+G z)^q
    have hU:Measurable U:=(hF.add hG).pow_const q
    have hs:=actualSwapMiddle_preserving (renewalEnvironment n) (volume:Measure ℝ) (Measure.count:Measure (Fin k→Bool))
    unfold μ renewalSiblingFamilyMeasure
    rw [←hs.map_eq,lintegral_map hU hs.measurable]
    rfl
  change (∫⁻z,(physicalPairFamilyDensity d false F G z)^q+
    (physicalPairFamilyDensity d true F G z)^q∂μ.prod pairOutputReference)≤_
  have h:=actual_physical_pair_family_energy μ hd hθ0 hθ1 hF hG
  rw [←hInput]
  exact h

theorem actualLiteralSiblingInput_finite {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3){d:ℝ≥0}(hd:√(d:ℝ)=ρ^k)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel hB ha (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst
        ≪(volume:Measure ℝ)):
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let f:=actualLiteralOldDensity (n:=n) (k:=k+1) hB ha hρ (by linarith) hC η w₀
    ∀b:Bool,∀ᵐz∂renewalSiblingFamilyMeasure n k,
      (∫⁻s,renewalSiblingInput f b (z,s)∂volume)≠⊤:=by
  intro hC f b
  have hf:Measurable f:=actualLiteralOldDensity_measurable hB ha hρ (by linarith) hC η w₀
  have hm:Measurable (fun z:RenewalSiblingFamily n k=>∫⁻s,renewalSiblingInput f b (z,s)∂volume):=
    (renewalSiblingInput_measurable hf b).lintegral_prod_right'
  let e:RenewalSiblingFamily n k→Fin (k+1)→Bool:=fun z=>actualCantorChild z.2 b
  let κ:=actualLiteralStageKernel hB ha hC η n
  let L:=actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k+1) ρ d)
  unfold renewalSiblingFamilyMeasure
  apply (Measure.ae_prod_iff_ae_ae (hm (measurableSet_singleton (⊤:ℝ≥0∞)).compl)).2
  filter_upwards [hAC] with w hw
  apply ae_of_all
  intro p
  have hAC':L.fst w≪(volume:Measure ℝ):=by
    rw [actualLocationLabelKernel_time_marginal _ _ (renewalPhysicalCantorLabel_measurable hρ hρ3 d) w,Kernel.fst_apply]
    exact hw
  have h:=actualLiteralOldDensity_canonical hB ha hρ hρ3 (show √(d:ℝ)=ρ^((k+1)-1) by simpa using hd)
    η w₀ w hw (actualCantorChild p b)
  change (∫⁻s,f ((w,s),actualCantorChild p b)∂volume)≠⊤
  rw [lintegral_congr_ae h]
  have he:=actualLabelTimeDensity_slice L w hAC' (actualCantorChild p b)
  have hm:=congrArg (fun ν:Measure ℝ=>ν univ) he
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hm
  rw [←hm]
  exact measure_ne_top _ _

/-- Genuine literal previous-stage sibling input produces the
isolated physical output with the exact L6 norm gain. -/
theorem actualLiteralIsolated_component {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3){d D:ℝ≥0}(hd:√(d:ℝ)=ρ^(k-1))(hD:√(D:ℝ)=ρ^k)
    (hD0:0<D)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    {θ:ℝ}(hθ0:0<θ)(hθ1:θ≤1/4)
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel hB ha (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst
        ≪(volume:Measure ℝ)):
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let f:=actualLiteralOldDensity (n:=n) (k:=k+1) hB ha hρ (by linarith) hC η w₀
    let κ:=actualLiteralStageKernel hB ha hC η n
    let K(e:Fin (k+1)→Bool):=actualLiteralStageLocation (n:=n) hB ha hρ (by linarith) hC η e
    let ν:Measure (RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):=
      (renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod Measure.count)
    let E:=∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ d)) w (1+θ)
      ∂renewalEnvironment n
    let iso:=renewalIsolatedDensity D f
    Measurable iso∧
      Measure.map Prod.fst ((renewalComparisonIsolatedJoint D ρ K hC (renewalLiteralRep ρ) w₀).withDensity (f∘Prod.snd))=
        ν.withDensity iso∧actualPositiveNorm ν (1+θ) iso≤
          ENNReal.ofReal (literalPairFactor θ)*E^(1/(1+θ):ℝ):=by
  intro hC f κ K ν E iso
  have hf:Measurable f:=actualLiteralOldDensity_measurable hB ha hρ (by linarith) hC η w₀
  have hfMass:=actualLiteralSiblingInput_finite hB ha hρ hρ3 hD η w₀ hAC
  refine ⟨renewalIsolatedDensity_measurable D hf,
    renewalIsolatedWeighted_density hD0 hρ hρ3 hD K hC _ w₀ f hf hfMass,?_⟩
  have h:=renewalIsolatedDensity_energy hD0 hθ0 hθ1 f hf
  rw [actualLiteralSibling_energy hB ha hρ hρ3 hd hD η w₀ (1+θ) hAC] at h
  have hθ:0≤1/(1+θ):=by positivity
  have hE:=ENNReal.rpow_le_rpow h hθ
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,
    ENNReal.ofReal_rpow_of_nonneg (literalPairMoment_nonneg hθ0.le hθ1) hθ] at hE
  exact hE.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (literalPairFactor_root hθ0.le hθ1)) le_rfl)

end Caloric.Actual
