import Caloric.ActualRenewalVariationStrong
import Caloric.ActualLiteralStageLocationBridge
import Caloric.ActualRenewalIsolatedFamilyEnergy

/-! Literal true TV comparison component. The only unresolved
analytic premise here is the actual pointwise-location,
newest-phase averaged numerical L8 bound. All positive kernel,
physical support, old density, and interpolation are exact. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1800000

theorem actualLiteralVariation_component {n k K₀:ℕ}(hK₀:16≤K₀)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    {D:ℝ≥0}(hD:√(D:ℝ)=ρ^(k-1))
    (hd:√(renewalYoungestLength (2*K₀) a n:ℝ)=ρ^k)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    {q u:ℝ}(hq:1<q)(hu:0<u)(hu1:u<1)(hEq:1/q=u+(1-u)/(3/2))
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel (by omega:0<2*K₀) ha
        (renewalPhysicalCantor_compact hρ.le (by have h:=hSmall;norm_num at h;linarith)).isClosed η n w).fst
          ≪(volume:Measure ℝ))
    {b:ℝ≥0∞}
    (hTV:∀(i:Fin (k+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup ρ i→
      (∫⁻w,signedMeasureTV
        (actualNormalizedCompactOutput hρ (by have h:=hSmall;norm_num at h;linarith) ((i,s),w))
        (actualNormalizedIsolatedOutput ρ ((i,s),w))∂renewalClockMeasure)≤b):
    let B:=2*K₀
    let hB:0<B:=by omega
    let hρ1:ρ<1:=by have h:=hSmall;norm_num at h;linarith
    let d:=renewalYoungestLength B a n
    let C:=renewalPhysicalCantor ρ
    let hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
    let K(e:Fin (k+1)→Bool):=actualLiteralStageLocation (n:=n) hB ha hρ hρ1 hC η e
    let f:=actualLiteralOldDensity (n:=n) (k:=k+1) hB ha hρ hρ1 hC η w₀
    let κ:=actualLiteralStageKernel hB ha hC η n
    let ν:Measure (RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):=
      (renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod Measure.count)
    let E:=∫⁻w,actualGroupTimeEnergy (actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ D)) w q
      ∂renewalEnvironment n
    let R:=renewalComparisonVariationJoint d hρ hρ1 K hC (renewalLiteralRep ρ) w₀
    ∃g:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞,Measurable g∧
      actualWeightedJointOutput R f=ν.withDensity g∧
      actualPositiveNorm ν q g≤b^u*(ENNReal.ofReal ((2:ℝ)^101))^(1-u)*E^(1/q:ℝ):=by
  intro B hB hρ1 d C hC K f κ ν E R
  have hρ3:ρ≤1/3:=by have h:=hSmall;norm_num at h;linarith
  let A:=renewalPhysicalL7Row (B:=B) (m:=n) (n:=n) (k:=k+1) le_rfl a
  let μ:Measure (RenewalOldInput n×(Fin (k+1)→Bool)):=(renewalOldParameterLaw n).prod Measure.count
  let G:=renewalLiteralGroup (k:=k+1) ρ
  let x₀:=renewalLiteralRep (k:=k+1) ρ
  have hf:Measurable f:=actualLiteralOldDensity_measurable hB ha hρ hρ1 hC η w₀
  have hG:∀i,MeasurableSet (G i):=renewalLiteralGroup_measurable hρ hρ1
  have hGC:∀i,G i⊆renewalScalarCarrier C:=renewalLiteralGroup_subset ρ
  have hKS:∀i v,∀ᵐx∂K i v,x∈G i:=fun i v=>actualLiteralStageLocation_support hB ha hρ hρ1 hC η i v
  have hGroup:∀i x,x∈G i→(√(d:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i:=
    fun i x hx=>renewalLiteralGroup_normalized hρ (by simpa using hd) i hx
  have hInd:∀i,renewalNewestIndependent (fun v=>K i v):=actualLiteralStageLocation_ind hB ha hρ hρ1 hC η
  have hCarrier:renewalNormalizedCarrier d C=actualRescaledCantor ρ (k+1):=
    renewalNormalizedCarrier_cantor_eq hρ (by simpa using hd)
  have hSupp:∀p:RenewalFamily n,∀v:ListInput (n-n) (k+1),
      ∀ᵐx∂renewalNormalizedLabelInput (le_rfl:n≤n) d K C x₀ p w₀ v,
        x∈actualSpatialGroup ρ v.2.2:=
    actualLiteralStage_normalized_support le_rfl hB ha hρ hρ3 (by simpa using hd) η w₀
  have hRC:=renewalComparisonVariation_row_column hK₀ ha hρ hSmall hSepρ K hInd hC hCarrier
    x₀ w₀ G hG hGC hKS hGroup hSupp
  letI:SigmaFinite ν:=by unfold ν;infer_instance
  have hA:Measurable A:=renewalPhysicalL7Row_measurable le_rfl a
  have hAF:∀ᵐy∂ν,A y≠⊤:=ae_of_all _ (renewalPhysicalL7Row_finite le_rfl a)
  let P:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞:=fun y=>A y+A y
  have hP:Measurable P:=hA.add hA
  have hPF:∀ᵐy∂ν,P y≠⊤:=hAF.mono (fun y hy=>ENNReal.add_ne_top.mpr ⟨hy,hy⟩)
  let F:=fun v=>f v^q
  have hF:Measurable F:=hf.pow_const q
  have hL1:((R.withDensity (fun z=>f z.2^q)) univ)≤b*actualPositiveEnergy μ q f:=
    renewalComparisonVariation_L1 d hρ hρ3 K hC x₀ w₀ G hG hGC hKS hGroup hTV F hF
  let fP:=fun v=>f v^(q/(3/2:ℝ))
  have hfP:Measurable fP:=hf.pow_const _
  have hLp:=actual_variation_common_row_energy ν μ R A hA hAF hRC.1 hRC.2 hfP
  have hPow:actualPositiveEnergy μ (3/2) fP=actualPositiveEnergy μ q f:=by
    unfold actualPositiveEnergy fP
    simp_rw [←ENNReal.rpow_mul,show q/(3/2:ℝ)*(3/2)=q by ring]
  rw [hPow] at hLp
  obtain ⟨g,hg,hEqg,hN⟩:=actual_joint_transport_interpolation R ν μ hP hPF hRC.1
    (p:=3/2) (by norm_num) hq hu hu1 hEq hf hL1 hLp
  have hIn:actualPositiveEnergy μ q f≤E:=actualLiteralChild_energy_le_parent hB ha hρ hρ3 hD hd η w₀ hq.le hAC
  refine ⟨g,hg,hEqg,hN.trans ?_⟩
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hIn (by positivity:0≤1/q)) _

end Caloric.Actual
