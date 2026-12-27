import Caloric.ActualLiteralStageNormAssembly
import Caloric.ActualLiteralVariationComponent
import Caloric.ActualLiteralCorrectionComponent

/-! Literal full physical stage contraction. The only remaining
inputs are the actual L8 averaged numerical TV bound and the
explicit scalar coefficient inequality; all time/clock/group
measures, causal inputs, isolated full, older corrections and
same-joint variations are literal actual objects. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 2200000

def literalPhysicalCorrectionCoefficient (B n i:ℕ)(u:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*√(((B:ℕ):ℝ)⁻¹))^(n-i)))^u*
    (ENNReal.ofReal (2^100*(√(normalizedListScale B (n-i+1):ℝ))^4))^(1-u)

theorem actualLiteralPhysical_stage {n k K₀:ℕ}(hK₀:16≤K₀)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    {D:ℝ≥0}(hD:√(D:ℝ)=ρ^(k-1))
    (hd:√(renewalYoungestLength (2*K₀) a n:ℝ)=ρ^k)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    {θ u:ℝ}(hθ0:0<θ)(hθ1:θ≤1/4)(hu:0<u)(hu1:u<1)(hEq:1/(1+θ)=u+(1-u)/(3/2))
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel (by omega:0<2*K₀) ha
        (renewalPhysicalCantor_compact hρ.le (by have h:=hSmall;norm_num at h;linarith)).isClosed η n w).fst
          ≪(volume:Measure ℝ))
    {b c:ℝ≥0∞}(hc:c≤1)
    (hTV:∀(i:Fin (k+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup ρ i→
      (∫⁻w,signedMeasureTV
        (actualNormalizedCompactOutput hρ (by have h:=hSmall;norm_num at h;linarith) ((i,s),w))
        (actualNormalizedIsolatedOutput ρ ((i,s),w))∂renewalClockMeasure)≤b)
    (hBudget:ENNReal.ofReal (literalPairFactor θ)+b^u*(ENNReal.ofReal ((2:ℝ)^101))^(1-u)+
      (∑i:Fin n,literalPhysicalCorrectionCoefficient (2*K₀) n i.val u)≤c):
    let B:=2*K₀
    let hB:0<B:=by omega
    let hρ1:ρ<1:=by have h:=hSmall;norm_num at h;linarith
    let d:=renewalYoungestLength B a n
    let C:=renewalPhysicalCantor ρ
    let hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
    let κ:=actualLiteralStageKernel hB ha hC η n
    let κ':=actualLiteralStageKernel hB ha hC η (n+1)
    let L:=actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=k) ρ D)
    let L':=actualLocationLabelKernel κ' (renewalPhysicalCantorLabel (k:=k+1) ρ d)
    (∀ᵐw∂renewalEnvironment (n+1),(κ' w).fst≪(volume:Measure ℝ))∧
      (∫⁻w,actualGroupTimeEnergy L' w (1+θ)∂renewalEnvironment (n+1))≤
        c*(∫⁻w,actualGroupTimeEnergy L w (1+θ)∂renewalEnvironment n):=by
  intro B hB hρ1 d C hC κ κ' L L'
  have hρ3:ρ≤1/3:=by have h:=hSmall;norm_num at h;linarith
  have hq:1<(1+θ):=by linarith
  have hd0:0<d:=renewalYoungestLength_pos hB ha n
  let K(e:Fin (k+1)→Bool):=actualLiteralStageLocation (n:=n) hB ha hρ hρ1 hC η e
  let f:=actualLiteralOldDensity (n:=n) (k:=k+1) hB ha hρ hρ1 hC η w₀
  let x₀:=renewalLiteralRep (k:=k+1) ρ
  let ν:Measure (RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):=
    (renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod Measure.count)
  let E:=∫⁻w,actualGroupTimeEnergy L w (1+θ)∂renewalEnvironment n
  let P:=actualJointInputMap (renewalAggregateJointFirstRun (B:=B) a K C x₀
    (renewalAnalyticPhysicalReport (k:=k+1) ρ d)) renewalOldInputRecord
  let V:=renewalComparisonVariationJoint d hρ hρ1 K hC x₀ w₀
  let I:=renewalComparisonIsolatedJoint d ρ K hC x₀ w₀
  let R(i:Fin n):=actualWeightedJointOutput (renewalProjectedCorrection (B:=B) a ρ K C x₀ i.castSucc) f
  let A:=ENNReal.ofReal (literalPairFactor θ)
  let A':=b^u*(ENNReal.ofReal ((2:ℝ)^101))^(1-u)
  let iso:=renewalIsolatedDensity d f
  have hIso:=actualLiteralIsolated_component hB ha hρ hρ3 hD hd hd0 η w₀ hθ0 hθ1 hAC
  obtain ⟨g,hg,hge,hgN⟩:=actualLiteralVariation_component hK₀ ha hρ hSmall hSepρ hD hd η w₀ hq
    hu hu1 hEq hAC hTV
  have hN:actualPositiveNorm ν (1+θ) (iso+g)≤(A+A')*E^(1/(1+θ):ℝ):=by
    calc
      _≤actualPositiveNorm ν (1+θ) iso+actualPositiveNorm ν (1+θ) g:=
        actualPositiveNorm_add ν hq.le hIso.1 hg
      _≤A*E^(1/(1+θ):ℝ)+A'*E^(1/(1+θ):ℝ):=add_le_add hIso.2.2 hgN
      _=_:=(add_mul _ _ _).symm
  have hDom₀:P≤I+V:=renewalComparisonVariation_domination hB ha hρ hρ3 K
    (actualLiteralStageLocation_ind hB ha hρ hρ1 hC η)
    hC (renewalNormalizedCarrier_cantor_eq hρ (by simpa using hd)) x₀ w₀
    (renewalLiteralGroup ρ) (renewalLiteralGroup_measurable hρ hρ1) (renewalLiteralGroup_subset ρ)
    (fun i v=>actualLiteralStageLocation_support hB ha hρ hρ1 hC η i v)
    (fun i x hx=>renewalLiteralGroup_normalized hρ (by simpa using hd) i hx)
  have hDom₁:actualWeightedJointOutput P f≤ν.withDensity (iso+g):=by
    have he:=actualWeightedJointOutput_mono hDom₀ f
    rw [actualWeightedJointOutput_add] at he
    change actualWeightedJointOutput P f≤
      Measure.map Prod.fst (I.withDensity (f∘Prod.snd))+actualWeightedJointOutput V f at he
    rw [hIso.2.1,hge,←withDensity_add_left hIso.1 g] at he
    exact he
  have hMain:renewalEnvironment (n+1)⊗ₘL'≤actualWeightedJointOutput P f+Measure.sum R:=
    actualLiteralStage_projected_domination hK₀ ha hρ hρ3 (by simpa using hd) η w₀ hAC
  have hAll:renewalEnvironment (n+1)⊗ₘL'≤ν.withDensity (iso+g)+Measure.sum R:=
    hMain.trans (add_le_add hDom₁ le_rfl)
  have hEach(i:Fin n):∃v,Measurable v∧R i=ν.withDensity v∧
      actualPositiveNorm ν (1+θ) v≤literalPhysicalCorrectionCoefficient B n i.val u*E^(1/(1+θ):ℝ):=
    actualLiteralCorrection_component hK₀ ha hρ hSmall hSepρ hD hd η w₀ hq hu hu1 hEq hAC i
  have hConclusion:=actualLiteralStage_norm_assembly (renewalEnvironment (n+1)) L' hq hc (iso+g)
    (hIso.1.add hg) hN R (fun i=>literalPhysicalCorrectionCoefficient B n i.val u) hEach hAll hBudget
  refine ⟨?_,hConclusion.2⟩
  filter_upwards [hConclusion.1] with w hw
  rw [actualLocationLabelKernel_time_marginal _ _ (renewalPhysicalCantorLabel_measurable hρ hρ3 d) w,Kernel.fst_apply] at hw
  exact hw

end Caloric.Actual
