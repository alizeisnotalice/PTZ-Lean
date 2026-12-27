import Caloric.ActualLiteralSourceInduction
import Caloric.ActualLiteralScalarCrosswalk

/-! Literal Proposition 2 statement includes each consecutive
stage inequality as well as its iterated consequence, all true
canonical conditional densities and finite initial law. The
source-specific row constants are explicit. The independently
formalized L8 comparison is to discharge hTV, no hidden
analytical statement is used in these receiver proofs. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1800000

theorem actualLiteralSource_consecutive {M:ℕ}(hM:19≤M)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    {θ u:ℝ}(hθ0:0<θ)(hθ1:θ≤1/4)(hu:0<u)(hu1:u<1)(hEq:1/(1+θ)=u+(1-u)/(3/2))
    {b c:ℝ≥0∞}(hc:c≤1)
    (hTV:∀n (i:Fin (n+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup (contractRho M) i→
      (∫⁻w,signedMeasureTV
        (actualNormalizedCompactOutput (sourceListRho_bounds hM).1
          (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith) ((i,s),w))
        (actualNormalizedIsolatedOutput (contractRho M) ((i,s),w))∂renewalClockMeasure)≤b)
    (hBudget:∀n,ENNReal.ofReal (literalPairFactor θ)+b^u*(ENNReal.ofReal ((2:ℝ)^101))^(1-u)+
      (∑i:Fin n,literalPhysicalCorrectionCoefficient (2*sourceListK M) n i.val u)≤c)
    (hAC0:∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel M hM η 0 w).fst≪(volume:Measure ℝ))
    (hE0:literalSourceStageEnergy M hM η 0 (1+θ)≠⊤):
    ∀n,(∀ᵐw∂renewalEnvironment n,(literalSourceStageKernel M hM η n w).fst≪(volume:Measure ℝ))∧
      literalSourceStageEnergy M hM η n (1+θ)≠⊤∧
      literalSourceStageEnergy M hM η (n+1) (1+θ)≤c*literalSourceStageEnergy M hM η n (1+θ)∧
      literalSourceStageEnergy M hM η n (1+θ)≤c^n*literalSourceStageEnergy M hM η 0 (1+θ):=by
  have hAll:=actualLiteralSource_all_stages hM η w₀ hθ0 hθ1 hu hu1 hEq hc hTV hBudget hAC0 hE0
  obtain ⟨hρ,hSmall,hSep⟩:=sourceListRho_bounds hM
  have hK:=sourceListK_ge16 hM
  have hRoot(n:ℕ):√(renewalYoungestLength (2*sourceListK M) 1 n:ℝ)=(contractRho M)^n:=by
    rw [sourceListB_eq (by omega:1≤M)]
    exact renewalSourceYoungestSqrt M n
  intro n
  obtain ⟨hn,hnF,hnE⟩:=hAll n
  have h:=actualLiteralPhysical_stage (n:=n) (k:=n) hK (by norm_num:0<(1:ℝ≥0))
    hρ hSmall hSep (hRoot (n-1)) (hRoot n) η w₀ hθ0 hθ1 hu hu1 hEq hn hc (hTV n) (hBudget n)
  exact ⟨hn,hnF,h.2,hnE⟩

theorem actual_fixed_source_budget_ennreal (n:ℕ):
    ENNReal.ofReal (literalPairFactor fixedTheta)+
      (ENNReal.ofReal (contractB1 43+contractB2 43))^(contractAlpha fixedTheta)*
      (ENNReal.ofReal ((2:ℝ)^101))^(1-contractAlpha fixedTheta)+
      (∑i:Fin n,literalPhysicalCorrectionCoefficient (2*sourceListK 43) n i.val (contractAlpha fixedTheta))
      ≤ENNReal.ofReal (1-fixedGamma):=by
  obtain ⟨hu,hu1,hEq⟩:=actual_fixed_parameter_interpolation
  apply actual_literal_scalar_budget (by norm_num:1≤43)
    (by norm_num [contractB1,contractB2,contractG,contractXi,contractRho,contractB])
    hu.le hu1.le (by norm_num [fixedTheta]) (by norm_num [fixedTheta]) n
  exact actual_fixed_row_transfer_budget n

theorem actual_allpole_source_budget_ennreal (n:ℕ):
    ENNReal.ofReal (literalPairFactor allPoleTheta)+
      (ENNReal.ofReal (contractB1 66+contractB2 66))^(contractAlpha allPoleTheta)*
      (ENNReal.ofReal ((2:ℝ)^101))^(1-contractAlpha allPoleTheta)+
      (∑i:Fin n,literalPhysicalCorrectionCoefficient (2*sourceListK 66) n i.val (contractAlpha allPoleTheta))
      ≤ENNReal.ofReal (1-allPoleGamma):=by
  obtain ⟨hu,hu1,hEq⟩:=actual_allpole_parameter_interpolation
  apply actual_literal_scalar_budget (by norm_num:1≤66)
    (by norm_num [contractB1,contractB2,contractG,contractXi,contractRho,contractB])
    hu.le hu1.le (by norm_num [allPoleTheta]) (by norm_num [allPoleTheta]) n
  exact actual_allpole_row_transfer_budget n

def actualLiteralPropTwoConclusion (M:ℕ)(hM:19≤M)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](θ γ:ℝ):Prop:=
  ∀n,(∀ᵐw∂renewalEnvironment n,(literalSourceStageKernel M hM η n w).fst≪(volume:Measure ℝ))∧
    literalSourceStageEnergy M hM η n (1+θ)≠⊤∧
    literalSourceStageEnergy M hM η (n+1) (1+θ)≤ENNReal.ofReal (1-γ)*literalSourceStageEnergy M hM η n (1+θ)∧
    literalSourceStageEnergy M hM η n (1+θ)≤(ENNReal.ofReal (1-γ))^n*literalSourceStageEnergy M hM η 0 (1+θ)

def actualSourceAveragedTV (M:ℕ)(hM:19≤M):Prop:=
  ∀n (i:Fin (n+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup (contractRho M) i→
    (∫⁻w,signedMeasureTV
      (actualNormalizedCompactOutput (sourceListRho_bounds hM).1
        (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith) ((i,s),w))
      (actualNormalizedIsolatedOutput (contractRho M) ((i,s),w))∂renewalClockMeasure)
        ≤ENNReal.ofReal (contractB1 M+contractB2 M)

theorem actualLiteralPropTwo_fixed_after_L8
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (hTV:actualSourceAveragedTV 43 (by norm_num))
    (hAC0:∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel 43 (by norm_num) η 0 w).fst≪(volume:Measure ℝ))
    (hE0:literalSourceStageEnergy 43 (by norm_num) η 0 (1+fixedTheta)≠⊤):
    actualLiteralPropTwoConclusion 43 (by norm_num) η fixedTheta fixedGamma:=by
  obtain ⟨hu,hu1,hEq⟩:=actual_fixed_parameter_interpolation
  exact actualLiteralSource_consecutive (by norm_num:19≤43) η w₀
    (by norm_num [fixedTheta]) (by norm_num [fixedTheta]) hu hu1 hEq
    (by norm_num [fixedGamma]) hTV actual_fixed_source_budget_ennreal hAC0 hE0

theorem actualLiteralPropTwo_allpole_after_L8
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (hTV:actualSourceAveragedTV 66 (by norm_num))
    (hAC0:∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel 66 (by norm_num) η 0 w).fst≪(volume:Measure ℝ))
    (hE0:literalSourceStageEnergy 66 (by norm_num) η 0 (1+allPoleTheta)≠⊤):
    actualLiteralPropTwoConclusion 66 (by norm_num) η allPoleTheta allPoleGamma:=by
  obtain ⟨hu,hu1,hEq⟩:=actual_allpole_parameter_interpolation
  exact actualLiteralSource_consecutive (by norm_num:19≤66) η w₀
    (by norm_num [allPoleTheta]) (by norm_num [allPoleTheta]) hu hu1 hEq
    (by norm_num [allPoleGamma,allPoleTheta]) hTV actual_allpole_source_budget_ennreal hAC0 hE0

/-- Actual fixed right pole is a genuine admissible level-zero
law; retain the source bound four without any finite-energy
assumption. -/
theorem actualLiteralPropTwo_rightpole_after_L8 (w₀:RenewalPhase)
    (hTV:actualSourceAveragedTV 43 (by norm_num)):
    actualLiteralPropTwoConclusion 43 (by norm_num) (Measure.dirac renewalRightPole) fixedTheta fixedGamma∧
      literalSourceStageEnergy 43 (by norm_num) (Measure.dirac renewalRightPole) 0 (1+fixedTheta)≤4:=by
  have hBase:=actualLiteralSourceBase (M:=43) (by norm_num) (q:=1+fixedTheta)
    (by norm_num [fixedTheta]) (by norm_num [fixedTheta])
  refine ⟨actualLiteralPropTwo_fixed_after_L8 _ w₀ hTV hBase.1
    (ne_top_of_le_ne_top (by norm_num) hBase.2),hBase.2⟩

end Caloric.Actual
