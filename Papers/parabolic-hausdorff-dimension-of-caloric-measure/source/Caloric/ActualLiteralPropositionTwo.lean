import Caloric.ActualMatchedRenewalB2
import Caloric.ActualAllPoleInitialStage

/-! Literal unconditional (within original E0 hypothesis) Proposition2
for each actual parameter row. Both concrete entrances discharge the
original finite initial density hypotheses by true Brownian ray/Gaussian
physical laws; the full b1+b2 comparison is discharged by the genuine
matched renewal proof, not supplied as an extra hypothesis. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set MeasureTheory

theorem actualLiteralPropTwo_fixed (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (hAC0:∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel 43 (by norm_num) η 0 w).fst≪(volume:Measure ℝ))
    (hE0:literalSourceStageEnergy 43 (by norm_num) η 0 (1+fixedTheta)≠⊤):
    actualLiteralPropTwoConclusion 43 (by norm_num) η fixedTheta fixedGamma:=
  actualLiteralPropTwo_fixed_after_L8 η w₀ (actualSourceAveragedTV_proved (by norm_num)) hAC0 hE0

theorem actualLiteralPropTwo_allpole (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (hAC0:∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel 66 (by norm_num) η 0 w).fst≪(volume:Measure ℝ))
    (hE0:literalSourceStageEnergy 66 (by norm_num) η 0 (1+allPoleTheta)≠⊤):
    actualLiteralPropTwoConclusion 66 (by norm_num) η allPoleTheta allPoleGamma:=
  actualLiteralPropTwo_allpole_after_L8 η w₀ (actualSourceAveragedTV_proved (by norm_num)) hAC0 hE0

theorem actualLiteralPropTwo_rightpole (w₀:RenewalPhase):
    actualLiteralPropTwoConclusion 43 (by norm_num) (Measure.dirac renewalRightPole) fixedTheta fixedGamma∧
    literalSourceStageEnergy 43 (by norm_num) (Measure.dirac renewalRightPole) 0 (1+fixedTheta)≤4:=
  actualLiteralPropTwo_rightpole_after_L8 w₀ (actualSourceAveragedTV_proved (by norm_num))

theorem actualLiteralPropTwo_reference (w₀:RenewalPhase):
    actualLiteralPropTwoConclusion 66 (by norm_num) (literalAllPoleEntrance 66 (by norm_num)) allPoleTheta allPoleGamma∧
    literalSourceStageEnergy 66 (by norm_num) (literalAllPoleEntrance 66 (by norm_num)) 0 (1+allPoleTheta) < 2:=
  actualLiteralPropTwo_reference_after_L8 w₀ (actualSourceAveragedTV_proved (by norm_num))

end Caloric.Actual
