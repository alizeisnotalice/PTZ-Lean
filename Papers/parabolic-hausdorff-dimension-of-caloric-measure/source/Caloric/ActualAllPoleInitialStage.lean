import Caloric.ActualAllPoleInitialDensity
import Caloric.ActualLiteralPropositionTwoRows

/-! Literal row-II reference entrance at time zero, actual
finite stage-zero canonical group density and energy <2.
The subsequent actual physical contraction consumes only
the explicit remaining averaged spatial comparison hTV.
Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

def literalAllPoleEntrance (M:ℕ)(hM:19≤M):Measure (SpaceTime 1):=
  allPoleEntranceLaw (renewalPhysicalCantor (contractRho M))

instance (M:ℕ)(hM:19≤M):IsProbabilityMeasure (literalAllPoleEntrance M hM):=by
  unfold literalAllPoleEntrance
  exact allPoleEntranceLaw_probability (renewalPhysicalCantor_nonempty _)
    (fun x hx=>renewalPhysicalCantor_nonpositive (sourceListRho_bounds hM).1.le hx)

theorem actualAllPoleInitial_stage {M:ℕ}(hM:19≤M){θ:ℝ}(hθ:0≤θ):
    (∀ᵐw∂renewalEnvironment 0,(literalSourceStageKernel M hM (literalAllPoleEntrance M hM) 0 w).fst
      ≪(volume:Measure ℝ))∧
    literalSourceStageEnergy M hM (literalAllPoleEntrance M hM) 0 (1+θ)≤(96:ℝ≥0∞)^θ:=by
  obtain ⟨hρ,hSmall,hSep⟩:=sourceListRho_bounds hM
  have hρ3:contractRho M≤1/3:=by norm_num at hSmall;linarith
  have hρ1:contractRho M<1:=by linarith
  let C:=renewalPhysicalCantor (contractRho M)
  let hC:=renewalPhysicalCantor_compact hρ.le hρ1
  let η:=literalAllPoleEntrance M hM
  let κ:=literalSourceStageKernel M hM η 0
  let d:=renewalYoungestLength (2*sourceListK M) 1 0
  let L:=actualLocationLabelKernel κ (renewalPhysicalCantorLabel (k:=0) (contractRho M) d)
  obtain ⟨f,hf,hLaw0,hBound,hMass⟩:=actualAllPoleInitial_density hC (renewalPhysicalCantor_nonempty _)
    (fun x hx=>renewalPhysicalCantor_nonpositive hρ.le hx)
  have hLaw(w:RenewalFamily 0):(κ w).fst=volume.withDensity f:=by
    change (actualStaticBaseScalar hC.isClosed (allPoleEntranceLaw C)).fst=_
    exact hLaw0
  have hAC(w:RenewalFamily 0):(κ w).fst≪(volume:Measure ℝ):=by
    rw [hLaw];exact withDensity_absolutelyContinuous _ _
  refine ⟨ae_of_all _ hAC,?_⟩
  have hL(w:RenewalFamily 0):L.fst w=volume.withDensity f:=by
    rw [actualLocationLabelKernel_time_marginal _ _
      (renewalPhysicalCantorLabel_measurable hρ hρ3 d) w,Kernel.fst_apply]
    exact hLaw w
  have hE(w:RenewalFamily 0):actualGroupTimeEnergy L w (1+θ)≤(96:ℝ≥0∞)^θ:=
    (actual_single_label_group_energy L w (fun j=>Fin.elim0 j) f hf (hL w) _).le.trans
      (allPoleInitial_energy hf hBound hMass hθ)
  unfold literalSourceStageEnergy
  change (∫⁻w,actualGroupTimeEnergy L w (1+θ)∂renewalEnvironment 0)≤_
  exact (lintegral_mono hE).trans_eq (by simp)

theorem actualAllPoleInitial_strict_two:
    literalSourceStageEnergy 66 (by norm_num) (literalAllPoleEntrance 66 (by norm_num)) 0 (1+allPoleTheta)<2:=by
  have hθ:0≤allPoleTheta:=by norm_num [allPoleTheta]
  apply (actualAllPoleInitial_stage (M:=66) (by norm_num) hθ).2.trans_lt
  have h96:(96:ℝ≥0∞)^allPoleTheta≤(128:ℝ≥0∞)^allPoleTheta:=
    ENNReal.rpow_le_rpow (by norm_num) hθ
  apply h96.trans_lt
  have hPow:(128:ℝ≥0∞)=(2:ℝ≥0∞)^((7:ℕ):ℝ):=by rw [ENNReal.rpow_natCast];norm_num
  calc
    (128:ℝ≥0∞)^allPoleTheta=(2:ℝ≥0∞)^(7*allPoleTheta):=by rw [hPow,←ENNReal.rpow_mul];norm_num
    _<(2:ℝ≥0∞)^(1:ℝ):=ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by norm_num [allPoleTheta])
    _=2:=ENNReal.rpow_one _

/-- Actual entrance row-II stage receiver; no hidden
initial absolute-continuity or finite-energy hypotheses. -/
theorem actualLiteralPropTwo_reference_after_L8 (w₀:RenewalPhase)
    (hTV:actualSourceAveragedTV 66 (by norm_num)):
    actualLiteralPropTwoConclusion 66 (by norm_num) (literalAllPoleEntrance 66 (by norm_num))
      allPoleTheta allPoleGamma∧
    literalSourceStageEnergy 66 (by norm_num) (literalAllPoleEntrance 66 (by norm_num)) 0 (1+allPoleTheta)<2:=by
  have hAC:=(actualAllPoleInitial_stage (M:=66) (by norm_num)
    (θ:=allPoleTheta) (by norm_num [allPoleTheta])).1
  have hE:=actualAllPoleInitial_strict_two
  exact ⟨actualLiteralPropTwo_allpole_after_L8 _ w₀ hTV hAC (ne_top_of_lt (hE.trans (by norm_num:(2:ℝ≥0∞)<⊤))),hE⟩

end Caloric.Actual
