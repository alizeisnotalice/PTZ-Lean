import Caloric.ActualSelectionPhysicalStageLaw
import Caloric.ActualSelectionBadBallDecay

/-! The original common clock/path probability of a bad finite-stage
ball is the true conditional stage mass integrated in the finite
environment. The conditional law is never replaced by an independent
copy of the stage contact position. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
set_option maxHeartbeats 1200000

def selectionStageBadBallEvent (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (j:ℕ)(R:ℝ)(A:ℝ≥0∞):Set RenewalListSample:=
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor (contractRho M)
  selectionStageBeforeSeven B 1 C (j+1)∩
    (fun v=>(renewalFinitePrefix (j+1) v.1,selectionStageRecord B 1 C (j+1) v))⁻¹'
    selectionJointBadBall (actualSelectionStageKernel M hM η (j+1)) R A

lemma selectionStageBadBallEvent_measurable (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (j:ℕ)(R:ℝ)(A:ℝ≥0∞):MeasurableSet (selectionStageBadBallEvent M hM η j R A):=by
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor (contractRho M)
  have hB:0<B:=by unfold B;have:=sourceListK_ge16 hM;omega
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  unfold selectionStageBadBallEvent
  exact (selectionStageBeforeSeven_measurable hB (by norm_num) hC _).inter
    ((((renewalFinitePrefix_measurable _).comp measurable_fst).prodMk
      (selectionStageRecord_measurable hB (by norm_num) hC _))
      (selectionJointBadBall_measurable _ _ _))

lemma selectionStageBadBallEvent_section (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (j:ℕ)(R:ℝ)(A:ℝ≥0∞)(w:IndependentRenewalClocks):
    (η.prod (wienerMeasure 1)) (Prod.mk w⁻¹'selectionStageBadBallEvent M hM η j R A)=
    selectionConditionalBadBallMass (actualSelectionStageKernel M hM η (j+1)) R A
      (renewalFinitePrefix (j+1) w):=by
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor (contractRho M)
  let K:=actualSelectionStageKernel M hM η (j+1)
  let u:=renewalFinitePrefix (j+1) w
  let P:=η.prod (wienerMeasure 1)
  let Z(v:SpaceTime 1×SpatialPath 1):SpaceTime 1:=selectionStageRecord B 1 C (j+1) (w,v)
  let W:=Prod.mk w⁻¹'selectionStageBeforeSeven B 1 C (j+1)
  let S:=Prod.mk u⁻¹'selectionJointBadBall K R A
  have hB:0<B:=by unfold B;have:=sourceListK_ge16 hM;omega
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  have hZ:Measurable Z:=(selectionStageRecord_measurable hB (by norm_num) hC _).comp
    (measurable_const.prodMk measurable_id)
  have hS:MeasurableSet S:=(measurable_const.prodMk measurable_id)
    (selectionJointBadBall_measurable K R A)
  have hLaw:Measure.map Z (P.restrict W)=K u:=by
    rw [actualSelectionStageKernel_apply M hM η (j+1) u]
    exact actualSelectionStageSectionLaw_eq M hM η j w
  change P (W∩Z⁻¹'S)=K u S
  rw [←hLaw,Measure.map_apply hZ hS,Measure.restrict_apply (hZ hS),inter_comm]

theorem actual_selection_stage_bad_ball_law (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (j:ℕ)(R:ℝ)(A:ℝ≥0∞):
    selectionFullLaw η (selectionStageBadBallEvent M hM η j R A)=
      ∫⁻w,selectionConditionalBadBallMass (actualSelectionStageKernel M hM η (j+1)) R A w
        ∂renewalEnvironment (j+1):=by
  have hF:Measurable (selectionConditionalBadBallMass (actualSelectionStageKernel M hM η (j+1)) R A):=
    selectionConditionalBadBallMass_measurable _ _ _
  unfold selectionFullLaw
  rw [Measure.prod_apply (selectionStageBadBallEvent_measurable M hM η j R A)]
  simp_rw [selectionStageBadBallEvent_section M hM η j R A]
  rw [←lintegral_map hF (renewalFinitePrefix_measurable _),renewalFinitePrefix_law]

end Caloric.Actual
