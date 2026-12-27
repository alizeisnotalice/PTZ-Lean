import Caloric.ActualSelectionStageBoxes
import Caloric.ActualSelectionSummabilityScalar

/-! Actual random finite-stage conditional ball mass. The parameter
clock is retained by a genuine measurable kernel; the bad event
is measured with the actual conditional output law, not independent
samples. Averaging the geometric neighbor inequality and true
labelled box energy gives the source Markov estimate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Metric
set_option maxHeartbeats 1200000

def actualSelectionStageKernel (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](k:ℕ):
    Kernel (RenewalFamily k) (SpaceTime 1):=
  ((literalSourceStageKernel M hM η k).restrict
    (show MeasurableSet {v:ℝ×ℝ|v.1<7} from measurable_fst measurableSet_Iio)).map selectionSpatialReport

instance (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](k:ℕ):
    IsFiniteKernel (actualSelectionStageKernel M hM η k):=by unfold actualSelectionStageKernel;infer_instance

lemma actualSelectionStageKernel_apply (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (k:ℕ)(w:RenewalFamily k):
    actualSelectionStageKernel M hM η k w=actualSelectionStageMeasure M hM η k w:=by
  unfold actualSelectionStageKernel actualSelectionStageMeasure
  rw [Kernel.map_apply _ selectionSpatialReport_measurable,Kernel.restrict_apply]

variable {W:Type*}[MeasurableSpace W]

/-- Joint ball mass about each actual output under the SAME phase. -/
def selectionJointBallMass (K:Kernel W (SpaceTime 1))(r:ℝ)(v:W×SpaceTime 1):ℝ≥0∞:=
  K v.1 (ball v.2 r)

lemma selectionJointBallMass_measurable (K:Kernel W (SpaceTime 1))[IsSFiniteKernel K](r:ℝ):
    Measurable (selectionJointBallMass K r):=by
  let J:Kernel (W×SpaceTime 1) (SpaceTime 1):=K.comap Prod.fst measurable_fst
  let E:Set ((W×SpaceTime 1)×SpaceTime 1):={v|dist v.2 v.1.2<r}
  have hE:MeasurableSet E:=measurableSet_lt (measurable_snd.dist measurable_fst.snd) measurable_const
  let F:((W×SpaceTime 1)×SpaceTime 1)→ℝ≥0∞:=E.indicator (fun _=>1)
  have hF:Measurable F:=measurable_const.indicator hE
  have hM:Measurable (fun v=>∫⁻y,F (v,y)∂J v):=hF.lintegral_kernel_prod_right'
  have hEq:∀v,(∫⁻y,F (v,y)∂J v)=selectionJointBallMass K r v:=by
    intro v
    change (∫⁻y,(ball v.2 r).indicator (fun _=>1) y∂K v.1)=_
    rw [lintegral_indicator_const measurableSet_ball,one_mul]
    rfl
  simpa only [hEq] using hM

def selectionJointBadBall (K:Kernel W (SpaceTime 1))(R:ℝ)(A:ℝ≥0∞):Set (W×SpaceTime 1):=
  {v|A<selectionJointBallMass K (3*R) v}

lemma selectionJointBadBall_measurable (K:Kernel W (SpaceTime 1))[IsSFiniteKernel K](R:ℝ)(A:ℝ≥0∞):
    MeasurableSet (selectionJointBadBall K R A):=
  measurableSet_lt measurable_const (selectionJointBallMass_measurable K _)

def selectionConditionalBadBallMass (K:Kernel W (SpaceTime 1))(R:ℝ)(A:ℝ≥0∞)(w:W):ℝ≥0∞:=
  K w (Prod.mk w⁻¹'selectionJointBadBall K R A)

lemma selectionConditionalBadBallMass_measurable (K:Kernel W (SpaceTime 1))[IsSFiniteKernel K]
    (R:ℝ)(A:ℝ≥0∞):Measurable (selectionConditionalBadBallMass K R A):=by
  let F:W×SpaceTime 1→ℝ≥0∞:=(selectionJointBadBall K R A).indicator (fun _=>1)
  have hF:Measurable F:=measurable_const.indicator (selectionJointBadBall_measurable K R A)
  have hM:Measurable (fun w=>∫⁻z,F (w,z)∂K w):=hF.lintegral_kernel_prod_right'
  have hEq:∀w,(∫⁻z,F (w,z)∂K w)=selectionConditionalBadBallMass K R A w:=by
    intro w
    have hE:MeasurableSet (Prod.mk w⁻¹'selectionJointBadBall K R A):=
      (measurable_const.prodMk measurable_id) (selectionJointBadBall_measurable K R A)
    change (∫⁻z,(Prod.mk w⁻¹'selectionJointBadBall K R A).indicator (fun _=>1) z∂K w)=_
    rw [lintegral_indicator_const hE,one_mul];rfl
  simpa only [hEq] using hM

/-- True averaged bad-stage mass with its source threshold power. -/
theorem actual_selection_stage_bad_ball_average (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {k:ℕ}(hk:0<k)
    (hAC:∀ᵐw∂renewalEnvironment k,(literalSourceStageKernel M hM η k).fst w≪(volume:Measure ℝ))
    {R θ:ℝ}(hR:contractRho M^(k-1)≤R)(hθ:0<θ)(hθ1:θ≤1)(A:ℝ≥0∞):
    (∫⁻w,selectionConditionalBadBallMass (actualSelectionStageKernel M hM η k) R A w∂renewalEnvironment k)*A^θ≤
      385*(ENNReal.ofReal (8*R/(((1/2:ℝ)^18)*(contractRho M)^(k-1))))^θ*
      (ENNReal.ofReal (R^2))^θ*literalSourceStageEnergy M hM η k (1+θ):=by
  let K:=actualSelectionStageKernel M hM η k
  let L:=actualLocationLabelKernel (literalSourceStageKernel M hM η k)
    (renewalPhysicalCantorLabel (k:=k) (contractRho M) (renewalYoungestLength (2*sourceListK M) 1 (k-1)))
  let c:ℝ≥0∞:=385*(ENNReal.ofReal (8*R/(((1/2:ℝ)^18)*(contractRho M)^(k-1))))^θ*
    (ENNReal.ofReal (R^2))^θ
  have hν:Measurable (selectionConditionalBadBallMass K R A):=selectionConditionalBadBallMass_measurable K R A
  have hE:Measurable (fun w=>actualGroupTimeEnergy L w (1+θ)):=actualGroupTimeEnergy_measurable _ _
  have hR0:0<R:=(pow_pos (sourceListRho_bounds hM).1 _).trans_le hR
  have hPoint:∀ᵐw∂renewalEnvironment k,
      selectionConditionalBadBallMass K R A w*A^θ≤c*actualGroupTimeEnergy L w (1+θ):=by
    filter_upwards [hAC] with w hw
    let ν:=actualSelectionStageMeasure M hM η k w
    change K w {z|A<K w (ball z (3*R))}*A^θ≤_
    rw [actualSelectionStageKernel_apply M hM η k w]
    apply (actual_selection_grid_bad_mass ν hR0 A hθ hθ1).trans
    have hBox:=actualSelectionStage_box_energy M hM η hk w hw hR (by linarith :1<1+θ)
    rw [show 1+θ-1=θ by ring] at hBox
    unfold selectionGridMass at *
    exact (mul_le_mul_right hBox 385).trans_eq (by unfold c L;ac_rfl)
  change _≤c*∫⁻w,actualGroupTimeEnergy L w (1+θ)∂renewalEnvironment k
  rw [←lintegral_mul_const'' _ hν.aemeasurable,←lintegral_const_mul _ hE]
  exact lintegral_mono_ae hPoint

end Caloric.Actual
