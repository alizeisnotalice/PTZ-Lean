import Caloric.ActualSurvivalReversal
import Caloric.ActualSurvivalDensity
import Caloric.ActualPocketJointKernel

/-! Actual finite killed transition kernel for every time/start, with
strict survival including the end time. The law is a genuine map of
the restricted continuous Wiener measure; jointly measurable
Radon–Nikodym density is obtained from an actual probability reference.
Only positive elapsed times are used in the density equality. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

abbrev KilledStart (n:ℕ) := SpaceTime n×ℝ≥0

def killedPositionLaw {n:ℕ} (c:Clock) (Ω:Set (SpaceTime n)) (w:KilledStart n) : Measure (Spatial n) :=
  Measure.map (physicalPos w.1.1 w.2) ((wienerMeasure n).restrict
    {p | (w.2:ℝ≥0∞)<exitTime c Ω w.1 p})

lemma killedExitEvent_joint_measurable {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) : MeasurableSet {w:KilledStart n×SpatialPath n |
      (w.1.2:ℝ≥0∞)<exitTime c Ω w.1.1 w.2} :=
  by
    let T (w:KilledStart n×SpatialPath n) := (w.1.2:ℝ≥0∞)
    let F (w:KilledStart n×SpatialPath n) := (w.1.1,w.2)
    let τ (z:SpaceTime n×SpatialPath n) := exitTime c Ω z.1 z.2
    have hT : Measurable T := measurable_coe_nnreal_ennreal.comp measurable_fst.snd
    have hF : Measurable F := measurable_fst.fst.prodMk measurable_snd
    have hτ : Measurable τ := actual_exitTime_joint_measurable (c:=c) hΩ
    change MeasurableSet {w | T w < (τ∘F) w}
    exact measurableSet_lt hT (hτ.comp hF)

lemma killedEndpoint_joint_measurable {n:ℕ} :
    Measurable (fun w:KilledStart n×SpatialPath n=>physicalPos w.1.1.1 w.1.2 w.2) :=
  measurable_fst.fst.fst.add
    ((continuous_eval.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).const_smul (√(2:ℝ)))

lemma killedPositionLaw_measurable {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω) :
    Measurable (killedPositionLaw c Ω) := by
  let P := wienerMeasure n
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let A : Set (KilledStart n×SpatialPath n) :=
    {w | physicalPos w.1.1.1 w.1.2 w.2∈B ∧ (w.1.2:ℝ≥0∞)<exitTime c Ω w.1.1 w.2}
  have hA : MeasurableSet A := (killedEndpoint_joint_measurable hB).inter (killedExitEvent_joint_measurable c hΩ)
  have he : (fun w=>killedPositionLaw c Ω w B)=(fun w=>P (Prod.mk w ⁻¹' A)) := by
    funext w
    unfold killedPositionLaw
    have hF := physicalPos_variable_measurable (n:=n) w.1.1
      (show Measurable (fun _:SpatialPath n=>w.2) from measurable_const)
    rw [Measure.map_apply hF hB,Measure.restrict_apply (hF hB)]
    rfl
  rw [he]
  exact measurable_measure_prodMk_left hA

def killedPositionKernel {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω) :
    Kernel (KilledStart n) (Spatial n) :=
  ⟨killedPositionLaw c Ω,killedPositionLaw_measurable c hΩ⟩

lemma killedPosition_total {n:ℕ} (c:Clock) (Ω:Set (SpaceTime n)) (w:KilledStart n) :
    killedPositionLaw c Ω w univ=wienerMeasure n {p|(w.2:ℝ≥0∞)<exitTime c Ω w.1 p} := by
  unfold killedPositionLaw
  rw [Measure.map_apply (physicalPos_variable_measurable w.1.1 measurable_const) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]

instance killedPositionKernel_finite {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω) :
    IsFiniteKernel (killedPositionKernel c hΩ) := by
  constructor
  refine ⟨1,by norm_num,?_⟩
  intro w
  change killedPositionLaw c Ω w univ≤1
  rw [killedPosition_total]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

theorem killedPositionLaw_le_free {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (w:KilledStart n)
    (ht:0<w.2) : killedPositionLaw c Ω w≤
      (volume : Measure (Spatial n)).withDensity (fun y=>heatWeight (y-w.1.1) (w.2:ℝ)) := by
  unfold killedPositionLaw heatWeight
  rw [←freePosition_heatLaw (wienerLaw_actual n) w.1.1 ht]
  exact Measure.map_mono Measure.restrict_le_self
    (physicalPos_variable_measurable w.1.1 measurable_const)

def killedReferenceMeasure (n:ℕ) : Measure (Spatial n) :=
  volume.withDensity (fun y=>heatWeight y 1)

instance killedReferenceMeasure_probability (n:ℕ) : IsProbabilityMeasure (killedReferenceMeasure n) := ⟨by
  unfold killedReferenceMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact heatKernel_lintegral_one (t:=(1:ℝ≥0)) (by norm_num)⟩

def killedReference (n:ℕ) : Kernel (KilledStart n) (Spatial n) := Kernel.const _ (killedReferenceMeasure n)

instance killedReference_finite (n:ℕ) : IsFiniteKernel (killedReference n) := by
  unfold killedReference;infer_instance

lemma volume_ac_killedReference (n:ℕ) : (volume : Measure (Spatial n))≪killedReferenceMeasure n := by
  have hM : Measurable (fun y:Spatial n=>heatWeight y 1) := heatWeight_measurable 1
  have hp : ∀ᵐ y : Spatial n ∂volume,heatWeight y 1≠0 := ae_of_all _ fun y=>
    ne_of_gt (ENNReal.ofReal_pos.2 (heatKernel_pos y (by norm_num)))
  exact withDensity_absolutelyContinuous' hM.aemeasurable hp

def killedJointDensity {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (w:KilledStart n) (y:Spatial n) : ℝ≥0∞ :=
  heatWeight y 1*Kernel.rnDeriv (killedPositionKernel c hΩ) (killedReference n) w y

lemma killedJointDensity_measurable {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω) :
    Measurable (fun w:KilledStart n×Spatial n=>killedJointDensity c hΩ w.1 w.2) :=
  ((heatWeight_measurable (n:=n) 1).comp measurable_snd).mul
    (Kernel.measurable_rnDeriv (killedPositionKernel c hΩ) (killedReference n))

theorem killedJointDensity_exact {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (w:KilledStart n) (ht:0<w.2) :
    volume.withDensity (killedJointDensity c hΩ w)=killedPositionLaw c Ω w := by
  have hAC : killedPositionLaw c Ω w≪volume :=
    (Measure.absolutelyContinuous_of_le (killedPositionLaw_le_free c w ht)).trans (withDensity_absolutelyContinuous _ _)
  have hAC' : killedPositionKernel c hΩ w≪killedReference n w := hAC.trans (volume_ac_killedReference n)
  have hm := Kernel.withDensity_rnDeriv_eq hAC'
  rw [Kernel.withDensity_apply] at hm
  · change (killedReferenceMeasure n).withDensity
      (Kernel.rnDeriv (killedPositionKernel c hΩ) (killedReference n) w)=killedPositionLaw c Ω w at hm
    rw [killedReferenceMeasure,←MeasureTheory.withDensity_mul volume (heatWeight_measurable 1)
      (Kernel.measurable_rnDeriv_right (killedPositionKernel c hΩ) (killedReference n) w)] at hm
    exact hm
  · exact Kernel.measurable_rnDeriv (killedPositionKernel c hΩ) (killedReference n)

end Caloric.Actual
