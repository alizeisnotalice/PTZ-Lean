import Caloric.ActualPointReturnHalf
import Caloric.ActualRenewalStaticFrame

/-! Actual first arrival at a point, restricted by elapsed time
strictly below 1. Isolated Borel state and complete stopped-frame
law; subsequent proof cannot silently assume independence after
a selected hitting time. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def actualPointArrivalTime (a:Spatial 1)(z:SpaceTime 1)(p:SpatialPath 1):ℝ≥0:=
  (pointReturnTime a z p).toNNReal

def actualPointArrivalEvent (a:Spatial 1)(z:SpaceTime 1):Set (SpatialPath 1):=
  {p|pointReturnTime a z p<1}

def actualPointArrivalState (a:Spatial 1)(z:SpaceTime 1)(p:SpatialPath 1):StopState 1:=
  actualState z.1 p (actualPointArrivalTime a z p)

def actualPointArrivalFullFrame (a:Spatial 1)(z:SpaceTime 1)(p:SpatialPath 1):StopFrame 1:=
  actualFrame z.1 p (actualPointArrivalTime a z p)

def actualPointArrivalLaw (a:Spatial 1)(z:SpaceTime 1):Measure (SpatialPath 1):=
  (wienerMeasure 1).restrict (actualPointArrivalEvent a z)

def actualPointArrivalStateLaw (a:Spatial 1)(z:SpaceTime 1):Measure (StopState 1):=
  Measure.map (actualPointArrivalState a z) (actualPointArrivalLaw a z)

theorem actualPointArrival_raw_measurable (a:Spatial 1)(z:SpaceTime 1):Measurable (pointReturnTime a z):=exitTime_measurable (c:=.forward) (pointReturnDomain_open a) z

theorem actualPointArrivalTime_measurable (a:Spatial 1)(z:SpaceTime 1):Measurable (actualPointArrivalTime a z):=
  ENNReal.measurable_toNNReal.comp (actualPointArrival_raw_measurable a z)

theorem actualPointArrivalEvent_measurable (a:Spatial 1)(z:SpaceTime 1):MeasurableSet (actualPointArrivalEvent a z):=
  measurableSet_lt (actualPointArrival_raw_measurable a z) measurable_const

theorem actualPointArrivalState_measurable (a:Spatial 1)(z:SpaceTime 1):Measurable (actualPointArrivalState a z):=
  (actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk (actualPointArrivalTime_measurable a z))

theorem actualPointArrivalFrame_measurable (a:Spatial 1)(z:SpaceTime 1):Measurable (actualPointArrivalFullFrame a z):=
  (actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk (actualPointArrivalTime_measurable a z))

theorem actualPointArrivalEvent_eq (a:Spatial 1)(z:SpaceTime 1):
    actualPointArrivalEvent a z=finiteExitSet .forward (pointReturnDomain a) z∩
      actualPointArrivalState a z ⁻¹' {v:StopState 1|v.1<1}:=by
  ext p
  let τ:=pointReturnTime a z p
  change τ<1↔τ≠⊤∧τ.toNNReal<1
  constructor
  · intro h
    have hF:τ≠⊤:=ne_top_of_lt (h.trans (by norm_num:(1:ℝ≥0∞)<⊤))
    exact ⟨hF,by simpa only [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hF,ENNReal.coe_one] using h⟩
  · rintro ⟨hF,h⟩
    simpa only [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hF,ENNReal.coe_one] using h

theorem actualPointArrival_fullFrame_law (a:Spatial 1)(z:SpaceTime 1):
    Measure.map (actualPointArrivalFullFrame a z) (actualPointArrivalLaw a z)=
      (actualPointArrivalStateLaw a z).prod (wienerMeasure 1):=by
  have hB:MeasurableSet {v:StopState 1|v.1<1}:=measurableSet_lt measurable_fst measurable_const
  have h:=renewal_static_frame_selected (pointReturnDomain_open a) (pointReturnDomain_compl_nonempty a) z
    (id:StopState 1→StopState 1) measurable_id hB
  unfold actualPointArrivalStateLaw actualPointArrivalLaw
  rw [actualPointArrivalEvent_eq]
  exact h

theorem actualPointArrivalStateLaw_mass (a:Spatial 1)(z:SpaceTime 1)(h: |z.1 0-a 0|≤1/2):
    (1/2:ℝ≥0∞)≤actualPointArrivalStateLaw a z univ:=by
  unfold actualPointArrivalStateLaw actualPointArrivalLaw
  rw [Measure.map_apply (actualPointArrivalState_measurable a z) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]
  exact actual_pointReturn_half_before_one a z h

theorem actualPointArrivalStateLaw_support (a:Spatial 1)(z:SpaceTime 1):
    ∀ᵐv∂actualPointArrivalStateLaw a z,v.1≤1∧v.2=a:=by
  unfold actualPointArrivalStateLaw
  have hS:MeasurableSet {v:StopState 1|v.1≤1∧v.2=a}:=
    (measurableSet_le measurable_fst measurable_const).inter (measurable_snd (measurableSet_singleton a))
  apply (ae_map_iff (actualPointArrivalState_measurable a z).aemeasurable hS).2
  filter_upwards [ae_restrict_mem (μ:=wienerMeasure 1) (actualPointArrivalEvent_measurable a z)] with p hp
  have hTime:pointReturnTime a z p<1:=hp
  have hF:pointReturnTime a z p≠⊤:=ne_top_of_lt (hTime.trans (by norm_num:(1:ℝ≥0∞)<⊤))
  change (pointReturnTime a z p).toNNReal≤1∧physicalPos z.1 (pointReturnTime a z p).toNNReal p=a
  refine ⟨?_,pointReturnTime_at_anchor .forward hF⟩
  simpa only [←ENNReal.coe_le_coe,ENNReal.coe_toNNReal hF,ENNReal.coe_one] using hTime.le

end Caloric.Actual
