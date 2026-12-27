import Caloric.ActualPointArrivalFrame

/-! Actual selected point arrival, followed by a uniformly successful
five-unit anchor trial. True stopped-frame product law already isolated.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def actualAnchorAfterArrivalState (s:ℝ)(w:StopFrame 1):SpaceTime 1×SpatialPath 1:=
  ((w.1.2,timeMake (s+(w.1.1:ℝ))),w.2)

theorem actualAnchorAfterArrivalState_measurable (s:ℝ):Measurable (actualAnchorAfterArrivalState s):=by
  have hTime:Measurable (fun w:StopFrame 1=>timeMake (s+(w.1.1:ℝ))):=
    continuous_timeMake.measurable.comp (measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_fst.fst))
  exact (measurable_fst.snd.prodMk hTime).prodMk measurable_snd

def actualAnchorAfterArrivalEvent (Ω:Set (SpaceTime 1))(s:ℝ):Set (StopFrame 1):=
  {w|exitTime .forward Ω (actualAnchorAfterArrivalState s w).1 (actualAnchorAfterArrivalState s w).2≤5}

theorem actualAnchorAfterArrivalEvent_measurable {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(s:ℝ):
    MeasurableSet (actualAnchorAfterArrivalEvent Ω s):=
  measurableSet_le ((actual_exitTime_joint_measurable (c:=.forward) hΩ).comp
    (actualAnchorAfterArrivalState_measurable s)) measurable_const

theorem actual_point_anchor_frame_mass_exact {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)
    (x:Spatial 1)(s:ℝ)(a:Spatial 1)
    (hAnchor:∀u:ℝ≥0,u≤1→(1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward Ω (a,timeMake (s+(u:ℝ))) p≤5}):
    (1/4096:ℝ≥0∞)*actualPointArrivalStateLaw a (x,timeMake s) univ≤(actualPointArrivalLaw a (x,timeMake s))
      (actualPointArrivalFullFrame a (x,timeMake s) ⁻¹' actualAnchorAfterArrivalEvent Ω s):=by
  let z:SpaceTime 1:=(x,timeMake s)
  let μ:=actualPointArrivalStateLaw a z
  let A:=actualAnchorAfterArrivalEvent Ω s
  have hA:MeasurableSet A:=actualAnchorAfterArrivalEvent_measurable hΩ s
  rw [←Measure.map_apply (actualPointArrivalFrame_measurable a z) hA,actualPointArrival_fullFrame_law,
    Measure.prod_apply hA]
  have hLow:∀ᵐw∂μ,(1/4096:ℝ≥0∞)≤wienerMeasure 1 (Prod.mk w ⁻¹' A):=by
    filter_upwards [actualPointArrivalStateLaw_support a z] with w hw
    change _≤wienerMeasure 1 {p|exitTime .forward Ω (w.2,timeMake (s+(w.1:ℝ))) p≤5}
    rw [hw.2]
    exact hAnchor _ hw.1
  have hI:=lintegral_mono_ae hLow
  rw [lintegral_const] at hI
  exact hI

theorem actual_point_anchor_frame_le_six {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)
    (x:Spatial 1)(s:ℝ)(a:Spatial 1):
    (actualPointArrivalLaw a (x,timeMake s))
      (actualPointArrivalFullFrame a (x,timeMake s) ⁻¹' actualAnchorAfterArrivalEvent Ω s)≤
      wienerMeasure 1 {p|exitTime .forward Ω (x,timeMake s) p≤6}:=by
  let z:SpaceTime 1:=(x,timeMake s)
  let A:=actualAnchorAfterArrivalEvent Ω s
  let F:=actualPointArrivalFullFrame a z
  have hA:MeasurableSet A:=actualAnchorAfterArrivalEvent_measurable hΩ s
  change (actualPointArrivalLaw a z) (F⁻¹' A)≤_
  unfold actualPointArrivalLaw
  rw [Measure.restrict_apply ((actualPointArrivalFrame_measurable a z) hA)]
  apply measure_mono
  rintro p ⟨hFuture,hTime⟩
  let T:=actualPointArrivalTime a z p
  have ht:pointReturnTime a z p<1:=hTime
  have hFin:pointReturnTime a z p≠⊤:=ne_top_of_lt (ht.trans (by norm_num:(1:ℝ≥0∞)<⊤))
  have hU:(T:ℝ≥0∞)≤1:=by rw [show (T:ℝ≥0∞)=pointReturnTime a z p from ENNReal.coe_toNNReal hFin];exact ht.le
  change exitTime .forward Ω (physicalPos x T p,timeMake (s+(T:ℝ))) (spatialPathShift T p)≤5 at hFuture
  have hRestart:=exitTime_restart_le (c:=.forward) hΩ z p T
  change exitTime .forward Ω z p≤(6:ℝ≥0∞)
  refine hRestart.trans ?_
  change (T:ℝ≥0∞)+exitTime .forward Ω
    (physicalPos x T p,timeMake (s+(T:ℝ))) (spatialPathShift T p)≤6
  exact (add_le_add hU hFuture).trans_eq (by norm_num)

theorem actual_point_then_anchor_six {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)
    (x:Spatial 1)(s:ℝ)(a:Spatial 1)(hDist: |x 0-a 0|≤1/2)
    (hAnchor:∀u:ℝ≥0,u≤1→(1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward Ω (a,timeMake (s+(u:ℝ))) p≤5}):
    (1/8192:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime .forward Ω (x,timeMake s) p≤6} :=by
  have hMass:=actualPointArrivalStateLaw_mass a (x,timeMake s) hDist
  have hProd:(1/8192:ℝ≥0∞)≤(1/4096:ℝ≥0∞)*actualPointArrivalStateLaw a (x,timeMake s) univ:=by
    rw [show (1/8192:ℝ≥0∞)=(1/4096)*(1/2) by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
      norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]]
    exact mul_le_mul_right hMass _
  exact (hProd.trans (actual_point_anchor_frame_mass_exact hΩ x s a hAnchor)).trans
    (actual_point_anchor_frame_le_six hΩ x s a)

theorem actual_point_then_anchor_six_strict {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)
    (x:Spatial 1)(s:ℝ)(a:Spatial 1)(hDist: |x 0-a 0|≤1)
    (hAnchor:∀u:ℝ≥0,u≤1→(1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward Ω (a,timeMake (s+(u:ℝ))) p≤5}):
    (1/16384:ℝ≥0∞)<wienerMeasure 1 {p|exitTime .forward Ω (x,timeMake s) p≤6} :=by
  have hMass:(1/4:ℝ≥0∞)<actualPointArrivalStateLaw a (x,timeMake s) univ:=by
    unfold actualPointArrivalStateLaw actualPointArrivalLaw
    rw [Measure.map_apply (actualPointArrivalState_measurable _ _) MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ]
    exact actual_pointReturn_quarter_before_one a (x,timeMake s) hDist
  have hProd:(1/16384:ℝ≥0∞)<(1/4096:ℝ≥0∞)*actualPointArrivalStateLaw a (x,timeMake s) univ:=by
    rw [show (1/16384:ℝ≥0∞)=(1/4096)*(1/4) by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
      norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]]
    simpa only [mul_comm] using ENNReal.mul_lt_mul_left (a:=1/4096) (by norm_num) (by norm_num) hMass
  exact (hProd.trans_le (actual_point_anchor_frame_mass_exact hΩ x s a hAnchor)).trans_le
    (actual_point_anchor_frame_le_six hΩ x s a)

end Caloric.Actual
