import Caloric.ActualJointExit
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000
/-- Deterministic free wait before a uniform future hit
probability, using actual fresh path after that time. -/
theorem actual_wait_then_hit_bound {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (c:Clock)(x:Spatial n)(s:ℝ)(u v:ℝ≥0){a:ℝ≥0∞}
    (hAfter:∀y:Spatial n,a≤wienerMeasure n {p|exitTime c Ω (y,timeMake (clockTime c s u)) p≤(v:ℝ≥0∞)}):
    a≤wienerMeasure n {p|exitTime c Ω (x,timeMake s) p≤((u+v:ℝ≥0):ℝ≥0∞)}:=by
  let P:=wienerMeasure n
  let z:SpaceTime n:=(x,timeMake s)
  let V(p:SpatialPath n):=actualState x p u
  let F(p:SpatialPath n):=actualFrame x p u
  let A:Set (StopFrame n):={w|exitTime c Ω (w.1.2,timeMake (clockTime c s u)) w.2≤(v:ℝ≥0∞)}
  have hF:Measurable F:=(actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk measurable_const)
  have hV:Measurable V:=(actualState_joint_continuous x).measurable.comp (measurable_id.prodMk measurable_const)
  let G(w:StopFrame n):SpaceTime n×SpatialPath n:=((w.1.2,timeMake (clockTime c s u)),w.2)
  have hMap:Measurable G:=(measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd
  have hT:Measurable (fun w=>exitTime c Ω (G w).1 (G w).2):=
    (actual_exitTime_joint_measurable (c:=c) hΩ).comp hMap
  have hA:MeasurableSet A:=measurableSet_le hT measurable_const
  have hMark:Measure.map F P=(Measure.map V P).prod P:=by
    have h:=deterministic_full_frame_law (wienerLaw_actual n) x u (A:=univ) MeasurableSet.univ
    simpa [F,V,P] using h
  let μ:=Measure.map V P
  have hμ:μ univ=1:=by unfold μ;rw [Measure.map_apply hV MeasurableSet.univ,preimage_univ,measure_univ]
  have hJoint:a≤(μ.prod P) A:=by
    rw [Measure.prod_apply hA]
    have hLow:∀w:StopState n,a≤P (Prod.mk w ⁻¹' A):=fun w=>hAfter w.2
    have hI: (∫⁻ w:StopState n,a ∂μ)≤(∫⁻ w:StopState n,P (Prod.mk w ⁻¹' A) ∂μ):=lintegral_mono hLow
    rw [lintegral_const,hμ,mul_one] at hI
    exact hI
  change a≤((Measure.map V P).prod P) A at hJoint
  rw [←hMark,Measure.map_apply hF hA] at hJoint
  apply hJoint.trans
  apply measure_mono
  intro p hp
  change exitTime c Ω (physicalPos x u p,timeMake (clockTime c s u)) (spatialPathShift u p)≤(v:ℝ≥0∞) at hp
  have h:=exitTime_restart_le (c:=c) hΩ z p u
  change exitTime c Ω z p≤((u+v:ℝ≥0):ℝ≥0∞)
  apply h.trans
  change (u:ℝ≥0∞)+exitTime c Ω (physicalPos x u p,timeMake (clockTime c s u)) (spatialPathShift u p)≤_
  rw [ENNReal.coe_add]
  exact add_le_add le_rfl hp

end Caloric.Actual
