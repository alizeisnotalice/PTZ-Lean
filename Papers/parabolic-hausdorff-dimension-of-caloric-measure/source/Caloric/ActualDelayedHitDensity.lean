import Caloric.ActualFreeHeatContinuous
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 2000000
/-- Exact test success between a deterministic positive lag and a
later finite horizon; earlier exits are irrelevant to this un-killed
free test. -/
def actualFutureHitProb {n:ℕ}(c:Clock)(Ω:Set (SpaceTime n))(S:ℝ)(v:ℝ≥0)(y:Spatial n):ℝ≥0∞:=
  wienerMeasure n {p|exitTime c Ω (y,timeMake S) p≤(v:ℝ≥0∞)}

theorem actualFutureHitProb_measurable {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (S:ℝ)(v:ℝ≥0):Measurable (actualFutureHitProb c Ω S v):=by
  let A:Set (Spatial n×SpatialPath n):={w|exitTime c Ω (w.1,timeMake S) w.2≤(v:ℝ≥0∞)}
  let G(w:Spatial n×SpatialPath n):SpaceTime n×SpatialPath n:=((w.1,timeMake S),w.2)
  have hG:Measurable G:=(measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hE:Measurable (fun w=>exitTime c Ω (G w).1 (G w).2):=
    (actual_exitTime_joint_measurable (c:=c) hΩ).comp hG
  have hA:MeasurableSet A:=measurableSet_le hE measurable_const
  have h:=measurable_measure_prodMk_left (ν:=wienerMeasure n) hA
  change Measurable (fun y=>wienerMeasure n (Prod.mk y ⁻¹' A))
  exact h

theorem actualFutureHitProb_le_one {n:ℕ}(c:Clock)(Ω:Set (SpaceTime n))(S:ℝ)(v:ℝ≥0)(y:Spatial n):
    actualFutureHitProb c Ω S v y≤1:=
  (measure_mono (subset_univ _)).trans_eq measure_univ

theorem actual_delayed_hit_density {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n){u:ℝ≥0}(hu:0<u)(v:ℝ≥0):
    wienerMeasure n {p|exitTime c Ω (trajectory c z p u) (spatialPathShift u p)≤(v:ℝ≥0∞)}=
      ∫⁻y,actualFutureHitProb c Ω (clockTime c (timeValue z.2) u) v y*
        actualHeatDensity z.1 y u∂volume:=by
  let P:=wienerMeasure n
  let F(p:SpatialPath n):=actualFrame z.1 p u
  let V(p:SpatialPath n):=actualState z.1 p u
  let S:=clockTime c (timeValue z.2) u
  let A:Set (StopFrame n):={w|exitTime c Ω (w.1.2,timeMake S) w.2≤(v:ℝ≥0∞)}
  have hF:Measurable F:=(actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk measurable_const)
  have hV:Measurable V:=(actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk measurable_const)
  let G(w:StopFrame n):SpaceTime n×SpatialPath n:=((w.1.2,timeMake S),w.2)
  have hG:Measurable G:=(measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd
  have hE:Measurable (fun w=>exitTime c Ω (G w).1 (G w).2):=
    (actual_exitTime_joint_measurable (c:=c) hΩ).comp hG
  have hA:MeasurableSet A:=measurableSet_le hE measurable_const
  have hMark:Measure.map F P=(Measure.map V P).prod P:=by
    simpa [F,V,P] using deterministic_full_frame_law (wienerLaw_actual n) z.1 u (A:=univ) MeasurableSet.univ
  let g:=actualFutureHitProb c Ω S v
  have hg:Measurable g:=actualFutureHitProb_measurable hΩ S v
  change P (F⁻¹'A)=_
  rw [←Measure.map_apply hF hA,hMark,Measure.prod_apply hA]
  change (∫⁻w,g w.2∂Measure.map V P)=_
  rw [←lintegral_map hg measurable_snd,Measure.map_map measurable_snd hV]
  change (∫⁻y,g y∂Measure.map (fun p:SpatialPath n=>z.1+√(2:ℝ)•p u) P)=_
  rw [freePosition_heatLaw (wienerLaw_actual n) z.1 hu]
  change (∫⁻y,g y∂(volume:Measure (Spatial n)).withDensity (fun y=>actualHeatDensity z.1 y u))=
    ∫⁻y,g y*actualHeatDensity z.1 y u∂volume
  rw [lintegral_withDensity_eq_lintegral_mul _ (actualHeatDensity_measurable z.1 u) hg]
  exact lintegral_congr fun _=>mul_comm _ _

theorem actual_delayed_hit_le_exit {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n){u:ℝ≥0}(hu:0<u)(v:ℝ≥0):
    (∫⁻y,actualFutureHitProb c Ω (clockTime c (timeValue z.2) u) v y*
      actualHeatDensity z.1 y u∂volume)≤
      wienerMeasure n {p|exitTime c Ω z p≤((u+v:ℝ≥0):ℝ≥0∞)}:=by
  rw [←actual_delayed_hit_density hΩ z hu v]
  apply measure_mono
  intro p hp
  exact (exitTime_restart_le hΩ z p u).trans (by
    rw [ENNReal.coe_add]
    exact add_le_add le_rfl hp)


end Caloric.Actual
