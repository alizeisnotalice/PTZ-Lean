import Caloric.ActualStaticGapDensity
import Caloric.ActualStaticPairMeasure

import Caloric.ActualAlignedGapCoupling

/-! Exact actual contact time in every complementary gap of a compact
one-dimensional closed contact set. The true interval and true
contact process use the SAME Wiener path. This is the geometric
receiver needed before integrating the source Lemma8 gap alignment. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

/-- Actual contact with C from an open complementary gap (a,b)
equals the true interval exit, not an assumed killed density. -/
theorem actual_compact_gap_exit {C:Set (Spatial 1)}(hC:IsClosed C)
    {a b:Spatial 1}(ha:a∈C)(hb:b∈C)
    (hGap:∀y:Spatial 1,a 0<y 0→y 0<b 0→y∉C)
    {z:SpaceTime 1}(hz:z∈intervalDomain (a 0) (b 0)):
    ∀ᵐ p∂wienerMeasure 1,
      renewalCompactReturnTime C z p=exitTime .forward (intervalDomain (a 0) (b 0)) z p ∧
      (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1 0=
        exactIntervalEnd (a 0) (b 0) z p := by
  filter_upwards [actual_interval_exit_finite hz,actual_interval_end_ae hz] with p hf hEnd
  let T:=exitTime .forward (intervalDomain (a 0) (b 0)) z p
  have hL:T≤renewalCompactReturnTime C z p:=actual_exitTime_domain_mono
    (intervalDomain_open _ _) (renewalCompactReturnDomain_open hC)
    (fun w hw=>hGap w.1 hw.1 hw.2) z p
  have hHit:T.toNNReal∈hitTimes .forward (renewalCompactReturnDomain C) z p:=by
    change ¬(trajectory .forward z p T.toNNReal).1∉C
    apply not_not.mpr
    rcases hEnd with hEnd|hEnd
    · have hX:(trajectory .forward z p T.toNNReal).1=a:=spatial_one_coord_injective hEnd
      rw [hX];exact ha
    · have hX:(trajectory .forward z p T.toNNReal).1=b:=spatial_one_coord_injective hEnd
      rw [hX];exact hb
  have hU:renewalCompactReturnTime C z p≤(T.toNNReal:ℝ≥0∞):=
    (exitTime_le_iff_hit (renewalCompactReturnDomain_open hC) z p T.toNNReal).2 ⟨_,le_rfl,hHit⟩
  rw [ENNReal.coe_toNNReal hf] at hU
  have he:=le_antisymm hU hL
  exact ⟨he,by rw [he];rfl⟩

/-- Literal left-ray outside every contact point, terminating at the
least point x of the set; reflected right-ray is the other case. -/
theorem actual_compact_left_ray_exit {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(hMin:∀w∈C,x 0≤w 0)
    {z:SpaceTime 1}(hz:z.1 0<x 0):
    ∀ᵐ p∂wienerMeasure 1,renewalCompactReturnTime C z p=pointReturnTime x z p ∧
      (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1=x := by
  have hR:=actual_ray_hit_finite_ae (wienerLaw_actual 1) (0:Fin 1) (sub_pos.mpr hz)
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1),hR] with p hp hFin
  let R:=rayDomain (0:Fin 1) (x 0-z.1 0)
  let T:=exitTime .forward R (rayPole 1) p
  have hL:exitTime .forward (exteriorLeftDomain (x 0)) z p≤renewalCompactReturnTime C z p:=
    actual_exitTime_domain_mono (exteriorLeftDomain_open _) (renewalCompactReturnDomain_open hC)
      (fun w hw hwC=>hw.not_ge (hMin _ hwC)) z p
  rw [exteriorLeftTime_eq_ray] at hL
  have hCoord:=ray_exit_coordinate (0:Fin 1) (sub_pos.mpr hz) hp hFin
  have hX:(trajectory .forward z p T.toNNReal).1=x := by
    apply spatial_one_coord_injective
    change (physicalPos z.1 T.toNNReal p) 0=x 0
    change (physicalPos (rayPole 1).1 T.toNNReal p) 0=x 0-z.1 0 at hCoord
    simp [physicalPos,rayPole] at hCoord ⊢
    linarith
  have hHit:T.toNNReal∈hitTimes .forward (renewalCompactReturnDomain C) z p:=by
    change ¬(trajectory .forward z p T.toNNReal).1∉C
    rw [hX];exact not_not.mpr hx
  have hU:renewalCompactReturnTime C z p≤(T.toNNReal:ℝ≥0∞):=
    (exitTime_le_iff_hit (renewalCompactReturnDomain_open hC) z p T.toNNReal).2 ⟨_,le_rfl,hHit⟩
  rw [ENNReal.coe_toNNReal hFin] at hU
  have he:=le_antisymm hU hL
  exact ⟨he.trans (ray_to_point_return hp hz).symm,by rw [he];exact hX⟩

/-- Static group time law over a true gap, with its actual endpoint.
When the selected group contains the left endpoint and excludes the
right, this is exactly the source's left interval submeasure. -/
def staticGroupTimeLaw (C U:Set (Spatial 1))(z:SpaceTime 1):Measure ℝ :=
  Measure.map (fun p=>(renewalCompactReturnTime C z p).toReal)
    ((wienerMeasure 1).restrict {p|renewalCompactReturnTime C z p≠⊤∧
      (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1∈U})

theorem actual_static_group_left_gap_law {C U:Set (Spatial 1)}(hC:IsClosed C)
    {a b:Spatial 1}(ha:a∈C)(hb:b∈C)(haU:a∈U)(hbU:b∉U)
    (hGap:∀y:Spatial 1,a 0<y 0→y 0<b 0→y∉C)
    {z:SpaceTime 1}(hz:z∈intervalDomain (a 0) (b 0)):
    staticGroupTimeLaw C U z=intervalLeftTimeLaw (a 0) (b 0) z := by
  unfold staticGroupTimeLaw intervalLeftTimeLaw
  apply actual_map_restrict_ae_congr
  · filter_upwards [actual_compact_gap_exit hC ha hb hGap hz,actual_interval_exit_finite hz,
      actual_interval_end_ae hz] with p hEq hFin hEnd
    let R:=renewalCompactReturnTime C z p
    let y:Spatial 1:=(trajectory .forward z p R.toNNReal).1
    have hNe:a 0≠b 0:=(hz.1.trans hz.2).ne
    rcases hEnd with hEnd|hEnd
    · have hy:y=a:=spatial_one_coord_injective (hEq.2.trans hEnd)
      have hY:(trajectory .forward z p (exitTime .forward (intervalDomain (a 0) (b 0)) z p).toNNReal).1=a:=by
        rw [←hEq.1];exact hy
      simp [hEq.1,hFin,hEnd,hY,haU]
    · have hy:y=b:=spatial_one_coord_injective (hEq.2.trans hEnd)
      have hY:(trajectory .forward z p (exitTime .forward (intervalDomain (a 0) (b 0)) z p).toNNReal).1=b:=by
        rw [←hEq.1];exact hy
      simp [hEq.1,hFin,hEnd,hY,hbU,hNe.symm]
  · exact (actual_compact_gap_exit hC ha hb hGap hz).mono fun p hp=>congrArg ENNReal.toReal hp.1

theorem actual_static_group_right_gap_law {C U:Set (Spatial 1)}(hC:IsClosed C)
    {a b:Spatial 1}(ha:a∈C)(hb:b∈C)(haU:a∉U)(hbU:b∈U)
    (hGap:∀y:Spatial 1,a 0<y 0→y 0<b 0→y∉C)
    {z:SpaceTime 1}(hz:z∈intervalDomain (a 0) (b 0)):
    staticGroupTimeLaw C U z=intervalRightTimeLaw (a 0) (b 0) z := by
  unfold staticGroupTimeLaw intervalRightTimeLaw
  apply actual_map_restrict_ae_congr
  · filter_upwards [actual_compact_gap_exit hC ha hb hGap hz,actual_interval_exit_finite hz,
      actual_interval_end_ae hz] with p hEq hFin hEnd
    let R:=renewalCompactReturnTime C z p
    let y:Spatial 1:=(trajectory .forward z p R.toNNReal).1
    have hNe:a 0≠b 0:=(hz.1.trans hz.2).ne
    rcases hEnd with hEnd|hEnd
    · have hy:y=a:=spatial_one_coord_injective (hEq.2.trans hEnd)
      have hY:(trajectory .forward z p (exitTime .forward (intervalDomain (a 0) (b 0)) z p).toNNReal).1=a:=by
        rw [←hEq.1];exact hy
      simp [hEq.1,hFin,hEnd,hY,haU,hNe]
    · have hy:y=b:=spatial_one_coord_injective (hEq.2.trans hEnd)
      have hY:(trajectory .forward z p (exitTime .forward (intervalDomain (a 0) (b 0)) z p).toNNReal).1=b:=by
        rw [←hEq.1];exact hy
      simp [hEq.1,hFin,hEnd,hY,hbU]
  · exact (actual_compact_gap_exit hC ha hb hGap hz).mono fun p hp=>congrArg ENNReal.toReal hp.1

end Caloric.Actual
