import Caloric.ActualGapContactLaw
import Caloric.ActualPairReflect

/-! True exterior-ray contact laws for arbitrary closed one-dimensional
contact arrays. Reflection is applied to the actual Wiener path and
the actual closed spatial target. No assumed ray output kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real
set_option maxHeartbeats 900000

lemma actual_compactReturn_reflect (C:Set (Spatial 1))(z:SpaceTime 1)(p:SpatialPath 1):
    renewalCompactReturnTime ((fun x:Spatial 1=>-x)⁻¹'C) (reflectSpatialST z) (-p)=
      renewalCompactReturnTime C z p := by
  have he:hitTimes .forward (renewalCompactReturnDomain ((fun x:Spatial 1=>-x)⁻¹'C)) (reflectSpatialST z) (-p)=
      hitTimes .forward (renewalCompactReturnDomain C) z p:=by
    ext t
    change (¬ -(trajectory .forward (reflectSpatialST z) (-p) t).1∉C)↔(¬ (trajectory .forward z p t).1∉C)
    rw [reflectSpatialTrajectory]
    simp [reflectSpatialST]
  unfold renewalCompactReturnTime exitTime
  rw [he]

theorem actual_compact_right_ray_exit {C:Set (Spatial 1)}(hC:IsClosed C)
    {x:Spatial 1}(hx:x∈C)(hMax:∀w∈C,w 0≤x 0)
    {z:SpaceTime 1}(hz:x 0 < z.1 0):
    ∀ᵐ p∂wienerMeasure 1,renewalCompactReturnTime C z p=pointReturnTime x z p ∧
      (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1=x := by
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1),renewalCompactReturnTime_finite hC hx z] with p hp hFin
  let τ:=renewalCompactReturnTime C z p
  let σ:=pointReturnTime x z p
  have hle:τ≤σ:=renewalCompactReturnTime_le_point hC hx z p
  have hCAt:=(renewalCompactReturnTime_at_C hC z p hFin)
  have hHit:(trajectory .forward z p τ.toNNReal).1 0≤x 0:=hMax _ hCAt
  let F:ℝ≥0→ℝ:=fun t=>(trajectory .forward z p t).1 0
  have hF:Continuous F:=(PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).comp (continuous_trajectory .forward z p).fst
  have hInit:F 0=z.1 0:=by unfold F;rw [trajectory_zero _ _ _ hp]
  have hMem:x 0∈Icc (F τ.toNNReal) (F 0):=⟨hHit,by rw [hInit];exact hz.le⟩
  obtain ⟨s,hs,hFs⟩:=intermediate_value_Icc' (show 0≤τ.toNNReal from zero_le) hF.continuousOn hMem
  have hAt:(trajectory .forward z p s).1=x:=spatial_one_coord_injective hFs
  have hU:σ≤(τ.toNNReal:ℝ≥0∞):=(exitTime_le_iff_hit (pointReturnDomain_open x) z p τ.toNNReal).2
    ⟨s,hs.2,by simpa [hitTimes,pointReturnDomain] using hAt⟩
  rw [ENNReal.coe_toNNReal hFin] at hU
  have he:τ=σ:=le_antisymm hle hU
  refine ⟨he,?_⟩
  change (trajectory .forward z p τ.toNNReal).1=x
  rw [he]
  have hf:σ≠⊤:=he ▸ hFin
  have hP:σ.toNNReal∈hitTimes .forward (pointReturnDomain x) z p:=
    (exitTime_isLeast (pointReturnDomain_open x) hf).1
  simpa [hitTimes,pointReturnDomain] using hP

/-- The actual compact first hit in the exterior ray has the entire
ray hitting-time law, with the actual least point as contact. -/
theorem actual_static_group_left_ray_law {C U:Set (Spatial 1)}(hC:IsClosed C)
    {a:Spatial 1}(ha:a∈C)(haU:a∈U)(hMin:∀w∈C,a 0≤w 0)
    {z:SpaceTime 1}(hz:z.1 0 < a 0):
    staticGroupTimeLaw C U z=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (a 0-z.1 0) := by
  unfold staticGroupTimeLaw rayHitTimeLaw
  apply actual_map_restrict_ae_congr
  · filter_upwards [actual_compact_left_ray_exit hC ha hMin hz,
      wiener_zero_ae (wienerLaw_actual 1)] with p hP hp
    have ht:=hP.1.trans (ray_to_point_return hp hz)
    change (renewalCompactReturnTime C z p≠⊤ ∧
      (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1∈U) ↔
      exitTime .forward (rayDomain (0:Fin 1) (a 0-z.1 0)) (rayPole 1) p≠⊤
    rw [hP.2,ht]
    simp [haU]
  · filter_upwards [actual_compact_left_ray_exit hC ha hMin hz,
      wiener_zero_ae (wienerLaw_actual 1)] with p hP hp
    exact congrArg ENNReal.toReal (hP.1.trans (ray_to_point_return hp hz))

/-- Right-ray analogue, directly comparing the entire actual return
law with the reflected ray on the SAME negated Wiener path. -/
theorem actual_static_group_right_ray_law {C U:Set (Spatial 1)}(hC:IsClosed C)
    {b:Spatial 1}(hb:b∈C)(hbU:b∈U)(hMax:∀w∈C,w 0≤b 0)
    {z:SpaceTime 1}(hz:b 0<z.1 0):
    staticGroupTimeLaw C U z=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (z.1 0-b 0):=by
  let P:=wienerMeasure 1
  let R(p:SpatialPath 1):ℝ≥0∞:=exitTime .forward (rayDomain (0:Fin 1) (z.1 0-b 0)) (rayPole 1) p
  let N(p:SpatialPath 1):SpatialPath 1:=-p
  let A:Set (SpatialPath 1):={p|R p≠⊤}
  let F(p:SpatialPath 1):ℝ:=(R p).toReal
  have hR:Measurable R:=exitTime_measurable (rayDomain_open _ _) _
  have hF:Measurable F:=ENNReal.measurable_toReal.comp hR
  have hA:MeasurableSet A:=(measurableSet_eq_fun hR measurable_const).compl
  have hN:Measurable N:=spatialPath_neg_measurable
  have hMap:Measure.map N P=P:=actual_wiener_neg (wienerLaw_actual 1)
  have hRay:rayHitTimeLaw P (0:Fin 1) (z.1 0-b 0)=
      Measure.map (F∘N) (P.restrict (N⁻¹'A)):=by
    change Measure.map F (P.restrict A)=_
    rw [←Measure.map_map hF hN,←Measure.restrict_map hN hA,hMap]
  have hEq:∀ᵐp∂P,renewalCompactReturnTime C z p=R (N p)∧
      (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1=b:=by
    filter_upwards [actual_compact_right_ray_exit hC hb hMax hz,wiener_zero_ae (wienerLaw_actual 1)] with p h hp
    have hp':(-p) 0=0:=by simp [hp]
    have hPos:(-z.1:Spatial 1) 0<(-b:Spatial 1) 0:=by simpa using neg_lt_neg hz
    have hRefl:=pointReturnTime_reflect b z p
    have hRay:=ray_to_point_return (x:= -b) (z:=(-z.1,z.2)) hp' hPos
    have hD:(-b:Spatial 1) 0-(-z.1:Spatial 1) 0=z.1 0-b 0:=by simp;ring
    rw [hD,hRefl] at hRay
    exact ⟨h.1.trans hRay,h.2⟩
  rw [hRay]
  unfold staticGroupTimeLaw
  apply actual_map_restrict_ae_congr
  · filter_upwards [hEq] with p hp
    change (renewalCompactReturnTime C z p≠⊤∧
      (trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1∈U)↔R (N p)≠⊤
    rw [hp.2,hp.1]
    simp [hbU]
  · exact hEq.mono (fun _ hp=>congrArg ENNReal.toReal hp.1)

end Caloric.Actual
