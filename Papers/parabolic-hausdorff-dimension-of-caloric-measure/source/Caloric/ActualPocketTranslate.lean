import Caloric.ActualStaticRayBound
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Draft actual conditional interval endpoint tail kernel. At a fixed
strict survival time s the existing whole continuous future Markov
law restarts the physical interval exit. Dominating that true endpoint
law by the free one-sided ray yields the local density estimate on
all Borel intervals after s. No static killed-density hypothesis. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem intervalExitTime_time_invariant (a b : ℝ) (z : SpaceTime 1) (T : ℝ)
    (p : SpatialPath 1) :
    exitTime .forward (intervalDomain a b) (z.1,timeMake T) p=
      exitTime .forward (intervalDomain a b) z p := by
  have he : hitTimes .forward (intervalDomain a b) (z.1,timeMake T) p=
      hitTimes .forward (intervalDomain a b) z p := by
    ext t;simp [hitTimes,intervalDomain,trajectory]
  unfold exitTime
  rw [he]

theorem exactIntervalEnd_time_invariant (a b : ℝ) (z : SpaceTime 1) (T : ℝ)
    (p : SpatialPath 1) :
    exactIntervalEnd a b (z.1,timeMake T) p=exactIntervalEnd a b z p := by
  unfold exactIntervalEnd
  rw [intervalExitTime_time_invariant]

theorem intervalEnd_joint_measurable (a b : ℝ) :
    Measurable (fun w : SpaceTime 1×SpatialPath 1=>exactIntervalEnd a b w.1 w.2) := by
  let τ (w : SpaceTime 1×SpatialPath 1) :=
    (exitTime .forward (intervalDomain a b) w.1 w.2).toNNReal
  have hτ : Measurable τ := ENNReal.measurable_toNNReal.comp
    (actual_exitTime_joint_measurable (c:=.forward) (intervalDomain_open a b))
  have h : Measurable (fun w : SpaceTime 1×SpatialPath 1=>trajectory .forward w.1 w.2 (τ w)) :=
    (actual_trajectory_all_continuous .forward).measurable.comp (measurable_id.prodMk hτ)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp measurable_fst).comp h

def pocketRayEnvelope (s t : ℝ) : ℝ≥0∞ :=
  if s<t then ENNReal.ofReal (1/(2*(t-s))) else 0

theorem pocketRayEnvelope_measurable (s : ℝ) : Measurable (pocketRayEnvelope s) := by
  unfold pocketRayEnvelope
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- The true right-endpoint exit law of a static interval, after
translation by s, dominated by a translated ray envelope. -/
theorem intervalRight_translate_le {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b)
    (s : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (hsB : B⊆Ioi s) :
    intervalRightTimeLaw a b z ((fun t : ℝ=>s+t) ⁻¹' B)≤∫⁻ t in B,pocketRayEnvelope s t := by
  let S := (fun t : ℝ=>s+t) ⁻¹' B
  have hS : MeasurableSet S := (measurable_const.add measurable_id) hB
  have hsPos : S⊆Ioi 0 := by
    intro t ht
    have h := hsB ht
    change s<s+t at h
    change 0<t
    linarith
  apply ((intervalRightTimeLaw_le_ray hz) S).trans
  rw [actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hz.2),
    withDensity_apply _ hS]
  have hMono : (∫⁻ t in S,ENNReal.ofReal (rayDensity (b-z.1 0) t))≤
      ∫⁻ t in S,pocketRayEnvelope s (s+t) := by
    apply setLIntegral_mono' hS
    intro t ht
    have h : 0<t := hsPos ht
    have he : pocketRayEnvelope s (s+t)=ENNReal.ofReal (1/(2*t)) := by
      rw [pocketRayEnvelope,if_pos (by linarith : s<s+t),add_sub_cancel_left]
    rw [he]
    exact ENNReal.ofReal_le_ofReal (rayDensity_half_inverse (sub_nonneg.mpr hz.2.le) h)
  have hPres := measurePreserving_add_left (volume : Measure ℝ) s
  have hf := pocketRayEnvelope_measurable s
  have hMap : (∫⁻ t,pocketRayEnvelope s t ∂((volume : Measure ℝ).map (fun t=>s+t)).restrict B)=
      ∫⁻ t in S,pocketRayEnvelope s (s+t) := by
    rw [Measure.restrict_map hPres.measurable hB,lintegral_map hf hPres.measurable]
  rw [hPres.map_eq] at hMap
  exact hMono.trans hMap.symm.le


end Caloric.Actual
