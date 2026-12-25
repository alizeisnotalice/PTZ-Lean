import R136.ActualUniformDetachment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma sphere_volume_null {d:ℕ} [Nonempty (Fin d)] (x:BVSpace d) (s:ℝ):volume (sphere x s)=0:=by
  rw [←closedBall_diff_ball,measure_diff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball,tsub_self]

lemma ballAvg_continuous {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    {s:ℝ} (hs:0< s):Continuous (fun x=>ballAvg u x s) :=by
  have H:Continuous (fun x:BVSpace d=>∫ y in ball x s,u y):=by
    rw [continuous_iff_continuousAt]
    intro x
    simp_rw [←integral_indicator measurableSet_ball]
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>‖u y‖)
    · exact Eventually.of_forall fun z=>hu.aestronglyMeasurable.indicator measurableSet_ball
    · exact Eventually.of_forall fun z=>Eventually.of_forall fun y=>by
        by_cases hy:y∈ball z s <;> simp [hy,norm_nonneg]
    · exact hu.norm
    · have ha:∀ᵐ y ∂volume,y∉sphere x s:=by rw [ae_iff];simpa using sphere_volume_null x s
      filter_upwards [ha] with y hy
      have hy':dist y x≠s:=hy
      have heq:(fun z:BVSpace d=>(ball z s).indicator u y)=ᶠ[𝓝 x]fun _=>(ball x s).indicator u y:=by
        by_cases h:dist y x< s
        · filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const h] with z hz
          rw [indicator_of_mem (show y∈ball z s from hz),indicator_of_mem (show y∈ball x s from h)]
        · have h':s<dist y x:=lt_of_le_of_ne (le_of_not_gt h) hy'.symm
          filter_upwards [continuousAt_const.eventually_lt (continuous_const.dist continuous_id).continuousAt h'] with z hz
          rw [indicator_of_notMem (show y∉ball z s from fun H=>(not_lt_of_ge hz.le) H),indicator_of_notMem (show y∉ball x s from h)]
      exact tendsto_const_nhds.congr' heq.symm
  unfold ballAvg
  have heq(x:BVSpace d):volume (ball x s)=volume (ball (0:BVSpace d) s):=by rw [volume_ball_scale x hs,volume_ball_scale (0:BVSpace d) hs]
  simp_rw [heq]
  exact H.div_const _

lemma apertureAvg_eq_offset_image {d:ℕ} (α s:ℝ) (u:BVSpace d→ℝ) (x:BVSpace d):
    apertureAvg α u s x=sSup ((fun v:BVSpace d=>ballAvg u (x+v) s) '' closedBall 0 (α*s)) :=by
  unfold apertureAvg
  congr 1
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z-x,?_,?_⟩
    · simpa [mem_closedBall,dist_zero_right] using hz
    · change ballAvg u (x+(z-x)) s=ballAvg u z s
      rw [show x+(z-x)=z by abel]
  · rintro ⟨v,hv,rfl⟩
    refine ⟨x+v,?_,rfl⟩
    rw [show x+v-x=v by abel]
    simpa [mem_closedBall,dist_zero_right] using hv

lemma apertureAvg_continuous {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (α:ℝ) {s:ℝ} (hs:0< s):Continuous (apertureAvg α u s) :=by
  rw [show apertureAvg α u s=(fun x=>sSup ((fun v:BVSpace d=>ballAvg u (x+v) s) '' closedBall 0 (α*s))) from funext (apertureAvg_eq_offset_image α s u)]
  apply (isCompact_closedBall (0:BVSpace d) (α*s)).continuous_sSup
  exact (ballAvg_continuous hu hs).comp (continuous_fst.add continuous_snd)

lemma apertureAvg_le_of_all {d:ℕ} {u:BVSpace d→ℝ} (α:ℝ) {s:ℝ} (hs:0< s) (hα:0 ≤ α)
    (x:BVSpace d) {b:ℝ} (h:∀ z,dist z x ≤ α*s→ballAvg u z s ≤ b):apertureAvg α u s x ≤ b:=by
  unfold apertureAvg
  apply csSup_le
  · exact ⟨ballAvg u x s,x,by simpa using mul_nonneg hα hs.le,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact h z (by rwa [dist_eq_norm])

lemma ballAvg_le_apertureAvg {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (α:ℝ) {s:ℝ} (hs:0< s) (x z:BVSpace d) (hz:dist z x ≤ α*s):
    ballAvg u z s ≤ apertureAvg α u s x:=by
  rw [apertureAvg_eq_offset_image]
  apply le_csSup ((isCompact_closedBall (0:BVSpace d) (α*s)).bddAbove_image (((ballAvg_continuous hu hs).comp (continuous_const.add continuous_id)).continuousOn))
  refine ⟨z-x,?_,?_⟩
  · simpa [mem_closedBall,dist_zero_right,←dist_eq_norm] using hz
  · change ballAvg u (x+(z-x)) s=ballAvg u z s
    rw [show x+(z-x)=z by abel]

end
end R136
