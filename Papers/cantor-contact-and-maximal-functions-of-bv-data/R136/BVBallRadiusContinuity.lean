import R136.ActualApertureContinuity
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1400000

/-- Real averages of locally integrable functions are continuous in strictly
positive radii. All domination is local on a fixed ball containing the
nearby varying balls. -/
theorem realBallMean_radius_continuousOn {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (c:BVSpace d):ContinuousOn (realBallMean u c) (Ioi 0):=by
  intro r hr
  have hr':0<r:=hr
  have H:ContinuousAt (fun s:ℝ=>∫ x in ball c s,u x) r:=by
    rw [ContinuousAt]
    simp_rw [←integral_indicator measurableSet_ball]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x=>‖(closedBall c (r+1)).indicator u x‖)
    · exact Eventually.of_forall fun s=>hu.aestronglyMeasurable.indicator measurableSet_ball
    · filter_upwards [Iio_mem_nhds (lt_add_one r)] with s hs
      apply Eventually.of_forall
      intro x
      by_cases h:x∈ball c s
      · have h':x∈closedBall c (r+1):=le_of_lt ((show dist x c<s from h).trans hs)
        rw [indicator_of_mem h,indicator_of_mem h']
      · rw [indicator_of_notMem h,norm_zero]
        exact norm_nonneg _
    · exact ((hu.integrableOn_isCompact (isCompact_closedBall c (r+1))).integrable_indicator measurableSet_closedBall).norm
    · have ha:∀ᵐ x ∂volume,x∉sphere c r:=by rw [ae_iff];simpa using sphere_volume_null c r
      filter_upwards [ha] with x hx
      have hx':dist x c≠r:=hx
      by_cases h:dist x c<r
      · apply tendsto_const_nhds.congr'
        filter_upwards [Ioi_mem_nhds h] with s hs
        rw [indicator_of_mem (show x∈ball c s from hs),indicator_of_mem (show x∈ball c r from h)]
      · have h':r<dist x c:=lt_of_le_of_ne (le_of_not_gt h) hx'.symm
        apply tendsto_const_nhds.congr'
        filter_upwards [Iio_mem_nhds h'] with s hs
        rw [indicator_of_notMem (show x∉ball c s from fun hh=>not_lt_of_ge hs.le (show dist x c<s from hh)),
          indicator_of_notMem (show x∉ball c r from h)]
  have HC:ContinuousAt ENNReal.toReal (volume (ball c r)):=ENNReal.continuousAt_toReal measure_ball_lt_top.ne
  have hV:ContinuousAt (fun s:ℝ=>(volume (ball c s)).toReal) r:=by
    change ContinuousAt (ENNReal.toReal ∘ (fun s:ℝ=>volume (ball c s))) r
    exact ContinuousAt.comp (f:=fun s:ℝ=>volume (ball c s)) HC (volume_ball_continuousAt c hr')
  have hn:(volume (ball c r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume c hr').ne',measure_ball_lt_top.ne⟩
  exact ((hV.inv₀ hn).mul H).continuousWithinAt

end
end R136
