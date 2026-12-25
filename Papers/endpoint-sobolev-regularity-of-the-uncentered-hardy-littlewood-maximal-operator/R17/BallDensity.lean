import R17.AverageDerivative
import R17.KernelTranslation

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual normalized open Euclidean ball density, not an abstract weight. -/
def ballDensity (d:ℕ) (r:ℝ) (y:X d):ℝ :=
  (ball (0:X d) r).indicator (fun _=>(volume (ball (0:X d) r)).toReal⁻¹) y

lemma ballDensity_measurable (d:ℕ) (r:ℝ) : Measurable (ballDensity d r) :=
  measurable_const.indicator measurableSet_ball

lemma ballDensity_bound (d:ℕ) (r:ℝ) (y:X d) :
    0≤ballDensity d r y ∧ ‖ballDensity d r y‖≤(volume (ball (0:X d) r)).toReal⁻¹ := by
  unfold ballDensity
  by_cases hy:y∈ball (0:X d) r
  · rw [indicator_of_mem hy,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    exact ⟨inv_nonneg.mpr ENNReal.toReal_nonneg,le_rfl⟩
  · rw [indicator_of_notMem hy,norm_zero]
    exact ⟨le_rfl,inv_nonneg.mpr ENNReal.toReal_nonneg⟩

lemma ballDensity_equal_ballAvg (f:X d→ℝ) (c:X d) {r:ℝ} (hr:0<r) :
    (∫ y, f y*ballDensity d r (y-c) ∂volume)=R136.ballAvg f c r := by
  unfold R136.ballAvg
  have hv : volume (ball c r)=volume (ball (0:X d) r) := by
    have hm := measurePreserving_add_left (volume:Measure (X d)) c
    have hp : (fun z:X d=>c+z) ⁻¹' ball c r=ball 0 r := by ext z; simp [mem_ball,dist_eq_norm]
    rw [←hp]
    exact (hm.measure_preimage (show MeasurableSet (ball c r) from measurableSet_ball).nullMeasurableSet).symm
  have hEq :
      (fun y:X d=>f y*ballDensity d r (y-c)) =
      (ball c r).indicator (fun y=>f y*(volume (ball (0:X d) r)).toReal⁻¹) := by
    funext y
    by_cases hy:y∈ball c r
    · have hy':y-c∈ball (0:X d) r:=by simpa [mem_ball,dist_eq_norm] using hy
      simp only [ballDensity,indicator_of_mem hy,indicator_of_mem hy']
    · have hy':y-c∉ball (0:X d) r:=by simpa [mem_ball,dist_eq_norm] using hy
      rw [ballDensity,indicator_of_notMem hy,indicator_of_notMem hy',mul_zero]
  rw [hEq,integral_indicator measurableSet_ball,integral_mul_const,hv]
  ring

/-- Actual directional derivative of the normalized moving-ball average
is the pairing with its literal density, for every smooth compactly
supported real input and every direction. -/
theorem unitAvgDerivative_ballDensity {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c v:X d) {r:ℝ} (hr:0<r) :
    unitAvgDerivative g c r v =
      ∫ y, fderiv ℝ g y v*ballDensity d r (y-c) ∂volume := by
  let f:X d→ℝ:=fun y=>fderiv ℝ g y v
  rw [ballDensity_equal_ballAvg f c hr,←unitAvg_eq_ballAvg f c hr,
    unitAvgDerivative_apply hg]
  unfold unitAvg R136.ballAvg f
  ring

end
end R17
