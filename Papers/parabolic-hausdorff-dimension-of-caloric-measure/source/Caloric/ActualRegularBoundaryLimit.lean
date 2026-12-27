import Caloric.ActualRegularExitConcentration
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Actual stochastic regularity at every point satisfying the
positive-lag germ criterion: all bounded continuous ambient tests
converge to the boundary value. Uses the genuine probability exit
law of a bounded-time domain and Portmanteau on the actual metric.
This is not a replacement definition of BG Perron regularity. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

theorem actual_regular_boundary_test {n:ℕ}{c:Clock}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    (z:SpaceTime n)(hReg:wienerMeasure n (actualImmediateReturn c Ω z)=1)
    (zj:ℕ→SpaceTime n)(hInside:∀j,zj j∈Ω)(hz:Tendsto zj atTop (𝓝 z))
    (φ:SpaceTime n→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂caloricMeasure (wienerMeasure n) c Ω (zj j)) atTop (𝓝 (φ z)):=by
  let μ(j:ℕ):ProbabilityMeasure (SpaceTime n):=
    ⟨caloricMeasure (wienerMeasure n) c Ω (zj j),
      caloricMeasure_probability_of_time_width (wienerLaw_actual n) hΩ hab hTime c (hInside j)⟩
  let ν:ProbabilityMeasure (SpaceTime n):=⟨Measure.dirac z,Measure.dirac.isProbabilityMeasure⟩
  have hConv:Tendsto μ atTop (𝓝 ν):=by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    change Measure.dirac z G≤liminf (fun j=>caloricMeasure (wienerMeasure n) c Ω (zj j) G) atTop
    rw [Measure.dirac_apply' _ hG.measurableSet]
    by_cases hzG:z∈G
    · obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp hG z hzG
      simp only [indicator_of_mem hzG,Pi.one_apply]
      have h:=actual_regular_exit_ball_liminf hΩ hC z hReg zj hz hr
      rw [←h]
      exact liminf_le_liminf (Eventually.of_forall fun _=>measure_mono hBall)
    · simp [hzG]
  have h:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hConv φ
  change Tendsto (fun j=>∫w,φ w∂caloricMeasure (wienerMeasure n) c Ω (zj j)) atTop
    (𝓝 (∫w,φ w∂Measure.dirac z)) at h
  simpa only [integral_dirac] using h

end Caloric.Actual
