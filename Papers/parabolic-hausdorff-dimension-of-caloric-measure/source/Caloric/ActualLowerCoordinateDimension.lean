import Caloric.ActualCoordinateHeatLift
import Caloric.ActualCoordinateGaugeLift
import Caloric.ActualSourceGaugeDimension
import Caloric.ActualComponentExit

/-! A genuine positive retained actual exit submeasure with
the source logarithmic ball estimate yields the exact claimed
lower bound on upper Hausdorff dimension after arbitrary
independent Gaussian coordinates, preserving true mass.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

theorem actual_retained_gauge_upperDim {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {η μ:Measure X}(hLe:η≤μ)(hPos:0<η univ){s:ℝ≥0}{A:ℝ}
    (hA:0≤A)(hAC:η≪sourceGaugeHausdorff (s:ℝ) A):
    (s:ℝ≥0∞)≤upperMeasureDim μ:=by
  have hNe:η≠0:=fun he=>hPos.ne' (by simp [he])
  have h1:=actualSourceGauge_lower_dimension η hA hAC
  have h2:=lowerDim_le_upperDim hNe
  have h3:=upperDim_mono_absolutelyContinuous hLe.absolutelyContinuous
  exact h1.trans (h2.trans h3)

theorem actual_retained_coordinate_upperDim {n:ℕ}(i:Fin (n+1))(c:Clock)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω){z:SpaceTime (n+1)}
    (hz:actualCoordinateProject i z∈Ω)(ν:Measure (SpaceTime 1))
    (hν:ν≤caloricMeasure (wienerMeasure 1) c Ω (actualCoordinateProject i z))
    (hPos:0<ν univ)(hTime:∀ᵐ y ∂ν,timeValue y.2≠timeValue z.2)
    {s:ℝ≥0}{A C δ:ℝ}(hs:0<s)(hA:0≤A)(hC:0<C)(hδ:0<δ)
    (hBall:∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ →
      ν (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    ((s+(n:ℝ≥0)):ℝ≥0∞)≤parabolicUpperDim
      (caloricMeasure (wienerMeasure (n+1)) c (actualCoordinateProject i ⁻¹' Ω) z):=by
  let μ:=caloricMeasure (wienerMeasure (n+1)) c (actualCoordinateProject i ⁻¹' Ω) z
  let η:=actualCoordinateHeatLift i z ν
  have hEq:actualCoordinateHeatLift i z (caloricMeasure (wienerMeasure 1) c Ω (actualCoordinateProject i z))=μ:=
    actualCoordinateHeatLift_eq_caloric i c hΩ hz
  have hLe:η≤actualCoordinateHeatLift i z (caloricMeasure (wienerMeasure 1) c Ω (actualCoordinateProject i z)):=
    actualCoordinateHeatLift_mono i z hν
  rw [hEq] at hLe
  have hMass:η univ=ν univ:=actualCoordinateHeatLift_mass i z ν hTime
  have hηPos:0<η univ:=hMass.symm ▸ hPos
  have hG:actualCoordinateLiftMeasure i ν≪sourceGaugeHausdorff ((s:ℝ)+n) A:=
    actualCoordinateLift_gauge_ac i ν (show 0<(s:ℝ) from hs) hA hC hδ hBall
  have hAC:η≪sourceGaugeHausdorff ((s+(n:ℝ≥0)):ℝ) A:=
    (actualCoordinateHeatLift_ac i z ν).trans hG
  exact actual_retained_gauge_upperDim hLe hηPos hA hAC

end Caloric.Actual
