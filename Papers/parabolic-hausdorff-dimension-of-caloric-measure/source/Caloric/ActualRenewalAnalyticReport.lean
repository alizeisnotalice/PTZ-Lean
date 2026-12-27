import Caloric.ActualRenewalPhysicalCantor

/-! Actual physical full-clock/time/label report independent of the analytic list proof. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 650000

/-- Normalized output label is evaluated on the normalized
actual spatial hit. Inverting the true physical coordinate and
then applying that label recovers it exactly. -/
def renewalAnalyticPhysicalReport {n k:ℕ}(ρ:ℝ)(d:ℝ≥0)
    (v:RenewalFamily (n+1)×RenewalReleaseState):RenewalFamily (n+1)×(ℝ×(Fin k→Bool)):=
  (v.1,v.2.1,actualSpatialLabel ρ ((√(d:ℝ))⁻¹•v.2.2))

theorem renewalAnalyticPhysicalReport_measurable {n k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)(d:ℝ≥0):
    Measurable (renewalAnalyticPhysicalReport (n:=n) (k:=k) ρ d):=
  measurable_fst.prodMk (measurable_snd.fst.prodMk ((actualSpatialLabel_measurable hρ hρ3).comp
    ((continuous_id.const_smul ((√(d:ℝ))⁻¹)).measurable.comp measurable_snd.snd)))

end Caloric.Actual
