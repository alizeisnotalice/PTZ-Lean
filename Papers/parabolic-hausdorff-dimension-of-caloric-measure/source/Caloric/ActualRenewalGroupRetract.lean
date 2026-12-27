import Caloric.ActualRenewalQuantile

/-! Exact group retraction to a fixed group point, independent of
the separate construction of left-time conditional CDFs. Enables
formalizing source Lemma9 for actual ADAPTED incoming conditional
laws (its exact stated premise), before building those laws from
the later independent source differentiation paragraph. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function

open scoped Classical in
def renewalGroupRetract (G:Set ℝ)(x₀:ℝ)(x:ℝ):ℝ:=if x∈G then x else x₀

theorem renewalGroupRetract_measurable {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ):
    Measurable (renewalGroupRetract G x₀):=by
  classical
  exact Measurable.ite hG measurable_id measurable_const

theorem renewalGroupRetract_mem {G:Set ℝ}{x₀:ℝ}(hx₀:x₀∈G)(x:ℝ):
    renewalGroupRetract G x₀ x∈G:=by
  classical
  unfold renewalGroupRetract
  split <;> assumption

end Caloric.Actual
