import R256.ActualConditionalNorm
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Actual conditional expectations under finite densities, with exact
multiplicative Bayes identity. No division by a possibly zero density is
used in the proof. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}

theorem actual_condExp_density_prod (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (hm : m ≤ m0) (w : Ω→ℝ≥0) (hw : Measurable[m0] w)
    (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    (f : Ω→ℝ) (hf : Integrable f (μ.withDensity (fun x=>(w x:ℝ≥0∞)))) :
    μ[fun x=>(w x:ℝ)*f x|m]=ᵐ[μ]
      fun x=>μ[fun x=>(w x:ℝ)|m] x*(μ.withDensity (fun x=>(w x:ℝ≥0∞)))[f|m] x := by
  let ν := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let F := ν[f|m]
  have hFi : Integrable F ν := integrable_condExp
  have hg : Integrable (fun x=>(w x:ℝ)*f x) μ := (integrable_withDensity_iff_integrable_smul hw).1 hf
  have hG : Integrable (fun x=>F x*(w x:ℝ)) μ := by
    have H := (integrable_withDensity_iff_integrable_smul hw).1 hFi
    simpa [smul_eq_mul,mul_comm] using H
  have hEq : μ[fun x=>F x*(w x:ℝ)|m]=ᵐ[μ] μ[fun x=>(w x:ℝ)*f x|m] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hg
    · intro s hs hfin
      exact integrable_condExp.integrableOn
    · intro s hs hfin
      rw [setIntegral_condExp hm hG hs]
      have H := setIntegral_condExp (μ:=ν) hm hf hs
      rw [setIntegral_withDensity_eq_setIntegral_smul hw _ (hm _ hs),
        setIntegral_withDensity_eq_setIntegral_smul hw _ (hm _ hs)] at H
      simpa [NNReal.smul_def,smul_eq_mul,mul_comm,F] using H
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  have hP := condExp_mul_of_stronglyMeasurable_left (μ:=μ) (m:=m)
    (show StronglyMeasurable[m] F from stronglyMeasurable_condExp) hG hwi
  apply hEq.symm.trans
  filter_upwards [hP] with ω hω
  exact hω.trans (mul_comm _ _)

end
end R256.Actual
