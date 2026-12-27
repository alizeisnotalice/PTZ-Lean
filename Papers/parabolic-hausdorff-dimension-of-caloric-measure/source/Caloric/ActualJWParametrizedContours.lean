import Caloric.ActualJWLevelFluxEntropy
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! True oriented path integral under the angle normalization
t ↦ 2πt. The conversion includes the actual derivative and its
Jacobian factor; no formal reparametrization assumption. -/
noncomputable section
open scoped Topology unitInterval
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def jwScaledCurvePath (P:ℝ→ℂ)(hP:Continuous P):Path (P 0) (P (2*π)):=
  ⟨⟨fun t:I=>P ((2*π)*t.val),hP.comp (continuous_const.mul continuous_subtype_val)⟩,
    by simp,by simp⟩

theorem jwScaledCurvePath_apply (P:ℝ→ℂ)(hP:Continuous P)(t:I):
    jwScaledCurvePath P hP t=P ((2*π)*t.val):=rfl

theorem jwScaledCurvePath_extend (P:ℝ→ℂ)(hP:Continuous P){t:ℝ}(ht:t∈Icc 0 1):
    (jwScaledCurvePath P hP).extend t=P ((2*π)*t):=by
  rw [Path.extend_apply _ ht]
  rfl

theorem jwScaledCurvePath_deriv (P:ℝ→ℂ)(hP:ContDiff ℝ 2 P){t:ℝ}(ht:t∈Ioo 0 1):
    deriv (jwScaledCurvePath P hP.continuous).extend t=(2*π) • deriv P ((2*π)*t):=by
  have hEv:(jwScaledCurvePath P hP.continuous).extend=ᶠ[𝓝 t]
      (fun u:ℝ=>P ((2*π)*u)):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact jwScaledCurvePath_extend P hP.continuous (Ioo_subset_Icc_self hu)
  have hp:HasDerivAt P (deriv P ((2*π)*t)) ((2*π)*t):=
    ((hP.differentiable (by norm_num)) _).hasDerivAt
  have hScale:HasDerivAt (fun u:ℝ=>(2*π)*u) (2*π) t:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (2*π)
  exact ((hp.scomp t hScale).congr_of_eventuallyEq hEv).deriv

theorem jwScaledCurvePath_integral (ω:ℂ→ℂ→L[ℝ]ℝ)
    (P:ℝ→ℂ)(hP:ContDiff ℝ 2 P):
    curveIntegral ω (jwScaledCurvePath P hP.continuous)=
      ∫ θ in (0:ℝ)..2*π,ω (P θ) (deriv P θ):=by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  have hEq:(∀ θ∈Ioo (0:ℝ) 1,
      ω ((jwScaledCurvePath P hP.continuous).extend θ)
        (deriv (jwScaledCurvePath P hP.continuous).extend θ)=
        (2*π)*ω (P ((2*π)*θ)) (deriv P ((2*π)*θ))):=by
    intro θ hθ
    rw [jwScaledCurvePath_extend P hP.continuous (Ioo_subset_Icc_self hθ),
      jwScaledCurvePath_deriv P hP hθ,map_smul,smul_eq_mul]
  have hi:(∫ t in (0:ℝ)..1,ω ((jwScaledCurvePath P hP.continuous).extend t)
      (deriv (jwScaledCurvePath P hP.continuous).extend t))=
      ∫ t in (0:ℝ)..1,(2*π)*ω (P ((2*π)*t)) (deriv P ((2*π)*t)):=by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one,←restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    exact hEq t ht
  rw [hi,intervalIntegral.integral_const_mul]
  have hScale:=intervalIntegral.smul_integral_comp_mul_left
    (fun t:ℝ=>ω (P t) (deriv P t)) (a:=0) (b:=1) (2*π)
  simpa only [smul_eq_mul,mul_zero,mul_one] using hScale

end Caloric.Actual
