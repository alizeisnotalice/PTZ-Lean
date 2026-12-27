import Caloric.ActualJWLogDifferential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Norm

/-! Actual Cauchy transform of the exterior logarithmic potential.
The exact derivative differentiates the genuine Bochner integral
off the support.  The norm of the real log-potential differential
is exactly the Cauchy transform modulus, not merely a bound.
This is the analytic input in JW p.141 and the CTV §7.3 argument
principle calculation; the topology of critical level sets and
Green's identity over their complement remain separate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory RealInnerProductSpace ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def jwCauchyKernel (z a:ℂ):ℂ:=(z-a)⁻¹

def jwCauchyKernelDeriv (z a:ℂ):ℂ:= -((z-a)^2)⁻¹

def jwCauchy (μ:Measure ℂ)(K:Set ℂ)(z:ℂ):ℂ:=
  ∫ a in K,jwCauchyKernel z a∂μ

def jwCauchyDeriv (μ:Measure ℂ)(K:Set ℂ)(z:ℂ):ℂ:=
  ∫ a in K,jwCauchyKernelDeriv z a∂μ

theorem jwCauchyKernel_measurable (z:ℂ):Measurable (jwCauchyKernel z):=
  (measurable_const.sub measurable_id).inv

theorem jwCauchyKernelDeriv_measurable (z:ℂ):Measurable (jwCauchyKernelDeriv z):=
  ((measurable_const.sub measurable_id).pow_const 2).inv.neg

theorem jwCauchyKernel_hasDerivAt {z a:ℂ}(hne:z≠a):
    HasDerivAt (fun w=>jwCauchyKernel w a) (jwCauchyKernelDeriv z a) z:=by
  have hh:=((hasDerivAt_id' z).sub_const a).inv (sub_ne_zero.mpr hne)
  change HasDerivAt (fun w:ℂ=>(w-a)⁻¹) (-(1:ℂ)/(z-a)^2) z at hh
  change HasDerivAt (fun w:ℂ=>(w-a)⁻¹) (-((z-a)^2)⁻¹) z
  simpa only [neg_div,one_div] using hh

theorem jwCauchyKernel_integrableOn (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    IntegrableOn (jwCauchyKernel z) K μ:=by
  apply Integrable.of_bound (jwCauchyKernel_measurable z).aestronglyMeasurable (1/δ)
  filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
  rw [jwCauchyKernel,norm_inv,←one_div]
  exact one_div_le_one_div_of_le hδ (hSep a ha)

theorem jwCauchyKernelDeriv_integrableOn (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    IntegrableOn (jwCauchyKernelDeriv z) K μ:=by
  apply Integrable.of_bound (jwCauchyKernelDeriv_measurable z).aestronglyMeasurable (1/δ^2)
  filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
  rw [jwCauchyKernelDeriv,norm_neg,norm_inv,norm_pow,←one_div]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hδ)
    ((sq_le_sq₀ hδ.le (norm_nonneg _)).mpr (hSep a ha))

theorem jwCauchy_hasDerivAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    HasDerivAt (jwCauchy μ K) (jwCauchyDeriv μ K z) z:=by
  let s:=ball z (δ/2)
  have hSep' (a:ℂ)(ha:a∈K)(w:ℂ)(hw:w∈s):δ/2≤‖w-a‖:=by
    have ht:‖z-a‖≤‖z-w‖+‖w-a‖:=by
      rw [←sub_add_sub_cancel z w a]
      exact norm_add_le _ _
    have hD:‖z-w‖<δ/2:=by
      have hh:dist w z<δ/2:=hw
      rwa [dist_eq_norm,norm_sub_rev] at hh
    linarith [hSep a ha]
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ.restrict K) (s:=s) (bound:=fun _=>1/(δ/2)^2)
    (F:=fun w a=>jwCauchyKernel w a) (F':=fun w a=>jwCauchyKernelDeriv w a)
    (ball_mem_nhds z (half_pos hδ))
    (Eventually.of_forall fun w=>(jwCauchyKernel_measurable w).aestronglyMeasurable)
    (jwCauchyKernel_integrableOn μ hK hδ hSep)
    ((jwCauchyKernelDeriv_measurable z).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with a ha w hw
      rw [jwCauchyKernelDeriv,norm_neg,norm_inv,norm_pow,←one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos (half_pos hδ))
        ((sq_le_sq₀ (half_pos hδ).le (norm_nonneg _)).mpr (hSep' a ha w hw)))
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with a ha w hw
      exact jwCauchyKernel_hasDerivAt (sub_ne_zero.mp
        (norm_pos_iff.mp ((half_pos hδ).trans_le (hSep' a ha w hw)))))
  exact h.2

theorem jwLogDifferential_complex_apply (z a e:ℂ):
    jwLogDifferential z a e=(e*jwCauchyKernel z a).re:=by
  rw [jwLogDifferential_apply,real_inner_eq_re_inner ℂ,RCLike.inner_apply,
    jwCauchyKernel,←div_eq_mul_inv,Complex.div_re,←Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,RCLike.re_to_complex]
  ring

theorem jwExteriorPotentialDerivative_cauchy (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖)(e:ℂ):
    jwExteriorPotentialDerivative μ K z e=(e*jwCauchy μ K z).re:=by
  have hI:=jwCauchyKernel_integrableOn μ hK hδ hSep
  have hD:=jwLogDifferential_integrableOn μ hK hδ hSep
  unfold jwExteriorPotentialDerivative jwCauchy
  rw [ContinuousLinearMap.integral_apply hD]
  calc
    _=∫ a in K,(e*jwCauchyKernel z a).re∂μ:=
      integral_congr_ae (ae_of_all _ fun a=>jwLogDifferential_complex_apply z a e)
    _=(∫ a in K,e*jwCauchyKernel z a∂μ).re:=integral_re (hI.const_mul e)
    _=_:=by rw [integral_const_mul]

theorem jwExteriorPotentialDerivative_eq_inner_cauchy (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    jwExteriorPotentialDerivative μ K z=innerSL ℝ (conj (jwCauchy μ K z)):=by
  ext e
  rw [jwExteriorPotentialDerivative_cauchy μ hK hδ hSep,innerSL_apply_apply,
    real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp

theorem jwExteriorPotentialDerivative_norm_cauchy (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖):
    ‖jwExteriorPotentialDerivative μ K z‖=‖jwCauchy μ K z‖:=by
  rw [jwExteriorPotentialDerivative_eq_inner_cauchy μ hK hδ hSep,
    innerSL_apply_norm,Complex.norm_conj]

end Caloric.Actual
