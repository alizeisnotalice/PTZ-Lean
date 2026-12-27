import Caloric.ActualJWOuterCircleLimit
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Genuine mean identity for the off-support logarithmic potential,
with explicit bounded product integrability for the circle × carrier
Fubini. Also the exact strictly submean perturbation |z|² used in the
domination proof. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex
open InnerProductSpace

theorem jwExteriorLog_circleMean {z a:ℂ}{r:ℝ}(hr:0<r)
    (hSep:r<‖z-a‖):
    Real.circleAverage (fun w=>jwExteriorLog w a) z r=jwExteriorLog z a:=by
  apply HarmonicOnNhd.circleAverage_eq
  intro w hw
  have hNe:w≠a:=by
    intro he;subst w
    have h:=mem_closedBall.mp hw
    rw [dist_eq_norm,norm_sub_rev,abs_of_pos hr] at h
    exact hSep.not_ge h
  have hA:AnalyticAt ℂ (fun w:ℂ=>w-a) w:=by fun_prop
  exact hA.harmonicAt_log_norm (sub_ne_zero.mpr hNe)

theorem jwExteriorPotential_circleMean (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{r δ R:ℝ}(hr:0<r)(hδ:0<δ)
    (hSep:∀a∈K,r+δ≤‖z-a‖)(hR:∀a∈K,‖a‖≤R):
    Real.circleAverage (jwExteriorPotential μ K) z r=jwExteriorPotential μ K z:=by
  let ν:=μ.restrict K
  let η:Measure ℝ:=volume.restrict (Ioc 0 (2*π))
  letI:IsFiniteMeasure η:=⟨by
    unfold η;rw [Measure.restrict_apply_univ,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
  let F (θ:ℝ)(a:ℂ):ℝ:=jwExteriorLog (circleMap z r θ) a
  have hMeas:Measurable (Function.uncurry F):=by
    unfold F Function.uncurry jwExteriorLog
    exact Real.measurable_log.comp
      (((continuous_circleMap z r).measurable.comp measurable_fst).sub measurable_snd).norm
  have hI:Integrable (Function.uncurry F) (η.prod ν):=by
    apply Integrable.of_bound hMeas.aestronglyMeasurable
      (|Real.log δ|+|Real.log (‖z‖+r+R)|)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hMeas.norm measurable_const)).2
    exact ae_of_all η fun θ=>by
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      have hDist:‖circleMap z r θ-z‖=r:=by
        rw [circleMap_sub_center,norm_circleMap_zero,abs_of_pos hr]
      have hD:δ≤‖circleMap z r θ-a‖:=by
        have h:=norm_add_le (z-circleMap z r θ) (circleMap z r θ-a)
        rw [sub_add_sub_cancel,norm_sub_rev z (circleMap z r θ),hDist] at h
        linarith [hSep a ha]
      have hU:‖circleMap z r θ-a‖≤‖z‖+r+R:=by
        have h:=norm_sub_le (circleMap z r θ) a
        have ht:=norm_add_le (circleMap z r θ-z) z
        rw [sub_add_cancel,hDist] at ht
        linarith [hR a ha]
      have hpos:=hδ.trans_le hD
      have hUp:=Real.log_le_log hpos hU
      have hLo:=Real.log_le_log hδ hD
      change ‖Real.log ‖circleMap z r θ-a‖‖≤_
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log δ),abs_nonneg (Real.log (‖z‖+r+R))],
        by linarith [le_abs_self (Real.log (‖z‖+r+R)),abs_nonneg (Real.log δ)]⟩
  rw [Real.circleAverage_def,smul_eq_mul,
    intervalIntegral.integral_of_le (le_of_lt two_pi_pos)]
  change (2*π)⁻¹*(∫θ,∫a,F θ a∂ν∂η)=_
  rw [integral_integral_swap hI,←integral_const_mul]
  unfold jwExteriorPotential
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
  have hh:=jwExteriorLog_circleMean hr (by linarith [hSep a ha])
  rw [Real.circleAverage_def,smul_eq_mul,
    intervalIntegral.integral_of_le (le_of_lt two_pi_pos)] at hh
  exact hh

theorem jw_circleMap_normSq (z:ℂ)(r θ:ℝ):
    ‖circleMap z r θ‖^2=‖z‖^2+r^2+
      (2*z.re*r)*Real.cos θ+(2*z.im*r)*Real.sin θ:=by
  let w:=circleMap (0:ℂ) r θ
  have hw:circleMap z r θ=z+w:=by unfold w; rw [←circleMap_sub_center z r θ];ring
  have hwN:‖w‖^2=r^2:=by rw [norm_circleMap_zero,sq_abs]
  have hNs:‖z+w‖^2=‖z‖^2+‖w‖^2+2*z.re*w.re+2*z.im*w.im:=by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  rw [hw,hNs,hwN]
  unfold w
  rw [circleMap_zero_re,circleMap_zero_im]
  ring

theorem jw_circleAverage_normSq (z:ℂ)(r:ℝ):
    Real.circleAverage (fun w:ℂ=>‖w‖^2) z r=‖z‖^2+r^2:=by
  rw [Real.circleAverage_def,smul_eq_mul]
  simp_rw [jw_circleMap_normSq]
  have hc:IntervalIntegrable (fun _:ℝ=>‖z‖^2+r^2) volume 0 (2*π):=intervalIntegrable_const
  have hCos:IntervalIntegrable (fun θ:ℝ=>(2*z.re*r)*Real.cos θ) volume 0 (2*π):=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hSin:IntervalIntegrable (fun θ:ℝ=>(2*z.im*r)*Real.sin θ) volume 0 (2*π):=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hc.add hCos) hSin,
    intervalIntegral.integral_add hc hCos,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos,integral_sin,Real.sin_two_pi,Real.sin_zero,Real.cos_two_pi,Real.cos_zero,
    intervalIntegral.integral_const]
  simp only [sub_self,mul_zero,add_zero,sub_zero,smul_eq_mul]
  field_simp [Real.pi_ne_zero]

end Caloric.Actual
