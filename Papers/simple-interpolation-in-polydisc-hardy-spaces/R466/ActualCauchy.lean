import R466.ActualOpenTents
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.AbsMax
namespace R466
open MeasureTheory Set Metric Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

/-- Torus parameterization agrees with the actual complex circle map. -/
theorem radial_circlePoint_coe (R t:ℝ):
    (↑R:ℂ)*circlePoint (t:Torus1)=circleMap 0 R (2*Real.pi*t):=by
  rw [circlePoint,AddCircle.toCircle_apply_mk,Circle.coe_exp,circleMap_zero]
  congr 2
  ring

/-- Actual normalized Cauchy formula on the circle of radius R.
   No boundary function or evaluation axiom is assumed. -/
theorem actual_cauchy_torus (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,((↑R:ℂ)*circlePoint ξ)*(((↑R:ℂ)*circlePoint ξ-w)⁻¹)*f ((↑R:ℂ)*circlePoint ξ))=f w := by
  have hwB:w∈ball (0:ℂ) R:=by simpa [Metric.mem_ball,dist_zero_right] using hw
  have H:=hf.circleIntegral_sub_inv_smul hwB
  let G:ℝ→ℂ:=fun t=>circleMap 0 R t*(circleMap 0 R t-w)⁻¹*f (circleMap 0 R t)
  have hG:(∮ z:ℂ in C(0,R),(z-w)⁻¹ • f z)=I*(∫ t in (0:ℝ)..2*Real.pi,G t):=by
    rw [circleIntegral,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [deriv_circleMap,smul_eq_mul,G]
    ring
  rw [hG,smul_eq_mul] at H
  have htorus:(∫ ξ:Torus1,((↑R:ℂ)*circlePoint ξ)*(((↑R:ℂ)*circlePoint ξ-w)⁻¹)*f ((↑R:ℂ)*circlePoint ξ))=
      (∫ t in (0:ℝ)..1,G (2*Real.pi*t)):=by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have He:=AddCircle.integral_preimage 1 (E:=ℂ) 0 (fun ξ:Torus1=>((↑R:ℂ)*circlePoint ξ)*(((↑R:ℂ)*circlePoint ξ-w)⁻¹)*f ((↑R:ℂ)*circlePoint ξ))
    simp only [zero_add,radial_circlePoint_coe] at He
    exact He.symm
  rw [htorus,intervalIntegral.integral_comp_mul_left G (by positivity : (2*Real.pi)≠0),mul_zero,mul_one]
  rw [Complex.real_smul]
  have hpi': (2*↑Real.pi:ℂ)≠0:=by exact_mod_cast (show 2*Real.pi≠0 by positivity)
  have hI: (I:ℂ)≠0:=I_ne_zero
  have H':(∫ t in (0:ℝ)..2*Real.pi,G t)=(2*↑Real.pi:ℂ)*f w:=by
    apply mul_left_cancel₀ hI
    simpa only [mul_assoc,mul_left_comm I] using H
  rw [H']
  push_cast
  field_simp

/-- Actual normalized Szegő reproducing formula at a strict interior radius. -/
theorem actual_cauchy_szego (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,(1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))⁻¹*f ((↑R:ℂ)*circlePoint ξ))=f w:=by
  rw [←actual_cauchy_torus f R hR w hw hf]
  apply integral_congr_ae
  filter_upwards with ξ
  let ζ:=circlePoint ξ
  have hζ:‖ζ‖=1:=circlePoint_norm _
  have hζ0:ζ≠0:=norm_ne_zero_iff.mp (by rw [hζ];norm_num)
  have hR0:(↑R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  have hden:(↑R:ℂ)*ζ-w≠0:=by
    intro H
    have H':(↑R:ℂ)*ζ=w:=sub_eq_zero.mp H
    have Hn:=congrArg norm H'
    rw [norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at Hn
    linarith
  have hmul:ζ*(starRingEnd ℂ) ζ=1:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hζ];norm_num
  have hratio:(1-(w/(↑R:ℂ))*(starRingEnd ℂ) ζ)=((↑R:ℂ)*ζ-w)/((↑R:ℂ)*ζ):=by
    field_simp [hR0,hζ0]
    linear_combination -w*↑R*hmul
  change (1-(w/(↑R:ℂ))*(starRingEnd ℂ) ζ)⁻¹ * f ((↑R:ℂ)*ζ)=
      (↑R:ℂ)*ζ*(((↑R:ℂ)*ζ-w)⁻¹)*f ((↑R:ℂ)*ζ)
  rw [hratio,inv_div,div_eq_mul_inv]
end
end R466
