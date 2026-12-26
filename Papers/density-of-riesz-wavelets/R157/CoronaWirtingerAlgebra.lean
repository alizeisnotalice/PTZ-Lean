import R157.CoronaWirtingerCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
namespace R157
open Set Filter Complex Finset Function
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1100000

lemma wirtingerZ_eventuallyEq {F G:ℂ→ℂ}{z:ℂ}(h:F=ᶠ[𝓝 z] G):
    wirtingerZ F z=wirtingerZ G z:=by
  unfold wirtingerZ
  rw [h.fderiv_eq (𝕜:=ℝ)]
lemma wirtingerBar_eventuallyEq {F G:ℂ→ℂ}{z:ℂ}(h:F=ᶠ[𝓝 z] G):
    wirtingerBar F z=wirtingerBar G z:=by
  unfold wirtingerBar
  rw [h.fderiv_eq (𝕜:=ℝ)]

lemma wirtingerZ_sub {F G:ℂ→ℂ}{z:ℂ}
    (hF:DifferentiableAt ℝ F z)(hG:DifferentiableAt ℝ G z):
    wirtingerZ (fun w=>F w-G w) z=wirtingerZ F z-wirtingerZ G z:=by
  unfold wirtingerZ
  rw [fderiv_fun_sub hF hG]
  simp only [ContinuousLinearMap.sub_apply]
  ring
lemma wirtingerBar_sub {F G:ℂ→ℂ}{z:ℂ}
    (hF:DifferentiableAt ℝ F z)(hG:DifferentiableAt ℝ G z):
    wirtingerBar (fun w=>F w-G w) z=wirtingerBar F z-wirtingerBar G z:=by
  unfold wirtingerBar
  rw [fderiv_fun_sub hF hG]
  simp only [ContinuousLinearMap.sub_apply]
  ring

lemma wirtingerZ_sum {ι:Type*}(s:Finset ι)(F:ι→ℂ→ℂ){z:ℂ}
    (hF:∀i∈s,DifferentiableAt ℝ (F i) z):
    wirtingerZ (fun w=>∑i∈s,F i w) z=∑i∈s,wirtingerZ (F i) z:=by
  classical
  unfold wirtingerZ
  rw [fderiv_fun_sum hF]
  simp only [ContinuousLinearMap.sum_apply,Finset.mul_sum,←Finset.sum_sub_distrib,
    div_eq_mul_inv,Finset.sum_mul]
lemma wirtingerBar_sum {ι:Type*}(s:Finset ι)(F:ι→ℂ→ℂ){z:ℂ}
    (hF:∀i∈s,DifferentiableAt ℝ (F i) z):
    wirtingerBar (fun w=>∑i∈s,F i w) z=∑i∈s,wirtingerBar (F i) z:=by
  classical
  unfold wirtingerBar
  rw [fderiv_fun_sum hF]
  simp only [ContinuousLinearMap.sum_apply,Finset.mul_sum,←Finset.sum_add_distrib,
    div_eq_mul_inv,Finset.sum_mul]

lemma actual_real_inv_diff {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z)(hz:F z ≠ 0):
    DifferentiableAt ℝ (fun w=>(F w)⁻¹) z:=
  ((hasFDerivAt_inv hz).restrictScalars ℝ).differentiableAt.comp z hF
lemma actual_real_inv_fderiv {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z)(hz:F z ≠ 0)(v:ℂ):
    (fderiv ℝ (fun w=>(F w)⁻¹) z) v=-(F z)⁻¹^2*(fderiv ℝ F z) v:=by
  have H:=(((hasFDerivAt_inv hz).restrictScalars ℝ).comp z hF.hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun w=>(F w)⁻¹) z=
    ((ContinuousLinearMap.toSpanSingleton ℂ (-((F z)^2)⁻¹)).restrictScalars ℝ).comp
      (fderiv ℝ F z) from H]
  change (ContinuousLinearMap.toSpanSingleton ℂ (-((F z)^2)⁻¹)) ((fderiv ℝ F z) v)=_
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,inv_pow]
  ring
lemma wirtingerZ_inv {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z)(hz:F z ≠ 0):
    wirtingerZ (fun w=>(F w)⁻¹) z=-(F z)⁻¹^2*wirtingerZ F z:=by
  unfold wirtingerZ
  rw [actual_real_inv_fderiv hF hz,actual_real_inv_fderiv hF hz]
  ring
lemma wirtingerBar_inv {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z)(hz:F z ≠ 0):
    wirtingerBar (fun w=>(F w)⁻¹) z=-(F z)⁻¹^2*wirtingerBar F z:=by
  unfold wirtingerBar
  rw [actual_real_inv_fderiv hF hz,actual_real_inv_fderiv hF hz]
  ring

lemma wirtingerZ_square {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z):
    wirtingerZ (fun w=>F w^2) z=2*F z*wirtingerZ F z:=by
  simp only [pow_two,wirtingerZ_mul hF hF]
  ring
lemma actual_real_conj_diff {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z):
    DifferentiableAt ℝ (fun w=>conj (F w)) z:=
  Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z hF
end
end R157
