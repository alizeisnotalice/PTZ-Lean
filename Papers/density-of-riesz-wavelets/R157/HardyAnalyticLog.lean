import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
namespace R157
open Set Metric Complex
noncomputable section
set_option maxHeartbeats 1000000

/-- Genuine holomorphic logarithmic primitive for a zero-free function
on the disk. Use Mathlib's proved convex Poincaré lemma, then show
f exp(−h) is exactly constant. No asserted Hardy factorization. -/
theorem zero_free_disk_log_primitive {R:ℝ}(hR:0<R){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R))(hn:∀z∈ball (0:ℂ) R,f z ≠ 0):
    ∃ h:ℂ→ℂ,AnalyticOnNhd ℂ h (ball 0 R) ∧ h 0=0∧
      (∀z∈ball (0:ℂ) R,HasDerivAt h (deriv f z/f z) z)∧
      (∀z∈ball (0:ℂ) R,f z=f 0*Complex.exp (h z)):=by
  let U:=ball (0:ℂ) R
  have hU:IsOpen U:=isOpen_ball
  have h0:(0:ℂ)∈U:=mem_ball_self hR
  have hD:DifferentiableOn ℂ (fun z=>deriv f z/f z) U:=by
    intro z hz
    exact ((hf z hz).deriv.differentiableAt.div (hf z hz).differentiableAt (hn z hz)).differentiableWithinAt
  obtain ⟨g,hg⟩:=(convex_ball (0:ℂ) R).exists_forall_hasDerivWithinAt hD
  let h:=fun z=>g z-g 0
  have hDer:∀z∈U,HasDerivAt h (deriv f z/f z) z:=fun z hz=>
    ((hg z hz).hasDerivAt (hU.mem_nhds hz)).sub_const _
  have hDiff:DifferentiableOn ℂ h U:=fun z hz=>(hDer z hz).differentiableAt.differentiableWithinAt
  have hAna:AnalyticOnNhd ℂ h U:=hDiff.analyticOnNhd hU
  refine ⟨h,hAna,sub_self _,hDer,?_⟩
  let F:=fun z=>f z*Complex.exp (-(h z))
  have hFD:∀z∈U,HasDerivAt F 0 z:=by
    intro z hz
    have hfD:HasDerivAt f (deriv f z) z:=(hf z hz).differentiableAt.hasDerivAt
    have hED:HasDerivAt (fun z=>Complex.exp (-(h z)))
        (Complex.exp (-(h z))*(-(deriv f z/f z))) z:=by
      simpa only [Function.comp_def,Pi.neg_apply] using
        (Complex.hasDerivAt_exp (-(h z))).comp z ((hDer z hz).neg)
    have H:=hfD.mul hED
    convert H using 1
    field_simp [hn z hz]
    ring
  have hConst:∀z∈U,F z=F 0:=fun z hz=>
    hU.is_const_of_deriv_eq_zero ((convex_ball (0:ℂ) R).isPreconnected)
      (fun y hy=>(hFD y hy).differentiableAt.differentiableWithinAt)
      (fun y hy=>(hFD y hy).deriv) hz h0
  intro z hz
  have H:=hConst z hz
  change f z*Complex.exp (-(h z))=f 0*Complex.exp (-(h 0)) at H
  have h0e:h 0=0:=sub_self _
  rw [h0e,neg_zero,Complex.exp_zero,mul_one] at H
  calc
    f z=(f z*Complex.exp (-(h z)))*Complex.exp (h z):=by
      rw [mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
    _=f 0*Complex.exp (h z):=by rw [H]
theorem zero_free_log_norm_primitive {R:ℝ}(hR:0<R){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R))(hn:∀z∈ball (0:ℂ) R,f z ≠ 0):
    ∃ h:ℂ→ℂ,AnalyticOnNhd ℂ h (ball 0 R) ∧ h 0=0∧
      deriv h 0=deriv f 0/f 0∧
      ∀z∈ball (0:ℂ) R,Real.log ‖f z‖=Real.log ‖f 0‖+(h z).re:=by
  obtain ⟨h,hA,h0,hD,hE⟩:=zero_free_disk_log_primitive hR hf hn
  let h0m: (0:ℂ)∈ball (0:ℂ) R:=mem_ball_self hR
  refine ⟨h,hA,h0,(hD 0 h0m).deriv,?_⟩
  intro z hz
  rw [hE z hz,norm_mul,Complex.norm_exp,Real.log_mul (norm_ne_zero_iff.mpr (hn 0 h0m)) (Real.exp_pos _).ne',
    Real.log_exp]
end
end R157
