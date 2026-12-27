import Caloric.ActualJWImplicitRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact ordinary single-valued logarithm integrals on the right
half-plane. These are used to count the turning of genuinely radial
curves without assuming a Jordan winding formula. -/
noncomputable section
open scoped Topology
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jwAngleUnit_ne (θ:ℝ):circleMap 0 1 θ≠0:=by
  intro h
  have hh:=norm_circleMap_zero 1 θ
  rw [h,norm_zero] at hh
  norm_num at hh

theorem jw_right_logDeriv_integral_zero (q q':ℝ→ℂ)
    (hD:∀θ,HasDerivAt q (q' θ) θ)(hQC:Continuous q')
    (hPer:Function.Periodic q (2*π))(hPos:∀θ,0<(q θ).re):
    (∫ θ in (0:ℝ)..2*π,(q' θ/q θ).im)=0:=by
  have hne (θ:ℝ):q θ≠0:=by
    intro hh
    have h:=hPos θ
    rw [hh,Complex.zero_re] at h
    exact lt_irrefl 0 h
  have hCont:Continuous q:=continuous_iff_continuousAt.mpr (fun θ=>(hD θ).continuousAt)
  have hCI:Continuous (fun θ=>(q' θ/q θ).im):=
    Complex.continuous_im.comp (hQC.div hCont hne)
  have hLog (θ:ℝ):HasDerivAt (fun t=>(Complex.log (q t)).im) (q' θ/q θ).im θ:=by
    have h:= (hD θ).clog_real (show q θ∈Complex.slitPlane from Or.inl (hPos θ))
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>hLog θ)
    (hCI.intervalIntegrable _ _)]
  have hp:q (2*π)=q 0:=by simpa using hPer 0
  rw [hp,sub_self]

/-- If the radial Cauchy component is positive on a genuine periodic
smooth graph, its angular rotation is exactly −1. This follows from
the single-valued right-half-plane logarithm of C (P (θ)) exp (iθ). -/
theorem jw_actual_radial_cauchy_logDeriv_integral
    (C C₁:ℂ→ℂ)(P:ℝ→ℂ)(hP:ContDiff ℝ 2 P)
    (hPer:Function.Periodic P (2*π))
    (hC:∀θ,HasDerivAt C (C₁ (P θ)) (P θ))
    (hC₁:Continuous (C₁∘P))
    (hRad:∀θ,0<(C (P θ)*circleMap 0 1 θ).re):
    (∫ θ in (0:ℝ)..2*π,(C₁ (P θ)/C (P θ)*deriv P θ).im)=-(2*π):=by
  let e:=circleMap 0 1
  let q:=fun θ=>C (P θ)*e θ
  let q':ℝ→ℂ:=fun θ=> C₁ (P θ)*deriv P θ*e θ+C (P θ)*(e θ*I)
  have hPd (θ:ℝ):HasDerivAt P (deriv P θ) θ:=
    ((hP.differentiable (by norm_num)) θ).hasDerivAt
  have hCD (θ:ℝ):HasDerivAt (fun t=>C (P t)) (C₁ (P θ)*deriv P θ) θ:=by
    simpa [Function.comp_def,smul_eq_mul,mul_comm] using (hC θ).scomp θ (hPd θ)
  have hCC:Continuous (fun t=>C (P t)):=continuous_iff_continuousAt.mpr (fun θ=>(hCD θ).continuousAt)
  have hQ'(θ:ℝ):HasDerivAt q (q' θ) θ:=
    (hCD θ).mul (hasDerivAt_circleMap 0 1 θ)
  have hQ'C:Continuous q':=
    ((hC₁.mul (hP.continuous_deriv (by norm_num))).mul (continuous_circleMap 0 1)).add
      (hCC.mul ((continuous_circleMap 0 1).mul continuous_const))
  have hQP:Function.Periodic q (2*π):=by
    intro θ
    simp only [q,e,hPer θ,periodic_circleMap 0 1 θ]
  have hQI:=jw_right_logDeriv_integral_zero q q' hQ' hQ'C hQP hRad
  have hne (θ:ℝ):C (P θ)≠0:=by
    intro h
    have hh:=hRad θ
    rw [h,zero_mul,Complex.zero_re] at hh
    exact (lt_irrefl _ hh)
  have hEq (θ:ℝ):(q' θ/q θ).im=(C₁ (P θ)/C (P θ)*deriv P θ).im+1:=by
    have hc:C (P θ)≠0:=hne θ
    have he:e θ≠0:=jwAngleUnit_ne θ
    have hE:q' θ/q θ=C₁ (P θ)/C (P θ)*deriv P θ+I:=by
      dsimp [q',q]
      field_simp <;> ring
    rw [hE,Complex.add_im,Complex.I_im]
  have hIC:Continuous (fun θ=>(C₁ (P θ)/C (P θ)*deriv P θ).im):=
    Complex.continuous_im.comp ((hC₁.div hCC hne).mul (hP.continuous_deriv (by norm_num)))
  simp_rw [hEq] at hQI
  rw [intervalIntegral.integral_add (hIC.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one] at hQI
  linarith

end Caloric.Actual
