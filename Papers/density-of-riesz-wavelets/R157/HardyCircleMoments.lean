import R157.HardyCircleMeanBasic
import R157.HardyAnalyticLog
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.CircleAverage
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

/-- First oriented real moment of a holomorphic logarithmic primitive.
A divided difference is analytic at zero, so the exact coefficient is
computed by the ordinary verified mean value property. -/
theorem analytic_re_first_moment {r:ℝ}(hr:0<r){h:ℂ→ℂ}
    (hA:AnalyticOnNhd ℂ h (closedBall 0 r))(h0:h 0=0)(u:ℂ):
    circleAverage (fun z=>(h z).re*(u*z).re) 0 r=
      r^2/2*(conj u*deriv h 0).re:=by
  let p:=fun z=>u*z*h z
  let q:=fun z=>((r^2:ℝ):ℂ)*conj u*dslope h 0 z
  have hP:AnalyticOnNhd ℂ p (closedBall 0 r):=by
    intro z hz
    exact ((analyticAt_const.mul analyticAt_id).mul (hA z hz))
  have hQ:AnalyticOnNhd ℂ q (closedBall 0 r):=by
    intro z hz
    exact analyticAt_const.mul ((hA z hz).dslope 0)
  have hp0:p 0=0:=by simp [p]
  have hq0:q 0=((r^2:ℝ):ℂ)*conj u*deriv h 0:=by
    change ((r^2:ℝ):ℂ)*conj u*dslope h 0 0=_
    rw [dslope_same]
  have hI1:CircleIntegrable (fun z=>(p z).re) 0 r:=
    (Complex.continuous_re.comp_continuousOn (hP.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hr.le
  have hI2:CircleIntegrable (fun z=>(q z).re) 0 r:=
    (Complex.continuous_re.comp_continuousOn (hQ.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hr.le
  have hEq:Set.EqOn (fun z=>(h z).re*(u*z).re)
      (fun z=>(1/2:ℝ)•((p z).re+(q z).re)) (sphere 0 |r|):=by
    intro z hz
    have hzNorm:‖z‖=r:=by simpa [abs_of_pos hr,Metric.mem_sphere,dist_zero_right] using hz
    have hz0:z ≠ 0:=norm_ne_zero_iff.mp (by rw [hzNorm];exact hr.ne')
    have hConj:conj z*z=((r^2:ℝ):ℂ):=by rw [Complex.conj_mul',hzNorm];norm_num
    have hSlope:dslope h 0 z=z⁻¹*h z:=by
      rw [dslope_of_ne h hz0,slope,h0]
      simp [vsub_eq_sub,smul_eq_mul]
    have hQeq:q z=conj (u*z)*h z:=by
      unfold q
      rw [hSlope,←hConj,map_mul]
      field_simp [hz0] <;> ring
    change (h z).re*(u*z).re=(1/2:ℝ)•((u*z*h z).re+(q z).re)
    rw [hQeq]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,smul_eq_mul]
    ring
  rw [circleAverage_congr_sphere hEq,circleAverage_fun_smul,circleAverage_fun_add hI1 hI2,
    analytic_closedBall_re_circleMean hr hP,analytic_closedBall_re_circleMean hr hQ,hp0,hq0]
  simp only [Complex.zero_re,zero_add,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- The actual first moment of the logarithm of the squared modulus of
a zero-free analytic function, with orientation u. -/
theorem analytic_log_norm_first_moment {R r:ℝ}(hr:0<r)(hR:r<R){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R))(hn:∀z∈ball (0:ℂ) R,f z ≠ 0)(u:ℂ):
    circleAverage (fun z=>Real.log (‖f z‖^2)*(u*z).re) 0 r=
      r^2*(conj u*(deriv f 0/f 0)).re:=by
  obtain ⟨h,hA,h0,hD,hE⟩:=zero_free_log_norm_primitive (hr.trans hR) hf hn
  have hSub:closedBall (0:ℂ) r⊆ball 0 R:=closedBall_subset_ball hR
  have hAc:=hA.mono hSub
  have hI:CircleIntegrable (fun z=>(u*z).re) 0 r:=(by fun_prop:ContinuousOn (fun z:ℂ=>(u*z).re) (sphere 0 r)).circleIntegrable hr.le
  have hJ:CircleIntegrable (fun z=>(h z).re*(u*z).re) 0 r:=by
    apply ContinuousOn.circleIntegrable hr.le
    exact (Complex.continuous_re.comp_continuousOn (hAc.continuousOn.mono sphere_subset_closedBall)).mul
      (by fun_prop)
  have hEq:Set.EqOn (fun z=>Real.log (‖f z‖^2)*(u*z).re)
      (fun z=>(2*Real.log ‖f 0‖:ℝ)•(u*z).re+(2:ℝ)•((h z).re*(u*z).re)) (sphere 0 |r|):=by
    intro z hz
    rw [abs_of_pos hr] at hz
    have hzU:=hSub (sphere_subset_closedBall hz)
    change Real.log (‖f z‖^2)*(u*z).re=(2*Real.log ‖f 0‖:ℝ)•(u*z).re+(2:ℝ)•((h z).re*(u*z).re)
    rw [Real.log_pow,hE z hzU]
    simp only [Nat.cast_ofNat,smul_eq_mul]
    ring
  have hIF:CircleIntegrable (fun z=>(2*Real.log ‖f 0‖:ℝ)•(u*z).re) 0 r:=by
    rw [show (fun z=> (2*Real.log ‖f 0‖:ℝ)•(u*z).re)=(2*Real.log ‖f 0‖:ℝ)•(fun z:ℂ=>(u*z).re) by funext z;rfl]
    exact hI.const_smul
  have hJF:CircleIntegrable (fun z=>(2:ℝ)•((h z).re*(u*z).re)) 0 r:=by
    rw [show (fun z=> (2:ℝ)•((h z).re*(u*z).re))=(2:ℝ)•(fun z:ℂ=>(h z).re*(u*z).re) by funext z;rfl]
    exact hJ.const_smul
  rw [circleAverage_congr_sphere hEq,circleAverage_fun_add hIF hJF,
    circleAverage_fun_smul,circleAverage_fun_smul,analytic_re_first_moment hr hAc h0 u,hD]
  have hUM:AnalyticOnNhd ℂ (fun z=>u*z) (closedBall 0 r):=by fun_prop
  rw [analytic_closedBall_re_circleMean hr hUM,mul_zero,Complex.zero_re,smul_zero,zero_add]
  simp only [smul_eq_mul]
  ring
end
end R157
