import R157.HardyCircleMoments
import R157.HardyHurwitzViaJensen
import R157.HardyEntropyGate
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

/-- Exact positive real weight on the circle of radius r. It is a
degree-one trigonometric polynomial, with average one. -/
def hardyCircleWeight (r t:ℝ)(u:ℂ)(z:ℂ):ℝ:=
  1+(2*t/(1+t^2)/r)*(u*z).re
def hardyCircleCoeff (t:ℝ):ℝ:=2*t/(1+t^2)
def hardyCircleEntropy (t:ℝ):ℝ:=2*t^2/(1+t^2)-Real.log (1+t^2)

lemma hardyCircleCoeff_pos {t:ℝ}(ht:0<t):0<hardyCircleCoeff t:=by unfold hardyCircleCoeff;positivity
lemma hardyCircleCoeff_lt_one {t:ℝ}(ht:0<t)(ht1:t<1):hardyCircleCoeff t<1:=by
  unfold hardyCircleCoeff
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne)]

lemma hardyCircleWeight_continuous (r t:ℝ)(u:ℂ):Continuous (hardyCircleWeight r t u):=by
  unfold hardyCircleWeight;fun_prop
lemma hardyCircleWeight_mean {r:ℝ}(hr:0<r)(t:ℝ)(u:ℂ):
    circleAverage (hardyCircleWeight r t u) 0 r=1:=by
  have hI:CircleIntegrable (fun z:ℂ=>(u*z).re) 0 r:=(by fun_prop:ContinuousOn (fun z:ℂ=>(u*z).re) (sphere 0 r)).circleIntegrable hr.le
  have hUM:AnalyticOnNhd ℂ (fun z=>u*z) (closedBall 0 r):=by fun_prop
  have hIS:CircleIntegrable (fun z=>(2*t/(1+t^2)/r)•(u*z).re) 0 r:=by
    rw [show (fun z=>(2*t/(1+t^2)/r:ℝ)•(u*z).re)=(2*t/(1+t^2)/r:ℝ)•(fun z:ℂ=>(u*z).re) by funext z;rfl]
    exact hI.const_smul
  unfold hardyCircleWeight
  rw [show (fun z:ℂ=>1+(2*t/(1+t^2)/r)*(u*z).re)=
    (fun _=>1)+(fun z=>(2*t/(1+t^2)/r)•(u*z).re) by rfl,
    circleAverage_add (circleIntegrable_const (1:ℝ) 0 r) hIS,circleAverage_const,
    circleAverage_fun_smul,analytic_closedBall_re_circleMean hr hUM,mul_zero,Complex.zero_re,smul_zero,add_zero]

/-- Actual norm-square representation of the weight. In particular
it is strictly positive on the entire circle for 0<t<1. -/
lemma hardyCircleWeight_normSq {r t:ℝ}(hr:0<r)(u:ℂ)(hu:‖u‖=1)
    {z:ℂ}(hz:‖z‖=r):
    hardyCircleWeight r t u z=‖1+((t/r:ℝ):ℂ)*u*z‖^2/(1+t^2):=by
  let v:=u*z
  have hNorm:‖v‖^2=r^2:=by unfold v;rw [norm_mul,hu,hz,one_mul]
  have hSq:(v.re)^2+(v.im)^2=r^2:=by
    have H:v.re*v.re+v.im*v.im=r^2:=by rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hNorm]
    simpa only [pow_two] using H
  have hExpr:‖1+((t/r:ℝ):ℂ)*v‖^2=1+2*(t/r)*v.re+(t/r)^2*r^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add]
    simp only [add_zero,←pow_two]
    rw [show (1+t/r*v.re)^2+(t/r*v.im)^2=1+2*(t/r)*v.re+(t/r)^2*((v.re)^2+(v.im)^2) by ring,hSq]
  have hArg:((t/r:ℝ):ℂ)*u*z=((t/r:ℝ):ℂ)*v:=mul_assoc _ _ _
  rw [hArg,hExpr]
  unfold hardyCircleWeight
  change 1+(2*t/(1+t^2)/r)*v.re=(1+2*(t/r)*v.re+(t/r)^2*r^2)/(1+t^2)
  field_simp [hr.ne',show 1+t^2 ≠ 0 by positivity] <;> ring
lemma hardyCircleWeight_pos {r t:ℝ}(hr:0<r)(ht:0<t)(ht1:t<1)(u:ℂ)(hu:‖u‖=1)
    {z:ℂ}(hz:‖z‖=r):0<hardyCircleWeight r t u z:=by
  rw [hardyCircleWeight_normSq hr u hu hz]
  have hNorm:‖((t/r:ℝ):ℂ)*u*z‖=t:=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg ht.le hr.le),hu,hz,mul_one]
    field_simp
  have hNonzero:1+((t/r:ℝ):ℂ)*u*z ≠ 0:=by
    intro he
    have hE:((t/r:ℝ):ℂ)*u*z= -(1:ℂ):=eq_neg_of_add_eq_zero_right he
    rw [hE,norm_neg,norm_one] at hNorm
    exact ht1.ne hNorm.symm
  positivity

/-- Mean log squared modulus of any actual zero-free analytic disk
function. Uses the verified Jensen identity rather than a boundary
factorization or boundary logarithm hypothesis. -/
lemma analytic_log_normSq_mean {R r:ℝ}(hr:0<r)(hR:r<R){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R))(hn:∀z∈ball (0:ℂ) R,f z ≠ 0):
    circleAverage (fun z=>Real.log (‖f z‖^2)) 0 r=2*Real.log ‖f 0‖:=by
  have hSub:closedBall (0:ℂ) r⊆ball 0 R:=closedBall_subset_ball hR
  have hEq:Set.EqOn (fun z=>Real.log (‖f z‖^2))
      (fun z=>(2:ℝ)•Real.log ‖f z‖) (sphere 0 |r|):=by
    intro z hz
    change Real.log (‖f z‖^2)=(2:ℝ)•Real.log ‖f z‖
    rw [Real.log_pow,Nat.cast_ofNat,smul_eq_mul]
  rw [circleAverage_congr_sphere hEq,circleAverage_fun_smul,
    analytic_zero_free_circleAverage hr (hf.mono hSub) (fun z hz=>hn z (hSub hz)),smul_eq_mul]

/-- Complete exact first-harmonic weighted log moment, no passage to
boundary needed. -/
theorem analytic_weighted_log_normSq {R r:ℝ}(hr:0<r)(hR:r<R){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R))(hn:∀z∈ball (0:ℂ) R,f z ≠ 0)(t:ℝ)(u:ℂ):
    circleAverage (fun z=>hardyCircleWeight r t u z*Real.log (‖f z‖^2)) 0 r=
      2*Real.log ‖f 0‖+hardyCircleCoeff t*r*(conj u*(deriv f 0/f 0)).re:=by
  have hSub:sphere (0:ℂ) r⊆ball 0 R:=sphere_subset_closedBall.trans (closedBall_subset_ball hR)
  have hC:ContinuousOn (fun z=>Real.log (‖f z‖^2)) (sphere 0 r):=by
    apply (hf.continuousOn.mono hSub).norm.pow 2 |>.log
    intro z hz
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hn z (hSub hz)))
  have hI:=hC.circleIntegrable hr.le
  have hM:CircleIntegrable (fun z=>Real.log (‖f z‖^2)*(u*z).re) 0 r:=
    (hC.mul (by fun_prop)).circleIntegrable hr.le
  have hEq:(fun z=>hardyCircleWeight r t u z*Real.log (‖f z‖^2))=
      (fun z=>Real.log (‖f z‖^2))+
      (fun z=>(hardyCircleCoeff t/r)•(Real.log (‖f z‖^2)*(u*z).re)):=by
    funext z;unfold hardyCircleWeight hardyCircleCoeff
    simp only [Pi.add_apply,smul_eq_mul]
    ring
  have hMS:CircleIntegrable (fun z=>(hardyCircleCoeff t/r)•(Real.log (‖f z‖^2)*(u*z).re)) 0 r:=by
    rw [show (fun z=>(hardyCircleCoeff t/r)•(Real.log (‖f z‖^2)*(u*z).re))=(hardyCircleCoeff t/r)•(fun z:ℂ=>Real.log (‖f z‖^2)*(u*z).re) by funext z;rfl]
    exact hM.const_smul
  rw [hEq,circleAverage_add hI hMS,circleAverage_fun_smul,smul_eq_mul,
    analytic_log_normSq_mean hr hR hf hn,analytic_log_norm_first_moment hr hR hf hn u]
  field_simp [hr.ne'] <;> ring

/-- Entropy of the positive degree-one trigonometric weight, evaluated
using only the actual closed-circle log mean and first moment of the
zero-free linear polynomial. -/
theorem hardyCircleWeight_entropy {r t:ℝ}(hr:0<r)(ht:0<t)(ht1:t<1)(u:ℂ)(hu:‖u‖=1):
    circleAverage (fun z=>hardyCircleWeight r t u z*Real.log (hardyCircleWeight r t u z)) 0 r=
      hardyCircleEntropy t:=by
  let R:ℝ:=(r+r/t)/2
  have hR:r<R:=by unfold R;have H:=lt_div_iff₀ ht |>.2 (show r*t<r by nlinarith);linarith
  let g:ℂ→ℂ:=fun z=>1+((t/r:ℝ):ℂ)*u*z
  have hG:AnalyticOnNhd ℂ g (ball 0 R):=by unfold g;fun_prop
  have hN:∀z∈ball (0:ℂ) R,g z ≠ 0:=by
    intro z hz he
    have hZ:‖z‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    have hNorm:‖((t/r:ℝ):ℂ)*u*z‖<1:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg ht.le hr.le),hu,mul_one]
      refine (mul_lt_mul_of_pos_left hZ (div_pos ht hr)).trans ?_
      unfold R
      field_simp [hr.ne',ht.ne']
      nlinarith
    have hE:((t/r:ℝ):ℂ)*u*z= -(1:ℂ):=eq_neg_of_add_eq_zero_right he
    rw [hE,norm_neg,norm_one] at hNorm
    exact (lt_irrefl _ hNorm)
  have hG0:g 0=1:=by simp [g]
  have hGD:deriv g 0=((t/r:ℝ):ℂ)*u:=by
    have H:HasDerivAt g (((t/r:ℝ):ℂ)*u) 0:=by
      unfold g
      simpa using (((hasDerivAt_id (0:ℂ)).const_mul (((t/r:ℝ):ℂ)*u)).const_add 1)
    exact H.deriv
  have hD:0<(1+t^2):=by positivity
  have hEq:Set.EqOn
      (fun z=>hardyCircleWeight r t u z*Real.log (hardyCircleWeight r t u z))
      (fun z=>hardyCircleWeight r t u z*Real.log (‖g z‖^2)-Real.log (1+t^2)*hardyCircleWeight r t u z)
      (sphere 0 |r|):=by
    intro z hz
    have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_pos hr] using hz
    have hzU:z∈ball (0:ℂ) R:=by rw [Metric.mem_ball,dist_zero_right,hZ];exact hR
    have H:hardyCircleWeight r t u z=‖g z‖^2/(1+t^2):=hardyCircleWeight_normSq hr u hu hZ
    change hardyCircleWeight r t u z*Real.log (hardyCircleWeight r t u z)=hardyCircleWeight r t u z*Real.log (‖g z‖^2)-Real.log (1+t^2)*hardyCircleWeight r t u z
    rw [H,Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr (hN z hzU))) hD.ne']
    ring
  have hSub:sphere (0:ℂ) r⊆ball 0 R:=sphere_subset_closedBall.trans (closedBall_subset_ball hR)
  have hGLog:ContinuousOn (fun z=>Real.log (‖g z‖^2)) (sphere 0 r):=by
    apply (hG.continuousOn.mono hSub).norm.pow 2 |>.log
    exact fun z hz=>pow_ne_zero _ (norm_ne_zero_iff.mpr (hN z (hSub hz)))
  have hI:CircleIntegrable (fun z=>hardyCircleWeight r t u z*Real.log (‖g z‖^2)) 0 r:=
    ((hardyCircleWeight_continuous r t u).continuousOn.mul hGLog).circleIntegrable hr.le
  have hW:CircleIntegrable (hardyCircleWeight r t u) 0 r:=(hardyCircleWeight_continuous r t u).continuousOn.circleIntegrable hr.le
  have hWS:CircleIntegrable (fun z=>Real.log (1+t^2)*hardyCircleWeight r t u z) 0 r:=by
    rw [show (fun z=>Real.log (1+t^2)*hardyCircleWeight r t u z)=Real.log (1+t^2)•hardyCircleWeight r t u by funext z;rfl]
    exact hW.const_smul
  rw [circleAverage_congr_sphere hEq,circleAverage_fun_sub hI hWS]
  have hConst:circleAverage (fun z=>Real.log (1+t^2)*hardyCircleWeight r t u z) 0 r=Real.log (1+t^2):=by
    rw [show (fun z=>Real.log (1+t^2)*hardyCircleWeight r t u z)=Real.log (1+t^2)•hardyCircleWeight r t u by rfl,
      circleAverage_smul,hardyCircleWeight_mean hr,smul_eq_mul,mul_one]
  rw [hConst,analytic_weighted_log_normSq hr hR hG hN t u,hG0,hGD,norm_one,Real.log_one,mul_zero,zero_add,div_one]
  have hRe:(conj u*(((t/r:ℝ):ℂ)*u)).re=t/r:=by
    rw [←mul_assoc,mul_comm (conj u) ((t/r:ℝ):ℂ),mul_assoc,Complex.conj_mul',hu]
    simp
  rw [hRe]
  unfold hardyCircleCoeff hardyCircleEntropy
  field_simp [hr.ne'] <;> ring
end
end R157
