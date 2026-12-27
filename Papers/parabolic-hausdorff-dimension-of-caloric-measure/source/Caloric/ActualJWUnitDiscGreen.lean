import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The exact unit-disc Green kernel in Jones–Wolff Lemma 1.2
(pp.135–137). The logarithmic pole is excluded in the real formulas;
the diagonal is infinite in the extended positive Green kernel.
We verify positivity, boundary zero, actual analytic harmonicity,
and a quantitative small-pole approximation independently of the
general punctured-domain Green/Dirichlet construction. -/
noncomputable section
open scoped ENNReal ComplexConjugate
namespace Caloric.Actual
open Set Metric Complex Real InnerProductSpace

def jwUnitDiscGreen (z a:ℂ):ℝ :=
  Real.log ‖1-conj a*z‖-Real.log ‖z-a‖

def jwUnitDiscGreenExtended (z a:ℂ):ℝ≥0∞ :=
  if z=a then ⊤ else ENNReal.ofReal (jwUnitDiscGreen z a)

theorem jwUnitDiscGreen_sq_difference (z a:ℂ):
    ‖1-conj a*z‖^2-‖z-a‖^2=(1-‖z‖^2)*(1-‖a‖^2):=by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im]
  ring

theorem jwUnitDiscGreen_numerator_ne_zero {z a:ℂ}
    (hz:‖z‖≤1)(ha:‖a‖<1):1-conj a*z≠0:=by
  have hB:‖conj a*z‖<1:=by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt (by simpa using ha)
  intro he
  have hEq:conj a*z=1:=(sub_eq_zero.mp he).symm
  rw [hEq,norm_one] at hB
  exact (lt_irrefl _) hB

theorem jwUnitDiscGreen_positive {z a:ℂ}
    (hz:‖z‖<1)(ha:‖a‖<1)(hne:z≠a):
    0<jwUnitDiscGreen z a:=by
  have hSqZ:0<1-‖z‖^2:=by nlinarith [norm_nonneg z]
  have hSqA:0<1-‖a‖^2:=by nlinarith [norm_nonneg a]
  have hD:=jwUnitDiscGreen_sq_difference z a
  have hd:‖z-a‖<‖1-conj a*z‖:=by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [mul_pos hSqZ hSqA]
  unfold jwUnitDiscGreen
  exact sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hd)

theorem jwUnitDiscGreen_boundary {z a:ℂ}(hz:‖z‖=1)(ha:‖a‖<1):
    jwUnitDiscGreen z a=0:=by
  have h:=jwUnitDiscGreen_sq_difference z a
  rw [hz] at h
  have he:‖1-conj a*z‖=‖z-a‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith
  simp [jwUnitDiscGreen,he]

theorem jwUnitDiscGreen_harmonicAt {z a:ℂ}(hz:‖z‖<1)(ha:‖a‖<1)(hne:z≠a):
    HarmonicAt (fun w=>jwUnitDiscGreen w a) z:=by
  have hF:AnalyticAt ℂ (fun w:ℂ=>1-conj a*w) z:=by fun_prop
  have hG:AnalyticAt ℂ (fun w:ℂ=>w-a) z:=by fun_prop
  exact (hF.harmonicAt_log_norm (jwUnitDiscGreen_numerator_ne_zero hz.le ha)).sub
    (hG.harmonicAt_log_norm (sub_ne_zero.mpr hne))

/-- Explicit non-singular logarithmic correction, valid for every
w in the closed half-disc.  The real logarithm is applied only to a
strictly positive norm. -/
theorem jw_log_one_sub_small (w:ℂ)(hw:‖w‖≤1/2):
    |Real.log ‖1-w‖|≤2*‖w‖:=by
  let t:=‖w‖
  let x:=‖1-w‖
  have ht:0≤t:=norm_nonneg _
  have hxL:1-t≤x:=by
    have hh:‖(1-w)+w‖≤‖1-w‖+‖w‖:=norm_add_le _ _
    rw [sub_add_cancel,norm_one] at hh
    linarith
  have hxU:x≤1+t:=by
    calc
      _≤‖(1:ℂ)‖+‖w‖:=norm_sub_le _ _
      _=_:=by rw [norm_one]
  have hx0:0<x:=by change t≤1/2 at hw;linarith
  have hUp:Real.log x≤2*t:=(Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hInv:=Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv] at hInv
  have hLo: -2*t≤Real.log x:=by
    have hAux:1/x-1≤2*t:=by
      apply (sub_le_iff_le_add).2
      apply (div_le_iff₀ hx0).2
      have hp:0≤(1+2*t)*(x-(1-t)):=mul_nonneg (by positivity) (sub_nonneg.mpr hxL)
      have hpt:0≤t*(1-2*t):=mul_nonneg ht (by change t≤1/2 at hw;linarith)
      nlinarith
    rw [←one_div] at hInv
    linarith
  change |Real.log x|≤2*t
  exact abs_le.mpr ⟨by linarith,hUp⟩

/-- Uniform true Green kernel approximation for a small pole a.
For the outer comparison |z|=3/4 of Lemma 1.2 this gives error
≤ (2+8/3)‖a‖, and for |z|=1/2 ≤ 6‖a‖. -/
theorem jwUnitDiscGreen_smallPole_error {z a:ℂ}{r:ℝ}
    (hr:0<r)(hzL:r≤‖z‖)(hzU:‖z‖≤1)(ha:‖a‖≤r/2):
    |jwUnitDiscGreen z a+Real.log ‖z‖|≤(2+2/r)*‖a‖:=by
  have hz0:0<‖z‖:=hr.trans_le hzL
  have hzNe:z≠0:=norm_pos_iff.mp hz0
  have hrU:r≤1:=hzL.trans hzU
  have hA:‖conj a*z‖≤1/2:=by
    rw [norm_mul,Complex.norm_conj]
    calc
      _≤‖a‖*1:=mul_le_mul_of_nonneg_left hzU (norm_nonneg _)
      _≤1/2:=by linarith
  have hB:‖a/z‖≤1/2:=by
    rw [norm_div]
    apply (div_le_iff₀ hz0).2
    linarith
  have hNe:1-a/z≠0:=by
    intro h
    have hh:=sub_eq_zero.mp h
    rw [←hh,norm_one] at hB
    norm_num at hB
  have hFact:z-a=z*(1-a/z):=by field_simp [hzNe] <;> ring
  have hLog:Real.log ‖z-a‖=Real.log ‖z‖+Real.log ‖1-a/z‖:=by
    rw [hFact,norm_mul,Real.log_mul hz0.ne' (norm_ne_zero_iff.mpr hNe)]
  rw [jwUnitDiscGreen,hLog,show Real.log ‖1-conj a*z‖-(Real.log ‖z‖+Real.log ‖1-a/z‖)+Real.log ‖z‖=
    Real.log ‖1-conj a*z‖-Real.log ‖1-a/z‖ by ring]
  have hTriangle:|Real.log ‖1-conj a*z‖-Real.log ‖1-a/z‖|≤
      |Real.log ‖1-conj a*z‖|+|Real.log ‖1-a/z‖|:=by
    simpa only [Real.norm_eq_abs] using norm_sub_le (Real.log ‖1-conj a*z‖) (Real.log ‖1-a/z‖)
  refine hTriangle.trans ?_
  refine (add_le_add (jw_log_one_sub_small _ hA) (jw_log_one_sub_small _ hB)).trans ?_
  rw [norm_mul,Complex.norm_conj,norm_div]
  have h1:=mul_le_mul_of_nonneg_left hzU (norm_nonneg a)
  have h2:‖a‖/‖z‖≤‖a‖/r:=div_le_div_of_nonneg_left (norm_nonneg a) hr hzL
  have h3:(2+2/r)*‖a‖=2*‖a‖+2*(‖a‖/r):=by ring
  rw [h3]
  nlinarith

end Caloric.Actual
