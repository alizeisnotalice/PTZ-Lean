import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def bk:ℝ:=2*Real.pi
lemma bk_pos:0<bk:=by unfold bk;positivity
lemma bk_one:1≤bk:=by unfold bk;linarith [Real.pi_gt_three]

def bessel0 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,Real.cos (bk*s*Real.cos θ))/bk
def bessel1 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,Real.cos θ*Real.sin (bk*s*Real.cos θ))/bk
def besselCos2 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,(Real.cos θ)^2*Real.cos (bk*s*Real.cos θ))/bk
def besselSin2 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,(Real.sin θ)^2*Real.cos (bk*s*Real.cos θ))/bk

lemma bessel0_deriv (s:ℝ):HasDerivAt bessel0 (-bk*bessel1 s) s:=by
  have H:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=-Real.pi) (b:=Real.pi) (μ:=volume) (x₀:=s)
    (F:=fun u θ=>Real.cos (bk*u*Real.cos θ))
    (F':=fun u θ=> -bk*(Real.cos θ*Real.sin (bk*u*Real.cos θ)))
    (bound:=fun _=>bk) (ε:=1) (by norm_num)
    (Eventually.of_forall fun _=>(by fun_prop))
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by fun_prop)
    (Eventually.of_forall fun θ _ u _=>by
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos bk_pos,abs_mul]
      have h1:=Real.abs_cos_le_one θ
      have h2:=Real.abs_sin_le_one (bk*u*Real.cos θ)
      calc
        _≤bk*(1*1):=mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) bk_pos.le
        _=_:=by ring)
    (by exact continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ u _=>by
      have H:HasDerivAt (fun u:ℝ=>bk*u*Real.cos θ) (bk*Real.cos θ) u:=by
        convert ((hasDerivAt_id u).const_mul bk).mul_const (Real.cos θ) using 1 <;> ring
      convert H.cos using 1 <;> ring)
  have hD:=H.2.div_const bk
  change HasDerivAt bessel0 ((∫θ in -Real.pi..Real.pi,-bk*(Real.cos θ*Real.sin (bk*s*Real.cos θ)))/bk) s at hD
  rw [intervalIntegral.integral_const_mul] at hD
  convert hD using 1
  unfold bessel1
  ring

lemma bessel1_deriv (s:ℝ):HasDerivAt bessel1 (bk*besselCos2 s) s:=by
  have H:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=-Real.pi) (b:=Real.pi) (μ:=volume) (x₀:=s)
    (F:=fun u θ=>Real.cos θ*Real.sin (bk*u*Real.cos θ))
    (F':=fun u θ=>bk*((Real.cos θ)^2*Real.cos (bk*u*Real.cos θ)))
    (bound:=fun _=>bk) (ε:=1) (by norm_num)
    (Eventually.of_forall fun _=>(by fun_prop))
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by fun_prop)
    (Eventually.of_forall fun θ _ u _=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos bk_pos,abs_mul,abs_pow]
      have h1:=pow_le_pow_left₀ (abs_nonneg (Real.cos θ)) (Real.abs_cos_le_one θ) 2
      have h2:=Real.abs_cos_le_one (bk*u*Real.cos θ)
      calc
        _≤bk*(1^2*1):=mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) bk_pos.le
        _=_:=by ring)
    (by exact continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ u _=>by
      have H:HasDerivAt (fun u:ℝ=>bk*u*Real.cos θ) (bk*Real.cos θ) u:=by
        convert ((hasDerivAt_id u).const_mul bk).mul_const (Real.cos θ) using 1 <;> ring
      convert H.sin.const_mul (Real.cos θ) using 1 <;> ring)
  have hD:=H.2.div_const bk
  change HasDerivAt bessel1 ((∫θ in -Real.pi..Real.pi,bk*((Real.cos θ)^2*Real.cos (bk*s*Real.cos θ)))/bk) s at hD
  rw [intervalIntegral.integral_const_mul] at hD
  convert hD using 1
  unfold besselCos2
  ring

lemma bessel0_continuous:Continuous bessel0:=continuous_iff_continuousAt.mpr fun s=>(bessel0_deriv s).continuousAt
lemma bessel1_continuous:Continuous bessel1:=continuous_iff_continuousAt.mpr fun s=>(bessel1_deriv s).continuousAt
lemma bessel0_zero:bessel0 0=1:=by
  unfold bessel0 bk
  simp only [mul_zero,zero_mul,Real.cos_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  field_simp [Real.pi_ne_zero]
  ring

lemma besselCos2_add_sin2 (s:ℝ):besselCos2 s+besselSin2 s=bessel0 s:=by
  unfold besselCos2 besselSin2 bessel0
  rw [←add_div,←intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change Real.cos θ ^ 2*Real.cos (bk*s*Real.cos θ)+Real.sin θ ^ 2*Real.cos (bk*s*Real.cos θ)=Real.cos (bk*s*Real.cos θ)
  rw [←add_mul,Real.cos_sq_add_sin_sq,one_mul]

lemma bessel1_sin2 (s:ℝ):bessel1 s=bk*s*besselSin2 s:=by
  let F:=fun θ:ℝ=>Real.sin θ*Real.sin (bk*s*Real.cos θ)
  let D:=fun θ:ℝ=>Real.cos θ*Real.sin (bk*s*Real.cos θ)-bk*s*((Real.sin θ)^2*Real.cos (bk*s*Real.cos θ))
  have hD:∀θ:ℝ,HasDerivAt F (D θ) θ:=by
    intro θ
    have H:HasDerivAt (fun θ:ℝ=>bk*s*Real.cos θ) (bk*s*(-Real.sin θ)) θ:=(Real.hasDerivAt_cos θ).const_mul (bk*s)
    convert (Real.hasDerivAt_sin θ).mul H.sin using 1 <;> simp only [D,F] <;> ring
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= -Real.pi) (b:=Real.pi)
    (fun θ _=>hD θ) (by apply Continuous.intervalIntegrable;unfold D;fun_prop)
  have hZ:F Real.pi-F (-Real.pi)=0:=by simp [F,Real.sin_pi]
  rw [hZ] at H
  unfold D at H
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at H
  unfold bessel1 besselSin2
  rw [mul_div]
  congr 1
  linarith

lemma bessel1_deriv_ode {s:ℝ}(hs:0<s):HasDerivAt bessel1 (bk*bessel0 s-bessel1 s/s) s:=by
  have h:=bessel1_deriv s
  convert h using 1
  have H:=besselCos2_add_sin2 s
  have H1:=bessel1_sin2 s
  rw [H1,show bk*s*besselSin2 s/s=bk*besselSin2 s by field_simp <;> ring]
  rw [←H]
  ring

end
end R210.Actual
