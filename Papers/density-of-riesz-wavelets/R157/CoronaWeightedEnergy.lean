import R157.HardyRadialParseval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R157
open Real
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1300000

/-- Smooth weighted polar disk energy. The normalized angular circle
measure and normalized radial area factor 2r are explicit. -/
def coronaDiskWeight (r:ℝ):ℝ:=2*r*(1-r^2)
def coronaWeightedEnergy (F:ℂ→ℂ):ℝ:=
  ∫r in (0:ℝ)..1,coronaDiskWeight r*circleAverage (fun z=>‖F z‖^2) 0 r
def coronaRadialMoment (n:ℕ):ℝ:=1/((n+1:ℕ)*(n+2:ℕ):ℝ)

lemma coronaDiskWeight_range {r:ℝ}(hr:r∈Icc (0:ℝ) 1):
    0≤coronaDiskWeight r∧coronaDiskWeight r≤2:=by
  have hR:0≤r:=hr.1
  have hR':r≤1:=hr.2
  have hB:r^2≤1:=by nlinarith
  unfold coronaDiskWeight
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hR) (sub_nonneg.mpr hB)
  · calc
      2*r*(1-r^2)≤2*r*1:=mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg r)) (by positivity)
      _≤2:=by linarith

/-- Exact radial normalization for the smooth weight, with no
improper logarithmic integral. -/
theorem corona_radial_monomial_moment (n:ℕ):
    (∫r in (0:ℝ)..1,coronaDiskWeight r*r^(2*n))=coronaRadialMoment n:=by
  have heq:(fun r:ℝ=>coronaDiskWeight r*r^(2*n))=
      (fun r=>2*r^(2*n+1)-2*r^(2*n+3)):=by
    funext r
    unfold coronaDiskWeight
    rw [pow_add,pow_add]
    ring
  rw [heq,intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow]
  simp only [one_pow,zero_pow (by omega:2*n+1+1≠0),zero_pow (by omega:2*n+3+1≠0),sub_zero]
  unfold coronaRadialMoment
  push_cast
  have h1:((n:ℝ)+1)≠0:=by positivity
  have h2:((n:ℝ)+2)≠0:=by positivity
  field_simp <;> ring

lemma coronaRadialMoment_nonneg (n:ℕ):0≤coronaRadialMoment n:=by unfold coronaRadialMoment;positivity
lemma coronaRadialMoment_le_one (n:ℕ):coronaRadialMoment n≤1:=by
  unfold coronaRadialMoment
  apply div_le_one_of_le₀
  · push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  · positivity
lemma coronaRadialMoment_deriv (n:ℕ):
    ((n+1:ℕ):ℝ)^2*coronaRadialMoment n=((n+1:ℕ):ℝ)/(n+2:ℕ):=by
  unfold coronaRadialMoment
  push_cast
  have h1:((n:ℝ)+1)≠0:=by positivity
  have h2:((n:ℝ)+2)≠0:=by positivity
  field_simp <;> ring

/-- The smooth weighted disk energy of an absolutely convergent
analytic coefficient function, computed by genuine radial Parseval
and dominated integration. -/
theorem corona_weighted_energy_coeff (a:ℕ→ℂ)
    (hS:Summable (fun n=>‖a n‖))(hSq:Summable (fun n=>‖a n‖^2)):
    coronaWeightedEnergy (fun z=>∑'n:ℕ,a n*z^n)=
      ∑'n:ℕ,‖a n‖^2*coronaRadialMoment n:=by
  let G:ℕ→ℝ→ℝ:=fun n r=>‖a n‖^2*(coronaDiskWeight r*r^(2*n))
  have hG:∀n,Continuous (G n):=by intro n;unfold G coronaDiskWeight;fun_prop
  have hBound:∀n,∀r∈Ioc (0:ℝ) 1,‖G n r‖≤2*‖a n‖^2:=by
    intro n r hr
    have hW:=coronaDiskWeight_range ⟨hr.1.le,hr.2⟩
    have hp:r^(2*n)≤1:=pow_le_one₀ hr.1.le hr.2
    unfold G
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hW.1 (pow_nonneg hr.1.le _)))]
    calc
      ‖a n‖^2*(coronaDiskWeight r*r^(2*n))≤‖a n‖^2*(coronaDiskWeight r*1):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hW.1) (sq_nonneg _)
      _≤2*‖a n‖^2:=by rw [mul_one,mul_comm 2];gcongr;exact hW.2
  have hLim:∀r∈Ioc (0:ℝ) 1,HasSum (fun n=>G n r)
      (coronaDiskWeight r*circleAverage (fun z=>‖∑'n:ℕ,a n*z^n‖^2) 0 r):=by
    intro r hr
    have hTerm:∀n,‖a n‖*r^n≤‖a n‖*1:=
      fun n=>mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1.le hr.2) (norm_nonneg _)
    have hR:Summable (fun n=>‖a n‖*r^n):=
      Summable.of_nonneg_of_le (fun n=>mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _)) (fun n=>by simpa using hTerm n) hS
    rw [hardy_radial_parseval_of_summable a hr.1 hR]
    have hRad:Summable (fun n=>‖a n‖^2*r^(2*n)):=
      Summable.of_nonneg_of_le (fun n=>mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
        (fun n=>mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2)) hSq
    apply (hRad.hasSum.mul_left (coronaDiskWeight r)).congr_fun
    intro n
    unfold G
    ring
  unfold coronaWeightedEnergy
  have H:=intervalIntegral.hasSum_integral_of_dominated_convergence
    (F:=G) (a:=0) (b:=1) (μ:=volume)
    (f:=fun r=>coronaDiskWeight r*circleAverage (fun z=>‖∑'n:ℕ,a n*z^n‖^2) 0 r)
    (fun n (_:ℝ)=>2*‖a n‖^2)
    (fun n=>(hG n).aestronglyMeasurable)
    (fun n=>by filter_upwards with r hr;simpa [uIoc_of_le (show (0:ℝ)≤1 by norm_num)] using hBound n r hr)
    (by filter_upwards with r hr;exact hSq.mul_left _)
    (intervalIntegrable_const)
    (by filter_upwards with r hr;simpa [uIoc_of_le (show (0:ℝ)≤1 by norm_num)] using hLim r hr)
  rw [←H.tsum_eq]
  congr 1
  funext n
  unfold G
  rw [intervalIntegral.integral_const_mul,corona_radial_monomial_moment]

/-- Actual derivative-energy coefficient gate (the caller supplies the
Taylor series of the literal derivative, not a norm identity). -/
theorem corona_weighted_derivative_energy_bound (a:ℕ→ℂ)(hSq:Summable (fun n=>‖a n‖^2))
    (hb:Summable (fun n=>‖((n+1:ℕ):ℂ)*a (n+1)‖))
    (hbSq:Summable (fun n=>‖((n+1:ℕ):ℂ)*a (n+1)‖^2)):
    coronaWeightedEnergy (fun z=>∑'n:ℕ,((n+1:ℕ):ℂ)*a (n+1)*z^n)≤
      ∑'n:ℕ,‖a n‖^2:=by
  let b:ℕ→ℂ:=fun n=>((n+1:ℕ):ℂ)*a (n+1)
  rw [show (fun z:ℂ=>∑'n:ℕ,((n+1:ℕ):ℂ)*a (n+1)*z^n)=(fun z=>∑'n:ℕ,b n*z^n) from rfl,
    corona_weighted_energy_coeff b hb hbSq]
  have hTerm:∀n,‖b n‖^2*coronaRadialMoment n≤‖a (n+1)‖^2:=by
    intro n
    simp only [b,norm_mul,Complex.norm_natCast,mul_pow]
    rw [mul_right_comm,coronaRadialMoment_deriv]
    exact mul_le_of_le_one_left (sq_nonneg _) (div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ (n+1)) (by positivity))
  have hS':Summable (fun n=>‖a (n+1)‖^2):=(summable_nat_add_iff 1).2 hSq
  have hW:Summable (fun n=>‖b n‖^2*coronaRadialMoment n):=
    Summable.of_nonneg_of_le (fun n=>mul_nonneg (sq_nonneg _) (coronaRadialMoment_nonneg _)) hTerm hS'
  refine (hW.tsum_le_tsum hTerm hS').trans ?_
  have heq:=hSq.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at heq
  linarith [sq_nonneg (‖a 0‖)]
end
end R157
