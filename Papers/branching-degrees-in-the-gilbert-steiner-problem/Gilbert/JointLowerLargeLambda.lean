import Gilbert.JointLowerThreshold
import Mathlib.Data.Complex.ExponentialBounds
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1600000

/-- The chi receiver needs lambda_s≥A in the entire intermediate range.
This scalar proof makes the two ranges s²≤n and s²>n explicit; n merely
has to dominate (A q)², so no delicate relative rate is required. -/
lemma large_lambda_of_bounds {n p s q c A:ℝ}
    (hn:1<n) (hp:3/4 ≤ p) (hp':p<1) (hq:0<q) (hc:0<c) (hc':c ≤ 1)
    (hU:n^(2*(1-p))-1 ≤ c*(1-p)*q)
    (hA:1 ≤ A) (hs:4*A^2 ≤ s) (hsn:2*s ≤ n)
    (hnlarge:(A*q)^2 ≤ n) :
    A ≤ lambda n p s := by
  have hA0:0<A := by linarith
  have hs1:1 ≤ s := by nlinarith
  have hs0:0<s := by linarith
  have hn0:0<n := by linarith
  have hst:s ≤ n := by linarith
  have hL0 : (1/2:ℝ) ≤ Real.log (n/s) :=
    (by linarith [Real.log_two_gt_d9] : (1/2:ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hs0).mpr hsn))
  by_cases H:s^2 ≤ n
  · have Hlog := Real.log_le_log (sq_pos_of_pos hs0) H
    rw [Real.log_pow] at Hlog
    norm_num at Hlog
    have hT:0<Real.log n := Real.log_pos hn
    have hratio : (1/2:ℝ) ≤ Real.log (n/s)/Real.log n := by
      apply (le_div_iff₀ hT).mpr
      rw [Real.log_div hn0.ne' hs0.ne']
      linarith
    have hpow : Real.sqrt s ≤ s^(2*p-1) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have hroot : 2*A ≤ Real.sqrt s := (Real.le_sqrt (by positivity) hs0.le).mpr (by nlinarith)
    have h := lambda_power_lower hn hp' hs1 hst
    apply le_trans _ h
    have hm := mul_le_mul (hroot.trans hpow) hratio (by norm_num : (0:ℝ)≤1/2) (Real.rpow_nonneg hs0.le _)
    linarith
  · have hss : A*q ≤ s := (sq_le_sq₀ (mul_nonneg hA0.le hq.le) hs0.le).mp (hnlarge.trans (lt_of_not_ge H).le)
    have h := lambda_log_lower hn hp' hs0 hst hq hc hU
    apply le_trans _ h
    apply (le_div_iff₀ (mul_pos hc hq)).mpr
    have H' := mul_le_mul_of_nonneg_left hc' (mul_nonneg hA0.le hq.le)
    have H'' := mul_le_mul_of_nonneg_left hL0 (show 0 ≤ 2*s by positivity)
    nlinarith only [H',H'',hss]

end GS.JointLower
