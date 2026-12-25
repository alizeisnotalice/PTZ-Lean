import Gilbert.JointLowerReceiver
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Set Filter
open scoped BigOperators Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1800000

lemma lambda_log_lower {n p s q c:ℝ} (hn:1<n) (hp:p<1) (hs:0<s) (hsn:s ≤ n)
    (hq:0<q) (hc:0<c) (hU:n^(2*(1-p))-1 ≤ c*(1-p)*q) :
    2*s*Real.log (n/s)/(c*q) ≤ lambda n p s := by
  let a := 1-p
  have ha:0<a := sub_pos.mpr hp
  have hn0 : 0<n := by linarith
  have hU0 : 0<n^(2*a)-1 := sub_pos.mpr (Real.one_lt_rpow hn (by linarith))
  have hL : 0 ≤ Real.log (n/s) := Real.log_nonneg ((one_le_div hs).mpr hsn)
  have he := Real.add_one_le_exp (2*a*Real.log (n/s))
  rw [←show (n/s)^(2*a)=Real.exp (2*a*Real.log (n/s)) by rw [Real.rpow_def_of_pos (div_pos hn0 hs)]; congr 1;ring] at he
  change 2*s*Real.log (n/s)/(c*q) ≤ s*((n/s)^(2*a)-1)/(n^(2*a)-1)
  apply (div_le_div_iff₀ (mul_pos hc hq) hU0).mpr
  have H := mul_le_mul_of_nonneg_left hU (mul_nonneg (by positivity : 0 ≤ 2*s) hL)
  have H' := mul_le_mul_of_nonneg_left (show 2*a*Real.log (n/s) ≤ (n/s)^(2*a)-1 by linarith) (by positivity : 0 ≤ s*(c*q))
  dsimp[a] at *
  nlinarith only [H,H']

lemma lambda_power_lower {n p s:ℝ} (hn:1<n) (hp:p<1) (hs:1 ≤ s) (hsn:s ≤ n) :
    s^(2*p-1)*(Real.log (n/s)/Real.log n) ≤ lambda n p s := by
  let a := 2*(1-p)
  let L := Real.log (n/s)
  let T := Real.log n
  have ha:0<a := by dsimp[a];linarith
  have hn0:0<n := by linarith
  have hs0:0<s := by linarith
  have hT:0<T := Real.log_pos hn
  have hL:0 ≤ L := Real.log_nonneg ((one_le_div hs0).mpr hsn)
  have hLT:L ≤ T := by
    dsimp[L,T]; rw [Real.log_div hn0.ne' hs0.ne'];linarith [Real.log_nonneg hs]
  have H := convexOn_exp.2 (Set.mem_univ (-a*T)) (Set.mem_univ (0:ℝ))
    (div_nonneg hL hT.le) (sub_nonneg.mpr ((div_le_one hT).mpr hLT))
    (show L/T+(1-L/T)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at H
  rw [show L/T*(-a*T)= -a*L by field_simp [hT.ne'];ring] at H
  have he : L/T*(1-Real.exp (-a*T)) ≤ 1-Real.exp (-a*L) := by linarith
  have hTexp : Real.exp (-a*T)=(n^a)⁻¹ := by
    rw [←Real.rpow_neg hn0.le,Real.rpow_def_of_pos hn0];dsimp[T]; congr 1;ring
  have hLexp : Real.exp (-a*L)=((n/s)^a)⁻¹ := by
    rw [←Real.rpow_neg (div_nonneg hn0.le hs0.le),Real.rpow_def_of_pos (div_pos hn0 hs0)];dsimp[L];congr 1;ring
  rw [hTexp,hLexp,Real.div_rpow hn0.le hs0.le,inv_div] at he
  have hnA : 1<n^a := Real.one_lt_rpow hn ha
  have hS : 0<s^a := Real.rpow_pos_of_pos hs0 _
  have hN : 0<n^a := Real.rpow_pos_of_pos hn0 _
  have hsEq : s^(2*p-1)=s/s^a := by
    rw [show 2*p-1=1-a by dsimp[a];ring,Real.rpow_sub hs0,Real.rpow_one]
  change s^(2*p-1)*(L/T) ≤ s*((n/s)^a-1)/(n^a-1)
  rw [hsEq,Real.div_rpow hn0.le hs0.le]
  apply (le_div_iff₀ (sub_pos.mpr hnA)).mpr
  have H' := mul_le_mul_of_nonneg_right he (mul_nonneg (div_nonneg hs0.le hS.le) hN.le)
  convert H' using 1 <;> field_simp [hT.ne',hS.ne',hN.ne'] <;> ring

lemma lambda_one {n p:ℝ} (hn:1<n) (hp:p<1) : lambda n p 1=1 := by
  unfold lambda
  rw [div_one,one_mul,div_self (sub_ne_zero.mpr (Real.one_lt_rpow hn (by linarith : 0<2*(1-p))).ne')]

/-- The target even sample count is large faster than every fixed polynomial
in q. This lower bound follows immediately by concavity of log in a, rather
than requiring a particular relative speed of a→0 and q→∞. -/
def idealSize (q c a:ℝ) := (1+c*a*q)^(1/(2*a))

end GS.JointLower
