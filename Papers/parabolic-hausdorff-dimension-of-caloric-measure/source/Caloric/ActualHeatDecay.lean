import Caloric.ActualHeatKernel
import Mathlib.Analysis.Complex.Exponential

/-! Actual pointwise parabolic Gaussian kernel decay with polynomial
multipliers. This supplies the kernel estimate in Lemma 1 and the
packing potential; constants depend only on the dimension/orders.
Draft, not a verified proof yet. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Real

def heatConstant (n : ℕ) : ℝ := ((√(4*π))^n)⁻¹

theorem heatConstant_pos (n : ℕ) : 0<heatConstant n := by
  unfold heatConstant
  positivity

def gaussianPolynomialConstant (k : ℕ) : ℝ := (4:ℝ)^k*k.factorial

theorem gaussianPolynomialConstant_ge_one (k : ℕ) : 1≤gaussianPolynomialConstant k := by
  have h₁ : (1:ℝ)≤4^k := one_le_pow₀ (by norm_num)
  have h₂ : (1:ℝ)≤k.factorial := by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos k))
  unfold gaussianPolynomialConstant
  simpa only [one_mul] using mul_le_mul h₁ h₂ (by norm_num : (0:ℝ)≤1) (by positivity)

theorem gaussianPolynomial_bound (k l : ℕ) {q : ℝ} (hq : 0≤q) :
    (max q 1)^k*q^l*exp (-q^2/4)≤gaussianPolynomialConstant (k+l) := by
  have he : exp (-q^2/4)≤1 := by
    rw [←Real.exp_zero,Real.exp_le_exp]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  by_cases h : q≤1
  · rw [max_eq_right h]
    simp only [one_pow,one_mul]
    have hq' : q^l≤1 := pow_le_one₀ hq h
    exact (mul_le_one₀ hq' (by positivity) he).trans
      (gaussianPolynomialConstant_ge_one _)
  · have h' : 1≤q := (lt_of_not_ge h).le
    rw [max_eq_left h',←pow_add]
    let m := k+l
    change q^m*exp (-q^2/4)≤gaussianPolynomialConstant m
    have hpoly : q^m≤(q^2)^m := by
      exact pow_le_pow_left₀ hq (by nlinarith [mul_nonneg hq (sub_nonneg.mpr h')]) _
    have hExp := Real.pow_div_factorial_le_exp (q^2/4) (show 0≤q^2/4 by positivity) m
    have hfac : 0<(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hcalc : (q^2)^m*exp (-q^2/4)≤(4:ℝ)^m*m.factorial := by
      have hT := (div_le_iff₀ hfac).mp hExp
      have hT' := mul_le_mul_of_nonneg_right hT (exp_pos (-q^2/4)).le
      have hcancel : (exp (q^2/4)*(m.factorial:ℝ))*exp (-q^2/4)=m.factorial := by
        rw [mul_right_comm,←Real.exp_add,show q^2/4+ -q^2/4=0 by ring,Real.exp_zero,one_mul]
      rw [hcancel,div_pow] at hT'
      have h4 : 0<(4:ℝ)^m := by positivity
      rw [mul_comm ((4:ℝ)^m)]
      apply (div_le_iff₀ h4).mp
      rw [show ((q^2)^m*exp (-q^2/4))/(4:ℝ)^m=
        (q^2)^m/(4:ℝ)^m*exp (-q^2/4) by ring]
      simpa [mul_comm] using hT'
    exact (mul_le_mul_of_nonneg_right hpoly (exp_pos _).le).trans hcalc

theorem heatKernel_scaled {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    heatKernel x t=heatConstant n/(√t)^n * exp (-((‖x‖/√t)^2)/4) := by
  have h0 : 0<4*π*t := by positivity
  have hs : 0<√t := sqrt_pos.mpr ht
  have hp : 0<√(4*π) := by positivity
  have hpref : (4*π*t)^(-(n:ℝ)/2)=heatConstant n/(√t)^n := by
    rw [show -(n:ℝ)/2=(1/2:ℝ)*(-(n:ℝ)) by ring,
      Real.rpow_mul h0.le,←sqrt_eq_rpow,Real.rpow_neg (sqrt_nonneg _),
      Real.rpow_natCast,Real.sqrt_mul (show 0≤4*π by positivity),mul_pow]
    unfold heatConstant
    field_simp [hp.ne',hs.ne'] <;> ring
  rw [heatKernel,if_pos ht,hpref]
  congr 1
  rw [div_pow,sq_sqrt ht.le] <;> ring

/-- Uniform bound on every normalized polynomial multiple of the
actual heat kernel. Includes the physical derivative factors of
orders 0,1,2 used in the parabolic potential expansion. -/
theorem heatKernel_polynomial_decay {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t)
    (j l : ℕ) :
    (max ‖x‖ (√t))^(n+j) * (heatKernel x t * (‖x‖/√t)^l / (√t)^j)
      ≤heatConstant n*gaussianPolynomialConstant (n+j+l) := by
  let s := √t
  have hs : 0<s := sqrt_pos.mpr ht
  let q := ‖x‖/s
  have hq : 0≤q := div_nonneg (norm_nonneg _) hs.le
  have hmx : max ‖x‖ s=s*max q 1 := by
    have h : max q 1=(max ‖x‖ s)/s := by
      unfold q
      rw [←max_div_div_right hs.le,div_self hs.ne']
    rw [h]
    field_simp [hs.ne'] <;> ring
  have hK := heatKernel_scaled x ht
  change heatKernel x t=heatConstant n/s^n*exp (-q^2/4) at hK
  have h := gaussianPolynomial_bound (n+j) l hq
  change (max ‖x‖ s)^(n+j)*(heatKernel x t*q^l/s^j)≤_
  rw [hmx,hK,mul_pow,pow_add]
  calc
    _=heatConstant n*((max q 1)^(n+j)*q^l*exp (-q^2/4)) := by
      field_simp [hs.ne'] <;> ring
    _≤_ := mul_le_mul_of_nonneg_left h (heatConstant_pos n).le

/-- Literal uniform W(z) ≤ C d_p(z,0)^(-n) away from the pole,
for both signs of time, with kernel exactly zero at nonpositive lag. -/
theorem heatKernel_decay {n : ℕ} (z : SpaceTime n) (hz : z≠(paraMake (0,0))) :
    heatKernel z.1 (timeValue z.2) ≤
      heatConstant n*gaussianPolynomialConstant n /
        (dist z (paraMake (0,0)))^n := by
  by_cases ht : 0<timeValue z.2
  · have h := heatKernel_polynomial_decay z.1 ht 0 0
    simp only [Nat.add_zero,pow_zero,mul_one,div_one] at h
    have hd : 0<dist z (paraMake (0,0)) := dist_pos.mpr hz
    have hdist : dist z (paraMake (0,0))=max ‖z.1‖ (√(timeValue z.2)) := by
      rw [parabolic_dist]
      simp [paraMake,abs_of_pos ht]
    rw [←hdist] at h
    apply (le_div_iff₀ (pow_pos hd n)).mpr
    simpa [mul_comm] using h
  · unfold heatKernel
    rw [if_neg ht]
    exact div_nonneg (mul_nonneg (heatConstant_pos n).le
      (zero_le_one.trans (gaussianPolynomialConstant_ge_one n))) (by positivity)

end Caloric.Actual
