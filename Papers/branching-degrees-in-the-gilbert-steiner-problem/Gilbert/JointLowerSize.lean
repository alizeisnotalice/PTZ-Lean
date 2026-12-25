import Gilbert.JointLowerThreshold
open Set Filter
open scoped BigOperators Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1800000

lemma ideal_positive {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) : 0 < idealSize q c a :=
  Real.rpow_pos_of_pos (by positivity) _
lemma ideal_upper_log {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (hc':c ≤ 1) (ha:0<a) :
    Real.log (idealSize q c a) ≤ q/2 := by
  have h : 0 ≤ c*a*q := by positivity
  rw [idealSize,Real.log_rpow (show 0<1+c*a*q by positivity)]
  have H := Real.log_le_sub_one_of_pos (show 0<1+c*a*q by positivity)
  have h2 : c*a*q ≤ a*q := by nlinarith [mul_nonneg (sub_nonneg.mpr hc') (mul_nonneg ha.le hq)]
  rw [one_div,inv_mul_eq_div]
  apply (div_le_iff₀ (show 0<2*a by positivity)).mpr
  linarith

lemma ideal_power {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) :
    (idealSize q c a)^(2*a)=1+c*a*q := by
  unfold idealSize
  rw [←Real.rpow_mul (show 0 ≤ 1+c*a*q by positivity),div_mul_cancel₀ _ (by positivity : 2*a≠0),Real.rpow_one]

lemma ideal_fixed_lower {q c a A:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) (hA:a ≤ A) :
    idealSize q c A ≤ idealSize q c a := by
  have hAp : 0<A := ha.trans_le hA
  have hα : 0 ≤ a/A := div_nonneg ha.le hAp.le
  have hα1 : 0 ≤ 1-a/A := sub_nonneg.mpr ((div_le_one hAp).mpr hA)
  have H := strictConcaveOn_log_Ioi.concaveOn.2 (show 1+c*A*q∈Ioi (0:ℝ) from (show 0<1+c*A*q by positivity))
    (show (1:ℝ)∈Ioi 0 by norm_num) hα hα1 (show a/A+(1-a/A)=1 by ring)
  simp only [smul_eq_mul,Real.log_one,mul_zero,add_zero,mul_one] at H
  rw [show a/A*(1+c*A*q)+(1-a/A)=1+c*a*q by field_simp [hAp.ne'];ring] at H
  apply (Real.log_le_log_iff (ideal_positive hq hc hAp) (ideal_positive hq hc ha)).mp
  rw [idealSize,idealSize,Real.log_rpow (by positivity : 0<1+c*A*q),Real.log_rpow (by positivity : 0<1+c*a*q)]
  have h := (mul_le_mul_of_nonneg_right H (inv_nonneg.mpr (show 0 ≤ 2*a by positivity)))
  convert h using 1 <;> field_simp [ha.ne',hAp.ne'] <;> ring

def targetK (q c a:ℝ) : ℕ := ⌊idealSize q c a/2⌋₊
def targetN (q c a:ℝ) : ℕ := 2*targetK q c a

lemma target_bounds {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) :
    (targetN q c a:ℝ) ≤ idealSize q c a ∧ idealSize q c a < (targetN q c a:ℝ)+2 := by
  have h := Nat.floor_le (div_nonneg (ideal_positive hq hc ha).le (by norm_num : (0:ℝ) ≤ 2))
  have h' := Nat.lt_floor_add_one (idealSize q c a/2)
  unfold targetN targetK
  push_cast
  constructor <;> linarith

lemma target_power_bounds {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (ha:0<a) (ha':2*a ≤ 1)
    (hn:1 ≤ targetN q c a) :
    c*a*q-4*a ≤ (targetN q c a:ℝ)^(2*a)-1 ∧
    (targetN q c a:ℝ)^(2*a)-1 ≤ c*a*q := by
  let n := (targetN q c a:ℝ)
  let N := idealSize q c a
  have hn1:1 ≤ n := by dsimp[n];exact_mod_cast hn
  have hn0:0<n := by linarith
  have hN:0<N := ideal_positive hq hc ha
  have hnt : n ≤ N ∧ N<n+2 := target_bounds hq hc ha
  have hNp : N^(2*a)=1+c*a*q := ideal_power hq hc ha
  have H := Real.rpow_le_rpow hn0.le hnt.1 (by positivity : 0 ≤ 2*a)
  rw [hNp] at H
  have hratio := rpow_one_add_le_one_add_mul_self (s:=N/n-1) (by linarith [div_nonneg hN.le hn0.le] : -1 ≤ N/n-1)
    (show 0 ≤ 2*a by positivity) ha'
  rw [show 1+(N/n-1)=N/n by ring,Real.div_rpow hN.le hn0.le,hNp] at hratio
  have H' := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hn0.le (2*a))
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn0 _).ne'] at H'
  have hp : n^(2*a) ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 ha'
  have hd : 0 ≤ N/n-1 := sub_nonneg.mpr ((one_le_div hn0).mpr hnt.1)
  have hD : 2*a*(N/n-1)*n^(2*a) ≤ 4*a := by
    have hh:=mul_le_mul_of_nonneg_left hp (mul_nonneg (by positivity : 0 ≤ 2*a) hd)
    have h' : 2*a*(N/n-1)*n=2*a*(N-n) := by field_simp [hn0.ne'] <;> ring
    rw [h'] at hh
    exact hh.trans (by nlinarith [mul_nonneg ha.le (show 0 ≤ n+2-N by linarith [hnt.2])])
  change c*a*q-4*a ≤ n^(2*a)-1 ∧ n^(2*a)-1 ≤ c*a*q
  constructor <;> nlinarith only [H,H',hD]

lemma target_log_upper {q c a:ℝ} (hq:0 ≤ q) (hc:0<c) (hc':c ≤ 1) (ha:0<a)
    (hn:0<targetN q c a) : Real.log (targetN q c a:ℝ) ≤ q/2 :=
  (Real.log_le_log (Nat.cast_pos.mpr hn) (target_bounds hq hc ha).1).trans (ideal_upper_log hq hc hc' ha)

/-- Eventual superpolynomial size for every joint sequence q→∞, a→0+.
For any power R a sufficiently small fixed A gives a lower ideal size
comparable to q^(2R), so this needs no relative rate assumption. -/
theorem target_superpoly (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c)
    (R:ℕ) (C:ℝ) (hC:0<C) :
    ∀ᶠ j in atTop,C*(q j:ℝ)^R ≤ (targetN (q j) c (a j):ℝ) := by
  let A : ℝ := 1/(2*((R+1:ℕ):ℝ))
  have hAp:0<A := by dsimp[A];positivity
  have haA:∀ᶠ j in atTop,a j<A := ha0.eventually_lt_const hAp
  have hqr:Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  let K := (c*A)^(R+1)
  have Kp:0<K := by dsimp[K];positivity
  have hlarge:∀ᶠ j in atTop, max 1 ((C+2)/K) ≤ (q j:ℝ) := hqr.eventually (eventually_ge_atTop _)
  filter_upwards [haA,hlarge] with j haj hj
  have hq1 : (1:ℝ) ≤ q j := (le_max_left _ _).trans hj
  have hq0 : (0:ℝ) ≤ q j := Nat.cast_nonneg _
  have hqL : (C+2)/K ≤ (q j:ℝ) := (le_max_right _ _).trans hj
  have hmul := (div_le_iff₀ Kp).mp hqL
  have hI := ideal_fixed_lower hq0 hc (ha j) haj.le
  have he : idealSize (q j) c A=(1+c*A*(q j:ℝ))^(R+1) := by
    rw [idealSize,show 1/(2*A)=((R+1:ℕ):ℝ) by dsimp[A];field_simp,Real.rpow_natCast]
  rw [he] at hI
  have hpow := pow_le_pow_left₀ (show 0≤c*A*(q j:ℝ) by positivity) (show c*A*(q j:ℝ)≤1+c*A*(q j:ℝ) by linarith) (R+1)
  rw [mul_pow] at hpow
  change K*(q j:ℝ)^(R+1) ≤ _ at hpow
  have hB := (target_bounds hq0 hc (ha j)).2
  have hqpow : 1≤(q j:ℝ)^R := one_le_pow₀ hq1
  have H := mul_le_mul_of_nonneg_right hmul (pow_nonneg hq0 R)
  rw [pow_succ] at hpow
  have h := hpow.trans hI
  nlinarith only [H,h,hB,hqpow,hC]

end GS.JointLower
