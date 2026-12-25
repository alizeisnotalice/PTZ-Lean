import Gilbert.JointLowerSize
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1600000
lemma targetN_tendsto (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c) :
    Tendsto (fun j=>(targetN (q j) c (a j):ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have h := target_superpoly q a hq ha ha0 hc 0 (max 1 B) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  filter_upwards [h] with j hj
  exact (le_max_right (1:ℝ) B).trans (by simpa only [pow_zero,mul_one] using hj)

lemma eventual_target_rate (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c ε:ℝ} (hc:0<c) (hc':1-ε<c) :
    ∀ᶠ j in atTop,1-ε ≤ (((targetN (q j) c (a j):ℕ):ℝ)^(2*a j)-1)/(a j*((q j:ℝ)+1)) := by
  have hqR:Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have ha' : ∀ᶠ j in atTop,a j<1/2 := ha0.eventually_lt_const (by norm_num)
  have hN : ∀ᶠ j in atTop,1 ≤ (targetN (q j) c (a j):ℝ) :=
    (targetN_tendsto q a hq ha ha0 hc).eventually (eventually_ge_atTop 1)
  have hq' : ∀ᶠ j in atTop, (4+|1-ε|)/(c-(1-ε)) ≤ (q j:ℝ) :=
    hqR.eventually (eventually_ge_atTop _)
  filter_upwards [ha',hN,hq'] with j haj hNj hqj
  have hA := ha j
  have hN1 : 1 ≤ targetN (q j) c (a j) := by exact_mod_cast hNj
  have hq0:0 ≤ (q j:ℝ) := Nat.cast_nonneg _
  have hd:0<(q j:ℝ)+1 := by positivity
  have H := (target_power_bounds hq0 hc hA (by linarith) hN1).1
  have G := (div_le_iff₀ (sub_pos.mpr hc')).mp hqj
  have B : (1-ε)*((q j:ℝ)+1) ≤ c*q j-4 := by nlinarith [le_abs_self (1-ε),G]
  have B' := mul_le_mul_of_nonneg_right B hA.le
  apply (le_div_iff₀ (mul_pos hA hd)).mpr
  nlinarith only [B',H]
end GS.JointLower
