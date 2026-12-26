import AcuteSets.GaussianNumbers

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped Topology ENNReal

def millsIntegrand (v : ℝ) (k : ℕ) (x : ℝ) := x^k*Real.exp (-v*x-x^2/2)
def millsMoment (v : ℝ) (k : ℕ) := ∫ x in Ioi (0:ℝ),millsIntegrand v k x

theorem millsIntegrand_integrable {v : ℝ} (hv : 0≤v) (k : ℕ) :
    IntegrableOn (millsIntegrand v k) (Ioi 0) := by
  have hm : Continuous (millsIntegrand v k) := by unfold millsIntegrand;fun_prop
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) (s:=(k:ℝ)) (by have hk : 0≤(k:ℝ) := Nat.cast_nonneg k; linarith)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0≤x := hx.le
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤millsIntegrand v k x from mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le),Real.rpow_natCast]
  unfold millsIntegrand
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg hx0 _)
  nlinarith [mul_nonneg hv hx0]

theorem millsMoment_pos {v : ℝ} (hv : 0≤v) (k : ℕ) : 0<millsMoment v k := by
  unfold millsMoment
  have hnon : 0≤ᵐ[(volume:Measure ℝ).restrict (Ioi 0)] millsIntegrand v k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnon (millsIntegrand_integrable hv k)]
  have he : Function.support (millsIntegrand v k)∩Ioi 0=Ioi 0 := by
    apply subset_antisymm inter_subset_right
    intro x hx
    exact ⟨(mul_pos (pow_pos hx _) (Real.exp_pos _)).ne',hx⟩
  rw [he,Real.volume_Ioi]
  simp

theorem millsIntegrand_zero_deriv (v x : ℝ) :
    HasDerivAt (millsIntegrand v 0) (-v*millsIntegrand v 0 x-millsIntegrand v 1 x) x := by
  have hd := (((hasDerivAt_id x).const_mul (-v)).sub ((hasDerivAt_pow 2 x).div_const 2)).exp
  convert hd using 1 <;> simp [millsIntegrand]
  · funext y;unfold millsIntegrand;norm_num <;> ring
  · ring

theorem millsIntegrand_succ_deriv (v x : ℝ) (k : ℕ) :
    HasDerivAt (millsIntegrand v (k+1)) ((k+1:ℝ)*millsIntegrand v k x-v*millsIntegrand v (k+1) x-millsIntegrand v (k+2) x) x := by
  have hd := (hasDerivAt_pow (k+1) x).mul ((((hasDerivAt_id x).const_mul (-v)).sub ((hasDerivAt_pow 2 x).div_const 2)).exp)
  convert hd using 1 <;> simp [millsIntegrand,Nat.cast_succ,pow_succ] <;> ring

/-- Exact integration by parts, including the genuine boundary at infinity. -/
theorem millsMoment_base {v : ℝ} (hv : 0≤v) : v*millsMoment v 0+millsMoment v 1=1 := by
  have hi0 := millsIntegrand_integrable hv 0
  have hi1 := millsIntegrand_integrable hv 1
  have hdint : IntegrableOn (fun x=>-v*millsIntegrand v 0 x-millsIntegrand v 1 x) (Ioi 0) := (hi0.const_mul (-v)).sub hi1
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _=>millsIntegrand_zero_deriv v x) hdint hi0
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>millsIntegrand_zero_deriv v x) hdint ht
  rw [integral_sub (hi0.const_mul (-v)) hi1,integral_const_mul] at h
  change -v*millsMoment v 0-millsMoment v 1=0-millsIntegrand v 0 0 at h
  simp [millsIntegrand] at h
  linarith

theorem millsMoment_recurrence {v : ℝ} (hv : 0≤v) (k : ℕ) :
    (k+1:ℝ)*millsMoment v k=v*millsMoment v (k+1)+millsMoment v (k+2) := by
  have h0 := millsIntegrand_integrable hv k
  have h1 := millsIntegrand_integrable hv (k+1)
  have h2 := millsIntegrand_integrable hv (k+2)
  have hdint : IntegrableOn (fun x=>(k+1:ℝ)*millsIntegrand v k x-v*millsIntegrand v (k+1) x-millsIntegrand v (k+2) x) (Ioi 0) := ((h0.const_mul _).sub (h1.const_mul _)).sub h2
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _=>millsIntegrand_succ_deriv v x k) hdint h1
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>millsIntegrand_succ_deriv v x k) hdint ht
  have hi : IntegrableOn (fun x=>(k+1:ℝ)*millsIntegrand v k x-v*millsIntegrand v (k+1) x) (Ioi 0) := (h0.const_mul _).sub (h1.const_mul _)
  rw [integral_sub hi h2,integral_sub (h0.const_mul (k+1:ℝ)) (h1.const_mul v),integral_const_mul,integral_const_mul] at h
  change (k+1:ℝ)*millsMoment v k-v*millsMoment v (k+1)-millsMoment v (k+2)=0-millsIntegrand v (k+1) 0 at h
  simp [millsIntegrand,pow_succ] at h
  linarith

/-- The actual ratios of these integrals satisfy the continued fraction
recurrence, no terminal numerical bound other than positivity. -/
def millsRatio (v : ℝ) (k : ℕ) := millsMoment v (k+1)/millsMoment v k

theorem millsRatio_recurrence {v : ℝ} (hv : 0≤v) (k : ℕ) :
    millsRatio v k=(k+1:ℝ)/(v+millsRatio v (k+1)) := by
  have h0 := millsMoment_pos hv k
  have h1 := millsMoment_pos hv (k+1)
  have h2 := millsMoment_pos hv (k+2)
  have hd : 0<v+millsRatio v (k+1) := add_pos_of_nonneg_of_pos hv (div_pos h2 h1)
  unfold millsRatio at hd ⊢
  apply (eq_div_iff hd.ne').mpr
  field_simp [h0.ne',h1.ne']
  nlinarith [millsMoment_recurrence hv k]

theorem millsMoment_ratio_base {v : ℝ} (hv : 0≤v) :
    millsMoment v 0=1/(v+millsRatio v 0) := by
  have h0 := millsMoment_pos hv 0
  have h1 := millsMoment_pos hv 1
  have hd : 0<v+millsRatio v 0 := add_pos_of_nonneg_of_pos hv (div_pos h1 h0)
  apply (eq_div_iff hd.ne').mpr
  unfold millsRatio
  field_simp [h0.ne']
  nlinarith [millsMoment_base hv]

theorem millsRatio_backward {v : ℝ} (hv : 0≤v) (n : ℕ) :
    Certificate.backwardReal v n (millsRatio v n)=millsRatio v 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Certificate.backwardReal,←millsRatio_recurrence hv n,ih]

/-- Original rational 20-level upper Mills bound, from the actual
integrals and the already verified order-reversal argument. -/
theorem millsMoment_twenty_upper {v : ℚ} (hv : 0<v) : millsMoment (v:ℝ) 0≤(Certificate.mills v:ℝ) := by
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  rw [millsMoment_ratio_base hv'.le,←millsRatio_backward hv'.le 20]
  exact Certificate.mills20_upper_terminal hv (div_nonneg (millsMoment_pos hv'.le 21).le (millsMoment_pos hv'.le 20).le)

end AcuteSets
