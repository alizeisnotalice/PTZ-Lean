import AcuteSets.GaussianLayercake

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

def tailCoefficient (k : ℕ) : ℝ := normalPhi 0*millsMoment 0 (k+1)/((k+1).factorial:ℝ)

theorem tailCoefficient_nonneg (k : ℕ) : 0≤tailCoefficient k := by
  unfold tailCoefficient
  exact div_nonneg (mul_nonneg (normalPhi_pos 0).le (millsMoment_pos le_rfl _).le) (by positivity)

theorem normalPhi_mills_zero (x : ℝ) : normalPhi x=normalPhi 0*millsIntegrand 0 0 x := by
  rw [normalPhi_formula,normalPhi_formula]
  simp [millsIntegrand]
  left;ring

/-- Positive Gaussian moments in the scalar standard law, computed
against actual Lebesgue Gaussian density. -/
theorem gaussian_positive_moment_E {t : ℝ} (ht : 0<t) (k : ℕ) :
    (∫⁻ z,ENNReal.ofReal ((max (t*z) 0)^(k+1)/((k+1).factorial:ℝ)) ∂gaussianReal 0 1)=
    ENNReal.ofReal (t^(k+1)*tailCoefficient k) := by
  let F := fun x : ℝ=> (max (t*x) 0)^(k+1)/((k+1).factorial:ℝ)
  let a : ℝ := t^(k+1)*normalPhi 0/((k+1).factorial:ℝ)
  have ha : 0≤a := by dsimp [a];exact div_nonneg (mul_nonneg (pow_nonneg ht.le _) (normalPhi_pos 0).le) (by positivity)
  have hm : Measurable F := by unfold F;fun_prop
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0)≠0),lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm.ennreal_ofReal]
  have he (x : ℝ) : gaussianPDF 0 1 x*ENNReal.ofReal (F x)=(Ioi (0:ℝ)).indicator (fun x=>ENNReal.ofReal (a*millsIntegrand 0 (k+1) x)) x := by
    change ENNReal.ofReal (normalPhi x)*ENNReal.ofReal (F x)=_
    rw [←ENNReal.ofReal_mul (normalPhi_pos _).le]
    by_cases hx : 0<x
    · rw [indicator_of_mem (show x∈Ioi (0:ℝ) from hx),normalPhi_mills_zero]
      dsimp only [F,a,millsIntegrand]
      rw [max_eq_left (mul_nonneg ht.le hx.le),mul_pow]
      simp only [pow_zero,one_mul,neg_zero,zero_mul,zero_sub]
      congr 1
      ring
    · rw [indicator_of_notMem (show x∉Ioi (0:ℝ) from hx)]
      dsimp only [F]
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hx)),zero_pow (by omega : k+1≠0),zero_div,mul_zero,ENNReal.ofReal_zero]
  change (∫⁻ x,gaussianPDF 0 1 x*ENNReal.ofReal (F x))=_
  rw [lintegral_congr he]
  rw [lintegral_indicator measurableSet_Ioi,←ofReal_integral_eq_lintegral_ofReal ((millsIntegrand_integrable le_rfl (k+1)).const_mul a)]
  · rw [integral_const_mul]
    congr 1
    change a*millsMoment 0 (k+1)=_
    unfold a tailCoefficient
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg ha (mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le)

theorem tail_power_E {t : ℝ} (ht : 0<t) (k : ℕ) :
    (∫⁻ s in Ioi (0:ℝ),Qe t s*ENNReal.ofReal (s^k/(k.factorial:ℝ)))=ENNReal.ofReal (t^(k+1)*tailCoefficient k) := by
  rw [standardGaussian_tail_power_E ht,gaussian_positive_moment_E ht]

theorem mills_zero_mass : normalPhi 0*millsMoment 0 0=1/2 := by
  have h := normalQ_zero
  rw [normalQ_integral,←Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ:=(volume:Measure ℝ))),show normalPhi=(fun x=>normalPhi 0*millsIntegrand 0 0 x) by funext x;exact normalPhi_mills_zero x,integral_const_mul] at h
  exact h

theorem mills_zero_one : millsMoment 0 1=1 := by simpa using millsMoment_base (v:=0) le_rfl

theorem mills_zero_recurrence (k : ℕ) : millsMoment 0 (k+2)=(k+1:ℝ)*millsMoment 0 k := by simpa using (millsMoment_recurrence (v:=0) le_rfl k).symm

theorem tailCoefficient_one : tailCoefficient 1=1/4 := by
  unfold tailCoefficient
  rw [show (1+1:ℕ)=0+2 by norm_num,mills_zero_recurrence]
  norm_num
  linarith [mills_zero_mass]

theorem tailCoefficient_two : tailCoefficient 2=normalPhi 0/3 := by
  unfold tailCoefficient
  rw [show (2+1:ℕ)=1+2 by norm_num,mills_zero_recurrence,mills_zero_one]
  norm_num
  ring

theorem tailCoefficient_three : tailCoefficient 3=1/16 := by
  unfold tailCoefficient
  rw [show (3+1:ℕ)=2+2 by norm_num,mills_zero_recurrence,show (2:ℕ)=0+2 by norm_num,mills_zero_recurrence]
  norm_num
  linarith [mills_zero_mass]

theorem tailCoefficient_recurrence (k : ℕ) : tailCoefficient (k+2)=tailCoefficient k/(k+3:ℝ) := by
  unfold tailCoefficient
  rw [show k+2+1=k+1+2 by omega,mills_zero_recurrence (k+1),show k+1+2=k+1+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have hf : ((k+1).factorial:ℝ)≠0 := by positivity
  have hk2 : (k:ℝ)+2≠0 := by positivity
  have hk3 : (k:ℝ)+3≠0 := by positivity
  field_simp [hf,hk2,hk3] <;> ring

theorem tailCoefficient_upper {k : ℕ} (hk : 2≤k) : tailCoefficient k≤134/1000 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _|k
    · omega
    rcases k with _|k
    · omega
    rcases k with _|k
    · rw [tailCoefficient_two];linarith [normalPhi_zero_lt]
    rcases k with _|k
    · rw [tailCoefficient_three];norm_num
    have hh := ih (k+2) (by omega) (by omega)
    rw [show k+1+1+1+1=k+2+2 by omega,tailCoefficient_recurrence]
    apply (div_le_iff₀ (by positivity : 0<(k+2:ℕ)+(3:ℝ))).mpr
    norm_num at *
    linarith [Nat.cast_nonneg (α:=ℝ) k]

end AcuteSets
