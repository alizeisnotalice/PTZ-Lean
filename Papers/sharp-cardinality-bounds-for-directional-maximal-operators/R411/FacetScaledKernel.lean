import R411.FacetAmbientConvolution
import R411.FacetBallMax
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def facetScaledKernel (n : ℕ) (s : ℝ) (x : DVec n) : ℂ :=
  ((s:ℂ)^n)⁻¹ * facetAmbientInverse n (s⁻¹•x)

lemma facetScaledKernel_integrable (n : ℕ) {s : ℝ} (hs : 0<s) : Integrable (facetScaledKernel n s) :=
  ((facetAmbientInverse n).integrable.comp_smul (inv_ne_zero hs.ne')).const_mul _

lemma facetScaledKernel_measurable (n : ℕ) (s : ℝ) : Measurable (facetScaledKernel n s) :=
  measurable_const.mul ((facetAmbientInverse n).continuous.measurable.comp (by fun_prop))

lemma facetScaledKernel_fourier (n : ℕ) {s : ℝ} (hs : 0<s) (ξ : DVec n) :
    𝓕 (facetScaledKernel n s) ξ=facetCutoff (s*‖ξ‖) := by
  rw [Real.fourierIntegral_eq']
  let g : DVec n→ℂ := fun x=>Complex.exp ((-2*Real.pi*inner ℝ x (s•ξ):ℝ)*Complex.I)*facetAmbientInverse n x
  have H : (fun x : DVec n=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I) • facetScaledKernel n s x)=
      fun x=>((s:ℂ)^n)⁻¹*g (s⁻¹•x) := by
    funext x
    unfold facetScaledKernel g
    rw [smul_eq_mul,real_inner_smul_left,real_inner_smul_right,← mul_assoc s⁻¹ s,inv_mul_cancel₀ hs.ne',one_mul]
    ring
  rw [H,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume g hs.le]
  rw [show Module.finrank ℝ (DVec n)=n by simp [DVec],Complex.real_smul]
  push_cast
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero n (by exact_mod_cast hs.ne')),one_mul]
  rw [show (∫ x,g x)=𝓕 (facetAmbientInverse n : DVec n→ℂ) (s•ξ) by rw [Real.fourierIntegral_eq']; rfl]
  rw [facetAmbientInverse_fourier,facetAmbientCutoff,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

lemma facetSchwartz_weighted_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E,ℂ)) (N : ℕ) :
    ∃ K : ℝ,0<K ∧ ∀ x,‖f x‖*(max 1 ‖x‖)^N≤K := by
  let K := 1+SchwartzMap.seminorm ℝ 0 0 f+SchwartzMap.seminorm ℝ N 0 f
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro x
  by_cases h : ‖x‖≤1
  · rw [max_eq_left h,one_pow,mul_one]
    exact (SchwartzMap.norm_le_seminorm ℝ f x).trans (by dsimp [K]; linarith [show 0≤SchwartzMap.seminorm ℝ N 0 f from apply_nonneg _ _])
  · rw [max_eq_right (le_of_not_ge h),mul_comm]
    exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ f N x).trans (by dsimp [K]; linarith [show 0≤SchwartzMap.seminorm ℝ 0 0 f from apply_nonneg _ _])

def facetRadialEnvelope {n : ℕ} (s : ℝ) (u : DVec n) : ℝ :=
  (s^n)⁻¹ / (max 1 (‖u‖/s))^(n+1)

lemma facetRadialEnvelope_nonneg {n : ℕ} {s : ℝ} (hs : 0<s) (u : DVec n) :
    0≤facetRadialEnvelope s u := by
  unfold facetRadialEnvelope
  exact div_nonneg (by positivity) (pow_nonneg ((zero_le_one : (0:ℝ)≤1).trans (le_max_left _ _)) _)

lemma facetRadialEnvelope_measurable (n : ℕ) (s : ℝ) : Measurable (facetRadialEnvelope (n:=n) s) := by
  unfold facetRadialEnvelope
  fun_prop

lemma facetRadialEnvelope_dyadic {n : ℕ} (s : ℝ) (hs : 0<s) (u : DVec n) :
    ∃ j : ℕ,u∈ball (0:DVec n) (dyadicRadius s j) ∧
      facetRadialEnvelope s u ≤ ((2:ℝ)^(n+1)/s^n)*( (1/2:ℝ)^(n+1))^j := by
  have he : ∃ j : ℕ, ‖u‖<dyadicRadius s j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (‖u‖/s) (show 1<(2:ℝ) by norm_num)
    exact ⟨j,(div_lt_iff₀ hs).mp hj⟩
  let j := Nat.find he
  have hj := Nat.find_spec he
  refine ⟨j,by rwa [mem_ball,dist_zero_right],?_⟩
  by_cases h0 : j=0
  · rw [h0,pow_zero,mul_one]
    unfold facetRadialEnvelope
    have H : 1≤(max 1 (‖u‖/s))^(n+1) := one_le_pow₀ (le_max_left _ _)
    have H2 : 1≤(2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
    exact (div_le_self (by positivity) H).trans (by rw [← one_div]; exact div_le_div_of_nonneg_right H2 (by positivity))
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have H := le_of_not_gt (Nat.find_min he (show k<j by omega))
    have H2 : (2:ℝ)^k ≤ max 1 (‖u‖/s) := ((le_div_iff₀ hs).mpr H).trans (le_max_right _ _)
    have HP := pow_le_pow_left₀ (show 0≤(2:ℝ)^k by positivity) H2 (n+1)
    unfold facetRadialEnvelope
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) HP).trans_eq ?_
    rw [hk,← pow_mul,← pow_mul,one_div,inv_pow]
    rw [show (n+1)*k.succ=k*(n+1)+(n+1) by rw [Nat.succ_eq_add_one]; ring,pow_add (2:ℝ) (k*(n+1)) (n+1)]
    field_simp [hs.ne'] <;> ring

lemma facetRadialEnvelope_le_sum {n : ℕ} (s : ℝ) (hs : 0<s) (u : DVec n) :
    ENNReal.ofReal (facetRadialEnvelope s u)≤
      ∑' j : ℕ,(ball (0:DVec n) (dyadicRadius s j)).indicator
        (fun _=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)) u := by
  obtain ⟨j,hj,h⟩ := facetRadialEnvelope_dyadic s hs u
  exact (ENNReal.ofReal_le_ofReal h).trans (by
    exact (show _ = (ball (0:DVec n) (dyadicRadius s j)).indicator (fun _=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)) u by rw [indicator_of_mem hj]).le.trans (ENNReal.le_tsum j))

lemma facetDyadic_weight_mass (n : ℕ) (s : ℝ) (hs : 0<s) (j : ℕ) :
    ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)*volume (ball (0:DVec n) (dyadicRadius s j))=
      ENNReal.ofReal ((2:ℝ)^(n+1))*(1/2:ℝ≥0∞)^j*volume (ball (0:DVec n) 1) := by
  rw [actualThin_volume_normalizer (dyadicRadius_pos hs j),← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have H : ((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j*(dyadicRadius s j)^n =
      (2:ℝ)^(n+1)*(1/2:ℝ)^j := by
    unfold dyadicRadius
    rw [mul_pow,← pow_mul,← pow_mul]
    rw [show (n+1)*j=n*j+j by ring,pow_add]
    have HH : ((1/2:ℝ)^(n*j))*((2:ℝ)^(j*n))=1 := by rw [Nat.mul_comm j n,← mul_pow]; norm_num
    calc
      _ = (2:ℝ)^(n+1)*((1/2:ℝ)^j)*(((1/2:ℝ)^(n*j))*((2:ℝ)^(j*n))) * (s^n/(s^n)) := by ring
      _ = _ := by rw [HH,mul_one,div_self (pow_ne_zero n hs.ne'),mul_one,pow_succ (2:ℝ) n] <;> simp
  rw [H,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2)]
  rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat,one_div]

theorem facetRadialEnvelope_ball_bound {n : ℕ} (s : ℝ) (hs : 0<s)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    (∫⁻ u,ENNReal.ofReal (facetRadialEnvelope s u)*‖f (x-u)‖ₑ)≤
      (2*ENNReal.ofReal ((2:ℝ)^(n+1))*volume (ball (0:DVec n) 1))*facetBallMax f x := by
  let G (j : ℕ) (u : DVec n) := (ball (0:DVec n) (dyadicRadius s j)).indicator
    (fun _=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)) u * ‖f (x-u)‖ₑ
  have H := lintegral_mono (μ:=volume) (fun u => (mul_le_mul_right' (facetRadialEnvelope_le_sum s hs u) ‖f (x-u)‖ₑ).trans_eq
    (by rw [← ENNReal.tsum_mul_right] : _=∑' j,G j u))
  have HG : ∀ j,AEMeasurable (G j) volume := fun j=>((measurable_const.indicator measurableSet_ball).mul (hf.enorm.comp (by fun_prop))).aemeasurable
  rw [lintegral_tsum HG] at H
  refine H.trans ?_
  have HS (j : ℕ) : (∫⁻ u,G j u)≤
      ENNReal.ofReal ((2:ℝ)^(n+1))*(1/2:ℝ≥0∞)^j*volume (ball (0:DVec n) 1)*facetBallMax f x := by
    rw [show G j=(ball (0:DVec n) (dyadicRadius s j)).indicator
      (fun u=>ENNReal.ofReal (((2:ℝ)^(n+1)/s^n)*((1/2:ℝ)^(n+1))^j)*‖f (x-u)‖ₑ) from by
        funext u; unfold G; by_cases h : u∈ball (0:DVec n) (dyadicRadius s j)
        · rw [indicator_of_mem h,indicator_of_mem h]
        · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul],
      lintegral_indicator measurableSet_ball,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_left' (facetBall_mass_le_max (dyadicRadius_pos hs j) f hf x) _).trans_eq (by
      rw [← mul_assoc,facetDyadic_weight_mass n s hs])
  refine (ENNReal.tsum_le_tsum HS).trans_eq ?_
  simp_rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num
  ring

end
end R411
