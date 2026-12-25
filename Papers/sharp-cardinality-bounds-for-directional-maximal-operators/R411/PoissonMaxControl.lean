import R411.PoissonFourier
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal SchwartzMap
noncomputable section
set_option maxHeartbeats 500000

def poissonEnvelope (r t : ℝ) : ℝ := r/(r^2+t^2)
def dyadicRadius (r : ℝ) (j : ℕ) : ℝ := (2:ℝ)^j*r
def dyadicWeight (r : ℝ) (j : ℕ) : ℝ := (4/r)*(1/4:ℝ)^j

lemma dyadicRadius_pos {r : ℝ} (hr : 0<r) (j : ℕ) : 0<dyadicRadius r j := by
  unfold dyadicRadius; positivity

lemma poissonEnvelope_dyadic (r t : ℝ) (hr : 0<r) :
    ∃ j : ℕ, |t|≤dyadicRadius r j ∧ poissonEnvelope r t≤dyadicWeight r j := by
  have he : ∃ j : ℕ,|t|≤dyadicRadius r j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (|t|/r) (show 1<(2:ℝ) by norm_num)
    exact ⟨j,((div_lt_iff₀ hr).mp hj).le⟩
  let j := Nat.find he
  have hj := Nat.find_spec he
  refine ⟨j,hj,?_⟩
  by_cases h0 : j=0
  · rw [h0,dyadicWeight,pow_zero,mul_one,poissonEnvelope]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith [sq_nonneg t]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin : dyadicRadius r k < |t| := lt_of_not_ge (Nat.find_min he (show k < j by rw [hk]; omega))
    have Hsq : (dyadicRadius r k)^2≤t^2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (dyadicRadius_pos hr k).le hmin.le _
    have H : r/(r^2+t^2)≤1/((4:ℝ)^k*r) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      unfold dyadicRadius at Hsq
      rw [mul_pow,← pow_mul,show k*2=2*k by omega,pow_mul] at Hsq
      norm_num at Hsq
      nlinarith [sq_nonneg r]
    have HE : dyadicWeight r j=1/((4:ℝ)^k*r) := by
      rw [hk,dyadicWeight,pow_succ,div_pow,one_pow]
      field_simp [hr.ne',show (4:ℝ)^k≠0 by positivity]
      ring
    rw [HE,poissonEnvelope]
    exact H

lemma poissonEnvelope_le_dyadic_sum (r t : ℝ) (hr : 0<r) :
    ENNReal.ofReal (poissonEnvelope r t) ≤
      ∑' j : ℕ, (Icc (-(dyadicRadius r j)) (dyadicRadius r j)).indicator
        (fun _=>ENNReal.ofReal (dyadicWeight r j)) t := by
  obtain ⟨j,hj,hbd⟩ := poissonEnvelope_dyadic r t hr
  have H := ENNReal.ofReal_le_ofReal hbd
  have hm : t∈Icc (-(dyadicRadius r j)) (dyadicRadius r j) := abs_le.mp hj
  rw [← indicator_of_mem hm (fun _=>ENNReal.ofReal (dyadicWeight r j))] at H
  exact H.trans (ENNReal.le_tsum j)

lemma line_mass_le_max {n : ℕ} (v : DVec n) {r : ℝ} (hr : 0<r) (f : DInput n) (x : DVec n) :
    (∫⁻ t in Icc (-r) r, ‖f (x-t•v)‖ₑ)≤ENNReal.ofReal (2*r)*actualLineMax v f x := by
  have H := le_iSup (fun r : {r : ℝ //0<r}=>actualLineAverage v r.val f x) ⟨r,hr⟩
  unfold actualLineAverage at H
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div] at H
  have H' := mul_le_mul_left' H (ENNReal.ofReal (2*r))
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul] at H'
  exact H'

lemma dyadic_weight_radius (r : ℝ) (hr : 0<r) (j : ℕ) :
    ENNReal.ofReal (dyadicWeight r j)*ENNReal.ofReal (2*dyadicRadius r j)=8*(1/2:ℝ≥0∞)^j := by
  rw [← ENNReal.ofReal_mul (by unfold dyadicWeight; positivity)]
  have H : dyadicWeight r j*(2*dyadicRadius r j)=8*(1/2:ℝ)^j := by
    unfold dyadicWeight dyadicRadius
    calc _ = 8*((1/4:ℝ)^j*(2:ℝ)^j) := by field_simp [hr.ne']; ring
         _ = _ := by rw [← mul_pow]; norm_num
  rw [H,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2)]
  rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

/-- Positive Poisson-type envelope controlled by the actual all-radius
centered maximal along the same real direction, constant 16. -/
theorem poissonEnvelope_line_bound {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {f : DInput n} (hf : Measurable f) (x : DVec n) :
    (∫⁻ t,ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ)≤16*actualLineMax v f x := by
  let G (j : ℕ) (t : ℝ) := (Icc (-(dyadicRadius r j)) (dyadicRadius r j)).indicator
    (fun _=>ENNReal.ofReal (dyadicWeight r j)) t * ‖f (x-t•v)‖ₑ
  have H : (∫⁻ t,ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ) ≤∫⁻ t, ∑' j,G j t := by
    apply lintegral_mono
    intro t
    refine (mul_le_mul_right' (poissonEnvelope_le_dyadic_sum r t hr) _).trans_eq ?_
    rw [← ENNReal.tsum_mul_right]
  have HG : ∀ j, AEMeasurable (G j) volume := by
    intro j
    exact ((measurable_const.indicator measurableSet_Icc).mul (hf.enorm.comp (by fun_prop))).aemeasurable
  rw [lintegral_tsum HG] at H
  refine H.trans ?_
  have HS (j : ℕ) : (∫⁻ t,G j t) ≤ 8*(1/2:ℝ≥0∞)^j*actualLineMax v f x := by
    rw [show G j = (Icc (-(dyadicRadius r j)) (dyadicRadius r j)).indicator
      (fun t=>ENNReal.ofReal (dyadicWeight r j)*‖f (x-t•v)‖ₑ) from by
        funext t; unfold G; by_cases h : t∈Icc (-(dyadicRadius r j)) (dyadicRadius r j)
        · rw [indicator_of_mem h,indicator_of_mem h]
        · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul],
      lintegral_indicator measurableSet_Icc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_left' (line_mass_le_max v (dyadicRadius_pos hr j) f x) _).trans_eq (by
      rw [← mul_assoc,dyadic_weight_radius r hr])
  refine (ENNReal.tsum_le_tsum HS).trans_eq ?_
  simp_rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num

lemma poissonKernel_norm_le_envelope (r t : ℝ) (hr : 0<r) :
    ‖poissonKernel r t‖≤poissonEnvelope r t := by
  unfold poissonKernel poissonEnvelope
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left hr.le (by positivity)
  have HP : 1≤Real.pi := by linarith [Real.pi_gt_three]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right HP (show 0≤r^2+t^2 by positivity)

def sharpTailKernel (r : ℝ) (t : ℝ) : ℂ :=
  (symmetricTail r).indicator (fun t=>((Real.pi:ℂ)⁻¹)*(t:ℂ)⁻¹) t

/-- Exact elementary comparison of original sharp truncation kernel with
the conjugate-Poisson kernel by a positive Poisson envelope. -/
lemma sharpTail_conjugate_compare (r t : ℝ) (hr : 0<r) :
    ‖sharpTailKernel r t-conjugatePoissonKernel r t‖≤poissonEnvelope r t := by
  have Hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  by_cases ht : t∈symmetricTail r
  · have ht' : r < |t| := ht
    have ht0 : t≠0 := by intro H; simp [H] at ht'; linarith
    rw [sharpTailKernel,indicator_of_mem ht,← Complex.ofReal_inv,← Complex.ofReal_inv,
      ← Complex.ofReal_mul,conjugatePoissonKernel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [show Real.pi⁻¹*t⁻¹-t/(Real.pi*(r^2+t^2))=
      (r^2)/(Real.pi*t*(r^2+t^2)) by field_simp [Real.pi_ne_zero,ht0,show r^2+t^2≠0 by positivity]; ring,
      abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0<Real.pi),
      abs_of_pos (by positivity : 0<r^2+t^2),abs_of_nonneg (sq_nonneg r)]
    unfold poissonEnvelope
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left ht'.le hr.le
    have H' := mul_le_mul_of_nonneg_right Hπ (abs_nonneg t)
    have H'' : r*|t| ≤ r*(Real.pi*|t|) := by simpa only [one_mul] using mul_le_mul_of_nonneg_left H' hr.le
    nlinarith [mul_le_mul_of_nonneg_right (H.trans H'') (show 0≤r^2+t^2 by positivity)]
  · have ht' : |t|≤r := le_of_not_gt ht
    rw [sharpTailKernel,indicator_of_notMem ht,zero_sub,norm_neg,conjugatePoissonKernel,Complex.norm_real,
      Real.norm_eq_abs,abs_div,abs_of_pos (show 0<Real.pi*(r^2+t^2) by positivity)]
    unfold poissonEnvelope
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right Hπ hr.le
    nlinarith [mul_le_mul_of_nonneg_right (ht'.trans (by linarith : r≤r*Real.pi)) (show 0≤r^2+t^2 by positivity)]

end
end R411
