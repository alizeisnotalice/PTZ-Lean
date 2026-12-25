import R411.SmoothHilbertDecay
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma actualSmoothHilbertUnit_continuous (P : ActualPositiveBandlimitedKernel) :
    Continuous (actualSmoothHilbertUnit P) := by
  have he : actualSmoothHilbertUnit P=(fun t=>𝓕 (actualSmoothHilbertFreq P) (-t)) := by
    rw [← actualSmoothHilbertUnit_inverse]
    funext t
    exact Real.fourierIntegralInv_eq_fourierIntegral_neg _ _
  rw [he]
  have H : Continuous (𝓕 (actualSmoothHilbertFreq P)) := VectorFourier.fourierIntegral_continuous (L:=innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (actualSmoothHilbertFreq_integrable P)
  exact H.comp continuous_neg

lemma actualSmoothHilbertUnit_bounded (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0≤K ∧ ∀ t,‖actualSmoothHilbertUnit P t‖≤K := by
  let S := SchwartzMap.seminorm ℝ 0 0 (actualSmoothPhi P)
  have hS : 0≤S := apply_nonneg _ _
  refine ⟨2*S,by positivity,fun t=>?_⟩
  unfold actualSmoothHilbertUnit
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=1) (C:=S) (f:=fun s=>actualSmoothPhiReal P s*Real.sin (2*Real.pi*t*s)) (fun s _=>?_ )
  · simpa [Real.norm_eq_abs] using H
  · rw [Real.norm_eq_abs,abs_mul]
    have H : |actualSmoothPhiReal P s|≤S := (Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ (actualSmoothPhi P) s)
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans H

/-- At every real location the Hilbert smooth kernel differs from the
conjugate Poisson kernel by an integrable positive Poisson envelope.
This uses actual twofold Fourier integration by parts, not an assumption
on the Hilbert transform's asymptotic. -/
theorem smoothHilbertUnit_diff_envelope (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ t,‖actualSmoothHilbertUnit P t-conjugatePoissonKernel 1 t‖≤K*poissonEnvelope 1 t := by
  obtain ⟨C,hC,hTail⟩ := smoothHilbert_tail_decay P
  obtain ⟨B,hB,hBound⟩ := actualSmoothHilbertUnit_bounded P
  let K := 2*(B+C+2)
  refine ⟨K,by positivity,?_⟩
  intro t
  have hπ : 1≤Real.pi := by linarith [Real.pi_gt_three]
  by_cases H : |t|≤1
  · have hq : ‖conjugatePoissonKernel 1 t‖≤1 := by
      rw [conjugatePoissonKernel,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (show 0<Real.pi*(1^2+t^2) by positivity)]
      apply (div_le_one (by positivity)).mpr
      have HH : 1≤Real.pi*(1^2+t^2) := by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg t)]
      exact H.trans HH
    have H2 : t^2≤1 := by nlinarith [sq_abs t,mul_nonneg (show 0≤1-|t| by linarith) (show 0≤1+|t| by positivity)]
    calc
      _ ≤ B+1 := (norm_sub_le _ _).trans (add_le_add (hBound _) hq)
      _ ≤ K*poissonEnvelope 1 t := by
        unfold poissonEnvelope
        rw [← mul_div_assoc,mul_one]
        apply (le_div_iff₀ (by positivity)).mpr
        unfold K
        nlinarith [mul_nonneg (by linarith : 0≤B+1) (show 0≤1-t^2 by linarith)]
  · have ht : t≠0 := by intro ht; simp [ht] at H
    have ht2 : 1≤t^2 := by nlinarith [sq_abs t,mul_nonneg (show 0≤|t|-1 by linarith [lt_of_not_ge H]) (show 0≤|t|+1 by positivity)]
    have hq : ‖Complex.ofReal (1/(Real.pi*t))-conjugatePoissonKernel 1 t‖≤1/t^2 := by
      rw [conjugatePoissonKernel,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [show 1/(Real.pi*t)-t/(Real.pi*(1^2+t^2))=1/(Real.pi*t*(1+t^2)) by field_simp [Real.pi_ne_zero,ht]; ring,
        abs_div,abs_one,abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0<1+t^2)]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have ha : 1≤|t| := le_of_lt (lt_of_not_ge H)
      have HH : 1≤Real.pi*|t| := one_le_mul_of_one_le_of_one_le hπ ha
      nlinarith [mul_le_mul_of_nonneg_right HH (show 0≤1+t^2 by positivity)]
    calc
      _ ≤ ‖actualSmoothHilbertUnit P t-Complex.ofReal (1/(Real.pi*t))‖+
          ‖Complex.ofReal (1/(Real.pi*t))-conjugatePoissonKernel 1 t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C/t^2+1/t^2 := add_le_add (hTail t ht) hq
      _ = (C+1)/t^2 := by ring
      _ ≤ K*poissonEnvelope 1 t := by
        unfold poissonEnvelope
        rw [← mul_div_assoc,mul_one]
        apply (div_le_div_iff₀ (sq_pos_of_ne_zero ht) (by positivity)).mpr
        unfold K
        nlinarith [mul_nonneg (by linarith : 0≤C+1) (show 0≤t^2-1 by linarith),mul_nonneg hB (sq_nonneg t)]

def actualSmoothHilbertScaled (P : ActualPositiveBandlimitedKernel) (r t : ℝ) : ℂ :=
  (r:ℂ)⁻¹*actualSmoothHilbertUnit P (t/r)

def actualSmoothHilbertDiff (P : ActualPositiveBandlimitedKernel) (r t : ℝ) : ℂ :=
  actualSmoothHilbertScaled P r t-conjugatePoissonKernel r t

theorem smoothHilbertDiff_envelope (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ r : ℝ,0<r→∀ t,‖actualSmoothHilbertDiff P r t‖≤K*poissonEnvelope r t := by
  obtain ⟨K,hK,hB⟩ := smoothHilbertUnit_diff_envelope P
  refine ⟨K,hK,?_⟩
  intro r hr t
  have hq : conjugatePoissonKernel r t=(r:ℂ)⁻¹*conjugatePoissonKernel 1 (t/r) := by
    unfold conjugatePoissonKernel
    rw [← Complex.ofReal_inv,← Complex.ofReal_mul]
    congr 1
    field_simp [hr.ne',Real.pi_ne_zero]
    ring
  rw [actualSmoothHilbertDiff,actualSmoothHilbertScaled,hq,← mul_sub,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  calc
    _ ≤ r⁻¹*(K*poissonEnvelope 1 (t/r)) := mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr hr.le)
    _ = _ := by unfold poissonEnvelope; field_simp [hr.ne']; ring

lemma actualSmoothHilbertDiff_measurable (P : ActualPositiveBandlimitedKernel) (r : ℝ) :
    Measurable (actualSmoothHilbertDiff P r) := by
  unfold actualSmoothHilbertDiff actualSmoothHilbertScaled conjugatePoissonKernel
  exact (measurable_const.mul ((actualSmoothHilbertUnit_continuous P).measurable.comp (by fun_prop))).sub (by fun_prop)

lemma actualSmoothHilbertDiff_integrable (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    Integrable (actualSmoothHilbertDiff P r) := by
  obtain ⟨K,hK,hB⟩ := smoothHilbertDiff_envelope P
  apply ((poissonKernel_integrable r hr).norm.const_mul (K*Real.pi)).mono'
    (actualSmoothHilbertDiff_measurable P r).aestronglyMeasurable
  filter_upwards with t
  refine (hB r hr t).trans_eq ?_
  rw [poissonKernel,poissonEnvelope,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  field_simp [Real.pi_ne_zero]
  ring

end
end R411
