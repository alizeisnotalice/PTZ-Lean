import R411.ActualSmoothConvolution
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2200000

def actualMagnitudeInput {n : ℕ} (f : DInput n) : DInput n := fun x=>Complex.ofReal ‖f x‖

def actualSmoothPhysicalMax {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (v : DVec n) (f : DInput n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ //0<r},‖actualLineConv v (actualSmoothKernel P r.val) f x‖ₑ

lemma actualSmoothKernel_memLp (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    MemLp (actualSmoothKernel P r) 2 volume := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  have hE : MemLp (poissonEnvelope r) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (show Measurable (poissonEnvelope r) by unfold poissonEnvelope; fun_prop).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs] using poissonEnvelope_sq_integrable r hr
  exact (hE.const_mul K).mono' (actualSmoothKernel_measurable P r).aestronglyMeasurable
    (Eventually.of_forall (fun t=>hB r hr t))

lemma actualSmoothKernel_real_nonnegative (P : ActualPositiveBandlimitedKernel) (r t : ℝ) (hr : 0<r) :
    actualSmoothKernel P r t=Complex.ofReal (r⁻¹*(P.ψ (t/r)).re) ∧
      0≤r⁻¹*(P.ψ (t/r)).re := by
  constructor
  · unfold actualSmoothKernel
    rw [(P.realNonneg (t/r)).1,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_re]
  · exact mul_nonneg (inv_nonneg.mpr hr.le) (P.realNonneg _).2

/-- Uniform pointwise control of the physical smooth maximal family by
the actual centered all-radii line maximal operator. -/
theorem actualSmoothPhysicalMax_upper (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f) (x : DVec n),
      actualSmoothPhysicalMax P v f x≤ENNReal.ofReal K*actualLineMax v f x := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  refine ⟨16*K,by positivity,?_⟩
  intro n v f hf x
  unfold actualSmoothPhysicalMax
  apply iSup_le
  intro r
  unfold actualLineConv
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ t,ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r.val t)*‖f (x-t•v)‖ₑ) := by
      apply lintegral_mono
      intro t
      change ‖actualSmoothKernel P r.val t*f (x-t•v)‖ₑ≤ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r.val t)*‖f (x-t•v)‖ₑ)
      rw [enorm_mul,← ofReal_norm,← mul_assoc,← ENNReal.ofReal_mul hK.le]
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hB r.val r.property t)) _
    _ = ENNReal.ofReal K*(∫⁻ t,ENNReal.ofReal (poissonEnvelope r.val t)*‖f (x-t•v)‖ₑ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal K*(16*actualLineMax v f x) := mul_le_mul_left' (poissonEnvelope_line_bound v r.val r.property hf x) _
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]; norm_num; ring

/-- Every true centered line average is bounded below by a fixed fraction
of the genuine positive smooth convolution on |f| at the rescaled radius.
The initial L² fiber hypothesis holds a.e. for every true L² input and
every nonzero direction, already formally established. -/
theorem actualSmoothPhysicalMax_lower (P : ActualPositiveBandlimitedKernel) :
    ∃ c : ℝ,0<c ∧ ∀ {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume),
      ENNReal.ofReal c*actualLineMax v f x≤actualSmoothPhysicalMax P v (actualMagnitudeInput f) x := by
  obtain ⟨δ,η,hδ,hη,hnear⟩ := P.positiveNearZero
  refine ⟨2*δ*η,by positivity,?_⟩
  intro n v f x hx
  unfold actualLineMax
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro r
  let ρ := r.val/δ
  have hr : 0<r.val := r.property
  have hρ : 0<ρ := div_pos hr hδ
  let k (t : ℝ) := ρ⁻¹*(P.ψ (t/ρ)).re
  let g (t : ℝ) := ‖f (x-t•v)‖
  have hk (t : ℝ) : actualSmoothKernel P ρ t=Complex.ofReal (k t) := (actualSmoothKernel_real_nonnegative P ρ t hρ).1
  have hk0 (t : ℝ) : 0≤k t := (actualSmoothKernel_real_nonnegative P ρ t hρ).2
  have hkAbs (t : ℝ) : ‖actualSmoothKernel P ρ t‖=k t := by rw [hk,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hk0 t)]
  have hkg : Integrable (fun t=>k t*g t) := by
    have HH := (actualSmoothKernel_memLp P ρ hρ).norm.integrable_mul hx.norm
    simpa only [hkAbs,g] using HH
  have hconv : ‖actualLineConv v (actualSmoothKernel P ρ) (actualMagnitudeInput f) x‖ₑ=
      ∫⁻ t,ENNReal.ofReal (k t*g t) := by
    unfold actualLineConv
    simp_rw [hk,actualMagnitudeInput,← Complex.ofReal_mul]
    rw [integral_complex_ofReal,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun t=>mul_nonneg (hk0 t) (norm_nonneg _))),
      ofReal_integral_eq_lintegral_ofReal hkg (Eventually.of_forall (fun t=>mul_nonneg (hk0 t) (norm_nonneg _)))]
  have hkLower (t : ℝ) (ht : t∈Icc (-r.val) r.val) : η/ρ≤k t := by
    unfold k
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
    apply hnear
    rw [abs_div,abs_of_pos hρ,div_le_iff₀ hρ]
    have H : |t|≤r.val := abs_le.mpr ht
    unfold ρ
    rwa [show δ*(r.val/δ)=r.val by field_simp]
  have hsmall :
      ENNReal.ofReal (η/ρ)*(∫⁻ t : ℝ in Icc (-r.val) r.val,‖f (x-t•v)‖ₑ)≤
        ∫⁻ t,ENNReal.ofReal (k t*g t) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self (le_refl _))
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (-r.val) r.val))] with t ht
    rw [ENNReal.ofReal_mul (hk0 t),show ENNReal.ofReal (g t)=‖f (x-t•v)‖ₑ from ofReal_norm _]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hkLower t ht)) _
  have he : ENNReal.ofReal (2*δ*η)*actualLineAverage v r.val f x=
      ENNReal.ofReal (η/ρ)*(∫⁻ t : ℝ in Icc (-r.val) r.val,‖f (x-t•v)‖ₑ) := by
    unfold actualLineAverage
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    congr 2
    unfold ρ
    field_simp
    ring
  rw [he]
  exact hsmall.trans (hconv.symm.le.trans (le_iSup
    (fun s : {s : ℝ //0<s}=>‖actualLineConv v (actualSmoothKernel P s.val) (actualMagnitudeInput f) x‖ₑ) ⟨ρ,hρ⟩))

end
end R411
