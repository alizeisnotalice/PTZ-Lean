import R411.SmoothHilbertSharpCompare
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma actualSign1D_pos_scale (r s : ℝ) (hr : 0<r) : actualSign1D (r*s)=actualSign1D s := by
  rcases lt_trichotomy s 0 with h|h|h
  · rw [actualSign1D_neg (mul_neg_of_pos_of_neg hr h),actualSign1D_neg h]
  · simp [h]
  · rw [actualSign1D_pos (mul_pos hr h),actualSign1D_pos h]

lemma actualSmoothHilbertScaled_inverse (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    𝓕⁻ (fun s=>actualSmoothHilbertFreq P (r*s))=actualSmoothHilbertScaled P r := by
  funext t
  rw [actualSmoothHilbertScaled,← actualSmoothHilbertUnit_inverse]
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  let f (s : ℝ) := Complex.exp (↑(2*Real.pi*⟪s,t/r⟫)*Complex.I) • actualSmoothHilbertFreq P s
  have H : (fun s : ℝ=>Complex.exp (↑(2*Real.pi*⟪s,t⟫)*Complex.I) • actualSmoothHilbertFreq P (r*s))=
      (fun s=>f (r*s)) := by
    funext s
    unfold f
    have hE : ⟪s,t⟫=⟪r*s,t/r⟫ := by
      rw [RCLike.inner_apply',RCLike.inner_apply']
      change s*t=(r*s)*(t/r)
      field_simp <;> ring
    rw [hE]
  rw [H,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hr),Complex.real_smul,Complex.ofReal_inv]

lemma smoothHilbertDiff_freq_continuous (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    Continuous (fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s) := by
  rw [continuous_iff_continuousOn_univ,← Iic_union_Ici (a:=(0:ℝ))]
  apply ContinuousOn.union_of_isClosed _ _ isClosed_Iic isClosed_Ici
  · apply (show ContinuousOn (fun s=>Complex.I*(actualSmoothPhi P (r*s)-poissonFreq r s)) (Iic (0:ℝ)) by
      unfold poissonFreq; fun_prop).congr
    intro s hs
    change s≤0 at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp only [actualSmoothHilbertFreq,actualSign1D_pos_scale r s hr,actualSign1D_neg h,conjugatePoissonFreq,mul_sub]
    · simp [h,actualSmoothHilbertFreq,actualSign1D,actualSmoothPhi_zero,conjugatePoissonFreq,poissonFreq]
  · apply (show ContinuousOn (fun s=>-Complex.I*(actualSmoothPhi P (r*s)-poissonFreq r s)) (Ici (0:ℝ)) by
      unfold poissonFreq; fun_prop).congr
    intro s hs
    change 0≤s at hs
    rcases lt_or_eq_of_le hs with h|h
    · simp only [actualSmoothHilbertFreq,actualSign1D_pos_scale r s hr,actualSign1D_pos h,conjugatePoissonFreq,mul_sub]
    · simp [← h,actualSmoothHilbertFreq,actualSign1D,actualSmoothPhi_zero,conjugatePoissonFreq,poissonFreq]

lemma actualSmoothHilbertDiff_inverse (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    𝓕⁻ (fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s)=actualSmoothHilbertDiff P r := by
  funext t
  rw [actualSmoothHilbertDiff,← congrFun (actualSmoothHilbertScaled_inverse P r hr) t,
    ← congrFun (conjugatePoissonFreq_inverse r hr) t]
  simp only [Real.fourierIntegralInv_eq',smul_eq_mul,mul_sub]
  apply integral_sub
  · exact ((actualSmoothHilbertFreq_integrable P).comp_mul_left' hr.ne').bdd_mul (by fun_prop)
      ⟨1,fun s=>by rw [Complex.norm_exp]; simp⟩
  · exact (conjugatePoissonFreq_integrable r hr).bdd_mul (by fun_prop)
      ⟨1,fun s=>by rw [Complex.norm_exp]; simp⟩

/-- Actual ordinary Fourier transform of the integrable difference between
the smooth Hilbert kernel and the conjugate Poisson kernel. -/
theorem actualSmoothHilbertDiff_fourier (P : ActualPositiveBandlimitedKernel) (r : ℝ) (hr : 0<r) :
    𝓕 (actualSmoothHilbertDiff P r)=fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s := by
  have H := actualSmoothHilbertDiff_inverse P r hr
  have Hi : Integrable (𝓕⁻ (fun s=>actualSmoothHilbertFreq P (r*s)-conjugatePoissonFreq r s)) := by
    rw [H]; exact actualSmoothHilbertDiff_integrable P r hr
  have HF := (smoothHilbertDiff_freq_continuous P r hr).fourier_inversion_inv
    ((actualSmoothHilbertFreq_integrable P).comp_mul_left' hr.ne' |>.sub (conjugatePoissonFreq_integrable r hr))
    (fourier_integrable_of_inverse_integrable Hi)
  rwa [H] at HF

def actualSmoothHilbertSymbol {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n) (r : ℝ) : ActualSymbol n :=
  actualSymbolProduct (actualSmoothSymbol P v r) (actualHilbertSymbol v)

/-- The actual completed A_{v,r}H_v agrees a.e. with the sum of two
genuine physical line convolutions. One is integrable-kernel correction
and one is true conjugate Poisson, both already checked. -/
theorem actualSmoothHilbertMultiplier_eq_physical {n : ℕ}
    (P : ActualPositiveBandlimitedKernel) (v : DVec n) (hv : v≠0)
    (r : ℝ) (hr : 0<r) (u : ActualL2 n) :
    (actualFourierMultiplier (actualSmoothHilbertSymbol P v r) u:DVec n→ℂ)=ᵐ[volume]
      fun x=>actualLineConv v (actualSmoothHilbertDiff P r) u x+
        actualLineConv v (conjugatePoissonKernel r) u x := by
  let D := lineConvSymbol v (actualSmoothHilbertDiff P r) (actualSmoothHilbertDiff_integrable P r hr)
  let Q := actualConjugatePoissonSymbol v r hr
  have he : actualFourierMultiplier (actualSmoothHilbertSymbol P v r) u=
      actualFourierMultiplier D u+actualFourierMultiplier Q u := by
    apply (actualFourierL2 n).injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [actualFourierMultiplier_freq_ae (actualSmoothHilbertSymbol P v r) u,
      actualFourierMultiplier_freq_ae D u,actualFourierMultiplier_freq_ae Q u,
      Lp.coeFn_add (actualFourierL2 n (actualFourierMultiplier D u))
        (actualFourierL2 n (actualFourierMultiplier Q u))] with ξ h1 h2 h3 h4
    rw [h1,h4,Pi.add_apply,h2,h3]
    change (actualSmoothPhi P (r*inner ℝ ξ v)*actualSign1D (inner ℝ ξ v)) * actualFourierL2 n u ξ=
      (𝓕 (actualSmoothHilbertDiff P r) (inner ℝ v ξ))*actualFourierL2 n u ξ+
        conjugatePoissonFreq r (inner ℝ v ξ)*actualFourierL2 n u ξ
    rw [actualSmoothHilbertDiff_fourier P r hr,real_inner_comm v ξ]
    simp only [actualSmoothHilbertFreq,actualSign1D_pos_scale r _ hr]
    ring
  obtain ⟨K,hK,hB⟩ := smoothHilbertDiff_envelope P
  rw [he]
  filter_upwards [lineConvSymbol_scaled_ae v r hr (actualSmoothHilbertDiff_measurable P r)
    (actualSmoothHilbertDiff_integrable P r hr) K hK (hB r hr) u,
    conjugatePoissonMultiplier_eq_physical_all v hv r hr u,
    Lp.coeFn_add (actualFourierMultiplier D u) (actualFourierMultiplier Q u)] with x hx hy hz
  rw [hz,Pi.add_apply]
  exact congrArg₂ (·+·) hx hy

lemma actualSmoothHilbertDiff_conv_bound {n : ℕ} (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ (v : DVec n) (r : ℝ),0<r→∀ (f : DInput n),Measurable f→∀ x,
      ‖actualLineConv v (actualSmoothHilbertDiff P r) f x‖ₑ≤ENNReal.ofReal K*actualLineMax v f x := by
  obtain ⟨K,hK,hB⟩ := smoothHilbertDiff_envelope P
  refine ⟨16*K,by positivity,?_⟩
  intro v r hr f hf x
  unfold actualLineConv
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc
    _ ≤ ∫⁻ t,ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ) := by
      apply lintegral_mono
      intro t
      change ‖actualSmoothHilbertDiff P r t*f (x-t•v)‖ₑ≤ENNReal.ofReal K*(ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ)
      rw [enorm_mul,← ofReal_norm,← mul_assoc,← ENNReal.ofReal_mul hK.le]
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hB r hr t)) _
    _ = ENNReal.ofReal K*(∫⁻ t,ENNReal.ofReal (poissonEnvelope r t)*‖f (x-t•v)‖ₑ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal K*(16*actualLineMax v f x) := mul_le_mul_left' (poissonEnvelope_line_bound v r hr hf x) _
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤16)]; norm_num; ring

/-- Genuine sharp all-real-positive-radius H* comparison to the one
actual smooth A_v,r H_v family and the positive M_v. No composition
of two large directional maximal operators and no sign cancellation
is assumed. -/
theorem actualHilbertMaxTrunc_smooth_comparison {n : ℕ} (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ (v : DVec n),v≠0→∀ (u : ActualL2 n),
      ∀ᵐ x ∂volume,actualHilbertMaxTrunc v u x≤
        actualFamilyMax (fun q : {q : ℚ //0<q}=>actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u) x+
        ENNReal.ofReal K*actualLineMax v u x := by
  obtain ⟨K,hK,hB⟩ := actualSmoothHilbertDiff_conv_bound (n:=n) P
  refine ⟨16+K,by positivity,?_⟩
  intro v hv u
  have hf : Measurable (u:DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  filter_upwards [lineFiber_memLp_ae v hv hf (Lp.memLp u),
    ae_all_iff.mpr (fun q : {q : ℚ //0<q}=>actualSmoothHilbertMultiplier_eq_physical P v hv (q.val:ℝ) (by exact_mod_cast q.property) u)] with x hx hq
  rw [actualHilbertMaxTrunc_eq_ratSup_pointwise v hf x hx]
  apply iSup_le
  intro q
  have hr : 0<(q.val:ℝ) := by exact_mod_cast q.property
  let T := actualHilbertTrunc v (q.val:ℝ) u x
  let H := actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u x
  let Q := actualLineConv v (conjugatePoissonKernel (q.val:ℝ)) u x
  let D := actualLineConv v (actualSmoothHilbertDiff P (q.val:ℝ)) u x
  have hH : H=D+Q := hq q
  have ht : ‖T-Q‖ₑ≤16*actualLineMax v u x :=
    sharpTail_conjugate_pointwise v (q.val:ℝ) hr hf x hx
  have hd : ‖D‖ₑ≤ENNReal.ofReal K*actualLineMax v u x := hB v (q.val:ℝ) hr u hf x
  have hmax : ‖H‖ₑ≤actualFamilyMax (fun q : {q : ℚ //0<q}=>actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u) x :=
    le_iSup (fun q : {q : ℚ //0<q}=>‖actualFourierMultiplier (actualSmoothHilbertSymbol P v (q.val:ℝ)) u x‖ₑ) q
  calc
    _ = ‖H+((T-Q)-D)‖ₑ := by change ‖T‖ₑ=_; rw [hH]; congr 1; abel
    _ ≤ ‖H‖ₑ+(‖T-Q‖ₑ+‖D‖ₑ) := (enorm_add_le _ _).trans (add_le_add_left (enorm_sub_le) _)
    _ ≤ _ := by
      refine add_le_add hmax ((add_le_add ht hd).trans_eq ?_)
      rw [ENNReal.ofReal_add (by norm_num) hK.le,ENNReal.ofReal_ofNat,add_mul]

end
end R411
