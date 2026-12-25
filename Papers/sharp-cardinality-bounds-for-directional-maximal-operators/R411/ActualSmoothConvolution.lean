import R411.ActualSmoothLocalization
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2200000

def actualSmoothKernel (P : ActualPositiveBandlimitedKernel) (r : ℝ) (t : ℝ) : ℂ :=
  (r:ℂ)⁻¹ * P.ψ (t/r)

lemma actualSmoothKernel_integrable (P : ActualPositiveBandlimitedKernel) {r : ℝ} (hr : 0<r) :
    Integrable (actualSmoothKernel P r) :=
  (P.ψ.integrable.comp_div hr.ne').const_mul _

lemma actualSmoothKernel_measurable (P : ActualPositiveBandlimitedKernel) (r : ℝ) :
    Measurable (actualSmoothKernel P r) := by
  unfold actualSmoothKernel
  exact measurable_const.mul (P.ψ.continuous.measurable.comp (by fun_prop))

/-- Genuine scaling law for the actual one-dimensional Fourier transform,
with the physical kernel r^{-1} ψ(t/r). -/
lemma actualSmoothKernel_fourier (P : ActualPositiveBandlimitedKernel) {r : ℝ} (hr : 0<r) (s : ℝ) :
    𝓕 (actualSmoothKernel P r) s=𝓕 (P.ψ:ℝ→ℂ) (r*s) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,Real.fourierIntegral_real_eq_integral_exp_smul]
  let g (t : ℝ) := Complex.exp (↑(-2*Real.pi*t*(r*s))*Complex.I)*P.ψ t
  have H : (fun t : ℝ=>Complex.exp (↑(-2*Real.pi*t*s)*Complex.I) • actualSmoothKernel P r t)=
      fun t=>(r:ℂ)⁻¹*g (t/r) := by
    funext t
    unfold actualSmoothKernel g
    rw [smul_eq_mul]
    have E : -2*Real.pi*(t/r)*(r*s)=-2*Real.pi*t*s := by field_simp <;> ring
    rw [E]
    ring
  rw [H,integral_const_mul,Measure.integral_comp_div,abs_of_pos hr,Complex.real_smul]
  change (r:ℂ)⁻¹*((r:ℂ)*∫ y,g y)=(∫ t,g t)
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hr.ne'),one_mul]

/-- The true Schwartz averaging kernel is pointwise dominated by the
already verified physical Poisson envelope uniformly over all radii. -/
theorem actualSmoothKernel_poissonEnvelope (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ r : ℝ,0<r→∀ t,‖actualSmoothKernel P r t‖≤K*poissonEnvelope r t := by
  let S₀ := SchwartzMap.seminorm ℝ 0 0 P.ψ
  let S₂ := SchwartzMap.seminorm ℝ 2 0 P.ψ
  let K := 1+S₀+S₂
  have hS₀ : 0≤S₀ := apply_nonneg _ _
  have hS₂ : 0≤S₂ := apply_nonneg _ _
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro r hr t
  have H₀ := SchwartzMap.norm_le_seminorm ℝ P.ψ (t/r)
  have H₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ P.ψ 2 (t/r)
  have H : ‖P.ψ (t/r)‖*(1+(t/r)^2)≤K := by
    rw [Real.norm_eq_abs,sq_abs] at H₂
    unfold K S₀ S₂
    linarith [show ‖P.ψ (t/r)‖*(1+(t/r)^2)= ‖P.ψ (t/r)‖+(t/r)^2*‖P.ψ (t/r)‖ by ring]
  have H' : ‖P.ψ (t/r)‖*(r^2+t^2)≤K*r^2 := by
    calc
      _ = (‖P.ψ (t/r)‖*(1+(t/r)^2))*r^2 := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H (sq_nonneg _)
  unfold actualSmoothKernel poissonEnvelope
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  rw [← div_eq_inv_mul,← mul_div_assoc]
  apply (div_le_div_iff₀ hr (by positivity : 0<r^2+t^2)).mpr
  simpa only [mul_assoc,pow_two] using H'

/-- Genuine physical smooth convolution equals the actual completed
Fourier multiplier on every L² input. -/
theorem actualSmoothMultiplier_eq_physical {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (v : DVec n) (r : ℝ) (hr : 0<r) (u : ActualL2 n) :
    (actualFourierMultiplier (actualSmoothSymbol P v r) u:DVec n→ℂ)=ᵐ[volume]
      actualLineConv v (actualSmoothKernel P r) u := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  have H := lineConvSymbol_scaled_ae v r hr (actualSmoothKernel_measurable P r)
    (actualSmoothKernel_integrable P hr) K hK (hB r hr) u
  have hEq : actualFourierMultiplier (actualSmoothSymbol P v r) u=
      actualFourierMultiplier (lineConvSymbol v (actualSmoothKernel P r) (actualSmoothKernel_integrable P hr)) u := by
    apply actualFourierMultiplier_congr
    intro ξ
    change 𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)=𝓕 (actualSmoothKernel P r) (inner ℝ v ξ)
    rw [actualSmoothKernel_fourier P hr,real_inner_comm v ξ]
  rw [hEq]
  exact H

def actualSymbolProduct {n : ℕ} (m₁ m₂ : ActualSymbol n) : ActualSymbol n where
  m ξ := m₁.m ξ*m₂.m ξ
  C := m₁.C*m₂.C
  measurable := m₁.measurable.mul m₂.measurable
  bound ξ := by rw [norm_mul]; exact mul_le_mul (m₁.bound ξ) (m₂.bound ξ) (norm_nonneg _) m₁.C_nonneg

lemma actualFourierMultiplier_product {n : ℕ} (m₁ m₂ : ActualSymbol n) (u : ActualL2 n) :
    actualFourierMultiplier (actualSymbolProduct m₁ m₂) u=
      actualFourierMultiplier m₁ (actualFourierMultiplier m₂ u) := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualSymbolProduct m₁ m₂) u,
    actualFourierMultiplier_freq_ae m₁ (actualFourierMultiplier m₂ u),
    actualFourierMultiplier_freq_ae m₂ u] with ξ h1 h2 h3
  rw [h1,h2,h3]
  exact mul_assoc _ _ _

/-- Actual positive telescope locality on the whole Fourier complement. -/
theorem actualSmoothLow_projection_identity {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1) (hδs : δ≤s)
    (hball : Metric.ball y s⊆interior C) (u : ActualL2 (d+1)) :
    actualFourierMultiplier (actualSmoothSymbol P (actualChartDirection y) r)
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u)=
    actualFourierMultiplier (actualSmoothLowSymbol P χ y r δ)
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u) := by
  rw [← actualFourierProjection_complement]
  exact actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open C).measurableSet
    (Eventually.of_forall (fun ξ hξ=>actualSmoothLow_off_cross P χ hr hy hδ0 hδ1 hδs hball ξ hξ)) u

/-- Exact paper (5.3) truncated-Hilbert local identity: actual
A_{v,r}H_v agrees with actual L_{C,v,r}H_w on the original common
Fourier residual. Both actual signs and the smooth high cone are used;
there is only one fixed Hilbert transform in the local argument. -/
theorem actualSmoothHilbert_projection_identity {d : ℕ}
    (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y w : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1) (hδs : δ≤s)
    (hball : Metric.ball y s⊆interior C)
    (hy' : y∈closure (interior C)) (hw : w∈closure (interior C)) (u : ActualL2 (d+1)) :
    actualFourierMultiplier (actualSymbolProduct (actualSmoothSymbol P (actualChartDirection y) r)
      (actualHilbertSymbol (actualChartDirection y)))
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u)=
    actualFourierMultiplier (actualSymbolProduct (actualSmoothLowSymbol P χ y r δ)
      (actualHilbertSymbol (actualChartDirection w)))
      (u-actualFourierProjection (actualCrossMask C) (actualCrossMask_open C).measurableSet u) := by
  rw [← actualFourierProjection_complement]
  apply actualMultiplier_eq_on_complement _ _ _ (actualCrossMask_open C).measurableSet
  filter_upwards [actual_inner_ne_zero_ae (actualChartDirection_nonzero y),
    actual_inner_ne_zero_ae (actualChartDirection_nonzero w)] with ξ h1 h2 hcross
  have hs := actualSignSymbol_eq_off_cross hy' hw hcross
    (by simpa only [actualChartEval_eq_inner] using h1)
    (by simpa only [actualChartEval_eq_inner] using h2)
  have hs' : (actualHilbertSymbol (actualChartDirection y)).m ξ=(actualHilbertSymbol (actualChartDirection w)).m ξ := by
    simpa [actualSignSymbol,actualHilbertSymbol,actualChartEval_eq_inner] using hs
  change _*_=_*_
  rw [hs',actualSmoothLow_off_cross P χ hr hy hδ0 hδ1 hδs hball ξ hcross]

end
end R411
