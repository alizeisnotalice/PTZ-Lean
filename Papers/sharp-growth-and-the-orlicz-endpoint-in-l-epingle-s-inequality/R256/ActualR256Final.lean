import R256.ActualWeightRepresentative
import R256.ActualR256NormStatements

/-! Original R256 v4 Theorems growth and endpoint, actual arbitrary
discrete filtered probability space (indeed finite measure), separable
real or complex Hilbert space, a.e. positive finite weights, exact A_p
power, critical and r-variation, actual weak-L1 norm. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]

theorem actualCriticalStrongFactor_finite (p:ℝ) (hp:1<p) :
    actualCriticalStrongFactor p 1≠⊤ := by
  have hp0 : 0<p := by linarith
  have hpp : 0<p/(p-1) := div_pos hp0 (sub_pos.mpr hp)
  unfold actualCriticalStrongFactor actualSparseFactor
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/p) ENNReal.ofReal_ne_top))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0≤1/(p/(p-1))) ENNReal.ofReal_ne_top))

def actualR256Cp (p:ℝ) : ℝ := (actualCriticalStrongFactor p 1).toReal

theorem actualR256Cp_eq (p:ℝ) (hp:1<p) : ENNReal.ofReal (actualR256Cp p)=actualCriticalStrongFactor p 1 :=
  ENNReal.ofReal_toReal (actualCriticalStrongFactor_finite p hp)

theorem actual_R256_input_LpNorm_eq {H:Type*} [NormedAddCommGroup H]
    (μ:Measure Ω) (f:Ω→H) {p:ℝ} (hp:0<p) :
    (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ)^(1/p)=eLpNorm f (ENNReal.ofReal p) μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by simpa using hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm_eq_enorm]

section RealHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_R256_endpoint_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p:ℝ} (hp:1<p)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p) := by
  let Q:=(actualAp p μ filt w).toReal
  have hQ : ENNReal.ofReal Q=actualAp p μ filt w := ENNReal.ofReal_toReal hAp
  have h := actual_weighted_critical_ae μ filt hp ENNReal.toReal_nonneg w hw hwp
    (le_of_eq hQ.symm) f hf hfLp
  have hpow : ENNReal.ofReal (Q^gammaP p)=(actualAp p μ filt w)^gammaP p := by
    exact (ENNReal.ofReal_rpow_of_nonneg (show 0≤Q from ENNReal.toReal_nonneg)
      (show 0≤gammaP p from zero_le_one.trans (le_max_left _ _))).symm.trans (congrArg (fun q:ℝ≥0∞=>q^gammaP p) hQ)
  rw [hpow,←actualR256Cp_eq p hp] at h
  exact h

theorem actual_R256_growth_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p r:ℝ} (hp:1<p) (hr:2<r)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p)) := by
  let Q:=(actualAp p μ filt w).toReal
  have hQ : ENNReal.ofReal Q=actualAp p μ filt w := ENNReal.ofReal_toReal hAp
  have h := actual_weighted_r_ae μ filt hr hp ENNReal.toReal_nonneg w hw hwp
    (le_of_eq hQ.symm) f hf hfLp
  have hpow : ENNReal.ofReal (Q^gammaP p)=(actualAp p μ filt w)^gammaP p := by
    exact (ENNReal.ofReal_rpow_of_nonneg (show 0≤Q from ENNReal.toReal_nonneg)
      (show 0≤gammaP p from zero_le_one.trans (le_max_left _ _))).symm.trans (congrArg (fun q:ℝ≥0∞=>q^gammaP p) hQ)
  rw [hpow,←actualR256Cp_eq p hp] at h
  exact h

theorem actual_R256_L1_norm_eq (μ:Measure Ω) (f:Ω→H) (hf:Integrable f μ) :
    ENNReal.ofReal (∫ x,‖f x‖ ∂μ)=eLpNorm f 1 μ := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall (fun _=>norm_nonneg _)),
    eLpNorm_one_eq_lintegral_enorm]
  simp_rw [ofReal_norm_eq_enorm]

theorem actual_R256_endpoint_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) :
    positiveWeakOne μ (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal actualCriticalWeakC*eLpNorm f 1 μ := by
  have h := actual_critical_weakNorm μ filt f hf
  have hC : 0≤actualCriticalWeakC := by unfold actualCriticalWeakC; linarith [binaryCriticalD_nonneg]
  rw [ENNReal.ofReal_mul hC,actual_R256_L1_norm_eq μ f hf] at h
  exact h

theorem actual_R256_growth_weak (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {r:ℝ} (hr:2<r) :
    positiveWeakOne μ (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r)*eLpNorm f 1 μ := by
  have h := actual_r_weakNorm μ filt f hf hr
  have hC : 0≤actualCriticalWeakC := by unfold actualCriticalWeakC; linarith [binaryCriticalD_nonneg]
  have hG : 0≤allGrowthC := by unfold allGrowthC; exact mul_nonneg endpointGrowthC_pos.le (zero_le_one.trans (le_max_left _ _))
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hG) (growthA_nonneg hr)),actual_R256_L1_norm_eq μ f hf] at h
  exact h
end RealHilbert

section ComplexHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_R256_complex_endpoint_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p:ℝ} (hp:1<p)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_endpoint_weighted μ filt hp w hw hwp hAp f hf hfLp

theorem actual_R256_complex_growth_weighted (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p r:ℝ} (hp:1<p) (hr:2<r)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≠⊤) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveStrongNorm p (μ.withDensity w) (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (allGrowthC*growthA r)*(ENNReal.ofReal (actualR256Cp p)*(actualAp p μ filt w)^gammaP p*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p)) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_growth_weighted μ filt hp hr w hw hwp hAp f hf hfLp

theorem actual_R256_complex_endpoint_weak (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:Integrable f μ) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveWeakOne μ (fun x=>variationLux orliczPsi (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal actualCriticalWeakC*eLpNorm f 1 μ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_endpoint_weak μ filt f hf

theorem actual_R256_complex_growth_weak (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:Integrable f μ) {r:ℝ} (hr:2<r) :
    letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    positiveWeakOne μ (fun x=>variationR r (actualConditionalPath μ filt f x))≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r)*eLpNorm f 1 μ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact actual_R256_growth_weak μ filt f hf hr
end ComplexHilbert
end
end R256.Actual
