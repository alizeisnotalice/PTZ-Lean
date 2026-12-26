import R193.ActualPrekopaLeindler
import Mathlib.MeasureTheory.Function.Jacobian

/-! Functional Prékopa–Leindler for actual compact-set log-concave
probabilities, via logarithmic layer-cake and the independently checked
one-dimensional Lebesgue theorem. This will support legitimate
log-concave weight perturbations in localization. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section

private theorem actual_lintegral_layer_finite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X→ℝ≥0∞} (hf : Measurable f) (hfinite : ∀ x, f x≠⊤) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0:ℝ), μ {x | ENNReal.ofReal t≤f x} := by
  have H := lintegral_eq_lintegral_meas_le μ
    (ae_of_all _ fun x=>(ENNReal.toReal_nonneg : 0≤(f x).toReal)) hf.ennreal_toReal.aemeasurable
  simp_rw [ENNReal.ofReal_toReal (hfinite _)] at H
  rw [H]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have heq : {x | t≤(f x).toReal}={x | ENNReal.ofReal t≤f x} := by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,←ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hfinite x),
      ENNReal.toReal_ofReal ht.le]
  rw [heq]

def logMassProfile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X→ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp t)*μ {x | ENNReal.ofReal (Real.exp t)≤f x}

theorem logMassProfile_measurable {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X→ℝ≥0∞) :
    Measurable (logMassProfile μ f) := by
  unfold logMassProfile
  apply Measurable.mul (by fun_prop)
  apply Antitone.measurable
  intro x y hxy
  exact measure_mono fun z hz=>
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hxy)).trans hz

theorem logMassProfile_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X→ℝ≥0∞} (hf : Measurable f) (hfinite : ∀ x, f x≠⊤) :
    (∫⁻ t, logMassProfile μ f t)=∫⁻ x, f x ∂μ := by
  rw [actual_lintegral_layer_finite μ hf hfinite]
  have hder : ∀ x∈(univ:Set ℝ), HasFDerivWithinAt Real.exp
      ((1:ℝ→L[ℝ]ℝ).smulRight (Real.exp x)) (univ:Set ℝ) x :=
    fun x _=>(Real.hasDerivAt_exp x).hasDerivWithinAt.hasFDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume:Measure ℝ) MeasurableSet.univ
    hder Real.exp_injective.injOn (fun t : ℝ=>μ {x | ENNReal.ofReal t≤f x})
  rw [image_univ,Real.range_exp,Measure.restrict_univ] at h
  simpa [logMassProfile,ContinuousLinearMap.det_one_smulRight,abs_of_pos (Real.exp_pos _)] using h.symm

theorem logConcave_measurable_mix_ennreal {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ) {A B C : Set (RealCoords n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (hC : a•A+b•B⊆C) : μ A^a*μ B^b≤μ C := by
  have h := logConcave_measurable_mix hμ hA hB hb (show b<1 by linarith)
    (show (1-b)•A+b•B⊆C by rwa [show 1-b=a by linarith])
  rw [show 1-b=a by linarith] at h
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha.le (measure_ne_top μ A))
    (ENNReal.rpow_ne_top_of_nonneg hb.le (measure_ne_top μ B))) (measure_ne_top μ C)).1
  rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←ENNReal.toReal_rpow]
  exact h

theorem actual_logconcave_PL_finite {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {f g h : RealCoords n→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfinF : ∀ x, f x≠⊤) (hfinG : ∀ x, g x≠⊤) (hfinH : ∀ x, h x≠⊤)
    (H : ∀ x y, f x^a*g y^b≤h (a•x+b•y)) :
    (∫⁻ x, f x ∂μ)^a*(∫⁻ x, g x ∂μ)^b≤∫⁻ x, h x ∂μ := by
  rw [←logMassProfile_integral μ hf hfinF,←logMassProfile_integral μ hg hfinG,
    ←logMassProfile_integral μ hh hfinH]
  refine actual_PL_real ha hb hab _ _ _ (logMassProfile_measurable μ _) (logMassProfile_measurable μ _)
    (logMassProfile_measurable μ _) fun t s=>?_
  let A := {x | ENNReal.ofReal (Real.exp t)≤f x}
  let B := {x | ENNReal.ofReal (Real.exp s)≤g x}
  let C := {x | ENNReal.ofReal (Real.exp (a*t+b*s))≤h x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hf
  have hB : MeasurableSet B := measurableSet_le measurable_const hg
  have he : ENNReal.ofReal (Real.exp t)^a*ENNReal.ofReal (Real.exp s)^b=
      ENNReal.ofReal (Real.exp (a*t+b*s)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ←ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
      Real.rpow_def_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp,Real.log_exp,←Real.exp_add]
    congr 2
    ring
  have hsub : a • A+b • B⊆C := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_smul_set.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_smul_set.mp hy
    change ENNReal.ofReal (Real.exp (a*t+b*s))≤h (a•u+b•v)
    rw [←he]
    exact (mul_le_mul' (ENNReal.rpow_le_rpow (show ENNReal.ofReal (Real.exp t)≤f u from hu) ha.le)
      (ENNReal.rpow_le_rpow (show ENNReal.ofReal (Real.exp s)≤g v from hv) hb.le)).trans (H u v)
  have hm := logConcave_measurable_mix_ennreal hμ hA hB ha hb hab hsub
  change (ENNReal.ofReal (Real.exp t)*μ A)^a*(ENNReal.ofReal (Real.exp s)*μ B)^b≤
    ENNReal.ofReal (Real.exp (a*t+b*s))*μ C
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le,mul_mul_mul_comm,he]
  exact mul_le_mul_left' hm _

/-- Actual finite log-concave density multiplication preserves
log-concavity of a true log-concave measure, not just of Lebesgue volume.
This explicit theorem is the weight-perturbation input used in geometric
localization. Finiteness is needed for the real-mass predicate. -/
theorem actual_logConcave_withDensity {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {w : RealCoords n→ℝ≥0∞} (hw : Measurable w) (hfinite : ∀ x, w x≠⊤)
    [IsFiniteMeasure (μ.withDensity w)]
    (hlog : ∀ a b : ℝ, 0<a → 0<b → a+b=1 →
      ∀ x y, w x^a*w y^b≤w (a•x+b•y)) : LogConcaveMeasure (μ.withDensity w) := by
  intro A B hA hB s hs hs1
  let C := (1-s)•A+s•B
  have hC : IsCompact C := (hA.smul (1-s)).add (hB.smul s)
  have h := actual_logconcave_PL_finite hμ (sub_pos.mpr hs1) hs (show 1-s+s=1 by ring)
    (hw.indicator hA.measurableSet) (hw.indicator hB.measurableSet) (hw.indicator hC.measurableSet)
    (show ∀ x, A.indicator w x≠⊤ from fun x=>by by_cases hx:x∈A <;> simp [hx,hfinite])
    (show ∀ x, B.indicator w x≠⊤ from fun x=>by by_cases hx:x∈B <;> simp [hx,hfinite])
    (show ∀ x, C.indicator w x≠⊤ from fun x=>by by_cases hx:x∈C <;> simp [hx,hfinite])
    (fun x y=>by
      by_cases hx:x∈A <;> by_cases hy:y∈B
      · have hz : (1-s)•x+s•y∈C := add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy)
        simpa [hx,hy,hz] using hlog (1-s) s (sub_pos.mpr hs1) hs (by ring) x y
      · simp [hx,hy,hs]
      · simp [hx,hy,sub_pos.mpr hs1]
      · simp [hx,hy,sub_pos.mpr hs1])
  rw [lintegral_indicator hA.measurableSet,lintegral_indicator hB.measurableSet,
    lintegral_indicator hC.measurableSet,←withDensity_apply w hA.measurableSet,
    ←withDensity_apply w hB.measurableSet,←withDensity_apply w hC.measurableSet] at h
  have hfinA : (μ.withDensity w A)^(1-s)≠⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _)
  have hfinB : (μ.withDensity w B)^s≠⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le (measure_ne_top _ _)
  have hr := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hfinA hfinB)
    (measure_ne_top (μ.withDensity w) C)).2 h
  rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←ENNReal.toReal_rpow] at hr
  exact hr

/-- A positive affine weight supported on an actual convex set is
pointwise log-concave, including when one operand lies outside. -/
theorem actual_affine_weight_logConcave {n : ℕ} {K : Set (RealCoords n)}
    (hK : Convex ℝ K) {f : RealCoords n→ℝ} (hAff : IsActualAffine f) (hpos : ∀ x∈K, 0≤f x) :
    ∀ a b : ℝ, 0<a → 0<b → a+b=1 → ∀ x y,
      (K.indicator (fun z=>ENNReal.ofReal (f z)) x)^a *
      (K.indicator (fun z=>ENNReal.ofReal (f z)) y)^b ≤
        K.indicator (fun z=>ENNReal.ofReal (f z)) (a•x+b•y) := by
  intro a b ha hb hab x y
  by_cases hx:x∈K <;> by_cases hy:y∈K
  · have hz := hK hx hy ha.le hb.le hab
    rw [indicator_of_mem hx,indicator_of_mem hy,indicator_of_mem hz]
    have hfx := hpos x hx
    have hfy := hpos y hy
    rw [ENNReal.ofReal_rpow_of_nonneg hfx ha.le,ENNReal.ofReal_rpow_of_nonneg hfy hb.le,
      ←ENNReal.ofReal_mul (Real.rpow_nonneg hfx _)]
    apply ENNReal.ofReal_le_ofReal
    rw [show f (a•x+b•y)=a*f x+b*f y by simpa [show 1-b=a by linarith] using hAff x y b]
    exact Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hfx hfy hab
  · simp [hx,hy,hb]
  · simp [hx,hy,ha]
  · simp [hx,hy,ha]

/-- True affine multiplicative perturbation on a compact convex support.
The normalization is explicit: callers must provide the actual probability
mass and the integrable/finite density instance. -/
theorem actual_affine_weighted_logConcave {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ) {K : Set (RealCoords n)}
    (hK : IsCompact K) (hKc : Convex ℝ K) {f : RealCoords n→ℝ}
    (hf : Continuous f) (hAff : IsActualAffine f) (hpos : ∀ x∈K,0≤f x)
    [IsFiniteMeasure (μ.withDensity (K.indicator (fun z=>ENNReal.ofReal (f z))))] :
    LogConcaveMeasure (μ.withDensity (K.indicator (fun z=>ENNReal.ofReal (f z)))) := by
  apply actual_logConcave_withDensity hμ (hf.measurable.ennreal_ofReal.indicator hK.measurableSet)
    (fun x=>by by_cases hx:x∈K <;> simp [hx])
  exact actual_affine_weight_logConcave hKc hAff hpos

end
end R193.Actual
