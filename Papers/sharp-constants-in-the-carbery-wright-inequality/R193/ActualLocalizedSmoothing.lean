import R193.ActualDensityDilation1D

/-! A genuine compactly supported tent convolution of an arbitrary
finite-dimensional log-concave law with a real affine coordinate. It
does not assume that the source has a density or is atom-free. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

def tentRaw (ε : ℝ) (x : ℝ) : ℝ := max (ε-|x|) 0

def tentNormalization (ε : ℝ) : ℝ := ∫ x : ℝ,tentRaw ε x

def normalizedTent (ε : ℝ) (x : ℝ) : ℝ := tentRaw ε x /tentNormalization ε

theorem tentRaw_continuous (ε : ℝ) : Continuous (tentRaw ε) :=
  (continuous_const.sub continuous_id.abs).max continuous_const

theorem tentRaw_compactSupport {ε : ℝ} (hε : 0<ε) : HasCompactSupport (tentRaw ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= -ε) (b:=ε))
  intro x hx
  have hn : tentRaw ε x≠0 := hx
  have h : |x|<ε := by
    by_contra! h'
    exact hn (max_eq_right (sub_nonpos.mpr h'))
  exact abs_le.mp h.le

theorem tentNormalization_pos {ε : ℝ} (hε : 0<ε) : 0<tentNormalization ε := by
  unfold tentNormalization
  apply (tentRaw_continuous ε).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (tentRaw_compactSupport hε) (fun _=>le_max_right _ _) (x:=0)
  simp [tentRaw,max_eq_left hε.le,hε.ne']

theorem normalizedTent_nonneg {ε : ℝ} (hε : 0<ε) (x : ℝ) :
    0≤normalizedTent ε x := div_nonneg (le_max_right _ _) (tentNormalization_pos hε).le

theorem normalizedTent_continuous (ε : ℝ) : Continuous (normalizedTent ε) :=
  (tentRaw_continuous ε).div_const _

theorem normalizedTent_bound {ε : ℝ} (hε : 0<ε) (x : ℝ) :
    normalizedTent ε x≤ε/tentNormalization ε := by
  apply div_le_div_of_nonneg_right _ (tentNormalization_pos hε).le
  exact max_le (by linarith [abs_nonneg x]) hε.le

theorem normalizedTent_zero_outside {ε : ℝ} (hε : 0<ε) {x : ℝ} (hx : ε≤|x|) :
    normalizedTent ε x=0 := by
  rw [normalizedTent,tentRaw,max_eq_right (sub_nonpos.mpr hx),zero_div]

theorem normalizedTent_integrable {ε : ℝ} (hε : 0<ε) : Integrable (normalizedTent ε) := by
  exact ((tentRaw_continuous ε).integrable_of_hasCompactSupport (tentRaw_compactSupport hε)).div_const _

theorem normalizedTent_integral {ε : ℝ} (hε : 0<ε) : ∫ x : ℝ,normalizedTent ε x=1 := by
  unfold normalizedTent
  rw [integral_div]
  exact div_self (tentNormalization_pos hε).ne'

theorem normalizedTent_lintegral {ε : ℝ} (hε : 0<ε) :
    ∫⁻ x : ℝ,ENNReal.ofReal (normalizedTent ε x)=1 := by
  rw [←ofReal_integral_eq_lintegral_ofReal (normalizedTent_integrable hε)
    (ae_of_all _ (normalizedTent_nonneg hε)),normalizedTent_integral hε,ENNReal.ofReal_one]

theorem normalizedTent_logConcave {ε : ℝ} (hε : 0<ε) : LogConcaveDensity1D (normalizedTent ε) := by
  intro x y s hs hs1
  let p := normalizedTent ε
  have hn := normalizedTent_nonneg hε
  by_cases hx : p x=0
  · change (p x)^(1-s)*(p y)^s≤p _
    rw [hx,Real.zero_rpow (by linarith : 1-s≠0),zero_mul]
    exact hn _
  by_cases hy : p y=0
  · change (p x)^(1-s)*(p y)^s≤p _
    rw [hy,Real.zero_rpow hs.ne',mul_zero]
    exact hn _
  have hxp : |x|<ε := by
    apply lt_of_not_ge
    exact fun H=>hx (normalizedTent_zero_outside hε H)
  have hyp : |y|<ε := by
    apply lt_of_not_ge
    exact fun H=>hy (normalizedTent_zero_outside hε H)
  have hnorm := tentNormalization_pos hε
  have H := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hs1.le) hs.le
    (hn x) (hn y) (show 1-s+s=1 by ring)
  apply H.trans
  change (1-s)*p x+s*p y≤p ((1-s)*x+s*y)
  have he : (1-s)*p x+s*p y=
      (((1-s)*(ε-|x|)+s*(ε-|y|))/tentNormalization ε) := by
    unfold p normalizedTent tentRaw
    rw [max_eq_left (sub_nonneg.mpr hxp.le),max_eq_left (sub_nonneg.mpr hyp.le)]
    ring
  rw [he]
  apply div_le_div_of_nonneg_right _ hnorm.le
  apply le_trans _ (le_max_left _ _)
  have habs := abs_add_le ((1-s)*x) (s*y)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs1.le),abs_of_nonneg hs.le] at habs
  nlinarith

def smoothedCoordinateDensity {n : ℕ} (μ : Measure (RealCoords n))
    (c : RealCoords n→ℝ) (ε : ℝ) (t : ℝ) : ℝ :=
  ∫ x, normalizedTent ε (t-c x) ∂μ

theorem smoothedCoordinate_integrable {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    Integrable (fun x=>normalizedTent ε (t-c x)) μ :=
  (integrable_const (ε/tentNormalization ε)).mono'
    ((normalizedTent_continuous ε).comp (continuous_const.sub hc)).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (normalizedTent_nonneg hε _)]; exact normalizedTent_bound hε _)

theorem smoothedCoordinateDensity_nonneg {n : ℕ} (μ : Measure (RealCoords n))
    (c : RealCoords n→ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ t,0≤smoothedCoordinateDensity μ c ε t := fun t=>integral_nonneg (fun x=>normalizedTent_nonneg hε _)

theorem smoothedCoordinateDensity_bound {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    smoothedCoordinateDensity μ c ε t≤ε/tentNormalization ε := by
  have H := integral_mono (smoothedCoordinate_integrable hc hε t)
    (integrable_const (μ:=μ) (ε/tentNormalization ε))
    (fun x=>normalizedTent_bound hε _)
  simpa [smoothedCoordinateDensity,integral_const,measureReal_univ_eq_one] using H

theorem smoothedCoordinateDensity_continuous {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0<ε) :
    Continuous (smoothedCoordinateDensity μ c ε) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (l:=𝓝 t) (bound:=fun _=>ε/tentNormalization ε)
  · exact Eventually.of_forall fun s=>((normalizedTent_continuous ε).comp (continuous_const.sub hc)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro s
    exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (normalizedTent_nonneg hε _)]; exact normalizedTent_bound hε _
  · exact integrable_const _
  · apply ae_of_all
    intro x
    exact ((normalizedTent_continuous ε).comp (continuous_id.sub continuous_const)).continuousAt.tendsto

theorem smoothedCoordinateDensity_ofReal {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0<ε) (t : ℝ) :
    ENNReal.ofReal (smoothedCoordinateDensity μ c ε t)=∫⁻ x,ENNReal.ofReal (normalizedTent ε (t-c x)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (smoothedCoordinate_integrable hc hε t)
    (ae_of_all _ fun x=>normalizedTent_nonneg hε _)

theorem smoothedCoordinateDensity_logConcave {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c) {ε : ℝ} (hε : 0<ε) :
    LogConcaveDensity1D (smoothedCoordinateDensity μ c ε) := by
  intro t u s hs hs1
  let p:=smoothedCoordinateDensity μ c ε
  have hn := smoothedCoordinateDensity_nonneg μ c hε
  let f : RealCoords n→ℝ≥0∞ := fun x=>ENNReal.ofReal (normalizedTent ε (t-c x))
  let g : RealCoords n→ℝ≥0∞ := fun x=>ENNReal.ofReal (normalizedTent ε (u-c x))
  let h : RealCoords n→ℝ≥0∞ := fun x=>ENNReal.ofReal (normalizedTent ε ((1-s)*t+s*u-c x))
  have hF : ∀ v : ℝ,Measurable (fun x : RealCoords n=>ENNReal.ofReal (normalizedTent ε (v-c x))) :=
    fun v=>((normalizedTent_continuous ε).comp (continuous_const.sub hc)).measurable.ennreal_ofReal
  have H := actual_logconcave_PL_finite hμ (sub_pos.mpr hs1) hs (show 1-s+s=1 by ring)
    (hF t) (hF u) (hF ((1-s)*t+s*u)) (fun _=>ENNReal.ofReal_ne_top)
    (fun _=>ENNReal.ofReal_ne_top) (fun _=>ENNReal.ofReal_ne_top) (fun x y=>?_ )
  · rw [←smoothedCoordinateDensity_ofReal hc hε,←smoothedCoordinateDensity_ofReal hc hε,
      ←smoothedCoordinateDensity_ofReal hc hε,
      ENNReal.ofReal_rpow_of_nonneg (hn _) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (hn _) hs.le,
      ←ENNReal.ofReal_mul (Real.rpow_nonneg (hn _) _)] at H
    exact (ENNReal.ofReal_le_ofReal_iff (hn _)).1 H
  · change ENNReal.ofReal (normalizedTent ε (t-c x))^(1-s)*
      ENNReal.ofReal (normalizedTent ε (u-c y))^s≤
      ENNReal.ofReal (normalizedTent ε ((1-s)*t+s*u-c ((1-s)•x+s•y)))
    rw [ENNReal.ofReal_rpow_of_nonneg (normalizedTent_nonneg hε _) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (normalizedTent_nonneg hε _) hs.le,
      ←ENNReal.ofReal_mul (Real.rpow_nonneg (normalizedTent_nonneg hε _) _),hAff]
    apply ENNReal.ofReal_le_ofReal
    have H := normalizedTent_logConcave hε (t-c x) (u-c y) s hs hs1
    convert H using 2 <;> ring

theorem smoothedCoordinateDensity_probability {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0<ε) :
    IsProbabilityMeasure (realDensityLaw (smoothedCoordinateDensity μ c ε)) := by
  constructor
  rw [realDensityLaw_apply (smoothedCoordinateDensity_continuous hc hε).measurable MeasurableSet.univ,
    setLIntegral_univ]
  simp_rw [smoothedCoordinateDensity_ofReal hc hε]
  rw [lintegral_lintegral_swap]
  · have H : ∀ x : RealCoords n, (∫⁻ t : ℝ,ENNReal.ofReal (normalizedTent ε (t-c x)))=1 := by
      intro x
      exact ((measurePreserving_sub_right (volume:Measure ℝ) (c x)).lintegral_comp
        (normalizedTent_continuous ε).measurable.ennreal_ofReal).trans (normalizedTent_lintegral hε)
    simp_rw [H,lintegral_const,measure_univ, mul_one]
  · exact (((normalizedTent_continuous ε).comp
      (continuous_fst.sub (hc.comp continuous_snd))).measurable.ennreal_ofReal).aemeasurable

theorem smoothedCoordinateDensity_compact_levels {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0<ε)
    {R : ℝ} (hR : ∀ᵐ x ∂μ, |c x|≤R) :
    ∀ r>0, IsCompact (densityLevel (smoothedCoordinateDensity μ c ε) r) := by
  intro r hr
  have H : ∀ t, R+ε< |t|→smoothedCoordinateDensity μ c ε t=0 := by
    intro t ht
    have he : (fun x=>normalizedTent ε (t-c x))=ᵐ[μ] (fun _=>0) := by
      filter_upwards [hR] with x hx
      apply normalizedTent_zero_outside hε
      have H' : |t|≤|t-c x|+|c x| := by simpa using abs_add_le (t-c x) (c x)
      linarith
    unfold smoothedCoordinateDensity
    rw [integral_congr_ae he,integral_zero]
  apply (isCompact_Icc (a:= -(R+ε)) (b:=R+ε)).of_isClosed_subset
    (isClosed_le continuous_const (smoothedCoordinateDensity_continuous hc hε))
  intro t ht
  apply abs_le.mp
  apply le_of_not_gt
  intro ht'
  have hz := H t ht'
  change r≤smoothedCoordinateDensity μ c ε t at ht
  rw [hz] at ht
  linarith

/-- Actual mass is preserved under a true ε-thickening of the affine
coordinate, regardless of atoms and without using convergence in law. -/
theorem smoothedCoordinateDensity_preserves_mass {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0<ε)
    {A : Set (RealCoords n)} (hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B)
    (hcontained : ∀ x∈A, Icc (c x-ε) (c x+ε)⊆B) :
    μ A≤realDensityLaw (smoothedCoordinateDensity μ c ε) B := by
  rw [realDensityLaw_apply (smoothedCoordinateDensity_continuous hc hε).measurable hB]
  simp_rw [smoothedCoordinateDensity_ofReal hc hε]
  rw [lintegral_lintegral_swap]
  · have he : μ A=∫⁻ x, A.indicator (fun _=>1:RealCoords n→ℝ≥0∞) x ∂μ := by
      rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
    rw [he]
    apply lintegral_mono
    intro x
    by_cases hx : x∈A
    · rw [indicator_of_mem hx]
      have H : (∫⁻ t in B,ENNReal.ofReal (normalizedTent ε (t-c x)))=
          ∫⁻ t : ℝ,ENNReal.ofReal (normalizedTent ε (t-c x)) := by
        rw [←lintegral_indicator hB]
        apply lintegral_congr
        intro t
        by_cases ht : t∈B
        · exact indicator_of_mem ht _
        · rw [indicator_of_notMem ht,normalizedTent_zero_outside hε _,ENNReal.ofReal_zero]
          apply le_of_not_gt
          intro ht'
          have H := abs_lt.mp ht'
          apply ht
          exact hcontained x hx ⟨by linarith [H.1],by linarith [H.2]⟩
      change 1≤∫⁻ t in B,ENNReal.ofReal (normalizedTent ε (t-c x))
      rw [H,(measurePreserving_sub_right (volume:Measure ℝ) (c x)).lintegral_comp
        (normalizedTent_continuous ε).measurable.ennreal_ofReal,normalizedTent_lintegral hε]
    · rw [indicator_of_notMem hx]
      exact bot_le
  · exact (((normalizedTent_continuous ε).comp
      (continuous_fst.sub (hc.comp continuous_snd))).measurable.ennreal_ofReal).aemeasurable


end
end R193.Actual
