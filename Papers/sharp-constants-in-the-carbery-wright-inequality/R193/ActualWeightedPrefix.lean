import R193.ActualLogConcaveRestriction

/-! One-dimensional weighted prefix inequality for arbitrary continuous
monotone densities, proved on genuine Lebesgue intervals and withDensity
measures. This is an intermediate kernel for general log-concave dilation,
not a full log-concave dilation theorem. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 3000000

def realDensityLaw (w : ℝ→ℝ) : Measure ℝ :=
  volume.withDensity (fun x=>ENNReal.ofReal (w x))

theorem realDensityLaw_apply {w : ℝ→ℝ} (hw : Measurable w)
    {A : Set ℝ} (hA : MeasurableSet A) :
    realDensityLaw w A=∫⁻ x in A, ENNReal.ofReal (w x) := by
  rw [realDensityLaw,withDensity_apply _ hA]

theorem densityLaw_layercake {w : ℝ→ℝ} (hw : Measurable w)
    (hn : ∀ x, 0≤w x) {A : Set ℝ} (hA : MeasurableSet A) :
    realDensityLaw w A=∫⁻ t in Ioi (0:ℝ), volume (A∩{x | t≤w x}) := by
  rw [realDensityLaw_apply hw hA,lintegral_eq_lintegral_meas_le _
    (ae_of_all _ hn) hw.aemeasurable]
  apply lintegral_congr
  intro t
  rw [Measure.restrict_apply (measurableSet_le measurable_const hw),inter_comm]

theorem continuous_antitone_level_prefix {w : ℝ→ℝ} (hw : Continuous w)
    {a b t : ℝ} (hab : a≤b) (hwmono : AntitoneOn w (Icc a b)) :
    ∃ y∈Icc a b, Ioc a b∩{x | t≤w x}=Ioc a y := by
  let S := Icc a b∩{x | t≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hw)
  by_cases hSnon : S.Nonempty
  · obtain ⟨y,hy,hymax⟩ := hS.exists_isMaxOn hSnon continuous_id.continuousOn
    refine ⟨y,hy.1,?_⟩
    ext x
    constructor
    · rintro ⟨hx,hxt⟩
      exact ⟨hx.1,hymax ⟨⟨hx.1.le,hx.2⟩,hxt⟩⟩
    · intro hx
      have hx' : x∈Icc a b := ⟨hx.1.le,hx.2.trans hy.1.2⟩
      exact ⟨⟨hx.1,hx'.2⟩,hy.2.trans (hwmono hx' hy.1 hx.2)⟩
  · refine ⟨a,⟨le_rfl,hab⟩,?_⟩
    have hzero : Ioc a b∩{x | t≤w x}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hxt⟩
      exact hSnon ⟨x,⟨hx.1.le,hx.2⟩,hxt⟩
    rw [hzero,Ioc_self]

/-- True mass comparison of source and actual dilation in any bounded
right interval starting at a nondilated point, for all nonnegative
continuous antitone weights (no global integrability assumption). -/
theorem actual_weighted_prefix_right {F : Set ℝ} (hF : IsCompact F)
    {w : ℝ→ℝ} (hw : Continuous w) (hn : ∀ x, 0≤w x)
    {T a b : ℝ} (hT : 1<T) (ha : a∉realDilation F T) (hab : a≤b)
    (hwmono : AntitoneOn w (Icc a b)) :
    ENNReal.ofReal T * realDensityLaw w (F∩Ioc a b)≤
      realDensityLaw w (realDilation F T∩Ioc a b) := by
  let D := realDilation F T
  have hD : IsOpen D := actual_realDilation_open hF (by linarith)
  rw [densityLaw_layercake hw.measurable hn (hF.measurableSet.inter measurableSet_Ioc),
    densityLaw_layercake hw.measurable hn (hD.measurableSet.inter measurableSet_Ioc),
    ←lintegral_const_mul' (ENNReal.ofReal T) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  obtain ⟨y,hy,he⟩ := continuous_antitone_level_prefix hw hab hwmono (t:=t)
  change ENNReal.ofReal T * volume ((F∩Ioc a b)∩{x | t≤w x})≤volume ((D∩Ioc a b)∩{x | t≤w x})
  rw [inter_assoc,he,inter_assoc,he]
  have H := realDilation_tail_prefix hF hT ha (y:=y)
  rw [inter_assoc,inter_assoc,show Ioi a∩Iic y=Ioc a y by rfl] at H
  have hfinF : volume (F∩Ioc a y)≠⊤ :=
    (measure_lt_top_of_subset inter_subset_right (by simp : volume (Ioc a y)≠⊤)).ne
  have hfinD : volume (D∩Ioc a y)≠⊤ :=
    (measure_lt_top_of_subset inter_subset_right (by simp : volume (Ioc a y)≠⊤)).ne
  have H' := ENNReal.ofReal_le_ofReal H
  rw [ENNReal.ofReal_mul (show 0≤T by linarith),
    measureReal_def,measureReal_def,ENNReal.ofReal_toReal hfinF,ENNReal.ofReal_toReal hfinD] at H'
  exact H'

theorem realDilation_suffix_volume {F : Set ℝ} (hF : IsCompact F)
    {T c y : ℝ} (hT : 1<T) (hc : c∉realDilation F T) (hyc : y≤c) :
    T*volume.real (F∩Icc y c) ≤ volume.real (realDilation F T∩Icc y c) := by
  let G := F∩Icc y c
  have hG : IsCompact G := hF.inter_right isClosed_Icc
  have hsub : realDilation G T⊆realDilation F T := realDilation_mono hF inter_subset_left (by linarith)
  have hfrac : T*volume.real G≤c-y := by
    rcases eq_or_lt_of_le hyc with rfl|hyc'
    · have hzero : volume.real G=0 := measureReal_mono_null (μ:=volume) (s₂:={y})
        (fun x hx=>mem_singleton_iff.mpr (le_antisymm hx.2.2 hx.2.1)) (by simp [measureReal_def]) (by simp)
      simp [hzero]
    · by_contra! h
      exact hc ⟨y,c,hyc',right_mem_Icc.mpr hyc,h⟩
  have H := actual_uniform_volume_dilation hG inter_subset_right hyc hT
  rw [max_eq_left (sub_nonneg.mpr hfrac)] at H
  have hrecv : volume.real (Icc y c∩(realDilation F T)ᶜ)≤c-y-T*volume.real G := by
    exact (measureReal_mono (μ:=volume) (inter_subset_inter_right _ (compl_subset_compl.mpr hsub))
      (isCompact_Icc.inter_right (actual_realDilation_open hG (by linarith)).isClosed_compl).measure_ne_top).trans H
  have hsum : volume.real (realDilation F T∩Icc y c)+volume.real (Icc y c∩(realDilation F T)ᶜ)=c-y := by
    rw [inter_comm (realDilation F T)]
    have h := measureReal_inter_add_diff (μ:=volume) (s:=Icc y c)
      (actual_realDilation_open hF (T:=T) (by linarith)).measurableSet isCompact_Icc.measure_ne_top
    rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hyc)] at h
    exact h
  linarith

theorem realDilation_suffix_Ico {F : Set ℝ} (hF : IsCompact F)
    {T c y : ℝ} (hT : 1<T) (hc : c∉realDilation F T) (hyc : y≤c) :
    T*volume.real (F∩Ico y c)≤volume.real (realDilation F T∩Ico y c) := by
  have heq : ∀ (A : Set ℝ), volume.real (A∩Ico y c)=volume.real (A∩Icc y c) := by
    intro A
    have he : A∩Ico y c=(A∩Icc y c)\{c} := by
      ext x
      constructor
      · rintro ⟨hx,hyx,hxc⟩
        exact ⟨⟨hx,hyx,hxc.le⟩,fun h=>ne_of_lt hxc h⟩
      · rintro ⟨⟨hx,hyx,hxc⟩,hne⟩
        exact ⟨hx,hyx,lt_of_le_of_ne hxc hne⟩
    rw [he,measureReal_diff_null (μ:=volume) (s₁:=A∩Icc y c) (s₂:={c}) (by simp [measureReal_def]) (by simp)]
  rw [heq,heq]
  exact realDilation_suffix_volume hF hT hc hyc

theorem continuous_monotone_level_suffix {w : ℝ→ℝ} (hw : Continuous w)
    {a b t : ℝ} (hab : a≤b) (hwmono : MonotoneOn w (Icc a b)) :
    ∃ y∈Icc a b, Ico a b∩{x | t≤w x}=Ico y b := by
  let S := Icc a b∩{x | t≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hw)
  by_cases hSnon : S.Nonempty
  · obtain ⟨y,hy,hymin⟩ := hS.exists_isMinOn hSnon continuous_id.continuousOn
    refine ⟨y,hy.1,?_⟩
    ext x
    constructor
    · rintro ⟨hx,hxt⟩
      exact ⟨hymin ⟨⟨hx.1,hx.2.le⟩,hxt⟩,hx.2⟩
    · intro hx
      have hx' : x∈Icc a b := ⟨hy.1.1.trans hx.1,hx.2.le⟩
      exact ⟨⟨hx'.1,hx.2⟩,hy.2.trans (hwmono hy.1 hx' hx.1)⟩
  · refine ⟨b,⟨hab,le_rfl⟩,?_⟩
    have hzero : Ico a b∩{x | t≤w x}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hxt⟩
      exact hSnon ⟨x,⟨hx.1,hx.2.le⟩,hxt⟩
    rw [hzero,Ico_self]

theorem actual_weighted_suffix_left {F : Set ℝ} (hF : IsCompact F)
    {w : ℝ→ℝ} (hw : Continuous w) (hn : ∀ x, 0≤w x)
    {T a b : ℝ} (hT : 1<T) (hb : b∉realDilation F T) (hab : a≤b)
    (hwmono : MonotoneOn w (Icc a b)) :
    ENNReal.ofReal T * realDensityLaw w (F∩Ico a b)≤
      realDensityLaw w (realDilation F T∩Ico a b) := by
  let D := realDilation F T
  have hD : IsOpen D := actual_realDilation_open hF (by linarith)
  rw [densityLaw_layercake hw.measurable hn (hF.measurableSet.inter measurableSet_Ico),
    densityLaw_layercake hw.measurable hn (hD.measurableSet.inter measurableSet_Ico),
    ←lintegral_const_mul' (ENNReal.ofReal T) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  obtain ⟨y,hy,he⟩ := continuous_monotone_level_suffix hw hab hwmono (t:=t)
  change ENNReal.ofReal T * volume ((F∩Ico a b)∩{x | t≤w x})≤volume ((D∩Ico a b)∩{x | t≤w x})
  rw [inter_assoc,he,inter_assoc,he]
  have H := realDilation_suffix_Ico hF hT hb hy.2
  have hfinF : volume (F∩Ico y b)≠⊤ :=
    (measure_lt_top_of_subset inter_subset_right (by simp : volume (Ico y b)≠⊤)).ne
  have hfinD : volume (D∩Ico y b)≠⊤ :=
    (measure_lt_top_of_subset inter_subset_right (by simp : volume (Ico y b)≠⊤)).ne
  have H' := ENNReal.ofReal_le_ofReal H
  rw [ENNReal.ofReal_mul (show 0≤T by linarith),
    measureReal_def,measureReal_def,ENNReal.ofReal_toReal hfinF,ENNReal.ofReal_toReal hfinD] at H'
  exact H'


end
end R193.Actual
