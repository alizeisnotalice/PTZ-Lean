import R193.ActualPowerRearrangement

/-! Closed-superlevel variant of the actual direct weighted prefix
and central budget. This includes compact cut densities with endpoint jumps.
The central clock is stated as a separate genuine density-measure inequality. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

theorem closed_antitone_level_prefix {w : ℝ→ℝ} 
    {a b t : ℝ} (hw : IsClosed {x | t≤w x}) (hab : a≤b) (hwmono : AntitoneOn w (Icc a b)) :
    ∃ y∈Icc a b, Ioc a b∩{x | t≤w x}=Ioc a y := by
  let S := Icc a b∩{x | t≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right hw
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

theorem actual_closed_weighted_prefix_right {F : Set ℝ} (hF : IsCompact F)
    {w : ℝ→ℝ} (hw : Measurable w) (hc : ∀ t>0,IsClosed {x | t≤w x}) (hn : ∀ x, 0≤w x)
    {T a b : ℝ} (hT : 1<T) (ha : a∉realDilation F T) (hab : a≤b)
    (hwmono : AntitoneOn w (Icc a b)) :
    ENNReal.ofReal T * realDensityLaw w (F∩Ioc a b)≤
      realDensityLaw w (realDilation F T∩Ioc a b) := by
  let D := realDilation F T
  have hD : IsOpen D := actual_realDilation_open hF (by linarith)
  rw [densityLaw_layercake hw hn (hF.measurableSet.inter measurableSet_Ioc),
    densityLaw_layercake hw hn (hD.measurableSet.inter measurableSet_Ioc),
    ←lintegral_const_mul' (ENNReal.ofReal T) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨y,hy,he⟩ := closed_antitone_level_prefix (hc t ht) hab hwmono (t:=t)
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

theorem closed_monotone_level_suffix {w : ℝ→ℝ} 
    {a b t : ℝ} (hw : IsClosed {x | t≤w x}) (hab : a≤b) (hwmono : MonotoneOn w (Icc a b)) :
    ∃ y∈Icc a b, Ico a b∩{x | t≤w x}=Ico y b := by
  let S := Icc a b∩{x | t≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right hw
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

theorem actual_closed_weighted_suffix_left {F : Set ℝ} (hF : IsCompact F)
    {w : ℝ→ℝ} (hw : Measurable w) (hc : ∀ t>0,IsClosed {x | t≤w x}) (hn : ∀ x, 0≤w x)
    {T a b : ℝ} (hT : 1<T) (hb : b∉realDilation F T) (hab : a≤b)
    (hwmono : MonotoneOn w (Icc a b)) :
    ENNReal.ofReal T * realDensityLaw w (F∩Ico a b)≤
      realDensityLaw w (realDilation F T∩Ico a b) := by
  let D := realDilation F T
  have hD : IsOpen D := actual_realDilation_open hF (by linarith)
  rw [densityLaw_layercake hw hn (hF.measurableSet.inter measurableSet_Ico),
    densityLaw_layercake hw hn (hD.measurableSet.inter measurableSet_Ico),
    ←lintegral_const_mul' (ENNReal.ofReal T) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨y,hy,he⟩ := closed_monotone_level_suffix (hc t ht) hab hwmono (t:=t)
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


theorem actual_central_density_budget_clock {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r))
    (hprob : realDensityLaw w univ=1)
    {F I J : Set ℝ} (hF : MeasurableSet F) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hJI : J⊆I) (hJf : volume J≠⊤)
    (htop : IsTopDensitySet w J) {h δ : ℝ} (hh : 0≤h) (hδ : 0<δ) (hδ1 : δ<1)
    (hJdensity : ∀ x∈J,h≤w x) (hOutside : ∀ x∈I\J,w x≤h)
    (hvol : volume (F∩J)≤ENNReal.ofReal (δ*volume.real J))
    (hclip : realDensityLaw (clippedDensity w h) (F∩I)≤
      ENNReal.ofReal δ*realDensityLaw (clippedDensity w h) I)
    {B : ℝ} (hpclock : (realDensityLaw (decreasingRearrangement w)).real (Ioc 0 (δ*volume.real J))≤B) :
    (realDensityLaw w).real (F∩I)≤δ*((realDensityLaw w).real I-(realDensityLaw w).real J)
      +B := by
  let μ := realDensityLaw w
  let q := decreasingRearrangement w
  let ν := realDensityLaw q
  let C := realDensityLaw (clippedDensity w h)
  let G := realDensityLaw (excessDensity w h)
  let CQ := realDensityLaw (clippedDensity q h)
  let GQ := realDensityLaw (excessDensity q h)
  let L := volume.real J
  let P := Ioc 0 (δ*L)
  have hL : 0≤L := measureReal_nonneg
  have hP : MeasurableSet P := measurableSet_Ioc
  have hq := decreasingRearrangement_measurable hM hbound hc
  have hnq := decreasingRearrangement_nonneg hM hbound
  have hpq : ν univ=1 := (decreasingRearrangement_total hw hn hM hbound hc).trans hprob
  letI : IsProbabilityMeasure μ := ⟨hprob⟩
  letI : IsProbabilityMeasure ν := ⟨hpq⟩
  have hCJ : C.real J=h*L := by
    have H := realDensityLaw_eq_const_on (clippedDensity_measurable hw h) hJ
      (fun x hx=>min_eq_right (hJdensity x hx))
    have H' := congrArg ENNReal.toReal H
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hh] at H'
    exact H'
  have hGzero : ∀ x∈I\J, excessDensity w h x=0 := fun x hx=>
    max_eq_right (sub_nonpos.mpr (hOutside x hx))
  have hGI : G.real I=G.real J := by
    have H := realDensityLaw_restrict_zero_outside (excessDensity_measurable hw h) hI hJ hGzero
    rw [inter_eq_right.mpr hJI] at H
    exact congrArg ENNReal.toReal H
  have hGFI : G.real (F∩I)=G.real (F∩J) := by
    have H := realDensityLaw_restrict_zero_outside (excessDensity_measurable hw h)
      (hF.inter hI) hJ (fun x hx=>hGzero x ⟨hx.1.2,hx.2⟩)
    rw [inter_assoc,inter_eq_right.mpr hJI] at H
    exact congrArg ENNReal.toReal H
  have hqP : ∀ x∈P,h≤q x := by
    intro x hx
    rcases eq_or_lt_of_le hh with rfl|hh'
    · exact hnq _
    · have hlength : L≤levelLength w h :=
        measureReal_mono hJdensity (hc h hh').measure_ne_top
      have hx' : x≤L := hx.2.trans (mul_le_of_le_one_left hL hδ1.le)
      have H : x∈Ioc 0 (levelLength w h) := ⟨hx.1,hx'.trans hlength⟩
      rw [←decreasingRearrangement_level hM hbound hc hh'] at H
      exact H
  have hCQP : CQ.real P=h*(δ*L) := by
    have H := realDensityLaw_eq_const_on (clippedDensity_measurable hq h) hP
      (fun x hx=>min_eq_right (hqP x hx))
    have H' := congrArg ENNReal.toReal H
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hh,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal (mul_nonneg hδ.le hL)] at H'
    exact H'
  have hgcomp := excessDensity_largest_mass hw hM hbound hc (hF.inter hJ) hh
    (mul_nonneg hδ.le hL) hvol
  have hgcompR : G.real (F∩J)≤GQ.real P :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top ν P)
      (excess_measure_le hq hnq hh hP)) hgcomp
  have hclipR : C.real (F∩I)≤δ*C.real I := by
    have hfin : C I≠⊤ := ne_top_of_le_ne_top (measure_ne_top μ I) (clipped_measure_le hw hI)
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hclip
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ.le] at H
    exact H
  have hsplitI : μ.real I=C.real I+G.real I := clipping_mass_split_real hw hn hh hI
  have hsplitJ : μ.real J=C.real J+G.real J := clipping_mass_split_real hw hn hh hJ
  have hsplitFI : μ.real (F∩I)=C.real (F∩I)+G.real (F∩I) :=
    clipping_mass_split_real hw hn hh (hF.inter hI)
  have hsplitP : ν.real P=CQ.real P+GQ.real P := clipping_mass_split_real hq hnq hh hP
  have hsum : μ.real (F∩I)≤δ*(μ.real I-μ.real J)+ν.real P := by
    rw [hGI] at hsplitI
    rw [hGFI] at hsplitFI
    nlinarith [mul_nonneg hδ.le (show 0≤δ*C.real I-C.real (F∩I) from sub_nonneg.mpr hclipR)]
  exact hsum.trans (by linarith)



end
end R193.Actual
