import R193.ActualRearrangement1D

/-! Central unimodal interval comparison via clipped monotone weights and
genuine equidistribution. All quantities use actual density measures. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

/-- A top set includes every strictly higher density level and is
contained in every lower level, allowing a partial level plateau. -/
def IsTopDensitySet (w : ℝ→ℝ) (J : Set ℝ) : Prop :=
  ∀ r>0, J⊆densityLevel w r ∨ densityLevel w r⊆J

theorem decreasingRearrangement_top_mass {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : volume J≠⊤) (htop : IsTopDensitySet w J) :
    realDensityLaw w J=realDensityLaw (decreasingRearrangement w) (Ioc 0 (volume.real J)) := by
  rw [densityLaw_layercake hw hn hJ,
    densityLaw_layercake (decreasingRearrangement_measurable hM hbound hc)
      (decreasingRearrangement_nonneg hM hbound) measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change volume (J∩densityLevel w r)=volume (Ioc 0 (volume.real J)∩densityLevel (decreasingRearrangement w) r)
  rw [decreasingRearrangement_level hM hbound hc hr]
  rcases htop r hr with h|h
  · have hl : volume.real J≤levelLength w r := measureReal_mono h (hc r hr).measure_ne_top
    rw [inter_eq_left.mpr h,inter_eq_left.mpr
      (show Ioc 0 (volume.real J)⊆Ioc 0 (levelLength w r) from fun x hx=>⟨hx.1,hx.2.trans hl⟩),
      Real.volume_Ioc,sub_zero,measureReal_def,ENNReal.ofReal_toReal hJf]
  · have hl : levelLength w r≤volume.real J := measureReal_mono h hJf
    rw [inter_eq_right.mpr h,inter_eq_right.mpr
      (show Ioc 0 (levelLength w r)⊆Ioc 0 (volume.real J) from fun x hx=>⟨hx.1,hx.2.trans hl⟩),
      Real.volume_Ioc,sub_zero,levelLength,measureReal_def,ENNReal.ofReal_toReal (hc r hr).measure_ne_top]

def excessDensity (w : ℝ→ℝ) (h : ℝ) (x : ℝ) : ℝ := max (w x-h) 0

theorem excessDensity_level {w : ℝ→ℝ} {h r : ℝ} (hr : 0<r) :
    densityLevel (excessDensity w h) r=densityLevel w (r+h) := by
  ext x
  change r≤max (w x-h) 0 ↔ r+h≤w x
  rw [le_max_iff]
  constructor
  · rintro (H|H)
    · linarith
    · linarith
  · intro H
    exact Or.inl (by linarith)

theorem excessDensity_measurable {w : ℝ→ℝ} (hw : Measurable w) (h : ℝ) :
    Measurable (excessDensity w h) := (hw.sub measurable_const).max measurable_const

theorem excessDensity_largest_mass {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {A : Set ℝ} (hA : MeasurableSet A)
    {h L : ℝ} (hh : 0≤h) (hL : 0≤L) (hvol : volume A≤ENNReal.ofReal L) :
    realDensityLaw (excessDensity w h) A≤
      realDensityLaw (excessDensity (decreasingRearrangement w) h) (Ioc 0 L) := by
  rw [densityLaw_layercake (excessDensity_measurable hw h) (fun _=>le_max_right _ _) hA,
    densityLaw_layercake (excessDensity_measurable (decreasingRearrangement_measurable hM hbound hc) h)
      (fun _=>le_max_right _ _) measurableSet_Ioc]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change volume (A∩densityLevel (excessDensity w h) r)≤
    volume (Ioc 0 L∩densityLevel (excessDensity (decreasingRearrangement w) h) r)
  rw [excessDensity_level hr,excessDensity_level hr,
    decreasingRearrangement_level hM hbound hc (show 0<r+h by linarith [show 0<r from hr])]
  rcases le_total L (levelLength w (r+h)) with hl|hl
  · rw [inter_eq_left.mpr (show Ioc 0 L⊆Ioc 0 (levelLength w (r+h)) from fun x hx=>⟨hx.1,hx.2.trans hl⟩),
      Real.volume_Ioc,sub_zero]
    exact (measure_mono inter_subset_left).trans hvol
  · rw [inter_eq_right.mpr (show Ioc 0 (levelLength w (r+h))⊆Ioc 0 L from fun x hx=>⟨hx.1,hx.2.trans hl⟩),
      Real.volume_Ioc,sub_zero,levelLength,measureReal_def,
      ENNReal.ofReal_toReal (hc _ (by linarith [show 0<r from hr])).measure_ne_top]
    exact measure_mono inter_subset_right

def clippedDensity (w : ℝ→ℝ) (h : ℝ) (x : ℝ) : ℝ := min (w x) h

theorem clippedDensity_measurable {w : ℝ→ℝ} (hw : Measurable w) (h : ℝ) :
    Measurable (clippedDensity w h) := hw.min measurable_const

theorem clippedDensity_nonneg {w : ℝ→ℝ} (hn : ∀ x,0≤w x) {h : ℝ} (hh : 0≤h) :
    ∀ x,0≤clippedDensity w h x := fun x=>le_min (hn x) hh

theorem realDensityLaw_clip_add {w : ℝ→ℝ} (hw : Measurable w) (hn : ∀ x,0≤w x)
    {h : ℝ} (hh : 0≤h) {A : Set ℝ} (hA : MeasurableSet A) :
    realDensityLaw w A=realDensityLaw (clippedDensity w h) A+realDensityLaw (excessDensity w h) A := by
  rw [realDensityLaw_apply hw hA,realDensityLaw_apply (clippedDensity_measurable hw h) hA,
    realDensityLaw_apply (excessDensity_measurable hw h) hA,←lintegral_add_left
      (clippedDensity_measurable hw h).ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_add (clippedDensity_nonneg hn hh x) (show 0≤excessDensity w h x from le_max_right _ _)]
  congr 1
  unfold clippedDensity excessDensity
  rcases le_total (w x) h with hx|hx
  · rw [min_eq_left hx,max_eq_right (sub_nonpos.mpr hx),add_zero]
  · rw [min_eq_right hx,max_eq_left (sub_nonneg.mpr hx)]
    ring

theorem realDensityLaw_eq_const_on {w : ℝ→ℝ} (hw : Measurable w)
    {A : Set ℝ} (hA : MeasurableSet A) {c : ℝ} (h : ∀ x∈A,w x=c) :
    realDensityLaw w A=ENNReal.ofReal c*volume A := by
  rw [realDensityLaw_apply hw hA]
  have he : (fun x=>ENNReal.ofReal (w x))=ᵐ[volume.restrict A] fun _=>ENNReal.ofReal c := by
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [h x hx]
  rw [lintegral_congr_ae he,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]

theorem realDensityLaw_restrict_zero_outside {w : ℝ→ℝ} (hw : Measurable w)
    {A J : Set ℝ} (hA : MeasurableSet A) (hJ : MeasurableSet J) (hzero : ∀ x∈A\J,w x=0) :
    realDensityLaw w A=realDensityLaw w (A∩J) := by
  rw [realDensityLaw_apply hw hA,realDensityLaw_apply hw (hA.inter hJ),
    ←lintegral_indicator hA,←lintegral_indicator (hA.inter hJ)]
  apply lintegral_congr
  intro x
  by_cases hx : x∈A
  · rw [indicator_of_mem hx]
    by_cases hy : x∈J
    · rw [indicator_of_mem (show x∈A∩J from ⟨hx,hy⟩)]
    · rw [indicator_of_notMem (fun h=>hy h.2),hzero x ⟨hx,hy⟩,ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hx,indicator_of_notMem (fun h=>hx h.1)]

theorem realDensityLaw_mono_density {w v : ℝ→ℝ} (hw : Measurable w) (hv : Measurable v)
    {A : Set ℝ} (hA : MeasurableSet A) (h : ∀ x∈A,w x≤v x) :
    realDensityLaw w A≤realDensityLaw v A := by
  rw [realDensityLaw_apply hw hA,realDensityLaw_apply hv hA]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hA] with x hx
  exact ENNReal.ofReal_le_ofReal (h x hx)

theorem top_mass_power_clock {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hlog : LogConcaveDensity1D w)
    (hprob : realDensityLaw w univ=1) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : volume J≠⊤) (htop : IsTopDensitySet w J) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    (realDensityLaw (decreasingRearrangement w)).real (Ioc 0 (δ*volume.real J))≤
      1-(1-(realDensityLaw w).real J)^δ := by
  let q := decreasingRearrangement w
  let L := volume.real J
  let μ := realDensityLaw w
  let ν := realDensityLaw q
  have hL : 0≤L := measureReal_nonneg
  have hq := decreasingRearrangement_measurable hM hbound hc
  have hnq := decreasingRearrangement_nonneg hM hbound
  have hlogq := decreasingRearrangement_logConcave hM hbound hc hlog
  have hpq : ν univ=1 := (decreasingRearrangement_total hw hn hM hbound hc).trans hprob
  letI : IsProbabilityMeasure μ := ⟨hprob⟩
  letI : IsProbabilityMeasure ν := ⟨hpq⟩
  have hqsupp : ∀ x≤0,q x=0 := by intro x hx; simp [q,decreasingRearrangement,not_lt_of_ge hx]
  have hmass := decreasingRearrangement_top_mass hw hn hM hbound hc hJ hJf htop
  have hmassR : μ.real J=ν.real (Ioc 0 L) := congrArg ENNReal.toReal hmass
  have hclock := logConcaveDensity_survival_clock hq hnq hlogq hqsupp hpq hL hδ hδ1
  have hclockR : (ν.real (Ioi L))^δ≤ν.real (Ioi (δ*L)) := by
    have H := ENNReal.toReal_mono (measure_ne_top ν _) hclock
    rw [←ENNReal.toReal_rpow] at H
    exact H
  have hsum := realDensityLaw_prefix_complement hq hqsupp hpq hL
  have hsum' := realDensityLaw_prefix_complement hq hqsupp hpq (mul_nonneg hδ.le hL)
  have he : ν.real (Ioi L)=1-μ.real J := by linarith
  rw [he] at hclockR
  linarith

theorem clipped_measure_le {w : ℝ→ℝ} (hw : Measurable w) {h : ℝ}
    {A : Set ℝ} (hA : MeasurableSet A) :
    realDensityLaw (clippedDensity w h) A≤realDensityLaw w A :=
  realDensityLaw_mono_density (clippedDensity_measurable hw h) hw hA (fun x _=>min_le_left _ _)

theorem excess_measure_le {w : ℝ→ℝ} (hw : Measurable w) (hn : ∀ x,0≤w x) {h : ℝ}
    (hh : 0≤h) {A : Set ℝ} (hA : MeasurableSet A) :
    realDensityLaw (excessDensity w h) A≤realDensityLaw w A :=
  realDensityLaw_mono_density (excessDensity_measurable hw h) hw hA
    (fun x _=>max_le (by linarith) (hn x))

theorem clipping_mass_split_real {w : ℝ→ℝ} (hw : Measurable w) (hn : ∀ x,0≤w x)
    [IsProbabilityMeasure (realDensityLaw w)] {h : ℝ} (hh : 0≤h)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (realDensityLaw w).real A=
      (realDensityLaw (clippedDensity w h)).real A+(realDensityLaw (excessDensity w h)).real A := by
  have hf : realDensityLaw (clippedDensity w h) A≠⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (realDensityLaw w) A) (clipped_measure_le hw hA)
  have hg : realDensityLaw (excessDensity w h) A≠⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (realDensityLaw w) A) (excess_measure_le hw hn hh hA)
  have H := congrArg ENNReal.toReal (realDensityLaw_clip_add hw hn hh hA)
  rw [ENNReal.toReal_add hf hg] at H
  exact H

/-- Abstract central interval inequality for any measurable top set J
inside I. The sole input is the geometric clipped-mass/length prefix
budget. This treats positive plateaux and zero threshold exactly. -/
theorem actual_central_density_budget {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hlog : LogConcaveDensity1D w)
    (hprob : realDensityLaw w univ=1)
    {F I J : Set ℝ} (hF : MeasurableSet F) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hJI : J⊆I) (hJf : volume J≠⊤)
    (htop : IsTopDensitySet w J) {h δ : ℝ} (hh : 0≤h) (hδ : 0<δ) (hδ1 : δ<1)
    (hJdensity : ∀ x∈J,h≤w x) (hOutside : ∀ x∈I\J,w x≤h)
    (hvol : volume (F∩J)≤ENNReal.ofReal (δ*volume.real J))
    (hclip : realDensityLaw (clippedDensity w h) (F∩I)≤
      ENNReal.ofReal δ*realDensityLaw (clippedDensity w h) I) :
    (realDensityLaw w).real (F∩I)≤δ*((realDensityLaw w).real I-(realDensityLaw w).real J)
      +1-(1-(realDensityLaw w).real J)^δ := by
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
  have hpclock := top_mass_power_clock hw hn hM hbound hc hlog hprob hJ hJf htop hδ hδ1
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


instance (w : ℝ→ℝ) : NoAtoms (realDensityLaw w) := by
  unfold realDensityLaw
  infer_instance

theorem density_mass_Ioc_to_Ioo (w : ℝ→ℝ) (A : Set ℝ) (a b : ℝ) :
    (realDensityLaw w).real (A∩Ioc a b)=(realDensityLaw w).real (A∩Ioo a b) := by
  have he : A∩Ioo a b=(A∩Ioc a b)\{b} := by
    ext x
    constructor
    · rintro ⟨hx,ha,hb⟩
      exact ⟨⟨hx,ha,hb.le⟩,fun h=>ne_of_lt hb h⟩
    · rintro ⟨⟨hx,ha,hb⟩,hne⟩
      exact ⟨hx,ha,lt_of_le_of_ne hb hne⟩
  rw [he,measureReal_diff_null (μ:=realDensityLaw w) (s₂:={b}) (by simp [measureReal_def]) (by simp)]

theorem density_mass_Ico_to_Ioo (w : ℝ→ℝ) (A : Set ℝ) (a b : ℝ) :
    (realDensityLaw w).real (A∩Ico a b)=(realDensityLaw w).real (A∩Ioo a b) := by
  have he : A∩Ioo a b=(A∩Ico a b)\{a} := by
    ext x
    constructor
    · rintro ⟨hx,ha,hb⟩
      exact ⟨⟨hx,ha.le,hb⟩,fun h=>ne_of_gt ha h⟩
    · rintro ⟨⟨hx,ha,hb⟩,hne⟩
      exact ⟨hx,lt_of_le_of_ne ha (Ne.symm hne),hb⟩
  rw [he,measureReal_diff_null (μ:=realDensityLaw w) (s₂:={a}) (by simp [measureReal_def]) (by simp)]

theorem ennreal_scaled_fraction {T : ℝ} (hT : 0<T) {A B : ℝ≥0∞}
    (h : ENNReal.ofReal T*A≤B) : A≤ENNReal.ofReal (1/T)*B := by
  have H := mul_le_mul_left' h (ENNReal.ofReal T)⁻¹
  have hpos : ENNReal.ofReal T≠0 := ne_of_gt (ENNReal.ofReal_pos.mpr hT)
  rw [←mul_assoc,ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top,one_mul,
    ←ENNReal.ofReal_inv_of_pos hT] at H
  simpa [one_div] using H

theorem nondilated_prefix_length {F : Set ℝ} (hF : IsCompact F)
    {T a c : ℝ} (hT : 1<T) (ha : a∉realDilation F T) (hac : a≤c) :
    volume (F∩Ioc a c)≤ENNReal.ofReal ((1/T)*volume.real (Ioc a c)) := by
  rcases eq_or_lt_of_le hac with rfl|hlt
  · simp
  have H : T*volume.real (F∩Icc a c)≤c-a := by
    by_contra! h
    exact ha ⟨a,c,hlt,left_mem_Icc.mpr hac,h⟩
  have hmono : volume.real (F∩Ioc a c)≤volume.real (F∩Icc a c) :=
    measureReal_mono (fun x hx=>⟨hx.1,hx.2.1.le,hx.2.2⟩) (hF.inter_right isClosed_Icc).measure_ne_top
  have hfrac : volume.real (F∩Ioc a c)≤(1/T)*(c-a) := by
    have hh := (mul_le_mul_of_nonneg_left hmono (show 0≤T by linarith)).trans H
    rw [one_div,mul_comm]
    apply (le_div_iff₀ (show 0<T by linarith)).2
    linarith
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hac)]
  have H' := ENNReal.ofReal_le_ofReal hfrac
  rwa [measureReal_def,ENNReal.ofReal_toReal
    (measure_lt_top_of_subset inter_subset_right (show volume (Ioc a c)≠⊤ by simp)).ne] at H'

theorem nondilated_suffix_length {F : Set ℝ} (hF : IsCompact F)
    {T c b : ℝ} (hT : 1<T) (hb : b∉realDilation F T) (hcb : c≤b) :
    volume (F∩Ico c b)≤ENNReal.ofReal ((1/T)*volume.real (Ico c b)) := by
  rcases eq_or_lt_of_le hcb with rfl|hlt
  · simp
  have H : T*volume.real (F∩Icc c b)≤b-c := by
    by_contra! h
    exact hb ⟨c,b,hlt,right_mem_Icc.mpr hcb,h⟩
  have hmono : volume.real (F∩Ico c b)≤volume.real (F∩Icc c b) :=
    measureReal_mono (fun x hx=>⟨hx.1,hx.2.1,hx.2.2.le⟩) (hF.inter_right isClosed_Icc).measure_ne_top
  have hfrac : volume.real (F∩Ico c b)≤(1/T)*(b-c) := by
    have hh := (mul_le_mul_of_nonneg_left hmono (show 0≤T by linarith)).trans H
    rw [one_div,mul_comm]
    apply (le_div_iff₀ (show 0<T by linarith)).2
    linarith
  rw [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hcb)]
  have H' := ENNReal.ofReal_le_ofReal hfrac
  rwa [measureReal_def,ENNReal.ofReal_toReal
    (measure_lt_top_of_subset inter_subset_right (show volume (Ico c b)≠⊤ by simp)).ne] at H'

/-- The increase of the power complement is at least δ times the increase
of its mass argument, including endpoints. -/
theorem power_complement_slope {a b δ : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hδ : 0<δ) (hδ1 : δ<1) :
    δ*(b-a)≤(1-a)^δ-(1-b)^δ := by
  let x:=1-b
  let y:=1-a
  have hx : 0≤x := by dsimp [x]; linarith
  have hxy : x≤y := by dsimp [x,y]; linarith
  have hy : y≤1 := by dsimp [y]; linarith
  by_cases hy0 : y=0
  · have hx0 : x=0 := le_antisymm (hxy.trans_eq hy0) hx
    have he : b=a := by dsimp [x,y] at hx0 hy0; linarith
    rw [he,sub_self,mul_zero,sub_self]
  · have hyp : 0<y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy0)
    have H := Real.geom_mean_le_arith_mean2_weighted hδ.le (sub_nonneg.mpr hδ1.le)
      (div_nonneg hx hyp.le) (show 0≤(1:ℝ) by norm_num) (show δ+(1-δ)=1 by ring)
    rw [Real.one_rpow,mul_one,Real.div_rpow hx hyp.le] at H
    have H' := (div_le_iff₀ (Real.rpow_pos_of_pos hyp δ)).1 H
    have hyδ : y≤y^δ := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge hyp hy hδ1.le : y^(1:ℝ)≤y^δ)
    have hgain := mul_le_mul_of_nonneg_right hyδ (show 0≤δ*(1-x/y) by
      exact mul_nonneg hδ.le (sub_nonneg.mpr ((div_le_one hyp).2 hxy)))
    have hprod : y*(δ*(1-x/y))=δ*(y-x) := by
      field_simp [hyp.ne']
      <;> ring
    rw [hprod] at hgain
    change δ*(b-a)≤y^δ-x^δ
    have he : b-a=y-x := by dsimp [x,y]; ring
    rw [he]
    nlinarith


/-- On the component containing the mode, orient the interval from the
higher endpoint. The top set cut at that endpoint's density may contain
a partial plateau. The clipped density is monotone over the full
component, so the genuine prefix inequality applies. -/
theorem central_interval_right {w : ℝ→ℝ} {M : ℝ}
    (hw : Continuous w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hlog : LogConcaveDensity1D w)
    (hprob : realDensityLaw w univ=1) {F : Set ℝ} (hF : IsCompact F)
    {T a b m : ℝ} (hT : 1<T) (ha : a∉realDilation F T)
    (ham : a≤m) (hmb : m≤b)
    (hleft : MonotoneOn w (Iic m)) (hright : AntitoneOn w (Ici m))
    (hend : w b≤w a) :
    ∃ J⊆Ioo a b, MeasurableSet J ∧
      (realDensityLaw w).real (F∩Ioo a b)≤(1/T)*
        ((realDensityLaw w).real (Ioo a b)-(realDensityLaw w).real J)
      +1-(1-(realDensityLaw w).real J)^(1/T) := by
  let S := Icc a b∩{x | w a≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hw)
  have hSn : S.Nonempty := ⟨a,⟨le_rfl,ham.trans hmb⟩,show w a≤w a from le_rfl⟩
  obtain ⟨c,hcS,hmax⟩ := hS.exists_isMaxOn hSn continuous_id.continuousOn
  have hac : a≤c := hcS.1.1
  have hcb : c≤b := hcS.1.2
  have hmS : m∈S := ⟨⟨ham,hmb⟩,hleft ham (show m∈Iic m from mem_Iic.mpr le_rfl) ham⟩
  have hmc : m≤c := hmax hmS
  let I := Ioc a b
  let J := Ioc a c
  let h := w a
  let δ := 1/T
  have hδ : 0<δ := by unfold δ; positivity
  have hδ1 : δ<1 := (div_lt_one (by linarith)).2 hT
  have hJI : J⊆I := fun x hx=>⟨hx.1,hx.2.trans hcb⟩
  have hJf : volume J≠⊤ := by simp [J]
  have hJdensity : ∀ x∈J,h≤w x := by
    intro x hx
    rcases le_total x m with hxm|hmx
    · exact hleft ham hxm hx.1.le
    · exact hcS.2.trans (hright hmx hmc hx.2)
  have hOutside : ∀ x∈I\J,w x≤h := by
    intro x hx
    by_contra! hh
    have hxS : x∈S := ⟨⟨hx.1.1.le,hx.1.2⟩,hh.le⟩
    exact hx.2 ⟨hx.1.1,hmax hxS⟩
  have htop : IsTopDensitySet w J := by
    intro r hr
    by_cases hrh : r≤h
    · exact Or.inl (fun x hx=>hrh.trans (hJdensity x hx))
    · have hhr : h<r := lt_of_not_ge hrh
      apply Or.inr
      intro x hx
      have hxa : a<x := by
        apply lt_of_not_ge
        intro hxa
        have H := hleft (hxa.trans ham) ham hxa
        exact not_le_of_gt hhr (hx.trans H)
      have hxb : x≤b := by
        apply le_of_not_gt
        intro hxb
        have H := (hright hmb (hmb.trans hxb.le) hxb.le).trans hend
        exact not_le_of_gt hhr (hx.trans H)
      exact ⟨hxa,hmax ⟨⟨hxa.le,hxb⟩,hhr.le.trans hx⟩⟩
  have hmono : AntitoneOn (clippedDensity w h) (Icc a b) := by
    intro x hx y hy hxy
    rcases le_total x m with hxm|hmx
    · change min (w y) h≤min (w x) h
      rw [min_eq_right (hleft ham hxm hx.1)]
      exact min_le_right _ _
    · exact min_le_min (hright hmx (hmx.trans hxy) hxy) le_rfl
  have hprefix := actual_weighted_prefix_right hF (hw.min continuous_const)
    (clippedDensity_nonneg hn (hn a)) hT ha (ham.trans hmb) hmono
  have hclip : realDensityLaw (clippedDensity w h) (F∩I)≤ENNReal.ofReal δ*realDensityLaw (clippedDensity w h) I :=
    ennreal_scaled_fraction (by linarith) (hprefix.trans (measure_mono inter_subset_right))
  have hvol := nondilated_prefix_length hF hT ha hac
  have H := actual_central_density_budget hw.measurable hn hM hbound hc hlog hprob
    hF.measurableSet (I:=I) (J:=J) measurableSet_Ioc measurableSet_Ioc hJI hJf
    htop (hn a) hδ hδ1 hJdensity hOutside hvol hclip
  let J' := Ioo a c
  have hJ' : (realDensityLaw w).real J=(realDensityLaw w).real J' := by
    simpa [J,J'] using density_mass_Ioc_to_Ioo w univ a c
  have hI' : (realDensityLaw w).real I=(realDensityLaw w).real (Ioo a b) := by
    simpa [I] using density_mass_Ioc_to_Ioo w univ a b
  have hFI' : (realDensityLaw w).real (F∩I)=(realDensityLaw w).real (F∩Ioo a b) :=
    density_mass_Ioc_to_Ioo w F a b
  rw [hJ',hI',hFI'] at H
  exact ⟨J',fun x hx=>⟨hx.1,hx.2.trans_le hcb⟩,measurableSet_Ioo,H⟩

theorem central_interval_left {w : ℝ→ℝ} {M : ℝ}
    (hw : Continuous w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hlog : LogConcaveDensity1D w)
    (hprob : realDensityLaw w univ=1) {F : Set ℝ} (hF : IsCompact F)
    {T a b m : ℝ} (hT : 1<T) (hb : b∉realDilation F T)
    (ham : a≤m) (hmb : m≤b)
    (hleft : MonotoneOn w (Iic m)) (hright : AntitoneOn w (Ici m))
    (hend : w a≤w b) :
    ∃ J⊆Ioo a b, MeasurableSet J ∧
      (realDensityLaw w).real (F∩Ioo a b)≤(1/T)*
        ((realDensityLaw w).real (Ioo a b)-(realDensityLaw w).real J)
      +1-(1-(realDensityLaw w).real J)^(1/T) := by
  let S := Icc a b∩{x | w b≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hw)
  have hSn : S.Nonempty := ⟨b,⟨ham.trans hmb,le_rfl⟩,show w b≤w b from le_rfl⟩
  obtain ⟨c,hcS,hmin⟩ := hS.exists_isMinOn hSn continuous_id.continuousOn
  have hac : a≤c := hcS.1.1
  have hcb : c≤b := hcS.1.2
  have hmS : m∈S := ⟨⟨ham,hmb⟩,hright (show m∈Ici m from mem_Ici.mpr le_rfl) hmb hmb⟩
  have hcm : c≤m := hmin hmS
  let I := Ico a b
  let J := Ico c b
  let h := w b
  let δ := 1/T
  have hδ : 0<δ := by unfold δ; positivity
  have hδ1 : δ<1 := (div_lt_one (by linarith)).2 hT
  have hJI : J⊆I := fun x hx=>⟨hac.trans hx.1,hx.2⟩
  have hJf : volume J≠⊤ := by simp [J]
  have hJdensity : ∀ x∈J,h≤w x := by
    intro x hx
    rcases le_total x m with hxm|hmx
    · exact hcS.2.trans (hleft hcm hxm hx.1)
    · exact hright hmx hmb hx.2.le
  have hOutside : ∀ x∈I\J,w x≤h := by
    intro x hx
    by_contra! hh
    have hxS : x∈S := ⟨⟨hx.1.1,hx.1.2.le⟩,hh.le⟩
    exact hx.2 ⟨hmin hxS,hx.1.2⟩
  have htop : IsTopDensitySet w J := by
    intro r hr
    by_cases hrh : r≤h
    · exact Or.inl (fun x hx=>hrh.trans (hJdensity x hx))
    · have hhr : h<r := lt_of_not_ge hrh
      apply Or.inr
      intro x hx
      have hxa : a≤x := by
        apply le_of_not_gt
        intro hxa
        have H := (hleft (hxa.le.trans ham) ham hxa.le).trans hend
        exact not_le_of_gt hhr (hx.trans H)
      have hxb : x<b := by
        apply lt_of_not_ge
        intro hxb
        have H := hright hmb (hmb.trans hxb) hxb
        exact not_le_of_gt hhr (hx.trans H)
      exact ⟨hmin ⟨⟨hxa,hxb.le⟩,hhr.le.trans hx⟩,hxb⟩
  have hmono : MonotoneOn (clippedDensity w h) (Icc a b) := by
    intro x hx y hy hxy
    rcases le_total y m with hym|hmy
    · exact min_le_min (hleft (hxy.trans hym) hym hxy) le_rfl
    · change min (w x) h≤min (w y) h
      rw [min_eq_right (hright hmy hmb hy.2)]
      exact min_le_right _ _
  have hsuffix := actual_weighted_suffix_left hF (hw.min continuous_const)
    (clippedDensity_nonneg hn (hn b)) hT hb (ham.trans hmb) hmono
  have hclip : realDensityLaw (clippedDensity w h) (F∩I)≤ENNReal.ofReal δ*realDensityLaw (clippedDensity w h) I :=
    ennreal_scaled_fraction (by linarith) (hsuffix.trans (measure_mono inter_subset_right))
  have hvol := nondilated_suffix_length hF hT hb hcb
  have H := actual_central_density_budget hw.measurable hn hM hbound hc hlog hprob
    hF.measurableSet (I:=I) (J:=J) measurableSet_Ico measurableSet_Ico hJI hJf
    htop (hn b) hδ hδ1 hJdensity hOutside hvol hclip
  let J' := Ioo c b
  have hJ' : (realDensityLaw w).real J=(realDensityLaw w).real J' := by
    simpa [J,J'] using density_mass_Ico_to_Ioo w univ c b
  have hI' : (realDensityLaw w).real I=(realDensityLaw w).real (Ioo a b) := by
    simpa [I] using density_mass_Ico_to_Ioo w univ a b
  have hFI' : (realDensityLaw w).real (F∩I)=(realDensityLaw w).real (F∩Ioo a b) :=
    density_mass_Ico_to_Ioo w F a b
  rw [hJ',hI',hFI'] at H
  exact ⟨J',fun x hx=>⟨lt_of_le_of_lt hac hx.1,hx.2⟩,measurableSet_Ioo,H⟩


end
end R193.Actual
