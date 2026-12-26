import R193.ActualWeightedPrefix

/-! Actual decreasing rearrangement of a continuous nonnegative function with
bounded compact positive superlevel sets. The rearrangement is defined by
the generalized inverse of true Lebesgue level lengths. No abstract
rearrangement result or density comparison is a premise. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 3000000

def densityLevel (w : ℝ→ℝ) (r : ℝ) : Set ℝ := {x | r≤w x}
def levelLength (w : ℝ→ℝ) (r : ℝ) : ℝ := volume.real (densityLevel w r)

def LogConcaveDensity1D (w : ℝ→ℝ) : Prop :=
  ∀ x y : ℝ, ∀ s : ℝ, 0<s → s<1 → (w x)^(1-s)*(w y)^s≤w ((1-s)*x+s*y)

def rearrangeCandidates (w : ℝ→ℝ) (z : ℝ) : Set ℝ :=
  {r | 0≤r ∧ (r=0∨z≤levelLength w r)}

def decreasingRearrangement (w : ℝ→ℝ) (z : ℝ) : ℝ :=
  if 0<z then sSup (rearrangeCandidates w z) else 0

theorem rearrangeCandidates_nonempty (w : ℝ→ℝ) (z : ℝ) :
    (rearrangeCandidates w z).Nonempty := ⟨0,le_rfl,Or.inl rfl⟩

theorem rearrangeCandidates_bdd {w : ℝ→ℝ} {z M : ℝ} (hz : 0<z) (hM : 0≤M) (hw : ∀ x,w x≤M) :
    BddAbove (rearrangeCandidates w z) := by
  refine ⟨M,?_⟩
  rintro r ⟨hr,hrz|hrz⟩
  · simpa [hrz] using hM
  · by_contra! h
    have he : densityLevel w r=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact not_le_of_gt h ((show r≤w x from hx).trans (hw x))
    have hzero : levelLength w r=0 := by simp [levelLength,he]
    linarith

theorem decreasingRearrangement_nonneg {w : ℝ→ℝ} {M : ℝ} (hM : 0≤M) (hw : ∀ x,w x≤M) :
    ∀ z,0≤decreasingRearrangement w z := by
  intro z
  unfold decreasingRearrangement
  split_ifs with hz
  · exact le_csSup (rearrangeCandidates_bdd hz hM hw) ⟨le_rfl,Or.inl rfl⟩
  · exact le_rfl

theorem positive_level_length_mono {w : ℝ→ℝ}
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    levelLength w b≤levelLength w a :=
  measureReal_mono (fun _ hx=>hab.trans hx) (hc a ha).measure_ne_top

/-- Continuity of the genuine superlevel length from below at every
positive threshold. This step keeps flat levels and jumps in the
rearrangement valid. -/
theorem levelLength_left_limit {w : ℝ→ℝ}
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {r : ℝ} (hr : 0<r) :
    Tendsto (fun N : ℕ=>levelLength w (r*(1-1/((N:ℝ)+2)))) atTop (𝓝 (levelLength w r)) := by
  let t : ℕ→ℝ := fun N=>r*(1-1/((N:ℝ)+2))
  have htpos : ∀ N,0<t N := by
    intro N
    apply mul_pos hr (sub_pos.mpr _)
    exact (div_lt_one (by positivity)).2 (by
      have h : 0≤(N:ℝ) := by positivity
      linarith)
  have htlt : ∀ N,t N<r := by
    intro N
    dsimp [t]
    have := div_pos (show 0<(1:ℝ) by norm_num) (show 0<(N:ℝ)+2 by positivity)
    nlinarith
  have htmono : Monotone t := by
    intro N M hNM
    dsimp [t]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have hNM' : (N:ℝ)≤M := by exact_mod_cast hNM
    have H := one_div_le_one_div_of_le (show 0<(N:ℝ)+2 by positivity)
      (show (N:ℝ)+2≤(M:ℝ)+2 by linarith)
    linarith
  have htlim : Tendsto t atTop (𝓝 r) := by
    have h0 : Tendsto (fun N : ℕ=>(1:ℝ)/((N:ℝ)+2)) atTop (𝓝 0) := by
      have hU := tendsto_one_div_add_atTop_nhds_zero_nat
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
      · exact fun N=>by positivity
      · intro N
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
    simpa [t] using (tendsto_const_nhds (x:=r)).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).sub h0)
  let A : ℕ→Set ℝ := fun N=>densityLevel w (t N)
  have hA : ∀ N, IsCompact (A N) := fun N=>hc _ (htpos N)
  have hAnt : Antitone A := fun l m hlm x hx=>(htmono hlm).trans hx
  have hInter : (⋂ N,A N)=densityLevel w r := by
    ext x
    constructor
    · intro hx
      exact le_of_tendsto htlim (Eventually.of_forall fun N=>mem_iInter.mp hx N)
    · intro hx
      exact mem_iInter.mpr (fun N=>(htlt N).le.trans hx)
  have HL := tendsto_measure_iInter_atTop (μ:=volume)
    (fun N=>(hA N).measurableSet.nullMeasurableSet) hAnt ⟨0,(hA 0).measure_ne_top⟩
  rw [hInter] at HL
  exact (ENNReal.tendsto_toReal (hc r hr).measure_ne_top).comp HL

theorem decreasingRearrangement_level {w : ℝ→ℝ} {M : ℝ}
    (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {r : ℝ} (hr : 0<r) :
    densityLevel (decreasingRearrangement w) r=Ioc 0 (levelLength w r) := by
  ext z
  by_cases hz : 0<z
  · change r≤decreasingRearrangement w z ↔ 0<z∧z≤levelLength w r
    rw [decreasingRearrangement,if_pos hz]
    constructor
    · intro hsup
      refine ⟨hz,?_⟩
      have H : ∀ N : ℕ,z≤levelLength w (r*(1-1/((N:ℝ)+2))) := by
        intro N
        let t := r*(1-1/((N:ℝ)+2))
        have ht : 0<t := by
          apply mul_pos hr (sub_pos.mpr _)
          exact (div_lt_one (by positivity)).2 (by
            have h : 0≤(N:ℝ) := by positivity
            linarith)
        have htr : t<r := by
          dsimp [t]
          have := div_pos (show 0<(1:ℝ) by norm_num) (show 0<(N:ℝ)+2 by positivity)
          nlinarith
        obtain ⟨a,ha,hta⟩ := exists_lt_of_lt_csSup
          (rearrangeCandidates_nonempty w z) (htr.trans_le hsup)
        have hapos : 0<a := ht.trans hta
        have haz := ha.2.resolve_left hapos.ne'
        exact haz.trans (positive_level_length_mono hc ht hta.le)
      exact ge_of_tendsto (levelLength_left_limit hc hr) (Eventually.of_forall H)
    · intro h
      exact le_csSup (rearrangeCandidates_bdd hz hM hbound) ⟨hr.le,Or.inr h.2⟩
  · change r≤decreasingRearrangement w z ↔ 0<z∧z≤levelLength w r
    rw [decreasingRearrangement,if_neg hz]
    simp [not_le_of_gt hr,hz]

theorem decreasingRearrangement_measurable {w : ℝ→ℝ} {M : ℝ}
    (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) :
    Measurable (decreasingRearrangement w) := by
  apply measurable_of_Ici
  intro r
  by_cases hr : 0<r
  · change MeasurableSet (densityLevel _ r)
    rw [decreasingRearrangement_level hM hbound hc hr]
    exact measurableSet_Ioc
  · have he : (decreasingRearrangement w)⁻¹' Ici r=univ := by
      ext x
      simp [mem_Ici,(le_of_not_gt hr).trans (decreasingRearrangement_nonneg hM hbound x)]
    rw [he]
    exact MeasurableSet.univ

theorem decreasingRearrangement_level_measure {w : ℝ→ℝ} {M : ℝ}
    (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {r : ℝ} (hr : 0<r) :
    volume (densityLevel (decreasingRearrangement w) r)=volume (densityLevel w r) := by
  rw [decreasingRearrangement_level hM hbound hc hr,Real.volume_Ioc,sub_zero,
    levelLength,measureReal_def,ENNReal.ofReal_toReal (hc r hr).measure_ne_top]

/-- Equidistribution of the entire actual densities, not merely a
distribution-function model. -/
theorem decreasingRearrangement_total {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) :
    realDensityLaw (decreasingRearrangement w) univ=realDensityLaw w univ := by
  rw [densityLaw_layercake (decreasingRearrangement_measurable hM hbound hc)
    (decreasingRearrangement_nonneg hM hbound) MeasurableSet.univ,
    densityLaw_layercake hw hn MeasurableSet.univ]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simp only [univ_inter]
  exact decreasingRearrangement_level_measure hM hbound hc hr

theorem densityLevel_convex {w : ℝ→ℝ} (hw : LogConcaveDensity1D w)
    {r : ℝ} (hr : 0<r) : Convex ℝ (densityLevel w r) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl|ha
  · have he : b=1 := by linarith
    simpa [he] using hy
  rcases eq_or_lt_of_le hb with rfl|hb
  · have he : a=1 := by linarith
    simpa [he] using hx
  have hb1 : b<1 := by linarith
  have ha' : a=1-b := by linarith
  have h0 := hw x y b hb hb1
  rw [←ha'] at h0
  have h1 : r^a≤(w x)^a := Real.rpow_le_rpow hr.le hx ha.le
  have h2 : r^b≤(w y)^b := Real.rpow_le_rpow hr.le hy hb.le
  have H := (mul_le_mul h1 h2 (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (hr.le.trans hx) _)).trans h0
  rw [←Real.rpow_add hr,hab,Real.rpow_one] at H
  exact H

theorem nonempty_compact_densityLevel_interval {w : ℝ→ℝ} (hw : LogConcaveDensity1D w)
    {r : ℝ} (hr : 0<r) (hc : IsCompact (densityLevel w r)) (hne : (densityLevel w r).Nonempty) :
    ∃ a b : ℝ, a≤b ∧ densityLevel w r=Icc a b := by
  obtain ⟨a,ha⟩ := hc.exists_isLeast hne
  obtain ⟨b,hb⟩ := hc.exists_isGreatest hne
  refine ⟨a,b,ha.2 hb.1,?_⟩
  exact subset_antisymm (fun x hx=>⟨ha.2 hx,hb.2 hx⟩)
    ((densityLevel_convex hw hr).ordConnected.out ha.1 hb.1)

theorem logConcave_level_length_mix {w : ℝ→ℝ}
    (hw : LogConcaveDensity1D w) (hc : ∀ r>0,IsCompact (densityLevel w r))
    {r t s : ℝ} (hr : 0<r) (ht : 0<t) (hs : 0<s) (hs1 : s<1)
    (hR : (densityLevel w r).Nonempty) (hT : (densityLevel w t).Nonempty) :
    (1-s)*levelLength w r+s*levelLength w t≤levelLength w (r^(1-s)*t^s) := by
  obtain ⟨a,b,hab,heR⟩ := nonempty_compact_densityLevel_interval hw hr (hc _ hr) hR
  obtain ⟨c,d,hcd,heT⟩ := nonempty_compact_densityLevel_interval hw ht (hc _ ht) hT
  let u := r^(1-s)*t^s
  have hu : 0<u := mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos ht _)
  have H : ∀ x∈densityLevel w r,∀ y∈densityLevel w t,
      (1-s)*x+s*y∈densityLevel w u := by
    intro x hx y hy
    exact (mul_le_mul (Real.rpow_le_rpow hr.le hx (by linarith))
      (Real.rpow_le_rpow ht.le hy hs.le) (Real.rpow_nonneg ht.le _)
      (Real.rpow_nonneg (hr.le.trans hx) _)).trans (hw x y s hs hs1)
  have ha : a∈densityLevel w r := by rw [heR]; exact ⟨le_rfl,hab⟩
  have hb : b∈densityLevel w r := by rw [heR]; exact ⟨hab,le_rfl⟩
  have hc' : c∈densityLevel w t := by rw [heT]; exact ⟨le_rfl,hcd⟩
  have hd' : d∈densityLevel w t := by rw [heT]; exact ⟨hcd,le_rfl⟩
  have hU : Icc ((1-s)*a+s*c) ((1-s)*b+s*d)⊆densityLevel w u :=
    (densityLevel_convex hw hu).ordConnected.out (H a ha c hc') (H b hb d hd')
  have hlen := measureReal_mono (μ:=volume) hU (hc u hu).measure_ne_top
  have hle : (1-s)*a+s*c≤(1-s)*b+s*d :=
    add_le_add (mul_le_mul_of_nonneg_left hab (by linarith)) (mul_le_mul_of_nonneg_left hcd hs.le)
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hle)] at hlen
  unfold levelLength
  rw [heR,heT,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab),max_eq_left (sub_nonneg.mpr hcd)]
  change (1-s)*(b-a)+s*(d-c)≤volume.real (densityLevel w u)
  linarith

/-- Decreasing rearrangement preserves true log-concavity, even with flat
positive levels. It is derived directly from the interval superlevel
length and the already proved exact generalized-inverse identities. -/
theorem decreasingRearrangement_logConcave {w : ℝ→ℝ} {M : ℝ}
    (hM : 0≤M) (hbound : ∀ x,w x≤M) (hc : ∀ r>0,IsCompact (densityLevel w r))
    (hw : LogConcaveDensity1D w) : LogConcaveDensity1D (decreasingRearrangement w) := by
  let q := decreasingRearrangement w
  have hn := decreasingRearrangement_nonneg hM hbound
  intro x y s hs hs1
  change (q x)^(1-s)*(q y)^s≤q ((1-s)*x+s*y)
  by_cases hx : q x=0
  · rw [hx,Real.zero_rpow (by linarith : 1-s≠0),zero_mul]
    exact hn _
  by_cases hy : q y=0
  · rw [hy,Real.zero_rpow hs.ne',mul_zero]
    exact hn _
  have hxpos : 0<q x := lt_of_le_of_ne (hn _) (Ne.symm hx)
  have hypos : 0<q y := lt_of_le_of_ne (hn _) (Ne.symm hy)
  have hxl : x∈Ioc 0 (levelLength w (q x)) := by
    rw [←decreasingRearrangement_level hM hbound hc hxpos]
    change q x≤q x
    exact le_rfl
  have hyl : y∈Ioc 0 (levelLength w (q y)) := by
    rw [←decreasingRearrangement_level hM hbound hc hypos]
    change q y≤q y
    exact le_rfl
  have hRx : (densityLevel w (q x)).Nonempty := by
    by_cases h : (densityLevel w (q x)).Nonempty
    · exact h
    · have hz : levelLength w (q x)=0 := by rw [levelLength,not_nonempty_iff_eq_empty.mp h,measureReal_empty]
      exact False.elim (not_le_of_gt hxl.1 (hxl.2.trans_eq hz))
  have hRy : (densityLevel w (q y)).Nonempty := by
    by_cases h : (densityLevel w (q y)).Nonempty
    · exact h
    · have hz : levelLength w (q y)=0 := by rw [levelLength,not_nonempty_iff_eq_empty.mp h,measureReal_empty]
      exact False.elim (not_le_of_gt hyl.1 (hyl.2.trans_eq hz))
  have hmix := logConcave_level_length_mix hw hc hxpos hypos hs hs1 hRx hRy
  have hqpos : 0<(q x)^(1-s)*(q y)^s := mul_pos
    (Real.rpow_pos_of_pos hxpos _) (Real.rpow_pos_of_pos hypos _)
  have H : (1-s)*x+s*y∈Ioc 0 (levelLength w ((q x)^(1-s)*(q y)^s)) := by
    exact ⟨add_pos (mul_pos (sub_pos.mpr hs1) hxl.1) (mul_pos hs hyl.1),
      (add_le_add (mul_le_mul_of_nonneg_left hxl.2 (by linarith))
        (mul_le_mul_of_nonneg_left hyl.2 hs.le)).trans hmix⟩
  rw [←decreasingRearrangement_level hM hbound hc hqpos] at H
  exact H


/-- Bathtub comparison: for every measurable set of at most L true
Lebesgue length, the decreasing prefix of length L has at least as much
weighted mass. -/
theorem decreasingRearrangement_largest_mass {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {A : Set ℝ} (hA : MeasurableSet A)
    {L : ℝ} (hL : 0≤L) (hvol : volume A≤ENNReal.ofReal L) :
    realDensityLaw w A≤realDensityLaw (decreasingRearrangement w) (Ioc 0 L) := by
  rw [densityLaw_layercake hw hn hA,
    densityLaw_layercake (decreasingRearrangement_measurable hM hbound hc)
      (decreasingRearrangement_nonneg hM hbound) measurableSet_Ioc]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change volume (A∩densityLevel w r)≤volume (Ioc 0 L∩densityLevel (decreasingRearrangement w) r)
  rw [decreasingRearrangement_level hM hbound hc hr]
  rcases le_total L (levelLength w r) with h|h
  · rw [inter_eq_left.mpr (show Ioc 0 L⊆Ioc 0 (levelLength w r) from fun x hx=>⟨hx.1,hx.2.trans h⟩),Real.volume_Ioc,sub_zero]
    exact (measure_mono inter_subset_left).trans hvol
  · rw [inter_eq_right.mpr (show Ioc 0 (levelLength w r)⊆Ioc 0 L from fun x hx=>⟨hx.1,hx.2.trans h⟩),Real.volume_Ioc,sub_zero,
      levelLength,measureReal_def,ENNReal.ofReal_toReal (hc _ hr).measure_ne_top]
    exact measure_mono inter_subset_right

theorem decreasingRearrangement_superlevel_mass {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) {h : ℝ} (hh : 0<h) :
    realDensityLaw w (densityLevel w h)=realDensityLaw (decreasingRearrangement w) (Ioc 0 (levelLength w h)) := by
  rw [densityLaw_layercake hw hn (hc h hh).measurableSet,
    densityLaw_layercake (decreasingRearrangement_measurable hM hbound hc)
      (decreasingRearrangement_nonneg hM hbound) measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change volume (densityLevel w h∩densityLevel w r)=
    volume (Ioc 0 (levelLength w h)∩densityLevel (decreasingRearrangement w) r)
  rw [decreasingRearrangement_level hM hbound hc hr]
  rcases le_total h r with hhr|hrh
  · have hl := positive_level_length_mono hc hh hhr
    rw [inter_eq_right.mpr (show densityLevel w r⊆densityLevel w h from fun _ hx=>hhr.trans hx),
      inter_eq_right.mpr (show Ioc 0 (levelLength w r)⊆Ioc 0 (levelLength w h) from fun x hx=>⟨hx.1,hx.2.trans hl⟩),Real.volume_Ioc,sub_zero,
      levelLength,measureReal_def,ENNReal.ofReal_toReal (hc _ hr).measure_ne_top]
  · have hl := positive_level_length_mono hc hr hrh
    rw [inter_eq_left.mpr (show densityLevel w h⊆densityLevel w r from fun _ hx=>hrh.trans hx),
      inter_eq_left.mpr (show Ioc 0 (levelLength w h)⊆Ioc 0 (levelLength w r) from fun x hx=>⟨hx.1,hx.2.trans hl⟩),Real.volume_Ioc,sub_zero,
      levelLength,measureReal_def,ENNReal.ofReal_toReal (hc _ hh).measure_ne_top]

/-- The true survival of a nonnegative-supported log-concave density
satisfies the exact multiplicative clock. Here no assumption of a smooth
rearrangement or strict levels is needed. -/
theorem logConcaveDensity_survival_clock {q : ℝ→ℝ} (hq : Measurable q) (hn : ∀ x,0≤q x)
    (hlog : LogConcaveDensity1D q) (hsupp : ∀ x≤0,q x=0)
    (hprob : realDensityLaw q univ=1) {L δ : ℝ} (hL : 0≤L)
    (hδ : 0<δ) (hδ1 : δ<1) :
    (realDensityLaw q (Ioi L))^δ≤realDensityLaw q (Ioi (δ*L)) := by
  let W : ℝ→ℝ≥0∞ := fun x=>ENNReal.ofReal (q x)
  have hW : Measurable W := hq.ennreal_ofReal
  let f := (Ioi L).indicator W
  let g := W
  let h := (Ioi (δ*L)).indicator W
  have H := actual_PL_real hδ (sub_pos.mpr hδ1) (show δ+(1-δ)=1 by ring)
    f g h (hW.indicator measurableSet_Ioi) hW (hW.indicator measurableSet_Ioi)
    (fun x y=>?_ )
  · unfold f g h at H
    have htotal : ∫⁻ x,W x=1 := by
      have H' := hprob
      rw [realDensityLaw_apply hq MeasurableSet.univ,setLIntegral_univ] at H'
      exact H'
    rw [lintegral_indicator measurableSet_Ioi,lintegral_indicator measurableSet_Ioi,htotal,
      ENNReal.one_rpow,mul_one] at H
    rw [realDensityLaw_apply hq measurableSet_Ioi,realDensityLaw_apply hq measurableSet_Ioi]
    exact H
  · by_cases hx : x∈Ioi L
    swap
    · have he : f x=0 := indicator_of_notMem hx _
      rw [he,ENNReal.zero_rpow_of_pos hδ,zero_mul]
      exact bot_le
    by_cases hy : 0<y
    swap
    · have he : g y=0 := by unfold g W; rw [hsupp y (le_of_not_gt hy),ENNReal.ofReal_zero]
      rw [he,ENNReal.zero_rpow_of_pos (sub_pos.mpr hδ1),mul_zero]
      exact bot_le
    have hz : δ*x+(1-δ)*y∈Ioi (δ*L) := by
      change δ*L<δ*x+(1-δ)*y
      have hx' : L<x := hx
      nlinarith [mul_pos hδ (sub_pos.mpr hx'),mul_pos (sub_pos.mpr hδ1) hy]
    change (f x)^δ*(g y)^(1-δ)≤h (δ*x+(1-δ)*y)
    unfold f h g W
    rw [indicator_of_mem hx,indicator_of_mem hz,
      ENNReal.ofReal_rpow_of_nonneg (hn x) hδ.le,
      ENNReal.ofReal_rpow_of_nonneg (hn y) (sub_nonneg.mpr hδ1.le),
      ←ENNReal.ofReal_mul (Real.rpow_nonneg (hn x) _)]
    have H := hlog x y (1-δ) (sub_pos.mpr hδ1) (by linarith)
    rw [show 1-(1-δ)=δ by ring] at H
    exact ENNReal.ofReal_le_ofReal H

theorem realDensityLaw_prefix_complement {q : ℝ→ℝ} (hq : Measurable q) (hsupp : ∀ x≤0,q x=0)
    (hprob : realDensityLaw q univ=1) {L : ℝ} (hL : 0≤L) :
    (realDensityLaw q).real (Ioc 0 L) + (realDensityLaw q).real (Ioi L)=1 := by
  let μ := realDensityLaw q
  letI : IsProbabilityMeasure μ := ⟨hprob⟩
  have hzero : μ (Iic 0)=0 := by
    rw [realDensityLaw_apply hq measurableSet_Iic]
    apply (lintegral_eq_zero_iff hq.ennreal_ofReal).2
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [hsupp x hx,ENNReal.ofReal_zero,Pi.zero_apply]
  have heq : Iic L=Iic 0∪Ioc 0 L := by
    ext x
    constructor
    · intro hx
      rcases le_total x 0 with h|h
      · exact Or.inl h
      · rcases eq_or_lt_of_le h with he|hh
        · exact Or.inl he.ge
        · exact Or.inr ⟨hh,hx⟩
    · rintro (hx|hx)
      · exact hx.trans hL
      · exact hx.2
  have hmass : μ.real (Iic L)=μ.real (Ioc 0 L) := by
    rw [heq,measureReal_union (μ:=μ)
      (show Disjoint (Iic (0:ℝ)) (Ioc 0 L) from disjoint_left.mpr fun x hx hy=>not_lt_of_ge hx hy.1)
      measurableSet_Ioc]
    have hz : μ.real (Iic 0)=0 := by rw [measureReal_def,hzero,ENNReal.toReal_zero]
    rw [hz,zero_add]
  have H := measureReal_add_measureReal_compl (μ:=μ) measurableSet_Iic (s:=Iic L)
  rw [measureReal_univ_eq_one,compl_Iic,hmass] at H
  exact H

/-- Exact upper comparison for any subset (not required to be an interval)
of at most δ times the **Lebesgue length** of a positive superlevel
interval. RHS is the global probability clock, not a renormalized law. -/
theorem logConcaveDensity_superlevel_bathtub {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hlog : LogConcaveDensity1D w)
    (hprob : realDensityLaw w univ=1) {A : Set ℝ} (hA : MeasurableSet A)
    {h δ : ℝ} (hh : 0<h) (hδ : 0<δ) (hδ1 : δ<1)
    (hvol : volume A≤ENNReal.ofReal (δ*levelLength w h)) :
    (realDensityLaw w).real A≤1-(1-(realDensityLaw w).real (densityLevel w h))^δ := by
  let q := decreasingRearrangement w
  let L := levelLength w h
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
  have hcomp := decreasingRearrangement_largest_mass hw hn hM hbound hc hA
    (mul_nonneg hδ.le hL) hvol
  have hcompR : μ.real A≤ν.real (Ioc 0 (δ*L)) := ENNReal.toReal_mono (measure_ne_top _ _) hcomp
  have hmass := decreasingRearrangement_superlevel_mass hw hn hM hbound hc hh
  have hmassR : μ.real (densityLevel w h)=ν.real (Ioc 0 L) := congrArg ENNReal.toReal hmass
  have hclock := logConcaveDensity_survival_clock hq hnq hlogq hqsupp hpq hL hδ hδ1
  have hclockR : (ν.real (Ioi L))^δ≤ν.real (Ioi (δ*L)) := by
    have H := ENNReal.toReal_mono (measure_ne_top ν _) hclock
    rw [←ENNReal.toReal_rpow] at H
    exact H
  have hsum := realDensityLaw_prefix_complement hq hqsupp hpq hL
  have hsum' := realDensityLaw_prefix_complement hq hqsupp hpq (mul_nonneg hδ.le hL)
  have he : ν.real (Ioi L)=1-μ.real (densityLevel w h) := by linarith
  rw [he] at hclockR
  linarith


end
end R193.Actual
