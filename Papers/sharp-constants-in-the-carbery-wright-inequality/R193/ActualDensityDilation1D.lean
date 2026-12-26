import R193.ActualCentralDilation

/-! Complete one-dimensional compact-source dilation for true log-concave
continuous probability densities with finite positive compact level sets.
No affine-needle or dilation theorem is assumed. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem logConcaveDensity_exists_mode {w : ℝ→ℝ} (hw : Continuous w)
    (hn : ∀ x,0≤w x) (hc : ∀ r>0,IsCompact (densityLevel w r))
    (hprob : realDensityLaw w univ=1) :
    ∃ m : ℝ, 0<w m ∧ ∀ x,w x≤w m := by
  have hpos : ∃ x,0<w x := by
    by_contra! H
    have hz : ∀ x,w x=0 := fun x=>le_antisymm (H x) (hn x)
    have hzero : realDensityLaw w univ=0 := by
      rw [realDensityLaw_apply hw.measurable MeasurableSet.univ]
      simp [hz]
    rw [hzero] at hprob
    exact zero_ne_one hprob
  obtain ⟨x,hx⟩ := hpos
  have hne : (densityLevel w (w x)).Nonempty := ⟨x,show w x≤w x from le_rfl⟩
  obtain ⟨m,hm,hmax⟩ := (hc (w x) hx).exists_isMaxOn hne hw.continuousOn
  refine ⟨m,hx.trans_le hm,?_⟩
  intro y
  by_cases hy : w x≤w y
  · exact hmax hy
  · exact (le_of_not_ge hy).trans hm

theorem logConcaveDensity_monotone_left {w : ℝ→ℝ} (hn : ∀ x,0≤w x)
    (hlog : LogConcaveDensity1D w) {m : ℝ} (hm : ∀ x,w x≤w m) :
    MonotoneOn w (Iic m) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl|hxy
  · exact le_refl (w x)
  rcases eq_or_lt_of_le (show y≤m from hy) with rfl|hym
  · exact hm _
  by_cases h0 : w x=0
  · rw [h0]; exact hn _
  have hxp : 0<w x := lt_of_le_of_ne (hn _) (Ne.symm h0)
  let s:=(y-x)/(m-x)
  have hmx : x<m := hxy.trans hym
  have hs : 0<s := div_pos (sub_pos.mpr hxy) (sub_pos.mpr hmx)
  have hs1 : s<1 := (div_lt_one (sub_pos.mpr hmx)).2 (sub_lt_sub_right hym _)
  have he : (1-s)*x+s*m=y := by
    unfold s
    field_simp [sub_ne_zero.mpr (Ne.symm hmx.ne)]
    <;> ring
  have H := hlog x m s hs hs1
  rw [he] at H
  have h0' : w x=(w x)^(1-s)*(w x)^s := by
    rw [←Real.rpow_add hxp,show 1-s+s=1 by ring,Real.rpow_one]
  exact h0'.le.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn _) (hm _) hs.le)
    (Real.rpow_nonneg (hn _) _)).trans H)

theorem logConcaveDensity_monotone_right {w : ℝ→ℝ} (hn : ∀ x,0≤w x)
    (hlog : LogConcaveDensity1D w) {m : ℝ} (hm : ∀ x,w x≤w m) :
    AntitoneOn w (Ici m) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl|hxy
  · exact le_refl (w x)
  rcases eq_or_lt_of_le (show m≤x from hx) with he|hmx
  · rw [←he]; exact hm _
  by_cases h0 : w y=0
  · rw [h0]; exact hn _
  have hyp : 0<w y := lt_of_le_of_ne (hn _) (Ne.symm h0)
  let s:=(x-m)/(y-m)
  have hmy : m<y := hmx.trans hxy
  have hs : 0<s := div_pos (sub_pos.mpr hmx) (sub_pos.mpr hmy)
  have hs1 : s<1 := (div_lt_one (sub_pos.mpr hmy)).2 (sub_lt_sub_right hxy _)
  have he : (1-s)*m+s*y=x := by
    unfold s
    field_simp [sub_ne_zero.mpr (Ne.symm hmy.ne)]
    <;> ring
  have H := hlog m y s hs hs1
  rw [he] at H
  have h0' : w y=(w y)^(1-s)*(w y)^s := by
    rw [←Real.rpow_add hyp,show 1-s+s=1 by ring,Real.rpow_one]
  exact h0'.le.trans ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hn _) (hm _) (by linarith))
    (Real.rpow_nonneg (hn _) _)).trans H)

theorem realDilation_bounded_with_source {F : Set ℝ} (hF : IsCompact F)
    {T : ℝ} (hT : 1<T) (m : ℝ) :
    ∃ R>0, |m|<R ∧ F⊆Ioo (-R) R ∧ realDilation F T⊆Ioo (-R) R := by
  obtain ⟨R0,hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp hF.isBounded
  let R:=|R0|+T*volume.real F+|m|+1
  have hR : 0<R := by dsimp [R]; positivity
  have hmR : |m|<R := by
    dsimp [R]
    have H : 0≤T*volume.real F := mul_nonneg (by linarith) measureReal_nonneg
    linarith [abs_nonneg R0]
  have hFb : ∀ z∈F,|z|≤|R0| := by
    intro z hz
    have H := hR0 hz
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at H
    exact H.trans (le_abs_self _)
  refine ⟨R,hR,hmR,?_,?_⟩
  · intro z hz
    have H := hFb z hz
    have h : |z|<R := by
      dsimp [R]
      have H' : 0≤T*volume.real F := mul_nonneg (by linarith) measureReal_nonneg
      linarith [abs_nonneg m]
    exact abs_lt.mp h
  · intro x hx
    obtain ⟨l,r,hlr,hxl,hfrac⟩ := hx
    have hne : (F∩Icc l r).Nonempty := by
      by_contra h
      have hz : volume.real (F∩Icc l r)=0 := by rw [not_nonempty_iff_eq_empty.mp h,measureReal_empty]
      rw [hz,mul_zero] at hfrac
      linarith
    obtain ⟨z,hz⟩ := hne
    have hdist : |x-z|≤r-l := abs_le.mpr
      ⟨by linarith [hxl.1,hz.2.2],by linarith [hxl.2,hz.2.1]⟩
    have hm : volume.real (F∩Icc l r)≤volume.real F := measureReal_mono inter_subset_left hF.measure_ne_top
    have hlen : r-l<T*volume.real F := hfrac.trans_le (mul_le_mul_of_nonneg_left hm (by linarith))
    have hx' : |x|≤|x-z|+|z| := by
      simpa only [sub_add_cancel] using abs_add_le (x-z) z
    have hb := hFb z hz.1
    have H : |x|<R := by
      dsimp [R]
      linarith [abs_nonneg m]
    exact abs_lt.mp H

theorem realDilation_central_endpoints {F : Set ℝ} (hF : IsCompact F)
    {T R m : ℝ} (hT : 1<T) (hmR : |m|<R)
    (hDR : realDilation F T⊆Ioo (-R) R) :
    ∃ a b : ℝ, -R≤a∧a≤m∧m≤b∧b≤R∧
      a∉realDilation F T∧b∉realDilation F T∧Ioo a b⊆realDilation F T := by
  let D := realDilation F T
  have hD : IsOpen D := actual_realDilation_open hF (by linarith)
  let L := Icc (-R) m∩Dᶜ
  let U := Icc m R∩Dᶜ
  have hL : IsCompact L := isCompact_Icc.inter_right hD.isClosed_compl
  have hU : IsCompact U := isCompact_Icc.inter_right hD.isClosed_compl
  have hLR : -R<m := (abs_lt.mp hmR).1
  have hmU : m<R := (abs_lt.mp hmR).2
  have hLn : L.Nonempty := ⟨-R,⟨le_rfl,hLR.le⟩,fun hx=>(lt_irrefl _ (hDR hx).1)⟩
  have hUn : U.Nonempty := ⟨R,⟨hmU.le,le_rfl⟩,fun hx=>(lt_irrefl _ (hDR hx).2)⟩
  obtain ⟨a,ha,hamax⟩ := hL.exists_isMaxOn hLn continuous_id.continuousOn
  obtain ⟨b,hb,hbmin⟩ := hU.exists_isMinOn hUn continuous_id.continuousOn
  refine ⟨a,b,ha.1.1,ha.1.2,hb.1.1,hb.1.2,ha.2,hb.2,?_⟩
  intro x hx
  by_contra h
  rcases le_total x m with hxm|hmx
  · have hxL : x∈L := ⟨⟨ha.1.1.trans hx.1.le,hxm⟩,h⟩
    exact not_le_of_gt hx.1 (hamax hxL)
  · have hxU : x∈U := ⟨⟨hmx,hx.2.le.trans hb.1.2⟩,h⟩
    exact not_le_of_gt hx.2 (hbmin hxU)

theorem density_mass_three_parts (w : ℝ→ℝ) [IsProbabilityMeasure (realDensityLaw w)]
    {A : Set ℝ} (hA : MeasurableSet A) {a b : ℝ} (hab : a≤b) :
    (realDensityLaw w).real A=(realDensityLaw w).real (A∩Iio a)
      +(realDensityLaw w).real (A∩Ioo a b)+(realDensityLaw w).real (A∩Ioi b) := by
  let μ := realDensityLaw w
  let L := A∩Iio a
  let C := A∩Icc a b
  let R := A∩Ioi b
  have hLR : Disjoint (L∪C) R := by
    apply disjoint_left.mpr
    rintro x (hx|hx) hy
    · exact not_lt_of_ge (hab.trans hy.2.le) hx.2
    · exact not_lt_of_ge hx.2.2 hy.2
  have hLC : Disjoint L C := disjoint_left.mpr (fun x hx hy=>not_lt_of_ge hy.2.1 hx.2)
  have hU : (L∪C)∪R=A := by
    ext x
    constructor
    · rintro ((hx|hx)|hx) <;> exact hx.1
    · intro hx
      rcases lt_or_ge x a with h|h
      · exact Or.inl (Or.inl ⟨hx,h⟩)
      rcases le_total x b with h'|h'
      · exact Or.inl (Or.inr ⟨hx,h,h'⟩)
      · rcases eq_or_lt_of_le h' with h'|h'
        · exact Or.inl (Or.inr ⟨hx,h,h'.ge⟩)
        · exact Or.inr ⟨hx,h'⟩
  have hsum := measureReal_union (μ:=μ) hLR (hA.inter measurableSet_Ioi)
  rw [hU,measureReal_union (μ:=μ) hLC (hA.inter measurableSet_Icc)] at hsum
  have hC : μ.real C=μ.real (A∩Ioc a b) := by
    have he : A∩Ioc a b=C\{a} := by
      ext x
      constructor
      · rintro ⟨hx,ha,hb⟩
        exact ⟨⟨hx,ha.le,hb⟩,fun h=>ne_of_gt ha h⟩
      · rintro ⟨⟨hx,ha,hb⟩,hne⟩
        exact ⟨hx,lt_of_le_of_ne ha (Ne.symm hne),hb⟩
    rw [he,measureReal_diff_null (μ:=μ) (s₂:={a}) (by simp [measureReal_def]) (by simp)]
  rw [hC,density_mass_Ioc_to_Ioo] at hsum
  exact hsum

/-- Full genuine 1D sharp dilation for regular densities. The remaining
passage from an arbitrary compact-set log-concave law is a separate
approximation theorem, not a premise of this regular-density statement. -/
theorem actual_logConcave_density_dilation_compact {w : ℝ→ℝ}
    (hw : Continuous w) (hn : ∀ x,0≤w x)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hlog : LogConcaveDensity1D w)
    (hprob : realDensityLaw w univ=1) {F : Set ℝ} (hF : IsCompact F)
    {T : ℝ} (hT : 1<T) :
    (realDensityLaw w).real (realDilation F T)ᶜ≤((realDensityLaw w).real Fᶜ)^T := by
  let μ := realDensityLaw w
  let D := realDilation F T
  let δ:=1/T
  have hδ : 0<δ := by unfold δ; positivity
  have hδ1 : δ<1 := (div_lt_one (by linarith)).2 hT
  letI : IsProbabilityMeasure μ := ⟨hprob⟩
  have hDm : MeasurableSet D := (actual_realDilation_open hF (by linarith)).measurableSet
  obtain ⟨m,hmpos,hm⟩ := logConcaveDensity_exists_mode hw hn hc hprob
  have hleft := logConcaveDensity_monotone_left hn hlog hm
  have hright := logConcaveDensity_monotone_right hn hlog hm
  obtain ⟨R,hR,hmR,hFR,hDR⟩ := realDilation_bounded_with_source hF hT m
  obtain ⟨a,b,hRa,ham,hmb,hbR,ha,hb,hcentral⟩ := realDilation_central_endpoints hF hT hmR hDR
  have hab := ham.trans hmb
  have htailL := actual_weighted_suffix_left hF hw hn hT ha hRa
    (fun x hx y hy hxy=>hleft (hx.2.trans ham) (hy.2.trans ham) hxy)
  have htailR := actual_weighted_prefix_right hF hw hn hT hb hbR
    (fun x hx y hy hxy=>hright (hmb.trans hx.1) (hmb.trans hy.1) hxy)
  have hL : ∀ A⊆Ioo (-R) R, A∩Ico (-R) a=A∩Iio a := by
    intro A hA
    ext x
    exact ⟨fun hx=>⟨hx.1,hx.2.2⟩,fun hx=>⟨hx.1,(hA hx.1).1.le,hx.2⟩⟩
  have hRt : ∀ A⊆Ioo (-R) R, A∩Ioc b R=A∩Ioi b := by
    intro A hA
    ext x
    exact ⟨fun hx=>⟨hx.1,hx.2.1⟩,fun hx=>⟨hx.1,hx.2,(hA hx.1).2.le⟩⟩
  rw [hL F hFR,hL D hDR] at htailL
  rw [hRt F hFR,hRt D hDR] at htailR
  have hlcomp := ennreal_scaled_fraction (show 0<T by linarith) htailL
  have hrcomp := ennreal_scaled_fraction (show 0<T by linarith) htailR
  have hlR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hlcomp
  have hrR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hrcomp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hδ.le] at hlR hrR
  have hrightleft : ∃ J⊆Ioo a b, MeasurableSet J∧
      μ.real (F∩Ioo a b)≤δ*(μ.real (Ioo a b)-μ.real J)+1-(1-μ.real J)^δ := by
    rcases le_total (w a) (w b) with h|h
    · exact central_interval_left hw hn hmpos.le hm hc hlog hprob hF hT hb ham hmb hleft hright h
    · exact central_interval_right hw hn hmpos.le hm hc hlog hprob hF hT ha ham hmb hleft hright h
  obtain ⟨J,hJ,hJm,hJbound⟩ := hrightleft
  have hpartF := density_mass_three_parts w hF.measurableSet hab
  have hpartD := density_mass_three_parts w hDm hab
  rw [inter_eq_right.mpr hcentral] at hpartD
  have hFmass : μ.real F≤δ*(μ.real D-μ.real J)+1-(1-μ.real J)^δ := by
    change μ.real F=μ.real (F∩Iio a)+μ.real (F∩Ioo a b)+μ.real (F∩Ioi b) at hpartF
    change μ.real D=μ.real (D∩Iio a)+μ.real (Ioo a b)+μ.real (D∩Ioi b) at hpartD
    change μ.real (F∩Iio a)≤δ*μ.real (D∩Iio a) at hlR
    change μ.real (F∩Ioi b)≤δ*μ.real (D∩Ioi b) at hrR
    nlinarith
  have hjd : μ.real J≤μ.real D := measureReal_mono (hJ.trans hcentral)
  have hpow := power_complement_slope measureReal_nonneg hjd measureReal_le_one hδ hδ1
  have hfcompl := measureReal_add_measureReal_compl (μ:=μ) hF.measurableSet
  have hdcompl := measureReal_add_measureReal_compl (μ:=μ) hDm
  rw [measureReal_univ_eq_one] at hfcompl hdcompl
  have H : (1-μ.real D)^δ≤1-μ.real F := by linarith
  have hD' : 1-μ.real D=μ.real Dᶜ := by linarith
  have hF' : 1-μ.real F=μ.real Fᶜ := by linarith
  rw [hD',hF'] at H
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg _) H (show 0≤T by linarith)
  rw [←Real.rpow_mul measureReal_nonneg,show δ*T=1 by dsimp [δ]; field_simp,Real.rpow_one] at H'
  exact H'

end
end R193.Actual
