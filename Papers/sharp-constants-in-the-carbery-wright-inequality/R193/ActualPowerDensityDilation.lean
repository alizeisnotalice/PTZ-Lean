import R193.ActualPowerSurvival

namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem clipped_closed_levels {w : ℝ→ℝ} (hc : ∀ r>0,IsCompact (densityLevel w r))
    (h : ℝ) : ∀ r>0,IsClosed {x | r≤clippedDensity w h x} := by
  intro r hr
  by_cases hh : r≤h
  · have he : {x | r≤clippedDensity w h x}=densityLevel w r := by ext x; simp [clippedDensity,densityLevel,hh]
    rw [he]
    exact (hc r hr).isClosed
  · have he : {x | r≤clippedDensity w h x}=∅ := by ext x; simp [clippedDensity,hh]
    rw [he]
    exact isClosed_empty

theorem positive_central_interval_right {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hpower : PowerConcaveDensity1D (σ/(1-σ)) w)
    (hprob : realDensityLaw w univ=1) {F : Set ℝ} (hF : IsCompact F)
    {T a b m : ℝ} (hT : 1<T) (ha : a∉realDilation F T)
    (ham : a≤m) (hmb : m≤b)
    (hleft : MonotoneOn w (Iic m)) (hright : AntitoneOn w (Ici m))
    (hend : w b≤w a) (hpos : 0<w a) :
    ∃ J⊆Ioo a b, MeasurableSet J ∧
      (realDensityLaw w).real (F∩Ioo a b)≤(1/T)*
        ((realDensityLaw w).real (Ioo a b)-(realDensityLaw w).real J)
      +positiveMassClock σ (1/T) ((realDensityLaw w).real J) := by
  let S := Icc a b∩{x | w a≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right (hc _ hpos).isClosed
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
  have hprefix := actual_closed_weighted_prefix_right hF (clippedDensity_measurable hw h)
    (clipped_closed_levels hc h)
    (clippedDensity_nonneg hn (hn a)) hT ha (ham.trans hmb) hmono
  have hclip : realDensityLaw (clippedDensity w h) (F∩I)≤ENNReal.ofReal δ*realDensityLaw (clippedDensity w h) I :=
    ennreal_scaled_fraction (by linarith) (hprefix.trans (measure_mono inter_subset_right))
  have hvol := nondilated_prefix_length hF hT ha hac
  have H := actual_central_density_budget_clock hw hn hM hbound hc hprob
    hF.measurableSet (I:=I) (J:=J) measurableSet_Ioc measurableSet_Ioc hJI hJf
    htop (hn a) hδ hδ1 hJdensity hOutside hvol hclip
    (top_mass_positive_clock hσ hσ1 hw hn hM hbound hc hpower hprob measurableSet_Ioc hJf htop hpos hJdensity hδ hδ1)
  let J' := Ioo a c
  have hJ' : (realDensityLaw w).real J=(realDensityLaw w).real J' := by
    simpa [J,J'] using density_mass_Ioc_to_Ioo w univ a c
  have hI' : (realDensityLaw w).real I=(realDensityLaw w).real (Ioo a b) := by
    simpa [I] using density_mass_Ioc_to_Ioo w univ a b
  have hFI' : (realDensityLaw w).real (F∩I)=(realDensityLaw w).real (F∩Ioo a b) :=
    density_mass_Ioc_to_Ioo w F a b
  rw [hJ',hI',hFI'] at H
  exact ⟨J',fun x hx=>⟨hx.1,hx.2.trans_le hcb⟩,measurableSet_Ioo,H⟩

theorem positive_central_interval_left {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hpower : PowerConcaveDensity1D (σ/(1-σ)) w)
    (hprob : realDensityLaw w univ=1) {F : Set ℝ} (hF : IsCompact F)
    {T a b m : ℝ} (hT : 1<T) (hb : b∉realDilation F T)
    (ham : a≤m) (hmb : m≤b)
    (hleft : MonotoneOn w (Iic m)) (hright : AntitoneOn w (Ici m))
    (hend : w a≤w b) (hpos : 0<w b) :
    ∃ J⊆Ioo a b, MeasurableSet J ∧
      (realDensityLaw w).real (F∩Ioo a b)≤(1/T)*
        ((realDensityLaw w).real (Ioo a b)-(realDensityLaw w).real J)
      +positiveMassClock σ (1/T) ((realDensityLaw w).real J) := by
  let S := Icc a b∩{x | w b≤w x}
  have hS : IsCompact S := isCompact_Icc.inter_right (hc _ hpos).isClosed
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
  have hsuffix := actual_closed_weighted_suffix_left hF (clippedDensity_measurable hw h)
    (clipped_closed_levels hc h)
    (clippedDensity_nonneg hn (hn b)) hT hb (ham.trans hmb) hmono
  have hclip : realDensityLaw (clippedDensity w h) (F∩I)≤ENNReal.ofReal δ*realDensityLaw (clippedDensity w h) I :=
    ennreal_scaled_fraction (by linarith) (hsuffix.trans (measure_mono inter_subset_right))
  have hvol := nondilated_suffix_length hF hT hb hcb
  have H := actual_central_density_budget_clock hw hn hM hbound hc hprob
    hF.measurableSet (I:=I) (J:=J) measurableSet_Ico measurableSet_Ico hJI hJf
    htop (hn b) hδ hδ1 hJdensity hOutside hvol hclip
    (top_mass_positive_clock hσ hσ1 hw hn hM hbound hc hpower hprob measurableSet_Ico hJf htop hpos hJdensity hδ hδ1)
  let J' := Ioo c b
  have hJ' : (realDensityLaw w).real J=(realDensityLaw w).real J' := by
    simpa [J,J'] using density_mass_Ico_to_Ioo w univ c b
  have hI' : (realDensityLaw w).real I=(realDensityLaw w).real (Ioo a b) := by
    simpa [I] using density_mass_Ico_to_Ioo w univ a b
  have hFI' : (realDensityLaw w).real (F∩I)=(realDensityLaw w).real (F∩Ioo a b) :=
    density_mass_Ico_to_Ioo w F a b
  rw [hJ',hI',hFI'] at H
  exact ⟨J',fun x hx=>⟨lt_of_le_of_lt hac hx.1,hx.2⟩,measurableSet_Ioo,H⟩

theorem actual_power_density_dilation_compact {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) {w : ℝ→ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hpower : PowerConcaveDensity1D (σ/(1-σ)) w)
    (hprob : realDensityLaw w univ=1) (hmode : ∃ m : ℝ, 0<w m ∧ ∀ x,w x≤w m) {F : Set ℝ} (hF : IsCompact F)
    {T : ℝ} (hT : 1<T) :
    (realDensityLaw w).real (realDilation F T)ᶜ≤(max (1-T+T*((realDensityLaw w).real Fᶜ)^σ) 0)^(1/σ) := by
  let μ := realDensityLaw w
  let D := realDilation F T
  let δ:=1/T
  have hδ : 0<δ := by unfold δ; positivity
  have hδ1 : δ<1 := (div_lt_one (by linarith)).2 hT
  letI : IsProbabilityMeasure μ := ⟨hprob⟩
  have hDm : MeasurableSet D := (actual_realDilation_open hF (by linarith)).measurableSet
  obtain ⟨m,hmpos,hm⟩ := hmode
  have hlog := powerDensity_imp_logConcave (div_pos hσ (sub_pos.mpr hσ1)) hn hpower
  have hleft := logConcaveDensity_monotone_left hn hlog hm
  have hright := logConcaveDensity_monotone_right hn hlog hm
  obtain ⟨R,hR,hmR,hFR,hDR⟩ := realDilation_bounded_with_source hF hT m
  obtain ⟨a,b,hRa,ham,hmb,hbR,ha,hb,hcentral⟩ := realDilation_central_endpoints hF hT hmR hDR
  have hab := ham.trans hmb
  have hdcompl := measureReal_add_measureReal_compl (μ:=μ) hDm
  rw [measureReal_univ_eq_one] at hdcompl
  by_cases hDm1 : μ.real D=1
  · have hz : μ.real Dᶜ=0 := by linarith
    change μ.real Dᶜ≤_
    rw [hz]
    exact Real.rpow_nonneg (le_max_right _ _) _
  have hpos : 0<w a ∨ 0<w b := by
    by_contra h
    have ha0 : w a=0 := le_antisymm (le_of_not_gt (fun ha=>h (Or.inl ha))) (hn a)
    have hb0 : w b=0 := le_antisymm (le_of_not_gt (fun hb=>h (Or.inr hb))) (hn b)
    have hz : ∀ x∈(univ: Set ℝ)\Ioo a b,w x=0 := by
      intro x hx
      rcases le_or_gt x a with hxa|hax
      · exact le_antisymm ((hleft (hxa.trans ham) ham hxa).trans_eq ha0) (hn x)
      · have hbx : b≤x := le_of_not_gt (fun hxb=>hx.2 ⟨hax,hxb⟩)
        exact le_antisymm ((hright hmb (hmb.trans hbx) hbx).trans_eq hb0) (hn x)
    have H := realDensityLaw_restrict_zero_outside hw MeasurableSet.univ measurableSet_Ioo hz
    rw [univ_inter,hprob] at H
    have H' : (1:ℝ)=μ.real (Ioo a b) := by exact by simpa [measureReal_def,μ] using congrArg ENNReal.toReal H
    exact hDm1 (le_antisymm measureReal_le_one (H'.trans_le (measureReal_mono hcentral)))
  have htailL := actual_closed_weighted_suffix_left hF hw (fun r hr=>(hc r hr).isClosed) hn hT ha hRa
    (fun x hx y hy hxy=>hleft (hx.2.trans ham) (hy.2.trans ham) hxy)
  have htailR := actual_closed_weighted_prefix_right hF hw (fun r hr=>(hc r hr).isClosed) hn hT hb hbR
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
      μ.real (F∩Ioo a b)≤δ*(μ.real (Ioo a b)-μ.real J)+positiveMassClock σ δ (μ.real J) := by
    rcases le_total (w a) (w b) with h|h
    · exact positive_central_interval_left hσ hσ1 hw hn hmpos.le hm hc hpower hprob hF hT hb ham hmb hleft hright h
        (hpos.elim (fun ha=>ha.trans_le h) id)
    · exact positive_central_interval_right hσ hσ1 hw hn hmpos.le hm hc hpower hprob hF hT ha ham hmb hleft hright h
        (hpos.elim id (fun hb=>hb.trans_le h))
  obtain ⟨J,hJ,hJm,hJbound⟩ := hrightleft
  have hpartF := density_mass_three_parts w hF.measurableSet hab
  have hpartD := density_mass_three_parts w hDm hab
  rw [inter_eq_right.mpr hcentral] at hpartD
  have hFmass : μ.real F≤δ*(μ.real D-μ.real J)+positiveMassClock σ δ (μ.real J) := by
    change μ.real F=μ.real (F∩Iio a)+μ.real (F∩Ioo a b)+μ.real (F∩Ioi b) at hpartF
    change μ.real D=μ.real (D∩Iio a)+μ.real (Ioo a b)+μ.real (D∩Ioi b) at hpartD
    change μ.real (F∩Iio a)≤δ*μ.real (D∩Iio a) at hlR
    change μ.real (F∩Ioi b)≤δ*μ.real (D∩Ioi b) at hrR
    nlinarith
  have hjd : μ.real J≤μ.real D := measureReal_mono (hJ.trans hcentral)
  have hpow := positiveMassClock_slope hσ hσ1 hδ hδ1 measureReal_nonneg hjd measureReal_le_one
  have hfcompl := measureReal_add_measureReal_compl (μ:=μ) hF.measurableSet
  rw [measureReal_univ_eq_one] at hfcompl
  have H : ((1-δ)+δ*(1-μ.real D)^σ)^(1/σ)≤1-μ.real F := by
    unfold positiveMassClock at hFmass hpow
    linarith
  have hbase : 0≤(1-δ)+δ*(1-μ.real D)^σ := add_nonneg (sub_nonneg.mpr hδ1.le) (mul_nonneg hδ.le (Real.rpow_nonneg (sub_nonneg.mpr measureReal_le_one) _))
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) H hσ.le
  rw [←Real.rpow_mul hbase,show 1/σ*σ=1 by field_simp,Real.rpow_one] at H'
  have hD' : 1-μ.real D=μ.real Dᶜ := by linarith
  have hF' : 1-μ.real F=μ.real Fᶜ := by linarith
  rw [hD',hF'] at H'
  have H'' := mul_le_mul_of_nonneg_left H' (show 0≤T by linarith)
  have he : T*((1-δ)+δ*(μ.real Dᶜ)^σ)=T-1+(μ.real Dᶜ)^σ := by
    dsimp [δ]
    field_simp <;> ring
  rw [he] at H''
  have Hbound : (μ.real Dᶜ)^σ≤max (1-T+T*(μ.real Fᶜ)^σ) 0 :=
    (show (μ.real Dᶜ)^σ≤1-T+T*(μ.real Fᶜ)^σ by linarith).trans (le_max_left _ _)
  have Hfin := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg _) Hbound (show 0≤1/σ by positivity)
  rw [←Real.rpow_mul measureReal_nonneg,show σ*(1/σ)=1 by field_simp,Real.rpow_one] at Hfin
  exact Hfin

end
end R193.Actual
