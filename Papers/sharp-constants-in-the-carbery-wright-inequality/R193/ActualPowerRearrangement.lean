import R193.ActualPowerNeedleDensity

/-! Positive-power rearrangement and its real one-dimensional integral
comparison. The proof preserves γ=σ/(1−σ), hence the exact σ survival
rather than merely its log-concave relaxation. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 4000000

def PowerConcaveDensity1D (γ : ℝ) (w : ℝ→ℝ) : Prop :=
  ∀ x y : ℝ, 0<w x → 0<w y → ∀ s : ℝ, 0<s → s<1 →
    (1-s)*(w x)^γ+s*(w y)^γ≤(w ((1-s)*x+s*y))^γ

theorem powerDensity_imp_logConcave {γ : ℝ} (hγ : 0<γ)
    {w : ℝ→ℝ} (hn : ∀ x,0≤w x) (h : PowerConcaveDensity1D γ w) :
    LogConcaveDensity1D w := by
  intro x y s hs hs1
  by_cases hx : w x=0
  · rw [hx,Real.zero_rpow (by linarith : 1-s≠0),zero_mul]
    exact hn _
  by_cases hy : w y=0
  · rw [hy,Real.zero_rpow hs.ne',mul_zero]
    exact hn _
  have H := h x y (lt_of_le_of_ne (hn x) (Ne.symm hx)) (lt_of_le_of_ne (hn y) (Ne.symm hy)) s hs hs1
  have H' := (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hs1.le) hs.le
    (Real.rpow_nonneg (hn x) γ) (Real.rpow_nonneg (hn y) γ) (show 1-s+s=1 by ring)).trans H
  apply (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg (hn x) _) (Real.rpow_nonneg (hn y) _))
    (hn _) hγ).1
  rw [Real.mul_rpow (Real.rpow_nonneg (hn x) _) (Real.rpow_nonneg (hn y) _),
    ←Real.rpow_mul (hn x),←Real.rpow_mul (hn y),mul_comm (1-s) γ,mul_comm s γ,
    Real.rpow_mul (hn x),Real.rpow_mul (hn y)]
  exact H'

theorem needleCut_powerConcave {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {a b : ℝ} (ha : a∈needleInterior μ c) (hb : b∈needleInterior μ c) :
    PowerConcaveDensity1D (σ/(1-σ)) (needleCutDensity μ c a b) := by
  intro x y hx hy s hs hs1
  have hxI : x∈Icc a b := by
    by_contra h
    rw [needleCutDensity,indicator_of_notMem h] at hx
    linarith
  have hyI : y∈Icc a b := by
    by_contra h
    rw [needleCutDensity,indicator_of_notMem h] at hy
    linarith
  have hzI : (1-s)*x+s*y∈Icc a b :=
    convex_Icc a b hxI hyI (sub_nonneg.mpr hs1.le) hs.le (by ring)
  have hI : Icc a b⊆needleInterior μ c := (needleInterior_convex c).ordConnected.out ha hb
  have H := (needleDensity_power_concave hσ hσ1 hμ hc hAff hnull hbd).2 (hI hxI) (hI hyI)
    (sub_nonneg.mpr hs1.le) hs.le (by ring)
  simpa [needleCutDensity,indicator_of_mem hxI,indicator_of_mem hyI,indicator_of_mem hzI,smul_eq_mul] using H

theorem power_level_length_mix {γ : ℝ} (hγ : 0<γ) {w : ℝ→ℝ} (hn : ∀ x,0≤w x)
    (hw : PowerConcaveDensity1D γ w) (hc : ∀ r>0,IsCompact (densityLevel w r))
    {r t s : ℝ} (hr : 0<r) (ht : 0<t) (hs : 0<s) (hs1 : s<1)
    (hR : (densityLevel w r).Nonempty) (hT : (densityLevel w t).Nonempty) :
    (1-s)*levelLength w r+s*levelLength w t≤levelLength w (((1-s)*r^γ+s*t^γ)^(1/γ)) := by
  have hlog := powerDensity_imp_logConcave hγ hn hw
  obtain ⟨a,b,hab,heR⟩ := nonempty_compact_densityLevel_interval hlog hr (hc _ hr) hR
  obtain ⟨c,d,hcd,heT⟩ := nonempty_compact_densityLevel_interval hlog ht (hc _ ht) hT
  let u := ((1-s)*r^γ+s*t^γ)^(1/γ)
  have hv : 0<(1-s)*r^γ+s*t^γ := add_pos
    (mul_pos (sub_pos.mpr hs1) (Real.rpow_pos_of_pos hr γ)) (mul_pos hs (Real.rpow_pos_of_pos ht γ))
  have hu : 0<u := Real.rpow_pos_of_pos hv _
  have H : ∀ x∈densityLevel w r,∀ y∈densityLevel w t,
      (1-s)*x+s*y∈densityLevel w u := by
    intro x hx y hy
    change u≤w ((1-s)*x+s*y)
    apply (Real.rpow_le_rpow_iff hu.le (hn _) hγ).1
    unfold u
    rw [←Real.rpow_mul hv.le,show 1/γ*γ=1 by field_simp,Real.rpow_one]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hx hγ.le) (by linarith))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hy hγ.le) hs.le)).trans
      (hw x y (hr.trans_le hx) (ht.trans_le hy) s hs hs1)
  have ha : a∈densityLevel w r := by rw [heR]; exact ⟨le_rfl,hab⟩
  have hb : b∈densityLevel w r := by rw [heR]; exact ⟨hab,le_rfl⟩
  have hc' : c∈densityLevel w t := by rw [heT]; exact ⟨le_rfl,hcd⟩
  have hd' : d∈densityLevel w t := by rw [heT]; exact ⟨hcd,le_rfl⟩
  have hU : Icc ((1-s)*a+s*c) ((1-s)*b+s*d)⊆densityLevel w u :=
    (densityLevel_convex hlog hu).ordConnected.out (H a ha c hc') (H b hb d hd')
  have hlen := measureReal_mono (μ:=volume) hU (hc u hu).measure_ne_top
  have hle : (1-s)*a+s*c≤(1-s)*b+s*d :=
    add_le_add (mul_le_mul_of_nonneg_left hab (by linarith)) (mul_le_mul_of_nonneg_left hcd hs.le)
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hle)] at hlen
  unfold levelLength
  rw [heR,heT,Real.volume_real_Icc,Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hab),max_eq_left (sub_nonneg.mpr hcd)]
  change (1-s)*(b-a)+s*(d-c)≤volume.real (densityLevel w u)
  linarith

theorem decreasingRearrangement_powerConcave {γ : ℝ} (hγ : 0<γ) {w : ℝ→ℝ} {M : ℝ}
    (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hw : PowerConcaveDensity1D γ w) :
    PowerConcaveDensity1D γ (decreasingRearrangement w) := by
  let q := decreasingRearrangement w
  have hnq := decreasingRearrangement_nonneg hM hbound
  intro x y hxpos hypos s hs hs1
  change (1-s)*(q x)^γ+s*(q y)^γ≤(q ((1-s)*x+s*y))^γ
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
  let L := (1-s)*(q x)^γ+s*(q y)^γ
  have hL : 0<L := add_pos (mul_pos (sub_pos.mpr hs1) (Real.rpow_pos_of_pos hxpos γ))
    (mul_pos hs (Real.rpow_pos_of_pos hypos γ))
  have hmix := power_level_length_mix hγ hn hw hc hxpos hypos hs hs1 hRx hRy
  have hqpos : 0<L^(1/γ) := Real.rpow_pos_of_pos hL _
  have H : (1-s)*x+s*y∈Ioc 0 (levelLength w (L^(1/γ))) :=
    ⟨add_pos (mul_pos (sub_pos.mpr hs1) hxl.1) (mul_pos hs hyl.1),
      (add_le_add (mul_le_mul_of_nonneg_left hxl.2 (by linarith))
        (mul_le_mul_of_nonneg_left hyl.2 hs.le)).trans hmix⟩
  rw [←decreasingRearrangement_level hM hbound hc hqpos] at H
  have H' := Real.rpow_le_rpow hqpos.le H hγ.le
  rw [←Real.rpow_mul hL.le,show 1/γ*γ=1 by field_simp,Real.rpow_one] at H'
  exact H'

theorem decreasingRearrangement_bound {w : ℝ→ℝ} {M : ℝ}
    (hM : 0≤M) (hbound : ∀ x,w x≤M) :
    ∀ x,decreasingRearrangement w x≤M := by
  intro x
  unfold decreasingRearrangement
  split_ifs with hx
  · apply csSup_le (rearrangeCandidates_nonempty w x)
    rintro r ⟨hr,hr0|hrx⟩
    · rwa [hr0]
    · by_contra! q
      have he : densityLevel w r=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact not_le_of_gt q (hy.trans (hbound y))
      rw [levelLength,he,measureReal_empty] at hrx
      linarith
  · exact hM

end
end R193.Actual
