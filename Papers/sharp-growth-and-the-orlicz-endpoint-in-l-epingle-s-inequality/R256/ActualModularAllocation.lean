import R256.ActualLuxemburg
import R256.ActualAllocation

/-! The corresponding modular length allocation for arbitrary nonnegative gauges on actual [0,1].
Using open windows changes no integral bound, and gives lower semicontinuous powered
oscillation even without continuity of the path in its time variable. -/
namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

noncomputable def windowTermPhi (Φ : ℝ→ℝ) (m : ℝ → H) (k : ℕ)
    (s t : Icc (0 : ℝ) 1) (x : ℝ) : ℝ≥0∞ :=
  if |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) then
    ENNReal.ofReal ((2 : ℝ)^k * Φ ‖m t - m s‖)
  else 0

noncomputable def allocationPhi (Φ : ℝ→ℝ) (m : ℝ → H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨆ s : Icc (0 : ℝ) 1, ⨆ t : Icc (0 : ℝ) 1, windowTermPhi Φ m k s t x

theorem lsc_windowTermPhi (Φ : ℝ→ℝ) (m : ℝ → H) (k : ℕ) (s t : Icc (0 : ℝ) 1) :
    LowerSemicontinuous (windowTermPhi Φ m k s t) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  let c := ENNReal.ofReal ((2 : ℝ)^k * Φ ‖m t - m s‖)
  by_cases hc : a < c
  · have heq : (windowTermPhi Φ m k s t) ⁻¹' Ioi a =
        {x : ℝ | |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))} := by
      ext x
      by_cases hx : |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))
      · change a < windowTermPhi Φ m k s t x ↔ _
        rw [windowTermPhi, if_pos hx]
        exact iff_of_true hc hx
      · change a < windowTermPhi Φ m k s t x ↔ _
        rw [windowTermPhi, if_neg hx]
        exact iff_of_false (not_lt_of_ge bot_le) hx
    rw [heq]
    exact (isOpen_lt (show Continuous (fun x : ℝ => |(s:ℝ)-x|) by fun_prop)
      (continuous_const (y := (2:ℝ)^(-(k:ℤ))))).inter
      (isOpen_lt (show Continuous (fun x : ℝ => |(t:ℝ)-x|) by fun_prop) continuous_const)
  · have heq : (windowTermPhi Φ m k s t) ⁻¹' Ioi a = ∅ := by
      ext x
      by_cases hx : |(s : ℝ)-x| < (2 : ℝ)^(-(k : ℤ)) ∧
                     |(t : ℝ)-x| < (2 : ℝ)^(-(k : ℤ))
      · change a < windowTermPhi Φ m k s t x ↔ False
        rw [windowTermPhi, if_pos hx]
        exact iff_false_intro hc
      · change a < windowTermPhi Φ m k s t x ↔ False
        rw [windowTermPhi, if_neg hx]
        exact iff_false_intro (not_lt_of_ge bot_le)
    rw [heq]
    exact isOpen_empty

theorem measurable_allocationPhi (Φ : ℝ→ℝ) (m : ℝ → H) :
    Measurable (allocationPhi Φ m) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun k => lowerSemicontinuous_iSup fun s =>
    lowerSemicontinuous_iSup fun t => lsc_windowTermPhi Φ m k s t

theorem lengthPhi_pointwise (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) {x : ℝ} (hx : x ∈ Ioo s t) :
    ENNReal.ofReal (Φ ‖m t - m s‖) ≤
      ENNReal.ofReal (2 * (t-s)) * allocationPhi Φ m x := by
  have hh : 0 < t-s := sub_pos.mpr hst
  have hh1 : t-s ≤ 1 := by linarith
  obtain ⟨k,hlo,hhi⟩ := R256.exists_dyadic_scale hh hh1
  let a : Icc (0:ℝ) 1 := ⟨s,hs, hst.le.trans ht⟩
  let b : Icc (0:ℝ) 1 := ⟨t,hs.trans hst.le,ht⟩
  have hwindow : |(a : ℝ)-x| < (2 : ℝ)^(-(k:ℤ)) ∧
                  |(b : ℝ)-x| < (2 : ℝ)^(-(k:ℤ)) := by
    change |s-x| < _ ∧ |t-x| < _
    rw [abs_of_neg (by linarith [hx.1]), abs_of_pos (by linarith [hx.2])]
    exact ⟨lt_of_lt_of_le (by linarith [hx.2]) hhi,
      lt_of_lt_of_le (by linarith [hx.1]) hhi⟩
  have henv : ENNReal.ofReal ((2 : ℝ)^k * Φ ‖m t - m s‖) ≤ allocationPhi Φ m x := by
    unfold allocationPhi
    apply le_iSup_of_le k
    apply le_iSup_of_le a
    apply le_iSup_of_le b
    rw [windowTermPhi, if_pos hwindow]
  have hnum : 1 ≤ 2 * (t-s) * (2 : ℝ)^k := by
    rw [zpow_neg, show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by push_cast; rfl, zpow_natCast] at hlo
    have hh' := (inv_lt_iff_one_lt_mul₀ (show 0 < (2:ℝ)^(k+1) by positivity)).mp hlo
    rw [pow_succ] at hh'
    nlinarith
  calc ENNReal.ofReal (Φ ‖m t - m s‖)
      ≤ ENNReal.ofReal ((2 * (t-s) * (2:ℝ)^k) * Φ ‖m t - m s‖) := by
        apply ENNReal.ofReal_le_ofReal
        have hn := hΦ _ (norm_nonneg (m t - m s))
        nlinarith
    _ = ENNReal.ofReal (2 * (t-s)) * ENNReal.ofReal ((2:ℝ)^k * Φ ‖m t - m s‖) := by
        rw [mul_assoc]
        exact ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := mul_le_mul_left' henv _

theorem lengthPhi_interval (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t) :
    ENNReal.ofReal (Φ ‖m t - m s‖) ≤
      2 * ∫⁻ x in Ioo s t, allocationPhi Φ m x := by
  have hh : 0 < t-s := sub_pos.mpr hst
  have h := lintegral_mono_ae (μ := volume.restrict (Ioo s t))
    (f := fun _ => ENNReal.ofReal (Φ ‖m t - m s‖))
    (g := fun x => ENNReal.ofReal (2 * (t-s)) * allocationPhi Φ m x) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact lengthPhi_pointwise Φ hΦ m hs ht hst hx)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    lintegral_const_mul _ (measurable_allocationPhi Φ m),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_ofNat] at h
  have hnonzero : ENNReal.ofReal (t-s) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hh)
  have hfinite := ENNReal.ofReal_ne_top (r := t-s)
  have hh' : ENNReal.ofReal (t-s) * ENNReal.ofReal (Φ ‖m t - m s‖) ≤
      ENNReal.ofReal (t-s) * (2 * ∫⁻ x in Ioo s t, allocationPhi Φ m x) := by
    convert h using 1 <;> simp only [mul_comm, mul_left_comm, mul_assoc]
  exact (ENNReal.mul_le_mul_left hnonzero hfinite).mp hh' 

theorem lengthPhi_partition (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) {n : ℕ}
    (π : Fin (n+1) → ℝ) (hπ : StrictMono π) (hmem : ∀ i, π i ∈ Icc 0 1) :
    (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖)) ≤
      2 * ∫⁻ x in Icc 0 1, allocationPhi Φ m x := by
  calc (∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖))
      ≤ ∑ i : Fin n, 2 * ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        apply Finset.sum_le_sum
        intro i hi
        exact lengthPhi_interval Φ hΦ m (hmem i.castSucc).1 (hmem i.succ).2 (hπ (Fin.castSucc_lt_succ i))
    _ = 2 * ∑ i : Fin n, ∫⁻ x in Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        rw [Finset.mul_sum]
    _ = 2 * ∫⁻ x in ⋃ i : Fin n, Ioo (π i.castSucc) (π i.succ), allocationPhi Φ m x := by
        congr 1
        rw [lintegral_iUnion (fun i => measurableSet_Ioo)]
        · rw [tsum_fintype]
        · intro i j hij
          rcases lt_or_gt_of_ne hij with h | h
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : i.succ ≤ j.castSucc := by
              change i.val + 1 ≤ j.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hx.2.trans' hy.1)
          · apply Set.disjoint_left.mpr
            intro x hx hy
            have hle : j.succ ≤ i.castSucc := by
              change j.val + 1 ≤ i.val
              exact Nat.succ_le_of_lt h
            have := hπ.monotone hle
            exact not_lt_of_ge this (hy.2.trans' hx.1)
    _ ≤ _ := by
        apply mul_le_mul_left'
        apply lintegral_mono' (Measure.restrict_mono _ le_rfl) le_rfl
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact ⟨(hmem i.castSucc).1.trans hi.1.le,hi.2.le.trans (hmem i.succ).2⟩

noncomputable def continuousModular (Φ : ℝ→ℝ) (m : ℝ → H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℝ,
    if StrictMono π ∧ ∀ i, π i ∈ Icc 0 1 then
      ∑ i : Fin n, ENNReal.ofReal (Φ ‖m (π i.succ) - m (π i.castSucc)‖) else 0

theorem lengthPhi_all_partitions (Φ : ℝ→ℝ) (hΦ : ∀ d≥0, 0≤Φ d) (m : ℝ → H) :
    continuousModular Φ m ≤ 2 * ∫⁻ x in Icc 0 1, allocationPhi Φ m x := by
  unfold continuousModular
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases h : StrictMono π ∧ ∀ i, π i ∈ Icc 0 1
  · simpa [h] using lengthPhi_partition Φ hΦ m π h.1 h.2
  · rw [if_neg h]
    exact bot_le

end R256.Actual
