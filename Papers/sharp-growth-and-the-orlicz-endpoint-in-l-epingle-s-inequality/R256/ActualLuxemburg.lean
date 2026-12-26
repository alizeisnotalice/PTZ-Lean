import R256.ActualVariation

namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

theorem intervalIntegrable_PsiAlpha {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) :
    IntervalIntegrable (fun t => 2 * t / (orliczL t)^α) volume 0 u := by
  apply IntervalIntegrable.mono_fun' ((continuous_const.mul continuous_id).intervalIntegrable 0 u)
  · rw [uIoc_of_le hu]
    have hc : ContinuousOn (fun t : ℝ => 2 * t / (orliczL t)^α) (Ioc 0 u) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hL : ContinuousAt orliczL t := by
        unfold orliczL
        have h1 : ContinuousAt (fun s : ℝ => Real.exp (Real.exp 1) + 1/s) t :=
          continuousAt_const.add (continuousAt_const.div continuousAt_id (ne_of_gt ht0))
        have h2 := h1.log (ne_of_gt (show 0 < Real.exp (Real.exp 1) + 1/t by positivity))
        exact h2.log (ne_of_gt (lt_trans (Real.exp_pos 1) (exp_one_lt_log_arg ht0)))
      have hpow : ContinuousAt (fun t => (orliczL t)^α) t :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (orliczL_pos ht0)))).comp hL
      exact (ContinuousAt.div (continuous_const.mul continuous_id).continuousAt hpow
        (ne_of_gt (Real.rpow_pos_of_pos (orliczL_pos ht0) _))).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hu]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hL := one_le_orliczL ht0
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))]
    exact div_le_self (by positivity) (Real.one_le_rpow hL hα)

theorem monotoneOn_PsiAlpha {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (orliczPsiAlpha α) (Ici 0) := by
  intro u hu v hv huv
  unfold orliczPsiAlpha
  apply intervalIntegral.integral_mono_interval le_rfl hu huv
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (by linarith [ht.1]) (Real.rpow_nonneg (le_of_lt (orliczL_pos ht.1)) _)
  · exact intervalIntegrable_PsiAlpha hα hv

theorem measurable_PsiAlpha_nonneg {α : ℝ} (hα : 0 ≤ α) :
    Measurable (fun u : ℝ => orliczPsiAlpha α (max 0 u)) := by
  apply Monotone.measurable
  intro u v huv
  apply monotoneOn_PsiAlpha hα
  · change 0 ≤ max 0 u
    exact le_max_left 0 u
  · change 0 ≤ max 0 v
    exact le_max_left 0 v
  · exact max_le_max le_rfl huv

noncomputable def modular (Φ : ℝ → ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) (b : ℝ) : ℝ :=
  ∑ i, Φ (increment m π i / b)

noncomputable def luxPartition (Φ : ℝ → ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) : ℝ≥0∞ :=
  sInf {v | ∃ b : ℝ, 0 < b ∧ modular Φ m π b ≤ 1 ∧ v = ENNReal.ofReal b}

noncomputable def variationLux (Φ : ℝ → ℝ) (m : ℕ → H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℕ, if StrictMono π then luxPartition Φ m π else 0

noncomputable def luxRat (Φ : ℝ → ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if 0 < q ∧ modular Φ m π (q : ℝ) ≤ 1 then ENNReal.ofReal (q : ℝ) else ⊤

theorem modular_antitone_pos (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    modular Φ m π c ≤ modular Φ m π b := by
  have hc := hb.trans_le hbc
  unfold modular
  apply Finset.sum_le_sum
  intro i hi
  have hpos : 0 ≤ increment m π i := norm_nonneg _
  exact hΦ (div_nonneg hpos hc.le) (div_nonneg hpos hb.le)
    (div_le_div_of_nonneg_left hpos hb hbc)

theorem luxPartition_eq_rat (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) :
    luxPartition Φ m π = luxRat Φ m π := by
  apply le_antisymm
  · unfold luxRat
    apply le_iInf
    intro q
    by_cases hq : 0 < q ∧ modular Φ m π (q : ℝ) ≤ 1
    · rw [if_pos hq]
      apply sInf_le
      exact ⟨(q : ℝ), by exact_mod_cast hq.1, hq.2, rfl⟩
    · simp [hq]
  · by_contra! hh
    have ⟨v, hv, hlt⟩ := sInf_lt_iff.mp (show sInf _ < luxRat Φ m π from hh)
    obtain ⟨b, hb, hmod, rfl⟩ := hv
    obtain ⟨q, hq, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    change ENNReal.ofReal b < ENNReal.ofReal (q : ℝ) at hq1
    change ENNReal.ofReal (q : ℝ) < luxRat Φ m π at hq2
    have hqreal : 0 < (q : ℝ) := by
      rw [← ENNReal.ofReal_pos]
      exact lt_of_le_of_lt bot_le hq1
    have hqb : b < (q : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hqreal).mp hq1
    have hqpos : 0 < q := by exact_mod_cast hb.trans hqb
    have hmodq := (modular_antitone_pos Φ hΦ m π hb hqb.le).trans hmod
    have hle := iInf_le
      (fun q : ℚ => if 0 < q ∧ modular Φ m π (q : ℝ) ≤ 1 then ENNReal.ofReal (q : ℝ) else ⊤) q
    rw [if_pos ⟨hqpos,hmodq⟩] at hle
    exact (not_lt_of_ge hle) hq2

section Measurable
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]

theorem measurable_modular_PsiAlpha {α : ℝ} (hα : 0 ≤ α) (m : ℕ → Ω → H)
    {n : ℕ} (π : Fin (n+1) → ℕ) (b : ℝ) (hb : 0 < b) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => modular (orliczPsiAlpha α) (fun k=>m k x) π b) := by
  unfold modular
  apply Finset.measurable_sum
  intro i hi
  have h : Measurable (fun x => increment (fun k=>m k x) π i / b) := by
    unfold increment
    fun_prop
  have hcomp := (measurable_PsiAlpha_nonneg hα).comp h
  convert hcomp using 1
  funext x
  simp only [Function.comp_apply]
  rw [max_eq_right (div_nonneg (show 0 ≤ increment (fun k=>m k x) π i from norm_nonneg _) hb.le)]

theorem measurable_luxPartition_PsiAlpha {α : ℝ} (hα : 0 ≤ α) (m : ℕ → Ω → H)
    {n : ℕ} (π : Fin (n+1) → ℕ) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => luxPartition (orliczPsiAlpha α) (fun k=>m k x) π) := by
  simp only [luxPartition_eq_rat _ (monotoneOn_PsiAlpha hα), luxRat]
  apply Measurable.iInf
  intro q
  by_cases hq : 0 < q
  · simp only [hq, true_and]
    exact Measurable.ite (measurableSet_le
      (measurable_modular_PsiAlpha hα m π _ (by exact_mod_cast hq) hm) measurable_const)
      measurable_const measurable_const
  · simp [hq]

theorem measurable_variationLux_PsiAlpha {α : ℝ} (hα : 0 ≤ α) (m : ℕ → Ω → H)
    (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => variationLux (orliczPsiAlpha α) (fun k=>m k x)) := by
  unfold variationLux
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π
  · simpa [hπ] using measurable_luxPartition_PsiAlpha hα m π hm
  · simp [hπ]

end Measurable

end R256.Actual
