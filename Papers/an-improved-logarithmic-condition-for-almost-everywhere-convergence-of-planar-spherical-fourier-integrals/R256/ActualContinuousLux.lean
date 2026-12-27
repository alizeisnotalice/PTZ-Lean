import R256.ActualOrliczEnvelope

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

variable {H : Type*} [NormedAddCommGroup H]

noncomputable def continuousLuxPartition (Φ : ℝ→ℝ) (m : ℝ→H) {n : ℕ}
    (π : Fin (n+1)→ℝ) : ℝ≥0∞ :=
  sInf {v | ∃ b : ℝ, 0<b ∧
     (∑ i : Fin n, Φ (‖m (π i.succ)-m (π i.castSucc)‖/b)) ≤ 1 ∧
       v=ENNReal.ofReal b}

noncomputable def continuousLux (Φ : ℝ→ℝ) (m : ℝ→H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1)→ℝ, if StrictMono π ∧ ∀ i,π i∈Icc 0 1
    then continuousLuxPartition Φ m π else 0

theorem psi_nonneg {d : ℝ} (hd : 0≤d) : 0≤orliczPsi d := by
  rw [← psiAlpha_one_eq]
  exact PsiAlpha_nonneg (by norm_num) hd

theorem psi_scale_zero {s d : ℝ} (hs : 0<s) (hs1 : s≤1) (hd : 0≤d) :
    orliczPsi (s*d) ≤ s^2*orliczPsi d := by
  rcases eq_or_lt_of_le hd with rfl | hp
  · simp [orliczPsi]
  · exact orliczPsi_scale hs hs1 hp

theorem actual_continuousLux_unit (m : ℝ→H)
    (hfinite : (2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x) ≠ ⊤) :
    continuousLux orliczPsi m ≤ ENNReal.ofReal (max 1 (Real.sqrt
      ((2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x).toReal))) := by
  let W := (2*∫⁻ x in Icc (0:ℝ) 1, allocationPhi orliczPsi m x).toReal
  let b := max 1 (Real.sqrt W)
  have hb : 0<b := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hb1 : 1≤b := le_max_left ..
  have hW0 : 0≤W := ENNReal.toReal_nonneg
  have hWb : W≤b^2 := by
    rw [← Real.sq_sqrt hW0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ..) 2
  unfold continuousLux
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π ∧ ∀ i, π i∈Icc 0 1
  · rw [if_pos hπ]
    apply sInf_le
    refine ⟨b,hb,?_,rfl⟩
    have hsum := lengthPhi_partition orliczPsi (fun d hd=>psi_nonneg hd) m π hπ.1 hπ.2
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => psi_nonneg (norm_nonneg _))] at hsum
    have hsum' : ∑ i : Fin n, orliczPsi ‖m (π i.succ)-m (π i.castSucc)‖ ≤ W :=
      (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hsum
    calc ∑ i : Fin n, orliczPsi (‖m (π i.succ)-m (π i.castSucc)‖/b)
        ≤ ∑ i : Fin n, b⁻¹^2 * orliczPsi ‖m (π i.succ)-m (π i.castSucc)‖ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [div_eq_inv_mul]
          exact psi_scale_zero (inv_pos.mpr hb) ((inv_le_one₀ hb).mpr hb1) (norm_nonneg _)
      _ = b⁻¹^2 * (∑ i : Fin n, orliczPsi ‖m (π i.succ)-m (π i.castSucc)‖) := by rw [Finset.mul_sum]
      _ ≤ b⁻¹^2*W := mul_le_mul_of_nonneg_left hsum' (sq_nonneg _)
      _ ≤ 1 := by
        rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos hb),mul_one]
        exact hWb
  · rw [if_neg hπ]
    exact bot_le

end R256.Actual
