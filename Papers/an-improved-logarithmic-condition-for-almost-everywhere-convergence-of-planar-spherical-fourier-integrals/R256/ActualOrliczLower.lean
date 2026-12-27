import R256.ActualLowerMain
import R256.ActualLuxemburg

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

theorem PsiAlpha_nonneg {α z : ℝ} (hα : 0 ≤ α) (hz : 0 ≤ z) :
    0 ≤ orliczPsiAlpha α z := by
  have h := monotoneOn_PsiAlpha hα (show (0:ℝ) ∈ Ici 0 by simp) (show z∈Ici 0 from hz) hz
  simpa [orliczPsiAlpha] using h

theorem PsiAlpha_lower_half {α z : ℝ} (hα : 0 ≤ α) (hz : 0 < z) :
    z^2/(2*(orliczL (z/2))^α) ≤ orliczPsiAlpha α z := by
  let C := z/(orliczL (z/2))^α
  have hmid : 0 < z/2 := by positivity
  have hn (t : ℝ) (ht : t∈Icc (z/2) z) : C ≤ 2*t/(orliczL t)^α := by
    have hL := orliczL_antitone hmid ht.1
    have ht0 : 0 < t := hmid.trans_le ht.1
    have hpow := Real.rpow_le_rpow (le_of_lt (orliczL_pos ht0)) hL hα
    unfold C
    exact (div_le_div_of_nonneg_left hz.le (Real.rpow_pos_of_pos (orliczL_pos ht0) _) hpow).trans
      (div_le_div_of_nonneg_right (by linarith [ht.1]) (Real.rpow_nonneg (le_of_lt (orliczL_pos ht0)) _))
  have hfin := intervalIntegrable_PsiAlpha hα hz.le
  have hmidfin : IntervalIntegrable (fun t => 2*t/(orliczL t)^α) volume (z/2) z :=
    hfin.mono_set (by
      rw [uIcc_of_le (by linarith : z/2≤z),uIcc_of_le hz.le]
      intro t ht
      exact ⟨by linarith [ht.1],ht.2⟩)
  have hm := intervalIntegral.integral_mono_on (show z/2≤z by linarith)
      (intervalIntegrable_const (c:=C)) hmidfin hn
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  have hmon := intervalIntegral.integral_mono_interval (f:=fun t=>2*t/(orliczL t)^α)
    hmid.le (show z/2≤z by linarith) le_rfl (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact div_nonneg (by linarith [ht.1]) (Real.rpow_nonneg (le_of_lt (orliczL_pos ht.1)) _)) hfin
  unfold orliczPsiAlpha
  calc z^2/(2*(orliczL (z/2))^α) = (z-z/2)*C := by unfold C; ring
    _ ≤ _ := hm.trans hmon

theorem luxPartition_ge_of_modular_gt {H : Type*} [NormedAddCommGroup H]
    (Φ : ℝ→ℝ) (hΦ : MonotoneOn Φ (Ici 0))
    (m : ℕ → H) {n : ℕ} (π : Fin (n+1)→ℕ) {b : ℝ} (hb : 0<b)
    (hmod : 1 < modular Φ m π b) :
    ENNReal.ofReal b ≤ luxPartition Φ m π := by
  apply le_sInf
  rintro _ ⟨c,hc,hcmod,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  exact (not_lt_of_ge (hcmod.trans' (modular_antitone_pos Φ hΦ m π hc h.le))) hmod

theorem good_pair_modular_lower {J : ℕ} {u α B : ℝ} (x : GSpace (2^J))
    (hu : 0 < u) (hα : 0 ≤ α) (hB : 0 < B) {a : ℕ×ℕ}
    (ha : a ∈ goodPairs J u x) :
    u^2 * ((a.2-a.1 : ℕ):ℝ)/(2*B^2*(orliczL (u/(2*B)))^α) ≤
      orliczPsiAlpha α (‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖ / B) := by
  obtain ⟨i,k,hk,rfl,hgood⟩ := goodPair_data ha
  let z := ‖gPartial (2^J) (dyadEnd i.val k) x - gPartial (2^J) (dyadStart i.val k) x‖ / B
  have hsq := Real.sqrt_pos.mpr (show 0 < (2:ℝ)^k by positivity)
  have hinc : u * Real.sqrt ((2:ℝ)^k) ≤
      ‖gPartial (2^J) (dyadEnd i.val k) x - gPartial (2^J) (dyadStart i.val k) x‖ := by
    unfold blockZ at hgood
    rw [abs_div, abs_of_pos hsq] at hgood
    rw [meshSpan_increment (2^J) _ _ x (by simp [dyadEnd])]
    exact (lt_div_iff₀ hsq).mp hgood |>.le
  have hs1 : 1 ≤ Real.sqrt ((2:ℝ)^k) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))
  have hstep : 0 < u/B := by positivity
  have hz : u*Real.sqrt ((2:ℝ)^k)/B ≤ z := div_le_div_of_nonneg_right hinc hB.le
  have hz' : u/B ≤ z := le_trans (div_le_div_of_nonneg_right (by nlinarith) hB.le) hz
  have hz0 : 0 < z := hstep.trans_le hz'
  have hL := orliczL_antitone (show 0 < u/(2*B) by positivity)
     (show u/(2*B) ≤ z/2 by rw [mul_comm 2 B,← div_div]; linarith)
  have hpow := Real.rpow_le_rpow (le_of_lt (orliczL_pos (show 0 < z/2 by positivity))) hL hα
  have hnum : u^2*(2:ℝ)^k/B^2 ≤ z^2 := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ (2:ℝ)^k by positivity)
    have hh : (u*Real.sqrt ((2:ℝ)^k)/B)^2 ≤ z^2 :=
      pow_le_pow_left₀ (by positivity) hz 2
    rw [div_pow,mul_pow,hs] at hh
    exact hh
  have hden : 0 < 2*(orliczL (z/2))^α := mul_pos (by norm_num)
    (Real.rpow_pos_of_pos (orliczL_pos (by positivity)) _)
  have hden2 : 2*(orliczL (z/2))^α ≤ 2*(orliczL (u/(2*B)))^α := by linarith
  rw [show (dyadEnd i.val k-dyadStart i.val k)=2^k by simp [dyadEnd],Nat.cast_pow,Nat.cast_ofNat]
  change _ ≤ orliczPsiAlpha α z
  calc u^2*(2:ℝ)^k/(2*B^2*(orliczL (u/(2*B)))^α) =
      (u^2*(2:ℝ)^k/B^2)/(2*(orliczL (u/(2*B)))^α) := by ring
    _ ≤ z^2/(2*(orliczL (z/2))^α) :=
      (div_le_div_of_nonneg_left (by positivity) hden hden2).trans
        (div_le_div_of_nonneg_right hnum hden.le)
    _ ≤ _ := PsiAlpha_lower_half hα hz0

theorem orlicz_mesh_lower_from_count (J : ℕ) (u α B : ℝ) (x : GSpace (2^J))
    (hu : 0<u) (hα : 0≤α) (hB : 0<B)
    (hbig : 1 < u^2 * ((goodLeaves J u x).card : ℝ)/(2*B^2*(orliczL (u/(2*B)))^α)) :
    ENNReal.ofReal B ≤ variationLux (orliczPsiAlpha α) (fun t=>gPartial (2^J) t x) := by
  let C := u^2/(2*B^2*(orliczL (u/(2*B)))^α)
  have hC : 0 ≤ C := by
    unfold C
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt (orliczL_pos (by positivity))) _))
  have hsum : C*((goodLeaves J u x).card : ℝ) ≤
      ∑ a ∈ maximalGood J u x, orliczPsiAlpha α (‖gPartial (2^J) a.2 x - gPartial (2^J) a.1 x‖/B) := by
    calc C*((goodLeaves J u x).card : ℝ) ≤ C*((∑ a ∈ maximalGood J u x,(a.2-a.1)) : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast goodLeaves_card_le J u x) hC
      _ = ∑ a ∈ maximalGood J u x, C*((a.2-a.1:ℕ):ℝ) := by push_cast; rw [Finset.mul_sum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        have hl := good_pair_modular_lower x hu hα hB (Finset.mem_filter.mp ha).1
        unfold C
        convert hl using 1 <;> ring
  have hbig' : 1 < C*((goodLeaves J u x).card : ℝ) := by
    unfold C
    convert hbig using 1 <;> ring
  obtain ⟨n,π,hπ,hpack⟩ := interval_packing_sum
    (fun z => orliczPsiAlpha α (z/B))
    (fun z hz => PsiAlpha_nonneg hα (div_nonneg hz hB.le))
    (fun t=>gPartial (2^J) t x) (maximalGood J u x)
    (fun a ha => (goodPair_bounds (Finset.mem_filter.mp ha).1).1)
    (maximal_good_disjoint J u x)
  have hmod : 1 < modular (orliczPsiAlpha α) (fun t=>gPartial (2^J) t x) π B :=
    (hbig'.trans_le hsum).trans_le hpack
  unfold variationLux
  apply le_iSup_of_le n
  apply le_iSup_of_le π
  rw [if_pos hπ]
  exact luxPartition_ge_of_modular_gt _ (monotoneOn_PsiAlpha hα) _ _ hB hmod

end R256.Actual
