import R256.ActualModularAllocation
import R256.ActualEndpointGrowth

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable def windowPowerConstant : ℝ := Real.log (4/Real.log 2+2)+1

theorem small_window_log (k : ℕ) {d : ℝ} (hd : 0<d)
    (hs : d≤(2:ℝ)^(-(k:ℝ)/4)) :
    Real.log ((k:ℝ)+2) ≤ windowPowerConstant*orliczL d := by
  let A := Real.log (Real.exp (Real.exp 1)+1/d)
  have hA : Real.exp 1 < A := exp_one_lt_log_arg hd
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hinv : (2:ℝ)^((k:ℝ)/4) ≤ 1/d := by
    have h := inv_anti₀ hd hs
    rw [← Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at h
    rw [one_div]
    convert h using 1 <;> ring
  have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (hinv.trans (by linarith [Real.exp_pos (Real.exp 1)] : 1/d ≤ Real.exp (Real.exp 1)+1/d))
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at h
  change ((k:ℝ)/4)*Real.log 2 ≤ A at h
  have hk : (k:ℝ) ≤ (4/Real.log 2)*A := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hlog2).mpr
    nlinarith
  have hA1 : 1≤A := by linarith [Real.add_one_le_exp 1]
  have hb : (k:ℝ)+2 ≤ (4/Real.log 2+2)*A := by nlinarith
  have hh := Real.log_le_log (show 0<(k:ℝ)+2 by positivity) hb
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  have hK : 0 ≤ Real.log (4/Real.log 2+2) := Real.log_nonneg (by linarith [div_pos (by norm_num : (0:ℝ)<4) hlog2])
  have hL : 1≤Real.log A := one_le_orliczL hd
  unfold windowPowerConstant
  change _ ≤ (Real.log (4/Real.log 2+2)+1)*Real.log A
  change _ ≤ Real.log (4/Real.log 2+2)+Real.log A at hh
  nlinarith [show 1≤Real.log A from hL, mul_nonneg hK (show 0≤Real.log A-1 by linarith [hL])]

theorem windowPowerConstant_nonneg : 0≤windowPowerConstant := by
  unfold windowPowerConstant
  have h : 1≤4/Real.log 2+2 := by
    have hh := div_pos (by norm_num : (0:ℝ)<4) (Real.log_pos (by norm_num : (1:ℝ)<2))
    linarith
  linarith [Real.log_nonneg h]

theorem small_window_modular (k : ℕ) {d : ℝ} (hd : 0≤d)
    (hs : d≤(2:ℝ)^(-(k:ℝ)/4)) :
    orliczPsi d ≤ windowPowerConstant*d^2/Real.log ((k:ℝ)+2) := by
  rcases eq_or_lt_of_le hd with rfl | hp
  · simp [orliczPsi]
  have hL := orliczL_pos hp
  have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
  have hbound := small_window_log k hp hs
  refine (orliczPsi_le hp).trans ?_
  rw [div_le_div_iff₀ hL hlog]
  nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg d)]

variable {H : Type*} [NormedAddCommGroup H]

noncomputable def windowSq (m : ℝ→H) (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ s : Icc (0:ℝ) 1, ⨆ t : Icc (0:ℝ) 1, windowTermPhi (fun d=>d^2) m k s t x

noncomputable def lowOrliczEnvelope (m : ℝ→H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, windowSq m k x / ENNReal.ofReal (Real.log ((k:ℝ)+2))

noncomputable def highOrliczEnvelope (m : ℝ→H) (x : ℝ) : ℝ≥0∞ :=
  ⨆ k : ℕ, if ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < windowSq m k x
    then windowSq m k x else 0

theorem actual_orlicz_envelope (m : ℝ→H) (x : ℝ) :
    allocationPhi orliczPsi m x ≤ ENNReal.ofReal windowPowerConstant*lowOrliczEnvelope m x +
        highOrliczEnvelope m x := by
  unfold allocationPhi
  refine iSup_le fun k=>iSup_le fun s=>iSup_le fun t=>?_
  by_cases hst : |(s:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(t:ℝ)-x|<(2:ℝ)^(-(k:ℤ))
  · rw [windowTermPhi,if_pos hst]
    let d := ‖m t - m s‖
    have hd : 0≤d := norm_nonneg _
    have hO : ENNReal.ofReal ((2:ℝ)^k*d^2) ≤ windowSq m k x := by
      unfold windowSq
      apply le_iSup_of_le s
      apply le_iSup_of_le t
      rw [windowTermPhi,if_pos hst]
    by_cases hlow : d≤(2:ℝ)^(-(k:ℝ)/4)
    · have hh := small_window_modular k hd hlow
      have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      have h1 : ENNReal.ofReal ((2:ℝ)^k * orliczPsi d) ≤
          ENNReal.ofReal windowPowerConstant *
             (ENNReal.ofReal ((2:ℝ)^k*d^2) / ENNReal.ofReal (Real.log ((k:ℝ)+2))) := by
        rw [← ENNReal.ofReal_div_of_pos hlog,← ENNReal.ofReal_mul windowPowerConstant_nonneg]
        apply ENNReal.ofReal_le_ofReal
        have h := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤(2:ℝ)^k by positivity)
        convert h using 1 <;> ring
      refine h1.trans ((mul_le_mul_left' ((ENNReal.div_le_div_right hO _).trans (le_iSup (fun k=>windowSq m k x / ENNReal.ofReal (Real.log ((k:ℝ)+2))) k)) _).trans le_self_add)
    · have hd0 : 0<d := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (le_of_not_ge hlow)
      have hpow : (2:ℝ)^((k:ℝ)/2) < (2:ℝ)^k*d^2 := by
        have hsq := pow_lt_pow_left₀ (lt_of_not_ge hlow) (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) (by norm_num : (2:ℕ)≠0)
        have hmul := mul_lt_mul_of_pos_left hsq (show 0<(2:ℝ)^k by positivity)
        rw [← Real.rpow_natCast ((2:ℝ)^(-(k:ℝ)/4)) 2,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
          ← Real.rpow_natCast (2:ℝ) k,← Real.rpow_add (by norm_num : (0:ℝ)<2)] at hmul
        convert hmul using 1 <;> simp [Real.rpow_natCast] <;> ring
      have hbig : ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < windowSq m k x :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hpow |>.trans_le hO
      have hhi : windowSq m k x ≤ highOrliczEnvelope m x := by
        unfold highOrliczEnvelope
        apply le_iSup_of_le k
        rw [if_pos hbig]
      have hmod : orliczPsi d ≤ d^2 :=
        (orliczPsi_le hd0).trans (div_le_self (sq_nonneg _) (one_le_orliczL hd0))
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmod (by positivity))).trans
        (hO.trans (hhi.trans le_add_self))
  · rw [windowTermPhi,if_neg hst]
    exact bot_le

end R256.Actual
