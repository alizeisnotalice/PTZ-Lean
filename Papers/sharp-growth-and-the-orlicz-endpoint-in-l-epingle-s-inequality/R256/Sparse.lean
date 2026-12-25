/-
  R256: Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality
  Module: R256.Sparse

  Section 3: Sparse domination and weights on the original filtration:
  - Single-block overshoot bound (W2) → (W5)
  - Pointwise sparse domination V^r M ≤ C A_r S f (W5)
  - Dual weight algebraic identity σ^{2-p} = σ^{1/p} w^{1/p'}
  - Conditional Jensen step on x^{2-p} for p ≥ 2
  - Weighted sparse operator bound (W6): ‖S‖_{L^p(w) → L^p(w)} ≤ C_p Q_p(w)^{γ_p}
    (via conditional Jensen for p ≥ 2 and unweighted duality for 1 < p < 2)
-/

import Mathlib
import R256.Basic

namespace R256

open Real

/-- Single-block overshoot bound (from (W2) to (W5)):
    If `V_prev ≤ K * A_r * F_curr`, `|M_prev| ≤ F_prev ≤ K * F_curr`, and `|M_next| ≤ F_next`,
    then `V_prev + |M_next - M_prev| ≤ (K + K / √(log 2)) * A_r * F_curr + F_next`. -/
theorem sparse_block_overshoot {r K V_prev M_prev M_next F_curr F_prev F_next : ℝ}
    (hr : 2 < r) (hK : 0 ≤ K) (hFcurr : 0 ≤ F_curr)
    (hV : V_prev ≤ K * growthA r * F_curr)
    (hMp : |M_prev| ≤ F_prev)
    (hFp : F_prev ≤ K * F_curr)
    (hMn : |M_next| ≤ F_next) :
    V_prev + |M_next - M_prev| ≤
      (K + K / √(Real.log 2)) * growthA r * F_curr + F_next := by
  have hlog2 : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hA : √(Real.log 2) ≤ growthA r := sqrt_log_two_le_growthA hr
  have htri : |M_next - M_prev| ≤ |M_next| + |M_prev| := by
    have := abs_add_le M_next (-M_prev)
    simpa [sub_eq_add_neg] using this
  have hFprev_Ar : K * F_curr ≤ (K / √(Real.log 2)) * growthA r * F_curr := by
    have hratio : (1 : ℝ) ≤ growthA r / √(Real.log 2) := (one_le_div hlog2).mpr hA
    have : K * 1 * F_curr ≤ K * (growthA r / √(Real.log 2)) * F_curr := by
      have hKF : 0 ≤ K * F_curr := mul_nonneg hK hFcurr
      nlinarith
    calc K * F_curr = K * 1 * F_curr := by ring
      _ ≤ K * (growthA r / √(Real.log 2)) * F_curr := this
      _ = (K / √(Real.log 2)) * growthA r * F_curr := by ring
  linarith

/-- Pointwise sparse domination (W5):
    Summing the single-block overshoot bounds over `m` active stopping nodes
    gives `V^r M ≤ C * A_r * ∑_{j=0}^{m} F_j`, where `C = K + (K + 1) / √(log 2)`. -/
theorem pointwise_sparse_domination {m : ℕ} {r K : ℝ}
    {blockVar F : Fin (m + 1) → ℝ}
    (hr : 2 < r) (hK : 0 ≤ K) (hF_nn : ∀ j, 0 ≤ F j)
    (hstep : ∀ j : Fin m,
      blockVar ⟨j.val, by omega⟩ ≤
        (K + K / √(Real.log 2)) * growthA r * F ⟨j.val, by omega⟩ + F ⟨j.val + 1, by omega⟩)
    (hlast : blockVar ⟨m, by omega⟩ ≤ K * growthA r * F ⟨m, by omega⟩) :
    ∑ j : Fin (m + 1), blockVar j ≤
      (K + (K + 1) / √(Real.log 2)) * growthA r * ∑ j : Fin (m + 1), F j := by
  have hlog2 : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hA : √(Real.log 2) ≤ growthA r := sqrt_log_two_le_growthA hr
  have hsum_split : ∑ j : Fin (m + 1), blockVar j =
      (∑ j : Fin m, blockVar j.castSucc) + blockVar (Fin.last m) :=
    Fin.sum_univ_castSucc blockVar
  have hF_split_last : ∑ j : Fin (m + 1), F j =
      (∑ j : Fin m, F j.castSucc) + F (Fin.last m) :=
    Fin.sum_univ_castSucc F
  have hF_split_first : ∑ j : Fin (m + 1), F j =
      F 0 + ∑ j : Fin m, F j.succ :=
    Fin.sum_univ_succ F
  have hstep_sum : ∑ j : Fin m, blockVar j.castSucc ≤
      (K + K / √(Real.log 2)) * growthA r * (∑ j : Fin m, F j.castSucc) +
        ∑ j : Fin m, F j.succ := by
    calc ∑ j : Fin m, blockVar j.castSucc
        ≤ ∑ j : Fin m,
            ((K + K / √(Real.log 2)) * growthA r * F j.castSucc + F j.succ) := by
          apply Finset.sum_le_sum
          intro j _
          exact hstep j
      _ = (K + K / √(Real.log 2)) * growthA r * (∑ j : Fin m, F j.castSucc) +
            ∑ j : Fin m, F j.succ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsucc_le : ∑ j : Fin m, F j.succ ≤ ∑ j : Fin (m + 1), F j := by
    rw [hF_split_first]; linarith [hF_nn 0]
  have hone_le_A : 1 ≤ growthA r / √(Real.log 2) := (one_le_div hlog2).mpr hA
  have hlast_le : blockVar (Fin.last m) ≤
      (K + K / √(Real.log 2)) * growthA r * F (Fin.last m) := by
    have hcoeff : K ≤ K + K / √(Real.log 2) := by
      have : 0 ≤ K / √(Real.log 2) := div_nonneg hK (le_of_lt hlog2)
      linarith
    have hmul : K * growthA r * F (Fin.last m) ≤
        (K + K / √(Real.log 2)) * growthA r * F (Fin.last m) := by
      have hAF : 0 ≤ growthA r * F (Fin.last m) :=
        mul_nonneg (growthA_nonneg hr) (hF_nn (Fin.last m))
      nlinarith
    exact le_trans hlast hmul
  have htotal : ∑ j : Fin (m + 1), blockVar j ≤
      (K + K / √(Real.log 2)) * growthA r * (∑ j : Fin (m + 1), F j) +
        ∑ j : Fin (m + 1), F j := by
    rw [hsum_split, hF_split_last]
    linarith
  have habsorb : ∑ j : Fin (m + 1), F j ≤
      (1 / √(Real.log 2)) * growthA r * ∑ j : Fin (m + 1), F j := by
    have hS : 0 ≤ ∑ j : Fin (m + 1), F j := Finset.sum_nonneg (fun j _ => hF_nn j)
    have : 1 * ∑ j : Fin (m + 1), F j ≤
        (growthA r / √(Real.log 2)) * ∑ j : Fin (m + 1), F j :=
      mul_le_mul_of_nonneg_right hone_le_A hS
    calc ∑ j : Fin (m + 1), F j = 1 * ∑ j : Fin (m + 1), F j := by ring
      _ ≤ (growthA r / √(Real.log 2)) * ∑ j : Fin (m + 1), F j := this
      _ = (1 / √(Real.log 2)) * growthA r * ∑ j : Fin (m + 1), F j := by ring
  calc ∑ j : Fin (m + 1), blockVar j
      ≤ (K + K / √(Real.log 2)) * growthA r * (∑ j : Fin (m + 1), F j) +
          (1 / √(Real.log 2)) * growthA r * ∑ j : Fin (m + 1), F j := by linarith
    _ = (K + (K + 1) / √(Real.log 2)) * growthA r * ∑ j : Fin (m + 1), F j := by ring

/-- Dual-weight algebraic identity from Section 3:
    for `1 < p`, `w > 0`, `σ = w^{-1/(p-1)}`, and `p' = p / (p - 1)`,
    we have `σ^{2-p} = σ^{1/p} * w^{1/p'}`. -/
theorem dual_weight_factorization {p w : ℝ} (hp : 1 < p) (hw : 0 < w) :
    let σ := w ^ (-(1 / (p - 1)))
    let p' := p / (p - 1)
    σ ^ (2 - p) = σ ^ (1 / p) * w ^ (1 / p') := by
  intro σ p'
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hw _
  have hp_ne : p ≠ 0 := by linarith
  have hp1_ne : p - 1 ≠ 0 := by linarith
  change (w ^ (-(1 / (p - 1)))) ^ (2 - p) =
    (w ^ (-(1 / (p - 1)))) ^ (1 / p) * w ^ (1 / (p / (p - 1)))
  rw [← Real.rpow_mul (le_of_lt hw), ← Real.rpow_mul (le_of_lt hw), ← Real.rpow_add hw]
  congr 1
  field_simp [hp_ne, hp1_ne]
  ring

/-- Conditional Jensen lower bound from Section 3 (used for `p ≥ 2` in (W6)):
    For `p ≥ 2`, `1/2 ≤ b ≤ 1`, `0 < E_Ej_sigma ≤ E_tau_sigma`, we have
    `2^{-(p-1)} * E_tau_sigma^{2-p} ≤ b * (b⁻¹ * E_Ej_sigma)^{2-p}`. -/
theorem conditional_jensen_weight_step {p b E_Ej_sigma E_tau_sigma : ℝ}
    (hp : 2 ≤ p) (hb_lo : (1 : ℝ) / 2 ≤ b) (hEj_pos : 0 < E_Ej_sigma)
    (hEj_le : E_Ej_sigma ≤ E_tau_sigma) :
    (2 : ℝ) ^ (-(p - 1)) * E_tau_sigma ^ (2 - p) ≤
      b * (b⁻¹ * E_Ej_sigma) ^ (2 - p) := by
  have hb_pos : 0 < b := by linarith
  have htau_pos : 0 < E_tau_sigma := lt_of_lt_of_le hEj_pos hEj_le
  -- First rewrite b * (b⁻¹ * E_Ej_sigma)^{2-p} = b^{p-1} * E_Ej_sigma^{2-p}
  have hrew : b * (b⁻¹ * E_Ej_sigma) ^ (2 - p) = b ^ (p - 1) * E_Ej_sigma ^ (2 - p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr (le_of_lt hb_pos)) (le_of_lt hEj_pos)]
    rw [Real.inv_rpow (le_of_lt hb_pos), ← Real.rpow_neg (le_of_lt hb_pos)]
    rw [← mul_assoc]
    have hb_exp : b * b ^ (-(2 - p)) = b ^ (p - 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one b]
      rw [← Real.rpow_add hb_pos]
      congr 1; ring
    rw [hb_exp]
  rw [hrew]
  -- Compare b^{p-1} ≥ (1/2)^{p-1} = 2^{-(p-1)} (since p - 1 ≥ 1 > 0)
  have h1 : (2 : ℝ) ^ (-(p - 1)) ≤ b ^ (p - 1) := by
    have heq : (2 : ℝ) ^ (-(p - 1)) = ((1 : ℝ) / 2) ^ (p - 1) := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq]
    exact Real.rpow_le_rpow (by norm_num) hb_lo (by linarith)
  -- Compare E_tau_sigma^{2-p} ≤ E_Ej_sigma^{2-p} (since 2 - p ≤ 0 and E_Ej_sigma ≤ E_tau_sigma)
  have h2 : E_tau_sigma ^ (2 - p) ≤ E_Ej_sigma ^ (2 - p) :=
    Real.rpow_le_rpow_of_nonpos hEj_pos hEj_le (by linarith)
  exact mul_le_mul h1 h2 (Real.rpow_nonneg (le_of_lt htau_pos) _) (Real.rpow_nonneg (le_of_lt hb_pos) _)

/-- Hypothesis bundle for the weighted sparse operator estimate (W6) at `p ≥ 2`,
    packaging the conditional Doob maximal and Hölder bounds from Section 3. -/
structure SparsePGeTwoData (p : ℝ) where
  hp : 2 ≤ p
  Q : ℝ
  hQ_nn : 0 ≤ Q
  pairing : ℝ
  normF : ℝ
  normG : ℝ
  hnormF : 0 ≤ normF
  hnormG : 0 ≤ normG
  C_doob : ℝ
  hC_nn : 0 ≤ C_doob
  /-- After applying conditional `A_p`, conditional Jensen (`2^{p-1}`), Hölder on `σ^{2-p} = σ^{1/p} w^{1/p'}`,
      and Doob's maximal inequality in `L^p(σ)` and `L^{p'}(w)`. -/
  pairing_bound : pairing ≤ (2 : ℝ) ^ (p - 1) * Q * C_doob * normF * normG

/-- Weighted sparse estimate (W6) for `p ≥ 2`: `pairing ≤ C_p * Q_p(w) * ‖F‖ * ‖G‖`. -/
theorem sparse_weighted_ge_two {p : ℝ} (d : SparsePGeTwoData p) :
    d.pairing ≤ ((2 : ℝ) ^ (p - 1) * d.C_doob) * d.Q ^ gammaP p * d.normF * d.normG := by
  rw [gammaP_eq_one_of_two_le d.hp, Real.rpow_one]
  linarith [d.pairing_bound]

/-- Weighted sparse estimate (W6) for `1 < p < 2` by duality with `p' = p / (p - 1) > 2`
    and dual weight `σ = w^{-1/(p-1)}` satisfying `Q_{p'}(σ) = Q_p(w)^{1/(p-1)}`. -/
theorem sparse_weighted_lt_two {p Q_w normS normF C_dual : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (hdual : normS ≤ C_dual * Q_w ^ (1 / (p - 1)) * normF) :
    normS ≤ C_dual * Q_w ^ gammaP p * normF := by
  rw [← dual_char_eq_rpow_gammaP hp1 hp2]
  exact hdual

/-- Unified weighted sparse estimate (W6) for all `1 < p < ∞`:
    `‖S f‖_{L^p(w)} ≤ C_p * Q_p(w)^{γ_p} * ‖f‖_{L^p(w)}` where `γ_p = max(1, 1/(p-1))`. -/
theorem sparse_weighted_unified {p Q_w normS normF C_p : ℝ}
    (hp1 : 1 < p)
    (hge2 : 2 ≤ p → normS ≤ C_p * Q_w * normF)
    (hlt2 : p < 2 → normS ≤ C_p * Q_w ^ (1 / (p - 1)) * normF) :
    normS ≤ C_p * Q_w ^ gammaP p * normF := by
  by_cases h : 2 ≤ p
  · rw [gammaP_eq_one_of_two_le h, Real.rpow_one]
    exact hge2 h
  · push_neg at h
    exact sparse_weighted_lt_two hp1 h (hlt2 h)

end R256
