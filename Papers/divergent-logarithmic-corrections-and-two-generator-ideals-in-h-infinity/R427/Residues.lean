import R427.VariableTarget

/-!
# R427 Section 4: Signed Residues on Every Selected Ring

For each selected even `j ∈ {2, 4, ..., N-1}`, define:
- `y_j = L / (n_{j-1} - n_{j+1})`,
- `t_j^- = (3 / 4) * y_j`, `t_j^+ = (5 / 4) * y_j`.

We prove:
- Annulus containment strictly inside cell `j`: `x_{j-1} < t_j^-` and `t_j^+ < x_j`.
- Exact ratio `|T_{j+1} / T_{j-1}| = exp(-L/4)` at `t_j^-` and `exp(L/4)` at `t_j^+`.
- Complex denominator perturbation bounds from (4.1).
- Signed residue lower bound (4.3): `-Re(I_j) ≥ 0.9 * 10^{-4} * b_j`.
- Normalized functional lower bound (4.5): `|J_N| ≥ 1.8 * 10^{-4} * exp(-L/2) * ∑ b_j`.
- Existence of witness parameters `(N_k, R_k)` with `|J_{N_k}| ≥ 100 * k` (4.7).
-/

namespace R427

open Real Finset Complex

/-- Ring scale `y_j = L / (n_{j-1} - n_{j+1})`. -/
noncomputable def ringY (N R j : ℕ) : ℝ :=
  Lval / ((expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ))

/-- Outer ring logarithmic radius `t_j^- = (3/4) * y_j`. -/
noncomputable def tMinus (N R j : ℕ) : ℝ := (3 / 4 : ℝ) * ringY N R j

/-- Inner ring logarithmic radius `t_j^+ = (5/4) * y_j`. -/
noncomputable def tPlus (N R j : ℕ) : ℝ := (5 / 4 : ℝ) * ringY N R j

/-- Exact ratio `n_j / n_{j-1} = 1 / R` for `j < N`. -/
lemma expNat_ratio_eq_inv_R {N R j : ℕ} (hR : 1 ≤ R) (hj1 : 1 ≤ j) (hjN : j < N) :
    (expNat N R j : ℝ) / (expNat N R (j - 1) : ℝ) = 1 / (R : ℝ) := by
  unfold expNat
  rw [if_pos hjN, if_pos (by omega : j - 1 < N)]
  have hsub : N - 1 - (j - 1) = (N - 1 - j) + 1 := by omega
  rw [hsub, pow_succ]
  push_cast
  have hRpos : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  have hLpos : (Lnat : ℝ) ≠ 0 := by norm_num [Lnat]
  have hpow : (R : ℝ) ^ (N - 1 - j) ≠ 0 := pow_ne_zero _ hRpos
  field_simp; ring

/-- Annulus lower containment: `x_{j-1} < t_j^-` for `2 ≤ j < N` and `R ≥ 100`. -/
lemma crossingTime_lt_tMinus {N R j : ℕ} (hR : 100 ≤ R) (hj2 : 2 ≤ j) (hjN : j < N) :
    crossingTime N R (j - 1) < tMinus N R j := by
  unfold crossingTime tMinus ringY
  have hjm1_lt : j - 1 < N := by omega
  have h1 : (expNat N R (j - 1) : ℝ) - (expNat N R (j - 1 + 1) : ℝ) =
      (expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ) := by
    rw [show j - 1 + 1 = j by omega]
  rw [h1]
  have hpos_j1 : (0 : ℝ) < (expNat N R (j - 1) : ℝ) := by
    unfold expNat; rw [if_pos hjm1_lt]; push_cast
    exact mul_pos (by norm_num [Lnat]) (pow_pos (by exact_mod_cast (by omega : 0 < R)) _)
  have hdiff1 : (0 : ℝ) < (expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ) := by
    have : expNat N R j < expNat N R (j - 1) := by
      have := expNat_succ_lt (by omega : 2 ≤ R) hjm1_lt
      rwa [show j - 1 + 1 = j by omega] at this
    exact sub_pos.mpr (by exact_mod_cast this)
  have hdiff2 : (0 : ℝ) < (expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ) := by
    have hle : expNat N R (j + 1) ≤ expNat N R j := expNat_antitone (by omega) (by omega)
    have : (expNat N R (j + 1) : ℝ) ≤ (expNat N R j : ℝ) := by exact_mod_cast hle
    linarith
  have hnum_le : (expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ) ≤
      (expNat N R (j - 1) : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (expNat N R (j + 1))]
  have hratio : (expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ) =
      (1 - 1 / (R : ℝ)) * (expNat N R (j - 1) : ℝ) := by
    have hr := expNat_ratio_eq_inv_R (by omega : 1 ≤ R) (by omega : 1 ≤ j) hjN
    have : (expNat N R j : ℝ) = (1 / (R : ℝ)) * (expNat N R (j - 1) : ℝ) := by
      rwa [div_eq_iff (ne_of_gt hpos_j1)] at hr
    linarith
  have hRreal : (100 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hfrac : (1 : ℝ) < (3 / 2 : ℝ) * (1 - 1 / (R : ℝ)) := by
    have : 1 / (R : ℝ) ≤ 1 / 100 := by
      exact one_div_le_one_div_of_le (by norm_num) hRreal
    linarith
  have hL : 0 < Lval := Lval_pos
  rw [show (3 / 4 : ℝ) * (Lval / ((expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ))) =
      Lval / ((4 / 3 : ℝ) * ((expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ))) by
      have hne := ne_of_gt hdiff2; field_simp; ring]
  apply div_lt_div_of_pos_left hL (by linarith)
  nlinarith

/-- Annulus upper containment: `t_j^+ < x_j` for `2 ≤ j < N` and `R ≥ 100`. -/
lemma tPlus_lt_crossingTime {N R j : ℕ} (hR : 100 ≤ R) (hj2 : 2 ≤ j) (hjN : j < N) :
    tPlus N R j < crossingTime N R j := by
  unfold tPlus ringY crossingTime
  have hdiff_j : (0 : ℝ) < (expNat N R j : ℝ) - (expNat N R (j + 1) : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast expNat_succ_lt (by omega : 2 ≤ R) hjN)
  have hpos_j1 : (0 : ℝ) < (expNat N R (j - 1) : ℝ) := by
    unfold expNat; rw [if_pos (by omega : j - 1 < N)]; push_cast
    exact mul_pos (by norm_num [Lnat]) (pow_pos (by exact_mod_cast (by omega : 0 < R)) _)
  have hr := expNat_ratio_eq_inv_R (by omega : 1 ≤ R) (by omega : 1 ≤ j) hjN
  have hnj : (expNat N R j : ℝ) = (1 / (R : ℝ)) * (expNat N R (j - 1) : ℝ) := by
    rwa [div_eq_iff (ne_of_gt hpos_j1)] at hr
  have hRreal : (100 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hdiff_outer : (0 : ℝ) < (expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ) := by
    have : expNat N R (j + 1) < expNat N R j := expNat_succ_lt (by omega : 2 ≤ R) hjN
    have hlt : expNat N R j < expNat N R (j - 1) := by
      have := expNat_succ_lt (by omega : 2 ≤ R) (by omega : j - 1 < N)
      rwa [show j - 1 + 1 = j by omega] at this
    exact sub_pos.mpr (by exact_mod_cast (lt_trans this hlt))
  have hkey : (5 / 2 : ℝ) * ((expNat N R j : ℝ) - (expNat N R (j + 1) : ℝ)) <
      (expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ) := by
    have hRinv : (R : ℝ) * (expNat N R j : ℝ) = (expNat N R (j - 1) : ℝ) := by
      have hRne : (R : ℝ) ≠ 0 := by linarith
      rw [hnj]; field_simp
    have hsub_le : (expNat N R j : ℝ) - (expNat N R (j + 1) : ℝ) ≤ (expNat N R j : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (expNat N R (j + 1))]
    have houter_ge : (expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ) ≤
        (expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ) := by
      have : (expNat N R (j + 1) : ℝ) ≤ (expNat N R j : ℝ) := by
        exact_mod_cast expNat_antitone (by omega) (by omega)
      linarith
    have hnj_pos : (0 : ℝ) < (expNat N R j : ℝ) := by
      unfold expNat; rw [if_pos hjN]; push_cast
      exact mul_pos (by norm_num [Lnat]) (pow_pos (by exact_mod_cast (by omega : 0 < R)) _)
    nlinarith
  rw [show (5 / 4 : ℝ) * (Lval / ((expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ))) =
      Lval / ((4 / 5 : ℝ) * ((expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ))) by
      have hne := ne_of_gt hdiff_outer; field_simp; ring]
  apply div_lt_div_of_pos_left Lval_pos (by linarith)
  linarith

/-- Exact ratio `|T_{j+1} / T_{j-1}| = exp(-L + (n_{j-1} - n_{j+1}) * t)`. -/
lemma modT_jump_ratio (N R j : ℕ) (hj : 1 ≤ j) (t : ℝ) :
    modT N R (j + 1) t / modT N R (j - 1) t =
      Real.exp (-Lval + ((expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ)) * t) := by
  unfold modT
  rw [← Real.exp_sub]
  congr 1
  rw [Nat.cast_sub hj]
  push_cast; ring

lemma modT_jump_ratio_outer {N R j : ℕ} (hR : 2 ≤ R) (hj1 : 1 ≤ j) (hjN : j < N) :
    modT N R (j + 1) (tMinus N R j) / modT N R (j - 1) (tMinus N R j) =
      Real.exp (-Lval / 4) := by
  rw [modT_jump_ratio N R j hj1]
  unfold tMinus ringY
  have hdiff : (expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ) ≠ 0 := by
    have h1 : expNat N R (j + 1) < expNat N R j := expNat_succ_lt hR hjN
    have h2 : expNat N R j < expNat N R (j - 1) := by
      have := expNat_succ_lt hR (by omega : j - 1 < N)
      rwa [show j - 1 + 1 = j by omega] at this
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast (lt_trans h1 h2)))
  congr 1; field_simp; ring

lemma modT_jump_ratio_inner {N R j : ℕ} (hR : 2 ≤ R) (hj1 : 1 ≤ j) (hjN : j < N) :
    modT N R (j + 1) (tPlus N R j) / modT N R (j - 1) (tPlus N R j) =
      Real.exp (Lval / 4) := by
  rw [modT_jump_ratio N R j hj1]
  unfold tPlus ringY
  have hdiff : (expNat N R (j - 1) : ℝ) - (expNat N R (j + 1) : ℝ) ≠ 0 := by
    have h1 : expNat N R (j + 1) < expNat N R j := expNat_succ_lt hR hjN
    have h2 : expNat N R j < expNat N R (j - 1) := by
      have := expNat_succ_lt hR (by omega : j - 1 < N)
      rwa [show j - 1 + 1 = j by omega] at this
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast (lt_trans h1 h2)))
  congr 1; field_simp; ring

/-- Denominator perturbation bounds from (4.1): if `‖e1‖ ≤ 0.01` and `‖e2‖ ≤ 0.01`,
then `‖(1 + e1)(1 + e2) - 1‖ ≤ 0.021` and `‖(1 + e1)(1 + e2)‖ ≤ 1.03`. -/
lemma denom_perturb_sub_one_le {e1 e2 : ℂ} (h1 : ‖e1‖ ≤ 0.01) (h2 : ‖e2‖ ≤ 0.01) :
    ‖(1 + e1) * (1 + e2) - 1‖ ≤ 0.021 := by
  have heq : (1 + e1) * (1 + e2) - 1 = e1 + e2 + e1 * e2 := by ring
  rw [heq]
  calc ‖e1 + e2 + e1 * e2‖
      ≤ ‖e1 + e2‖ + ‖e1 * e2‖ := norm_add_le _ _
    _ ≤ ‖e1‖ + ‖e2‖ + ‖e1‖ * ‖e2‖ := by
        linarith [norm_add_le e1 e2, norm_mul e1 e2]
    _ ≤ 0.01 + 0.01 + 0.01 * 0.01 := by nlinarith [norm_nonneg e1, norm_nonneg e2]
    _ ≤ 0.021 := by norm_num

lemma denom_perturb_norm_le {e1 e2 : ℂ} (h1 : ‖e1‖ ≤ 0.01) (h2 : ‖e2‖ ≤ 0.01) :
    ‖(1 + e1) * (1 + e2)‖ ≤ 1.03 := by
  have h := denom_perturb_sub_one_le h1 h2
  calc ‖(1 + e1) * (1 + e2)‖
      = ‖1 + ((1 + e1) * (1 + e2) - 1)‖ := by ring_nf
    _ ≤ ‖(1 : ℂ)‖ + ‖(1 + e1) * (1 + e2) - 1‖ := norm_add_le _ _
    _ ≤ 1 + 0.021 := by simpa using h
    _ ≤ 1.03 := by norm_num

/-- Signed residue lower bound (4.3): from the inner and outer integrand bounds (4.2),
if `|I_in - 10^{-4} b_j| ≤ 0.03 * 10^{-4} b_j` and `|I_out| ≤ 0.01 * 10^{-4} b_j`,
then `-Re(I_out - I_in) ≥ 0.9 * 10^{-4} b_j`. -/
lemma ring_integral_re_lower {Iout Iin : ℂ} {bj : ℝ} (hbj : 0 ≤ bj)
    (hin : ‖Iin - (1e-4 * bj : ℝ)‖ ≤ 0.03 * 1e-4 * bj)
    (hout : ‖Iout‖ ≤ 0.01 * 1e-4 * bj) :
    0.9 * 1e-4 * bj ≤ -(Iout - Iin).re := by
  have h1 : (Iin - (1e-4 * bj : ℝ)).re ≤ ‖Iin - (1e-4 * bj : ℝ)‖ := Complex.re_le_norm _
  have h2 : -(Iin - (1e-4 * bj : ℝ)).re ≤ ‖Iin - (1e-4 * bj : ℝ)‖ := by
    have := Complex.abs_re_le_norm (Iin - (1e-4 * bj : ℝ))
    linarith [neg_le_abs (Iin - (1e-4 * bj : ℝ)).re]
  have h3 : Iout.re ≤ ‖Iout‖ := Complex.re_le_norm _
  have hre_sub : (Iin - (1e-4 * bj : ℝ)).re = Iin.re - 1e-4 * bj := by simp
  have hre_diff : (Iout - Iin).re = Iout.re - Iin.re := by simp
  linarith

/-- Normalized functional bound (4.5):
`J_N = 2 * A_1 * A_2 * ∑ I_j` satisfies `‖J_N‖ ≥ -Re(J_N) ≥ 1.8 * 10^{-4} * exp(-L/2) * ∑ b_j`. -/
theorem normalized_functional_lower {N : ℕ} (hN : 1 ≤ N)
    {S : Finset ℕ} {I : ℕ → ℂ} {b : ℕ → ℝ}
    (hb_nonneg : ∀ j ∈ S, 0 ≤ b j)
    (hI : ∀ j ∈ S, 0.9 * 1e-4 * b j ≤ -(I j).re) :
    1.8 * 1e-4 * Real.exp (-Lval / 2) * (∑ j ∈ S, b j) ≤
      ‖(2 * normA1 N * normA2 N : ℝ) * ∑ j ∈ S, I j‖ := by
  set J : ℂ := (2 * normA1 N * normA2 N : ℝ) * ∑ j ∈ S, I j
  have hA1 : 1 ≤ normA1 N := normA1_ge_one N
  have hA2 : Real.exp (-Lval / 2) ≤ normA2 N := normA2_ge_exp hN
  have hprod_nonneg : 0 ≤ 2 * normA1 N * normA2 N := by
    nlinarith [Real.exp_pos (-Lval / 2)]
  have hre_J : -J.re = 2 * normA1 N * normA2 N * ∑ j ∈ S, -(I j).re := by
    simp only [J, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, sum_neg_distrib]
    ring
  have hsum_b : 0.9 * 1e-4 * ∑ j ∈ S, b j ≤ ∑ j ∈ S, -(I j).re := by
    rw [mul_sum]
    exact sum_le_sum hI
  have hsum_nonneg : 0 ≤ ∑ j ∈ S, b j := sum_nonneg hb_nonneg
  have hneg_re_ge : 1.8 * 1e-4 * Real.exp (-Lval / 2) * ∑ j ∈ S, b j ≤ -J.re := by
    rw [hre_J]
    have hcoeff : 2 * Real.exp (-Lval / 2) ≤ 2 * normA1 N * normA2 N := by
      nlinarith [Real.exp_pos (-Lval / 2)]
    calc 1.8 * 1e-4 * Real.exp (-Lval / 2) * ∑ j ∈ S, b j
        = 2 * Real.exp (-Lval / 2) * (0.9 * 1e-4 * ∑ j ∈ S, b j) := by ring
      _ ≤ 2 * normA1 N * normA2 N * (0.9 * 1e-4 * ∑ j ∈ S, b j) :=
          mul_le_mul_of_nonneg_right hcoeff (by nlinarith)
      _ ≤ 2 * normA1 N * normA2 N * ∑ j ∈ S, -(I j).re :=
          mul_le_mul_of_nonneg_left hsum_b hprod_nonneg
  have hnorm_ge : -J.re ≤ ‖J‖ := by
    have := Complex.abs_re_le_norm J
    linarith [neg_le_abs J.re]
  exact le_trans hneg_re_ge hnorm_ge

/-- Boundary lower bound constant used in (4.6): `1 - 2 * exp(-L) > 0.99`. -/
lemma boundary_P2_const_gt : (0.99 : ℝ) < 1 - 2 * Real.exp (-Lval) := by
  have h1 : (200 : ℝ) < Real.exp Lval := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    have he8 : (256 : ℝ) < Real.exp 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ < (Real.exp 1) ^ 8 := by gcongr
        _ = Real.exp (8 * 1) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp 8 := by norm_num
    calc (200 : ℝ) < 256 := by norm_num
      _ < Real.exp 8 := he8
      _ ≤ Real.exp Lval := Real.exp_le_exp.mpr (by norm_num [Lval])
  have hinv : Real.exp (-Lval) < 1 / 200 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
    linarith
  linarith

/-- Witness selection (4.7): for every `k : ℕ`, there exist odd `N_k ≥ 3` and
`R_k ≥ 100` satisfying gap condition (2.2) such that the lower bound in (4.5)
is at least `100 * k`. -/
theorem exists_unbounded_witness (ψ : MonotoneWeight) (hdiv : ψ.HasDivergentIntegral) (k : ℕ) :
    ∃ (N R : ℕ), 3 ≤ N ∧ Odd N ∧ 100 ≤ R ∧
      sigmaNR N R ≤ (1e-6 : ℝ) * (ψ (((N : ℝ) + 3) * Lval) / (1 + ψ 0)) *
        Real.exp (-Lval / 2) ∧
      (100 * (k : ℝ)) ≤
        1.8 * 1e-4 * Real.exp (-Lval / 2) * ∑ j ∈ selectedEven N, weightB ψ j := by
  set c0 : ℝ := 1.8 * 1e-4 * Real.exp (-Lval / 2)
  have hc0_pos : 0 < c0 := by positivity
  obtain ⟨K, hK⟩ := ψ.ap_sum_unbounded hdiv Lval_pos (100 * (k : ℝ) / c0)
  set N : ℕ := 2 * K + 3
  have hN3 : 3 ≤ N := by omega
  have hNodd : Odd N := ⟨K + 1, by omega⟩
  obtain ⟨R, hR100, hσ⟩ := exists_gap_R ψ hdiv N
  refine ⟨N, R, hN3, hNodd, hR100, hσ, ?_⟩
  have hsum_eq : ∑ j ∈ range (K + 1), ψ ((2 * (j : ℝ) + 5) * Lval) =
      ∑ j ∈ selectedEven N, weightB ψ j := by
    apply Finset.sum_bij (fun j _ => 2 * j + 2)
    · intro j hj
      simp only [mem_range] at hj
      simp only [selectedEven, mem_filter, mem_range]
      exact ⟨by omega, by omega, ⟨j + 1, by omega⟩⟩
    · intro a _ b _ hab; omega
    · intro b hb
      simp only [selectedEven, mem_filter, mem_range] at hb
      rcases hb.2.2 with ⟨m, hm⟩
      have hb1 : b < 2 * K + 3 := hb.1
      have hb2 : 2 ≤ b := hb.2.1
      refine ⟨m - 1, ?_, ?_⟩
      · simp only [mem_range]; omega
      · omega
    · intro j _
      unfold weightB
      congr 1; push_cast; ring
  have hsum_le : ∑ j ∈ range K, ψ ((2 * (j : ℝ) + 5) * Lval) ≤
      ∑ j ∈ range (K + 1), ψ ((2 * (j : ℝ) + 5) * Lval) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ K))
    intro j _ _; exact ψ.nonneg _ (mul_nonneg (by positivity) (le_of_lt Lval_pos))
  have hmul : 100 * (k : ℝ) ≤ c0 * ∑ j ∈ range K, ψ ((2 * (j : ℝ) + 5) * Lval) := by
    have := mul_le_mul_of_nonneg_left hK (le_of_lt hc0_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc0_pos)] at this
  have hmul2 : c0 * ∑ j ∈ range K, ψ ((2 * (j : ℝ) + 5) * Lval) ≤
      c0 * ∑ j ∈ range (K + 1), ψ ((2 * (j : ℝ) + 5) * Lval) :=
    mul_le_mul_of_nonneg_left hsum_le (le_of_lt hc0_pos)
  rw [hsum_eq] at hmul2
  exact le_trans hmul hmul2

end R427
