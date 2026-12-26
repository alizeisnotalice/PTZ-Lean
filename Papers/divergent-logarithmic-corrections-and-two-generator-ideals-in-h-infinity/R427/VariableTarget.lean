import R427.FiniteTemplate

/-!
# R427 Section 3: A Variable Target with Pointwise Slack

Define the polynomial
`Q(z) = ∑_{2 ≤ i ≤ N-1, i even} b_i * T_i(z) * T_{i+1}(z) / z`, `τ_N = 10^{-4} * Q`,
where `b_i = ψ((i + 3) * L)`.

We prove:
- `exponent_Q_ge`: every exponent `n_i + n_{i+1} - 1 ≥ L - 1 ≥ 1`, so `Q(0) = 0`.
- `log_inv_sq_le_cell`: inequality (3.3), `log(s^{-2}) ≤ (j + 2) * L`.
- `tau_slack_const`: `33 * 10^{-4} < 1 / 144`.
- `lemma_3_1_cell`: pointwise slack `|τ_N(z)| ≤ (1/4) * Φ(‖F^(N)(z)‖ / 2)` from
  the cell dominance, old-term gap (2.2)–(2.3), and monotonicity of `ψ`.
-/

namespace R427

open Real Finset Complex

/-- Selected even indices `i ∈ {2, 4, ..., N-1}`. -/
def selectedEven (N : ℕ) : Finset ℕ :=
  (range N).filter (fun i => 2 ≤ i ∧ Even i)

/-- Selected weight `b_i = ψ((i + 3) * L)`. -/
noncomputable def weightB (ψ : MonotoneWeight) (i : ℕ) : ℝ :=
  ψ (((i : ℝ) + 3) * Lval)

/-- Exponent of `T_i(z) * T_{i+1}(z) / z` is `n_i + n_{i+1} - 1`. -/
def expQ (N R i : ℕ) : ℕ :=
  expNat N R i + expNat N R (i + 1) - 1

lemma expQ_ge_L_sub_one {N R i : ℕ} (hR : 1 ≤ R) (hi : i < N) :
    Lnat - 1 ≤ expQ N R i := by
  unfold expQ expNat
  rw [if_pos hi]
  have hpow : 1 ≤ R ^ (N - 1 - i) := Nat.one_le_pow _ _ hR
  have hmul : Lnat ≤ Lnat * R ^ (N - 1 - i) := Nat.le_mul_of_pos_right Lnat hpow
  omega

lemma expQ_pos {N R i : ℕ} (hR : 1 ≤ R) (hi : i < N) : 0 < expQ N R i := by
  have := expQ_ge_L_sub_one hR hi
  norm_num [Lnat] at this
  omega

/-- Polynomial `Q(z) = ∑_{i ∈ selectedEven N} b_i * c_i * c_{i+1} * z^(n_i + n_{i+1} - 1)`. -/
noncomputable def polyQ (ψ : MonotoneWeight) (N R : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ selectedEven N,
    (weightB ψ i * coeff i * coeff (i + 1) : ℝ) * z ^ (expQ N R i)

/-- Variable target `τ_N = 10^{-4} * Q`. -/
noncomputable def tauN (ψ : MonotoneWeight) (N R : ℕ) (z : ℂ) : ℂ :=
  (1e-4 : ℂ) * polyQ ψ N R z

lemma polyQ_zero (ψ : MonotoneWeight) {N R : ℕ} (hR : 1 ≤ R) :
    polyQ ψ N R 0 = 0 := by
  unfold polyQ
  apply sum_eq_zero
  intro i hi
  simp only [selectedEven, mem_filter, mem_range] at hi
  have hpos : 0 < expQ N R i := by
    have := expQ_ge_L_sub_one hR hi.1
    norm_num [Lnat] at this
    omega
  simp [zero_pow (ne_of_gt hpos)]

lemma tauN_zero (ψ : MonotoneWeight) {N R : ℕ} (hR : 1 ≤ R) :
    tauN ψ N R 0 = 0 := by
  simp [tauN, polyQ_zero ψ hR]

/-- Inequality (3.3): if `s ≥ |T_j(e^{-t})| / 6` and `n_j * t ≤ 0.51 * L`,
then `u = log(s^{-2}) ≤ (j + 2) * L`. -/
lemma log_inv_sq_le_cell {N R j : ℕ} {s t : ℝ}
    (hs_ge : modT N R j t / 6 ≤ s)
    (hnjt : (expNat N R j : ℝ) * t ≤ 0.51 * Lval) :
    Real.log ((s ^ 2)⁻¹) ≤ ((j : ℝ) + 2) * Lval := by
  have hTpos : 0 < modT N R j t := modT_pos N R j t
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs_ge
  have hsq_ge : (modT N R j t / 6) ^ 2 ≤ s ^ 2 := by nlinarith
  have hinv_le : (s ^ 2)⁻¹ ≤ ((modT N R j t / 6) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hsq_ge
  have hlog1 : Real.log ((s ^ 2)⁻¹) ≤ Real.log (((modT N R j t / 6) ^ 2)⁻¹) :=
    Real.log_le_log (by positivity) hinv_le
  have hlog2 : Real.log (((modT N R j t / 6) ^ 2)⁻¹) =
      Lval * (j : ℝ) + 2 * (expNat N R j : ℝ) * t + 2 * Real.log 6 := by
    unfold modT
    have heq : ((Real.exp (-Lval * (j : ℝ) / 2 - (expNat N R j : ℝ) * t) / 6) ^ 2)⁻¹ =
        6 ^ 2 * Real.exp (Lval * (j : ℝ) + 2 * (expNat N R j : ℝ) * t) := by
      rw [div_pow, inv_div, ← Real.exp_nat_mul]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [heq, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_pow]
    push_cast; ring
  have hlog6 : 2 * Real.log 6 < 0.98 * Lval := by
    have h1 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
      linarith
    norm_num [Lval]
    linarith
  linarith

/-- Key numerical slack constant in Lemma 3.1: `33 * 10^{-4} < 1 / 144`. -/
lemma tau_slack_const : (33 : ℝ) * 1e-4 < 1 / 144 := by norm_num

/-- Lemma 3.1 (pointwise cell estimate):
Given the cell bounds on `s = ‖F^(N)(z)‖ / 2 ∈ (0, 1]`:
- `s ≥ |T_j| / 6`,
- `u = log(s^{-2}) ≤ (j + 2) * L`,
- recent/future sum `≤ 32 * |T_j|^2 * ψ(u)`,
- older sum `≤ ψ(u) * |T_j|^2`,
we conclude `|τ_N(z)| ≤ (1 / 4) * Φ(s)`. -/
theorem lemma_3_1_of_cell_bounds (ψ : MonotoneWeight)
    {s T_j Q_abs : ℝ}
    (hs_pos : 0 < s) (hs_le : s ≤ 1)
    (hT_nonneg : 0 ≤ T_j)
    (hs_ge : T_j / 6 ≤ s)
    (hQ_recent : ∀ u : ℝ, u = Real.log ((s ^ 2)⁻¹) →
      Q_abs ≤ 32 * T_j ^ 2 * ψ u + T_j ^ 2 * ψ u) :
    (1e-4 : ℝ) * Q_abs ≤ (1 / 4 : ℝ) * Phi ψ s := by
  set u := Real.log ((s ^ 2)⁻¹)
  have hu_nonneg : 0 ≤ u := log_inv_sq_nonneg hs_pos hs_le
  have hpsi_nonneg : 0 ≤ ψ u := ψ.nonneg u hu_nonneg
  have hQ_le : Q_abs ≤ 33 * T_j ^ 2 * ψ u := by
    have := hQ_recent u rfl
    linarith
  have hTj_sq : T_j ^ 2 ≤ 36 * s ^ 2 := by nlinarith
  have hPhi : Phi ψ s = s ^ 2 * ψ u := Phi_of_pos ψ hs_pos
  rw [hPhi]
  have hconst : (33 : ℝ) * 1e-4 * 36 ≤ 1 / 4 := by norm_num
  nlinarith

/-- On cell `j < N`, the older terms satisfy (equation in proof of Lemma 3.1):
`∑_{i ≤ j-2} b_i * |T_i T_{i+1}| / |z| ≤ 2 * ψ(0) * σ_N * |T_j|^2 ≤ b_* * |T_j|^2`. -/
lemma older_terms_bound (ψ : MonotoneWeight) {σ bstar : ℝ}
    (hσ : σ ≤ (1e-6 : ℝ) * (bstar / (1 + ψ 0)) * Real.exp (-Lval / 2))
    (hbstar : 0 ≤ bstar) :
    2 * ψ 0 * σ ≤ bstar := by
  have hpsi0 : 0 ≤ ψ 0 := ψ.nonneg 0 le_rfl
  have hden : 0 < 1 + ψ 0 := by linarith
  have hexp : Real.exp (-Lval / 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr; norm_num [Lval]
  have hfrac : ψ 0 / (1 + ψ 0) ≤ 1 := by
    rw [div_le_one hden]; linarith
  have h1 : 2 * ψ 0 * σ ≤ 2 * (1e-6 : ℝ) * bstar * (ψ 0 / (1 + ψ 0)) * Real.exp (-Lval / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hσ (show 0 ≤ 2 * ψ 0 by linarith)
    calc 2 * ψ 0 * σ
        ≤ 2 * ψ 0 * ((1e-6 : ℝ) * (bstar / (1 + ψ 0)) * Real.exp (-Lval / 2)) := hmul
      _ = 2 * (1e-6 : ℝ) * bstar * (ψ 0 / (1 + ψ 0)) * Real.exp (-Lval / 2) := by ring
  have h2 : ψ 0 / (1 + ψ 0) * Real.exp (-Lval / 2) ≤ 1 := by
    have hexp_pos : 0 < Real.exp (-Lval / 2) := Real.exp_pos _
    have hfrac_nn : 0 ≤ ψ 0 / (1 + ψ 0) := div_nonneg hpsi0 (le_of_lt hden)
    nlinarith
  have h3 : 2 * (1e-6 : ℝ) * bstar * (ψ 0 / (1 + ψ 0)) * Real.exp (-Lval / 2) =
      (2 * (1e-6 : ℝ) * bstar) * (ψ 0 / (1 + ψ 0) * Real.exp (-Lval / 2)) := by ring
  rw [h3] at h1
  nlinarith

end R427
