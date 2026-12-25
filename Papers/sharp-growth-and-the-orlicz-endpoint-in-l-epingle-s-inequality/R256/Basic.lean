/-
  R256: Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality
  Module: R256.Basic

  Core definitions and elementary analytic inequalities:
  - Growth function A_r = √(log(2 + 1 / (r - 2)))
  - Weighted exponent γ_p = max(1, 1 / (p - 1)) and dual exponent algebra
  - Elementary exponential/geometric inequalities for union bounds (U2)
  - Cosh-potential Hessian eigenvalue bound (H1) and optimal λ = u / h
-/

import Mathlib

namespace R256

open Real

/-- Growth function `A_r = √(log(2 + 1/(r-2)))` from Section 1 of R256. -/
noncomputable def growthA (r : ℝ) : ℝ :=
  √(Real.log (2 + 1 / (r - 2)))

/-- Weight exponent `γ_p = max(1, 1/(p-1))` for martingale `A_p` weights. -/
noncomputable def gammaP (p : ℝ) : ℝ :=
  max 1 (1 / (p - 1))

/-- For `r > 2`, the argument `2 + 1/(r-2)` is strictly greater than `2`. -/
lemma two_lt_two_add_inv {r : ℝ} (hr : 2 < r) : 2 < 2 + 1 / (r - 2) := by
  have hsub : 0 < r - 2 := by linarith
  have hinv : 0 < 1 / (r - 2) := div_pos one_pos hsub
  linarith

/-- For `r > 2`, `log 2 ≤ log(2 + 1/(r-2))`. -/
lemma log_two_le_log_growth_arg {r : ℝ} (hr : 2 < r) :
    Real.log 2 ≤ Real.log (2 + 1 / (r - 2)) :=
  Real.log_le_log (by norm_num) (le_of_lt (two_lt_two_add_inv hr))

/-- Lower bound `√(log 2) ≤ A_r` for every `r > 2`. -/
lemma sqrt_log_two_le_growthA {r : ℝ} (hr : 2 < r) :
    √(Real.log 2) ≤ growthA r := by
  unfold growthA
  exact Real.sqrt_le_sqrt (log_two_le_log_growth_arg hr)

/-- Strict positivity `0 < A_r` for every `r > 2`. -/
lemma growthA_pos {r : ℝ} (hr : 2 < r) : 0 < growthA r := by
  unfold growthA
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (Real.log_pos (by norm_num))
    (log_two_le_log_growth_arg hr))

/-- Nonnegativity `0 ≤ A_r` for every `r > 2`. -/
lemma growthA_nonneg {r : ℝ} (hr : 2 < r) : 0 ≤ growthA r :=
  le_of_lt (growthA_pos hr)

/-- Square identity `A_r^2 = log(2 + 1/(r-2))` for `r > 2`. -/
lemma growthA_sq {r : ℝ} (hr : 2 < r) :
    growthA r ^ 2 = Real.log (2 + 1 / (r - 2)) := by
  unfold growthA
  exact Real.sq_sqrt (le_trans (le_of_lt (Real.log_pos (by norm_num)))
    (log_two_le_log_growth_arg hr))

/-- Monotonicity: `A_r` is decreasing (antitone) on `(2, ∞)`. -/
lemma growthA_antitone {r₁ r₂ : ℝ} (hr₁ : 2 < r₁) (hle : r₁ ≤ r₂) :
    growthA r₂ ≤ growthA r₁ := by
  unfold growthA
  apply Real.sqrt_le_sqrt
  have h1 : 0 < r₁ - 2 := by linarith
  have h2 : 0 < r₂ - 2 := by linarith
  apply Real.log_le_log (by linarith [div_pos one_pos h2])
  have hinv : 1 / (r₂ - 2) ≤ 1 / (r₁ - 2) :=
    div_le_div_of_nonneg_left zero_le_one h1 (by linarith)
  linarith

/-- For `p ≥ 2`, `γ_p = 1`. -/
lemma gammaP_eq_one_of_two_le {p : ℝ} (hp : 2 ≤ p) : gammaP p = 1 := by
  unfold gammaP
  apply max_eq_left
  have hp1 : 0 < p - 1 := by linarith
  rw [div_le_one hp1]
  linarith

/-- For `1 < p ≤ 2`, `γ_p = 1 / (p - 1)`. -/
lemma gammaP_eq_inv_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    gammaP p = 1 / (p - 1) := by
  unfold gammaP
  apply max_eq_right
  have hsub : 0 < p - 1 := by linarith
  rw [one_le_div hsub]
  linarith

/-- `γ_p ≥ 1` for all `p`. -/
lemma one_le_gammaP (p : ℝ) : 1 ≤ gammaP p :=
  le_max_left 1 (1 / (p - 1))

/-- For `1 < p`, `0 < γ_p`. -/
lemma gammaP_pos (p : ℝ) : 0 < gammaP p :=
  lt_of_lt_of_le zero_lt_one (one_le_gammaP p)

/-- Dual-weight characteristic identity: if `Q_dual = Q^{1/(p-1)}`, then for `1 < p < 2`,
    `Q_dual = Q^{γ_p}`. -/
lemma dual_char_eq_rpow_gammaP {p Q : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    Q ^ (1 / (p - 1)) = Q ^ gammaP p := by
  rw [gammaP_eq_inv_of_le_two hp1 (le_of_lt hp2)]

/-- Conjugate exponent `p' = p / (p - 1)` satisfies `1 / (p' - 1) = p - 1` and `p' - 1 = 1 / (p - 1)`. -/
lemma conj_sub_one {p : ℝ} (hp : 1 < p) :
    p / (p - 1) - 1 = 1 / (p - 1) := by
  have hne : p - 1 ≠ 0 := by linarith
  field_simp [hne]

/-- For `1 < p < 2`, the conjugate exponent `p' = p / (p - 1)` satisfies `2 < p'`. -/
lemma two_lt_conj_of_lt_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    2 < p / (p - 1) := by
  have hsub : 0 < p - 1 := by linarith
  rw [lt_div_iff₀ hsub]
  linarith

/-- Elementary inequality `2^{kε/r} ≥ 1 + (log 2) * k * ε / r` from Section 2 (U2). -/
lemma two_rpow_ge_linear {k : ℕ} {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    1 + Real.log 2 * (k : ℝ) * ε / r ≤ (2 : ℝ) ^ ((k : ℝ) * ε / r) := by
  have hx : 0 ≤ (k : ℝ) * ε / r := by positivity
  have hrew : (2 : ℝ) ^ ((k : ℝ) * ε / r) = Real.exp (Real.log 2 * ((k : ℝ) * ε / r)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hrew]
  have := Real.add_one_le_exp (Real.log 2 * ((k : ℝ) * ε / r))
  have hassoc : Real.log 2 * ((k : ℝ) * ε / r) = Real.log 2 * (k : ℝ) * ε / r := by ring
  linarith

/-- Elementary inequality `(1 - e^{-x})^{-1} ≤ 1 + x^{-1}` for `x > 0` from Section 2 (U2). -/
lemma inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have hpos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hmul : 1 ≤ (1 + x⁻¹) * (1 - Real.exp (-x)) := by
    have he : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have hle : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [he]
      exact inv_anti₀ (by linarith) hexp
    have h1 : 1 - (1 + x)⁻¹ ≤ 1 - Real.exp (-x) := by linarith
    have h2 : (1 + x⁻¹) * (1 - (1 + x)⁻¹) = 1 := by
      have hxne : x ≠ 0 := ne_of_gt hx
      have h1xne : 1 + x ≠ 0 := by linarith
      field_simp [hxne, h1xne]
      ring
    nlinarith [inv_nonneg.mpr (le_of_lt hx)]
  have := (inv_le_iff_one_le_mul₀ hpos).mpr hmul
  linarith

/-- `tanh t ≤ t` for all `t ≥ 0` (used for the cosh-potential Hessian bound H1). -/
lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  have hpos : 0 ≤ Real.exp t - Real.exp (-t) := by
    have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  -- Equivalently, f(t) = t * cosh t - sinh t has f(0) = 0 and f'(t) = t * sinh t ≥ 0
  have hderiv : ∀ x : ℝ, HasDerivAt (fun s => s * Real.cosh s - Real.sinh s)
      (x * Real.sinh x) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => s * Real.cosh s) (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 : HasDerivAt Real.sinh (Real.cosh x) x := Real.hasDerivAt_sinh x
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn (fun s => s * Real.cosh s - Real.sinh s) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    · exact (fun x _ => (hderiv x).hasDerivWithinAt)
    · intro x hx
      have hx0 : 0 ≤ x := by exact le_of_lt (by simpa using hx)
      have hsinh0 : 0 ≤ Real.sinh x := by
        rw [Real.sinh_eq]
        have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
        linarith
      exact mul_nonneg hx0 hsinh0
  have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 = 0 := by simp
  have := hmono (Set.left_mem_Ici) (Set.mem_Ici.mpr ht) ht
  dsimp only at this
  linarith

/-- Hilbert-space cosh-potential Hessian eigenvalue bound (H1):
    For `F(x) = cosh(λ |x|)` with `λ > 0` and `|x| > 0`, the tangential eigenvalue
    satisfies `λ sinh(λ |x|) / |x| ≤ λ^2 cosh(λ |x|)`. -/
theorem cosh_hessian_eigenvalue_bound {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    lam * Real.sinh (lam * r) / r ≤ lam ^ 2 * Real.cosh (lam * r) := by
  have h := sinh_le_mul_cosh (mul_nonneg (le_of_lt hlam) (le_of_lt hr))
  rw [div_le_iff₀ hr]
  nlinarith

/-- Lower bound `cosh t ≥ (1/2) e^t` for all `t : ℝ` (used in optional stopping of `Z_t`). -/
lemma half_exp_le_cosh (t : ℝ) : Real.exp t / 2 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h : 0 < Real.exp (-t) := Real.exp_pos (-t)
  linarith

/-- Optimization of the cosh supermartingale bound in (H1):
    setting `λ = u / h` gives `2 * exp (-λ * u + λ^2 * h / 2) = 2 * exp (-u^2 / (2 * h))`. -/
theorem h1_optimal_exponent {u h : ℝ} (hh : 0 < h) :
    2 * Real.exp (-(u / h) * u + (u / h) ^ 2 * h / 2) =
      2 * Real.exp (-u ^ 2 / (2 * h)) := by
  congr 2
  have hhne : h ≠ 0 := ne_of_gt hh
  field_simp [hhne]
  ring

/-- For `h > 0`, `u ≥ 0`, the bound `2 * exp (-λ * u + λ^2 * h / 2)` is minimized at `λ = u / h`. -/
theorem h1_bound_minimized (u h lam : ℝ) (hh : 0 < h) :
    2 * Real.exp (-u ^ 2 / (2 * h)) ≤ 2 * Real.exp (-lam * u + lam ^ 2 * h / 2) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (lam - u / h) ^ 2 * h / 2 := by positivity
  have hhne : h ≠ 0 := ne_of_gt hh
  have hid : -lam * u + lam ^ 2 * h / 2 - (-u ^ 2 / (2 * h)) = (lam - u / h) ^ 2 * h / 2 := by
    field_simp [hhne]
    ring
  linarith

end R256
