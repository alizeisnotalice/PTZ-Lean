/-
  R256: Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality
  Module: R256.LowerBound

  Section 2 (Gaussian lower bound) and Section 5 (sharpness of α = 1):
  - Nested dyadic sibling identity Z_k = 2^{-1/2} (Z_{k+1} + G_k)
  - Implication: (∀ k ≤ J, |Z_k| ≤ u) → (∀ k < J, |G_k| ≤ (1 + √2) u)
  - Choice J = ⌊1 / (r - 2)⌋ satisfies J * (r - 2) ≤ 1 and 2^{-J(r-2)/2} ≥ 1/√2
  - Maximal good interval variation lower bound:
    (V^r B_mesh)^r ≥ u^r * ∑_I |I|^{r/2} ≥ 2^{-J(r-2)/2} * u^r * ∑_I |I|
  - Two-step Rademacher martingale lower bound for r ≥ 2 + ε_0
  - Orlicz endpoint sharpness for 0 ≤ α < 1: (log(J+1))^{1-α} divergence
-/

import Mathlib
import R256.Basic
import R256.Orlicz

namespace R256

open Real

/-- Nested dyadic sibling identity bound from Section 2:
    If `Z_k = 2^{-1/2} * (Z_{k+1} + G_k)` and `|Z_k| ≤ u`, `|Z_{k+1}| ≤ u`,
    then `|G_k| ≤ (1 + √2) * u`. -/
theorem sibling_increment_bound {Zk Zk1 Gk u : ℝ}
    (hid : Zk = (√2)⁻¹ * (Zk1 + Gk))
    (hZk : |Zk| ≤ u) (hZk1 : |Zk1| ≤ u) :
    |Gk| ≤ (1 + √2) * u := by
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hG_eq : Gk = √2 * Zk - Zk1 := by
    have : √2 * Zk = Zk1 + Gk := by
      rw [hid, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqrt2_pos), one_mul]
    linarith
  rw [hG_eq]
  calc |√2 * Zk - Zk1|
      ≤ |√2 * Zk| + |Zk1| := by
        simpa [sub_eq_add_neg] using abs_add_le (√2 * Zk) (-Zk1)
    _ = √2 * |Zk| + |Zk1| := by rw [abs_mul, abs_of_pos hsqrt2_pos]
    _ ≤ √2 * u + u := by nlinarith
    _ = (1 + √2) * u := by ring

/-- Contrapositive for all levels `0 ≤ k < J`: if some sibling increment satisfies
    `|G_k| > (1 + √2) * u`, then some nested Gaussian satisfies `|Z_k| > u`. -/
theorem exists_large_nested_gaussian {J : ℕ} {Z G : Fin (J + 1) → ℝ} {u : ℝ}
    (hrel : ∀ k : Fin J, Z ⟨k.val, by omega⟩ =
      (√2)⁻¹ * (Z ⟨k.val + 1, by omega⟩ + G ⟨k.val, by omega⟩))
    (hG : ∃ k : Fin J, (1 + √2) * u < |G ⟨k.val, by omega⟩|) :
    ∃ j : Fin (J + 1), u < |Z j| := by
  rcases hG with ⟨k, hk⟩
  by_contra h
  push_neg at h
  have hle := sibling_increment_bound (hrel k) (h ⟨k.val, by omega⟩) (h ⟨k.val + 1, by omega⟩)
  linarith

/-- For `c = 1/4`, the critical Gaussian exponent satisfies `c * (1 + √2) < √2`,
    so `((1 + √2) * c)^2 / 2 < 1` (ensuring `(J - 1) * P(|G| > (1 + √2) u) → ∞`). -/
lemma gaussian_exponent_lt_one :
    (((1 / 4 : ℝ) * (1 + √2)) ^ 2) / 2 < 1 := by
  have hsqrt2_lt : √2 < (3 / 2 : ℝ) := by
    have : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr this
  have hprod : (1 / 4 : ℝ) * (1 + √2) < 1 := by linarith
  have hsq : ((1 / 4 : ℝ) * (1 + √2)) ^ 2 < 1 := by
    have hnn : 0 ≤ (1 / 4 : ℝ) * (1 + √2) := by positivity
    nlinarith
  linarith

/-- Dyadic depth `J = ⌊1 / (r - 2)⌋₊` from Section 2. -/
noncomputable def dyadicDepth (r : ℝ) : ℕ :=
  Nat.floor (1 / (r - 2))

/-- For `r > 2`, `J * (r - 2) ≤ 1`. -/
lemma dyadicDepth_mul_le_one {r : ℝ} (hr : 2 < r) :
    (dyadicDepth r : ℝ) * (r - 2) ≤ 1 := by
  have hsub : 0 < r - 2 := by linarith
  have hfl : (dyadicDepth r : ℝ) ≤ 1 / (r - 2) :=
    Nat.floor_le (le_of_lt (div_pos one_pos hsub))
  have := mul_le_mul_of_nonneg_right hfl (le_of_lt hsub)
  calc (dyadicDepth r : ℝ) * (r - 2)
      ≤ 1 / (r - 2) * (r - 2) := this
    _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hsub)

/-- Lower bound on the scale factor: `1 / √2 ≤ 2^{-J(r-2)/2}` for `r > 2`. -/
lemma inv_sqrt_two_le_depth_factor {r : ℝ} (hr : 2 < r) :
    (√2)⁻¹ ≤ (2 : ℝ) ^ (-((dyadicDepth r : ℝ) * (r - 2) / 2)) := by
  have hmul : (dyadicDepth r : ℝ) * (r - 2) ≤ 1 := dyadicDepth_mul_le_one hr
  have hexp : -(1 : ℝ) / 2 ≤ -((dyadicDepth r : ℝ) * (r - 2) / 2) := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hlhs : (2 : ℝ) ^ (-(1 : ℝ) / 2) = (√2)⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_eq_rpow]
  rwa [hlhs] at hpow

/-- Maximal good interval variation lower bound from Section 2:
    Given a finite family of maximal good intervals `I` with lengths `len I ≥ 2^{-J}`
    and increments `inc I ≥ u * √(len I)`, we have
    `∑_I (inc I)^r ≥ 2^{-J(r-2)/2} * u^r * ∑_I len I ≥ (1 / √2) * u^r * ∑_I len I`. -/
theorem maximal_good_variation_lower_bound {m : ℕ} {r u : ℝ}
    {len inc : Fin m → ℝ}
    (hr : 2 < r) (hu : 0 ≤ u)
    (hlen_lo : ∀ i, (2 : ℝ) ^ (-(dyadicDepth r : ℝ)) ≤ len i)
    (hinc : ∀ i, u * √(len i) ≤ inc i) :
    (√2)⁻¹ * u ^ r * (∑ i : Fin m, len i) ≤ ∑ i : Fin m, (inc i) ^ r := by
  have hr_pos : 0 < r := by linarith
  have hfactor := inv_sqrt_two_le_depth_factor hr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hlen_pos : 0 < len i := lt_of_lt_of_le (by positivity) (hlen_lo i)
  have h1 : (u * √(len i)) ^ r ≤ (inc i) ^ r :=
    Real.rpow_le_rpow (mul_nonneg hu (Real.sqrt_nonneg _)) (hinc i) (le_of_lt hr_pos)
  have h2 : (u * √(len i)) ^ r = u ^ r * (len i) ^ ((r - 2) / 2) * len i := by
    rw [Real.mul_rpow hu (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (le_of_lt hlen_pos)]
    rw [mul_assoc]
    congr 1
    conv_rhs => rw [← Real.rpow_add_one (ne_of_gt hlen_pos)]
    congr 1; ring
  have h3 : (2 : ℝ) ^ (-((dyadicDepth r : ℝ) * (r - 2) / 2)) ≤ (len i) ^ ((r - 2) / 2) := by
    have hrew : (2 : ℝ) ^ (-((dyadicDepth r : ℝ) * (r - 2) / 2)) =
        ((2 : ℝ) ^ (-(dyadicDepth r : ℝ))) ^ ((r - 2) / 2) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hrew]
    exact Real.rpow_le_rpow (by positivity) (hlen_lo i) (by linarith)
  calc (√2)⁻¹ * u ^ r * len i
      = u ^ r * (√2)⁻¹ * len i := by ring
    _ ≤ u ^ r * (len i) ^ ((r - 2) / 2) * len i := by
        have hstep : (√2)⁻¹ ≤ (len i) ^ ((r - 2) / 2) := le_trans hfactor h3
        have : 0 ≤ u ^ r * len i := mul_nonneg (Real.rpow_nonneg hu r) (le_of_lt hlen_pos)
        nlinarith
    _ = (u * √(len i)) ^ r := h2.symm
    _ ≤ (inc i) ^ r := h1

/-- Comparison of `√(log(J + 1))` with `A_r = √(log(2 + 1/(r-2)))` for `J = ⌊1/(r-2)⌋`. -/
lemma growthA_le_const_sqrt_log_depth {r : ℝ} (hr : 2 < r) :
    growthA r ≤ √(Real.log ((dyadicDepth r : ℝ) + 3)) := by
  unfold growthA
  apply Real.sqrt_le_sqrt
  have hsub : 0 < r - 2 := by linarith
  have hlt : 1 / (r - 2) < (dyadicDepth r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : 2 + 1 / (r - 2) ≤ (dyadicDepth r : ℝ) + 3 := by linarith
  exact Real.log_le_log (by linarith [div_pos one_pos hsub]) hle

/-- Two-step Rademacher martingale lower bound for `r ≥ 2 + ε_0`:
    For `M_0 = 0`, `M_1 = ±1`, `V^r M = 1`, while `A_r ≤ A_{2 + ε_0}`.
    Hence `V^r M / A_r ≥ 1 / A_{2 + ε_0} > 0`. -/
theorem two_step_martingale_lower_bound {r ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hr : 2 + ε₀ ≤ r) :
    (1 : ℝ) / growthA (2 + ε₀) ≤ 1 / growthA r := by
  have h2ε : 2 < 2 + ε₀ := by linarith
  have hr2 : 2 < r := by linarith
  exact div_le_div_of_nonneg_left zero_le_one (growthA_pos hr2) (growthA_antitone h2ε hr)

/-- Sharpness of the critical Orlicz power `α = 1` (Section 5):
    For `0 ≤ α < 1`, the ratio `u^2 / (L_bound)^α` with `u = c * √(log(J+1))`
    and `L_bound = C * log(J+1)` equals `(c^2 / C^α) * (log(J+1))^{1 - α}`. -/
theorem orlicz_sharpness_growth_rate {c C α L : ℝ}
    (hC : 0 < C) (hL : 0 < L) :
    (c * √L) ^ 2 / (C * L) ^ α = (c ^ 2 / C ^ α) * L ^ (1 - α) := by
  have hsq : (c * √L) ^ 2 = c ^ 2 * L := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hL)]
  rw [hsq, Real.mul_rpow (le_of_lt hC) (le_of_lt hL)]
  have hdiv : L / L ^ α = L ^ (1 - α) := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  calc c ^ 2 * L / (C ^ α * L ^ α)
      = (c ^ 2 / C ^ α) * (L / L ^ α) := by ring
    _ = (c ^ 2 / C ^ α) * L ^ (1 - α) := by rw [hdiv]

/-- For `0 ≤ α < 1`, `(log(J + 1))^{1 - α} → ∞` as `J → ∞`,
    refuting any uniform `V^{Ψ_α}` bound with `0 ≤ α < 1`. -/
theorem orlicz_sharpness_diverges {α : ℝ} (hα1 : α < 1) :
    Filter.Tendsto (fun J : ℕ => (Real.log ((J : ℝ) + 1)) ^ (1 - α))
      Filter.atTop Filter.atTop := by
  have hexp : 0 < 1 - α := by linarith
  have h1 : Filter.Tendsto (fun J : ℕ => (J : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun J : ℕ => Real.log ((J : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp h1
  exact (tendsto_rpow_atTop hexp).comp h2

end R256
