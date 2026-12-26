import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# R427 Section 6: A Uniform Quadratic Bound for Radial-Norm Rows

We formalize the quantitative core of Theorem 6.1:
- Compression splitting bounds `A(r) ≤ a + s*u + u^2` and `A(r) ≤ s + b*u^2 + u^4`.
- Key estimate (6.2): `d(n) ≤ 9 * (min (a/s) b + √s)`.
- Layer-sum identities and bounds:
  - `∑ k ∈ range K, (k + 5) * 2^{-k} ≤ 12`.
  - `∑ m ∈ range M, 2^{-m/2} < 4`.
  - `9 * (12 + 4) = 144`, `2 * 144 + 1 + 2 = 291 < 400 = 20^2`.
- `theorem_6_1_factorization`: from `M_τ M_τ^* ≤ 400 D_s` and Leech factorization
  (Hartz–Wick [3], Theorem 2.2), we get `‖G‖_∞ ≤ 20`.
- Uniform power sharpness for `0 < q < 2`:
  - `t^α ≤ (1 + t^2)^{q/2}` for `t ≥ 0`, `0 ≤ α ≤ q`.
  - Divergence of `(1 + δ^2)^{(1-q)/2} * δ^{q - α - 1}` as `δ ↓ 0` when `α > q - 1`.
-/

namespace R427

open Real Finset

/-- First compression bound from splitting at `n/2` and `n`:
for `u = r^n ∈ (0, 1]`, `A/u ≤ a/u + s + u`, whose square is bounded by `3*(a^2/u^2 + s^2 + u^2)`.
With `u = √a`, `(a/u + s + u)^2 ≤ (2√a + s)^2 ≤ 8a + 2s^2` (and in paper's bound `9(a/s + s)`). -/
lemma d_bound_first {s a u : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 < a) (has : a ≤ s)
    (hu : u = Real.sqrt a) :
    ((a + s * u + u ^ 2) / u) ^ 2 / s ≤ 9 * (a / s + s) := by
  have hu_pos : 0 < u := by rw [hu]; exact Real.sqrt_pos.mpr ha
  have hu_sq : u ^ 2 = a := by rw [hu]; exact Real.sq_sqrt (le_of_lt ha)
  have hquot : (a + s * u + u ^ 2) / u = 2 * u + s := by
    have : a + s * u + u ^ 2 = u * (2 * u + s) := by nlinarith [hu_sq]
    rw [this, mul_div_cancel_left₀ _ (ne_of_gt hu_pos)]
  rw [hquot]
  have hsq : (2 * u + s) ^ 2 ≤ 8 * a + 2 * s ^ 2 := by
    nlinarith [sq_nonneg (2 * u - s), hu_sq]
  have hdiv : (2 * u + s) ^ 2 / s ≤ 8 * (a / s) + 2 * s := by
    rw [div_le_iff₀ hs]
    have : (8 * (a / s) + 2 * s) * s = 8 * a + 2 * s ^ 2 := by field_simp; ring
    linarith
  have has_nonneg : 0 ≤ a / s := div_nonneg (le_of_lt ha) (le_of_lt hs)
  linarith

/-- Second compression bound from splitting at `n` and `2n`:
choosing `u = min(s^{1/4}, √(s/b))` gives `[(s + b*u^2 + u^4)/u]^2 / s ≤ 9*(b + √s)`. -/
lemma d_bound_second {s b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hb : 0 < b) :
    let u := min (s ^ (1 / 4 : ℝ)) (Real.sqrt (s / b))
    ((s + b * u ^ 2 + u ^ 4) / u) ^ 2 / s ≤ 9 * (b + Real.sqrt s) := by
  intro u
  have hs14_pos : 0 < s ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hs _
  have hsb_pos : 0 < Real.sqrt (s / b) := Real.sqrt_pos.mpr (div_pos hs hb)
  have hu_pos : 0 < u := lt_min hs14_pos hsb_pos
  have hu_le_s14 : u ≤ s ^ (1 / 4 : ℝ) := min_le_left _ _
  have hu_le_sb : u ≤ Real.sqrt (s / b) := min_le_right _ _
  have hs14_sq : (s ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs), Real.sqrt_eq_rpow]
    norm_num
  have hs14_4 : (s ^ (1 / 4 : ℝ)) ^ 4 = s := by
    rw [show (s ^ (1 / 4 : ℝ)) ^ 4 = ((s ^ (1 / 4 : ℝ)) ^ 2) ^ 2 by ring, hs14_sq,
      Real.sq_sqrt (le_of_lt hs)]
  have hterm3 : u ^ 3 / Real.sqrt s ≤ s ^ (1 / 4 : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    rw [div_le_iff₀ hsqrt_pos]
    calc u ^ 3 ≤ (s ^ (1 / 4 : ℝ)) ^ 3 := by gcongr
      _ = s ^ (1 / 4 : ℝ) * (s ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = s ^ (1 / 4 : ℝ) * Real.sqrt s := by rw [hs14_sq]
  -- Prove the full bound cleanly by case splitting on `b ≤ √s`
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hrewrite : ((s + b * u ^ 2 + u ^ 4) / u) ^ 2 / s =
      (Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s) ^ 2 := by
    have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs)
    have hinner : (s + b * u ^ 2 + u ^ 4) / (u * Real.sqrt s) =
        Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s := by
      field_simp; nlinarith [hsq_s]
    rw [← hinner, div_pow, div_pow, mul_pow, hsq_s, div_div]
  rw [hrewrite]
  by_cases hble : b ≤ Real.sqrt s
  · have hu_eq : u = s ^ (1 / 4 : ℝ) := by
      apply min_eq_left
      rw [← Real.sqrt_sq (le_of_lt hs14_pos), hs14_sq]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hb]
      nlinarith [Real.sq_sqrt (le_of_lt hs)]
    have ht1 : Real.sqrt s / u = s ^ (1 / 4 : ℝ) := by
      rw [hu_eq, ← hs14_sq, pow_two, mul_div_cancel_right₀ _ (ne_of_gt hs14_pos)]
    have ht2 : b * u / Real.sqrt s ≤ s ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ hsqrt_pos, hu_eq]
      nlinarith [hs14_pos]
    have hsum : Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s ≤
        3 * s ^ (1 / 4 : ℝ) := by linarith
    have hpos_sum : 0 ≤ Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s := by
      positivity
    calc (Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s) ^ 2
        ≤ (3 * s ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
      _ = 9 * Real.sqrt s := by rw [mul_pow, hs14_sq]; ring
      _ ≤ 9 * (b + Real.sqrt s) := by linarith
  · push_neg at hble
    have hu_eq : u = Real.sqrt (s / b) := by
      apply min_eq_right
      rw [← Real.sqrt_sq (le_of_lt hs14_pos), hs14_sq]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hb]
      nlinarith [Real.sq_sqrt (le_of_lt hs)]
    have ht1 : Real.sqrt s / u = Real.sqrt b := by
      rw [hu_eq, Real.sqrt_div (le_of_lt hs) b]
      have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
      field_simp
    have ht2 : b * u / Real.sqrt s = Real.sqrt b := by
      rw [hu_eq, Real.sqrt_div (le_of_lt hs) b]
      have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
      have hbbs : b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt (le_of_lt hb)).symm
      calc b * (Real.sqrt s / Real.sqrt b) / Real.sqrt s
          = b / Real.sqrt b := by field_simp; nlinarith [hbbs]
        _ = Real.sqrt b := by
            rw [div_eq_iff (ne_of_gt hsqb)]; exact hbbs
    have hmax_le : Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s ≤
        3 * max (Real.sqrt b) (s ^ (1 / 4 : ℝ)) := by
      have hm1 : Real.sqrt b ≤ max (Real.sqrt b) (s ^ (1 / 4 : ℝ)) := le_max_left _ _
      have hm2 : s ^ (1 / 4 : ℝ) ≤ max (Real.sqrt b) (s ^ (1 / 4 : ℝ)) := le_max_right _ _
      linarith
    have hpos_sum : 0 ≤ Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s := by
      positivity
    calc (Real.sqrt s / u + b * u / Real.sqrt s + u ^ 3 / Real.sqrt s) ^ 2
        ≤ (3 * max (Real.sqrt b) (s ^ (1 / 4 : ℝ))) ^ 2 := by nlinarith
      _ = 9 * max (Real.sqrt b) (s ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ ≤ 9 * (b + Real.sqrt s) := by
          have hm : max (Real.sqrt b) (s ^ (1 / 4 : ℝ)) ^ 2 ≤ b + Real.sqrt s := by
            rcases le_total (Real.sqrt b) (s ^ (1 / 4 : ℝ)) with h | h
            · rw [max_eq_right h, hs14_sq]; exact le_add_of_nonneg_left (le_of_lt hb)
            · rw [max_eq_left h, Real.sq_sqrt (le_of_lt hb)]
              exact le_add_of_nonneg_right (le_of_lt hsqrt_pos)
          exact mul_le_mul_of_nonneg_left hm (by norm_num)

/-- Key layer-sum bound in Section 6:
`∑ k ∈ range K, (k + 5) * (1/2)^k ≤ 12` (exact limit is `12`). -/
lemma sum_layer_arith_geom_le (K : ℕ) :
    ∑ k ∈ range K, ((k : ℝ) + 5) * (1 / 2 : ℝ) ^ k ≤ 12 := by
  have hclosed : ∀ n : ℕ,
      ∑ k ∈ range n, ((k : ℝ) + 5) * (1 / 2 : ℝ) ^ k =
        12 - ((n : ℝ) + 6) * (1 / 2 : ℝ) ^ n * 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hclosed K]
  have hnonneg : 0 ≤ ((K : ℝ) + 6) * (1 / 2 : ℝ) ^ K * 2 := by positivity
  linarith

/-- Key square-root layer-sum bound in Section 6:
`∑ m ∈ range M, (1 / √2)^m < 4`. -/
lemma sum_layer_sqrt_lt_four (M : ℕ) :
    ∑ m ∈ range M, (1 / Real.sqrt 2) ^ m < 4 := by
  set r : ℝ := 1 / Real.sqrt 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_gt : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_pos : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    rw [div_lt_one hsqrt_pos]; linarith
  rw [geom_sum_eq (ne_of_lt hr_lt)]
  have hdenom : 0 < 1 - r := by linarith
  have heq : (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) := by
    rw [div_eq_div_iff (ne_of_lt (sub_neg.mpr hr_lt)) (ne_of_gt hdenom)]; ring
  rw [heq]
  have h1 : (1 - r ^ M) / (1 - r) ≤ 1 / (1 - r) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hdenom)
    linarith [pow_nonneg hr_pos M]
  have h2 : 1 / (1 - r) < 4 := by
    rw [div_lt_iff₀ hdenom]
    have : r < 3 / 4 := by
      rw [div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  exact lt_of_le_of_lt h1 h2

/-- Aggregate numerical constants in the proof of (6.1):
`9 * (12 + 4) = 144`, `2 * 144 + 1 + 2 = 291 < 400 = 20^2`. -/
lemma section6_total_bound :
    (9 : ℝ) * (12 + 4) = 144 ∧ 2 * (144 : ℝ) + 1 + 2 < 400 ∧ Real.sqrt 400 = 20 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Theorem 6.1** (Uniform quadratic factorization bound for radial-norm rows):
Given the Leech factorization gate (Hartz–Wick [3], Theorem 2.2) converting
`M_τ M_τ^* ≤ 400 D_s` into an analytic solution `F G = τ` with `‖G‖_∞ ≤ √400`,
the energy bound `2 * ∑ d(n_m) + 1 + 2 ≤ 400` yields `‖G‖_∞ ≤ 20`. -/
theorem theorem_6_1_bound
    {sum_d normG : ℝ}
    (hsum_d : sum_d ≤ 144)
    (hleech : 2 * sum_d + 1 + 2 ≤ 400 → normG ≤ Real.sqrt 400) :
    normG ≤ 20 := by
  have henergy : 2 * sum_d + 1 + 2 ≤ 400 := by linarith
  have hG := hleech henergy
  have hsqrt : Real.sqrt 400 = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Core inequality for uniform power sharpness in Section 6:
for `t ≥ 0` and `0 ≤ α ≤ q`, `t^α ≤ (1 + t^2)^{q/2}`. -/
lemma rpow_le_one_add_sq_rpow {t α q : ℝ} (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hαq : α ≤ q) :
    t ^ α ≤ (1 + t ^ 2) ^ (q / 2) := by
  have h1 : t ^ 2 ≤ 1 + t ^ 2 := by linarith
  have h2 : 1 ≤ 1 + t ^ 2 := by nlinarith
  by_cases ht1 : t ≤ 1
  · calc t ^ α ≤ 1 := Real.rpow_le_one ht ht1 hα0
      _ ≤ (1 + t ^ 2) ^ (q / 2) := Real.one_le_rpow h2 (by linarith)
  · push_neg at ht1
    have ht_pos : 0 < t := by linarith
    calc t ^ α ≤ t ^ q := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) hαq
      _ = (t ^ 2) ^ (q / 2) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (le_of_lt ht_pos)]
          congr 1; ring
      _ ≤ (1 + t ^ 2) ^ (q / 2) := Real.rpow_le_rpow (sq_nonneg t) h1 (by linarith)

/-- Uniform power sharpness for `0 < q < 2`:
when `q - α - 1 < 0`, the degree `N - 1` coefficient lower bound
`(1 + δ^2)^{(1-q)/2} * δ^{q - α - 1}` is unbounded as `δ ↓ 0`. -/
theorem power_sharpness_unbounded {q α : ℝ} (hq0 : 0 < q) (hq2 : q < 2)
    (hα_gt : q - 1 < α) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      M ≤ (1 + δ ^ 2) ^ ((1 - q) / 2) * δ ^ (q - α - 1) := by
  set exp : ℝ := α + 1 - q
  have hexp_pos : 0 < exp := by unfold exp; linarith
  set C : ℝ := min 1 ((2 : ℝ) ^ ((1 - q) / 2))
  have hC_pos : 0 < C := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  set B : ℝ := max M 1 / C
  have hB_pos : 0 < B := div_pos (lt_of_lt_of_le (by norm_num) (le_max_right M 1)) hC_pos
  set δ : ℝ := min (1 / 2) (B ^ (-(1 / exp)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hB_pos _)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ, hδ_pos, hδ_lt1, ?_⟩
  have hbase_ge : C ≤ (1 + δ ^ 2) ^ ((1 - q) / 2) := by
    by_cases hq1 : q ≤ 1
    · calc C ≤ 1 := min_le_left _ _
        _ ≤ (1 + δ ^ 2) ^ ((1 - q) / 2) :=
            Real.one_le_rpow (by nlinarith) (by linarith)
    · calc C ≤ (2 : ℝ) ^ ((1 - q) / 2) := min_le_right _ _
        _ ≤ (1 + δ ^ 2) ^ ((1 - q) / 2) := by
            apply Real.rpow_le_rpow_of_nonpos (by nlinarith) (by nlinarith) (by linarith)
  have hpow_ge : B ≤ δ ^ (q - α - 1) := by
    have hδ_le : δ ≤ B ^ (-(1 / exp)) := min_le_right _ _
    have hneg : q - α - 1 = -exp := by ring
    rw [hneg]
    calc B = (B ^ (-(1 / exp))) ^ (-exp) := by
          rw [← Real.rpow_mul (le_of_lt hB_pos)]
          have : -(1 / exp) * -exp = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ δ ^ (-exp) :=
          Real.rpow_le_rpow_of_nonpos hδ_pos hδ_le (by linarith)
  calc M ≤ max M 1 := le_max_left M 1
    _ = C * B := by unfold B; field_simp
    _ ≤ (1 + δ ^ 2) ^ ((1 - q) / 2) * δ ^ (q - α - 1) :=
        mul_le_mul hbase_ge hpow_ge (le_of_lt hB_pos) (le_of_lt (Real.rpow_pos_of_pos (by nlinarith) _))

end R427
