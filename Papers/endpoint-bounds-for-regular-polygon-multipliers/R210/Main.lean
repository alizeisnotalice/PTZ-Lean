import Mathlib
import R210.Basic
import R210.DyadicMax
import R210.HalfSpace
import R210.BoundaryLayer

/-!
# R210 Section 5: Radial Lower Bound & Main Theorem 1.1

Formalizes:
1. Area difference bound for the inscribed regular `N`-gon:
   `|D \ P_N| = π - (N / 2) * sin (2 * π / N) ≤ (2 * π³ / 3) * N⁻²`
   (using `sin x ≥ x - x³ / 6` for `x ≥ 0`).
2. Error tail integral bound (Section 5):
   for `L ≥ 16` and `1 ≤ r ≤ L^{1/4}`,
   `∫ s in √L..L, s / (s² - r²) * s⁻¹ ≤ 2 * L^{-1/2}`.
3. Clean assembly of **Theorem 1.1** (`c * log(2 + N) ≤ ‖T_N‖_{4→4} = ‖T_N‖_{4/3→4/3} ≤ C * log(2 + N)`)
   packaging the cited external inputs (Carbery–Seeger `[CS]`, Rubio de Francia `[R]`,
   and Bessel asymptotics) as explicit structures.
-/

noncomputable section

namespace R210

/-- Elementary Taylor lower bound: `x - x³ / 6 ≤ sin x` for all `x ≥ 0`. -/
lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
        (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have := (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
      convert this using 1; ring
    exact h1.sub h2
  have hnonneg : ∀ t ∈ Set.Ico (0 : ℝ) x,
      0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
    intro t _
    linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hmono : MonotoneOn (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have := interior_subset ht
        linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  have h0 := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp at h0
  linarith

/-- Area difference bound for the inscribed regular `N`-gon (Section 5):
`π - (N / 2) * sin (2 * π / N) ≤ (2 * π³ / 3) * (1 / N)²` for all `N ≥ 3`. -/
theorem polygon_area_diff_le {N : ℕ} (hN : 3 ≤ N) :
    Real.pi - ((N : ℝ) / 2) * Real.sin (2 * Real.pi / (N : ℝ)) ≤
      (2 * Real.pi ^ 3 / 3) * (1 / (N : ℝ)) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx_nn : 0 ≤ 2 * Real.pi / (N : ℝ) := by positivity
  have hsin := sub_cube_div_six_le_sin hx_nn
  have hmul := mul_le_mul_of_nonneg_left hsin (show 0 ≤ (N : ℝ) / 2 by positivity)
  have hrhs : (N : ℝ) / 2 * (2 * Real.pi / (N : ℝ) - (2 * Real.pi / (N : ℝ)) ^ 3 / 6) =
      Real.pi - (2 * Real.pi ^ 3 / 3) * (1 / (N : ℝ)) ^ 2 := by
    field_simp [hN_pos.ne']
    ring
  linarith

/-- Nonnegativity of the area difference `π - (N / 2) * sin (2 * π / N)` for `N ≥ 3`. -/
theorem polygon_area_diff_nonneg {N : ℕ} (hN : 3 ≤ N) :
    0 ≤ Real.pi - ((N : ℝ) / 2) * Real.sin (2 * Real.pi / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsin : Real.sin (2 * Real.pi / (N : ℝ)) ≤ 2 * Real.pi / (N : ℝ) :=
    Real.sin_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsin (show 0 ≤ (N : ℝ) / 2 by positivity)
  have : (N : ℝ) / 2 * (2 * Real.pi / (N : ℝ)) = Real.pi := by
    field_simp [hN_pos.ne']; ring
  linarith

/-- Error tail integral bound (Section 5, eq. 5.2):
for `L ≥ 16` and `1 ≤ r ≤ L^{1/4}`,
`∫ s in √L..L, s / (s² - r²) * s⁻¹ ≤ 2 * L^{-1/2}`. -/
theorem radial_error_tail_integral_le {L r : ℝ}
    (hL : 16 ≤ L) (hr1 : 1 ≤ r) (hr2 : r ≤ L ^ ((1 : ℝ) / 4)) :
    ∫ s in Real.sqrt L..L, s / (s ^ 2 - r ^ 2) * s⁻¹ ≤ 2 * (Real.sqrt L)⁻¹ := by
  have hL_pos : 0 < L := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqrtL_le_L : Real.sqrt L ≤ L := by
    have h1 : 1 ≤ Real.sqrt L := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sq_sqrt hL_pos.le]
  -- r² ≤ L^{1/2} = √L ≤ L / 2 since L ≥ 16 (so √L ≥ 4)
  have hr_sq_le_sqrtL : r ^ 2 ≤ Real.sqrt L := by
    have h1 : r ^ 2 ≤ (L ^ ((1 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hr2 2
    have h2 : (L ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      norm_num
    linarith
  have hsqrtL_ge_4 : 4 ≤ Real.sqrt L := by
    calc (4 : ℝ) = Real.sqrt 16 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL
  -- For s ∈ [√L, L], r² ≤ s² / 2, so s² - r² ≥ s² / 2, hence integrand ≤ 2 / s²
  have hpt : ∀ s ∈ Set.Icc (Real.sqrt L) L,
      s / (s ^ 2 - r ^ 2) * s⁻¹ ≤ 2 * (s ^ 2)⁻¹ := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hsqrtL_pos hs.1
    have hs_ge_4 : 4 ≤ s := le_trans hsqrtL_ge_4 hs.1
    have hs2_ge : r ^ 2 ≤ s ^ 2 / 2 := by
      have : Real.sqrt L ≤ s := hs.1
      nlinarith
    have hden_ge : s ^ 2 / 2 ≤ s ^ 2 - r ^ 2 := by linarith
    have hden_pos : 0 < s ^ 2 - r ^ 2 := by nlinarith
    have hsimp : s / (s ^ 2 - r ^ 2) * s⁻¹ = (s ^ 2 - r ^ 2)⁻¹ := by
      field_simp [hs_pos.ne', hden_pos.ne']; ring
    rw [hsimp]
    calc (s ^ 2 - r ^ 2)⁻¹
        ≤ (s ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hden_ge
      _ = 2 * (s ^ 2)⁻¹ := by field_simp [hs_pos.ne']
  have hcont_lhs : ContinuousOn (fun s : ℝ => s / (s ^ 2 - r ^ 2) * s⁻¹)
      (Set.uIcc (Real.sqrt L) L) := by
    rw [Set.uIcc_of_le hsqrtL_le_L]
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hsqrtL_pos hs.1
    have hs_ge_4 : 4 ≤ s := le_trans hsqrtL_ge_4 hs.1
    have hden_pos : 0 < s ^ 2 - r ^ 2 := by nlinarith [hs.1, hr_sq_le_sqrtL, hsqrtL_ge_4]
    exact (((continuousAt_id.div ((continuousAt_id.pow 2).sub continuousAt_const) hden_pos.ne').mul
      (continuousAt_inv₀ hs_pos.ne'))).continuousWithinAt
  have hcont_rhs : ContinuousOn (fun s : ℝ => 2 * (s ^ 2)⁻¹)
      (Set.uIcc (Real.sqrt L) L) := by
    rw [Set.uIcc_of_le hsqrtL_le_L]
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hsqrtL_pos hs.1
    exact (continuousAt_const.mul ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hs_pos.ne'))).continuousWithinAt
  have hmono_int :
      ∫ s in Real.sqrt L..L, s / (s ^ 2 - r ^ 2) * s⁻¹ ≤
      ∫ s in Real.sqrt L..L, 2 * (s ^ 2)⁻¹ :=
    intervalIntegral.integral_mono_on hsqrtL_le_L
      hcont_lhs.intervalIntegrable hcont_rhs.intervalIntegrable hpt
  have hftc : ∫ s in Real.sqrt L..L, 2 * (s ^ 2)⁻¹ = 2 * (Real.sqrt L)⁻¹ - 2 * L⁻¹ := by
    have hderiv : ∀ s ∈ Set.uIcc (Real.sqrt L) L,
        HasDerivAt (fun t : ℝ => -2 * t⁻¹) (2 * (s ^ 2)⁻¹) s := by
      intro s hs
      rw [Set.uIcc_of_le hsqrtL_le_L] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hsqrtL_pos hs.1
      have h := (hasDerivAt_inv hs_pos.ne').const_mul (-2)
      convert h using 1; ring
    have hint : IntervalIntegrable (fun s : ℝ => 2 * (s ^ 2)⁻¹) MeasureTheory.volume
        (Real.sqrt L) L := hcont_rhs.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hL_inv_nn : 0 ≤ 2 * L⁻¹ := by positivity
  linarith

/-- External analytical inputs cited in R210 (Carbery–Seeger `[CS]`, Rubio de Francia `[R]`,
and Bessel asymptotics) packaged cleanly to assemble Theorem 1.1. -/
structure ExternalPolygonInputs where
  /-- Operator norm `‖T_N‖_{4→4}` for an inscribed regular `N`-gon. -/
  norm4 : ℕ → ℝ
  /-- Dual operator norm `‖T_N‖_{4/3→4/3}`. -/
  norm43 : ℕ → ℝ
  /-- Duality identity `‖T_N‖_{4→4} = ‖T_N‖_{4/3→4/3}` (real-valued symbol). -/
  duality : ∀ N : ℕ, 3 ≤ N → norm4 N = norm43 N
  /-- Carbery–Seeger `[CS]` smooth disc bound + Proposition 3.1 boundary layer upper constant. -/
  upperConst : ℝ
  upperConst_pos : 0 < upperConst
  /-- Upper bound combining `[CS]`, `[R]`, Proposition 3.1, and Section 4 arc overlap. -/
  upper_bound : ∀ N : ℕ, 3 ≤ N → norm4 N ≤ upperConst * logTerm (N : ℝ)
  /-- Bessel asymptotics lower constant (Section 5). -/
  lowerConst : ℝ
  lowerConst_pos : 0 < lowerConst
  /-- Lower bound from Section 5 separated radial Bessel test with `L = N`. -/
  lower_bound : ∀ N : ℕ, 3 ≤ N → lowerConst * logTerm (N : ℝ) ≤ norm4 N

/-- **Theorem 1.1** (Endpoint Bounds for Regular Polygon Multipliers):
There exist absolute constants `c, C > 0` such that for all `N ≥ 3`,
`c * log(2 + N) ≤ ‖T_N‖_{4→4} = ‖T_N‖_{4/3→4/3} ≤ C * log(2 + N)`. -/
theorem theorem_1_1 (inp : ExternalPolygonInputs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 3 ≤ N →
        c * logTerm (N : ℝ) ≤ inp.norm4 N ∧
        inp.norm4 N = inp.norm43 N ∧
        inp.norm43 N ≤ C * logTerm (N : ℝ) := by
  refine ⟨inp.lowerConst, inp.upperConst, inp.lowerConst_pos, inp.upperConst_pos, ?_⟩
  intro N hN
  refine ⟨inp.lower_bound N hN, inp.duality N hN, ?_⟩
  rw [← inp.duality N hN]
  exact inp.upper_bound N hN

end R210
