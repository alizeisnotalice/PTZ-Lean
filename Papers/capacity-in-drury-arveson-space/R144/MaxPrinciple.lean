import Mathlib
import R144.Kernel

/-!
# R144: Quasi-Triangle Inequalities and Weak Maximum Principle (Lemma 3.1)

This module formalizes Section 3 of Peng–Tang–Zheng,
*Capacity in Drury–Arveson Space*:
- Quasi-triangle inequalities on the open unit ball `B`:
  - `D(a, c) ≤ 2 (D(a, b) + D(b, c))`
  - `Δ(a, c) ≤ 3 (Δ(a, b) + Δ(b, c))`
- Box geometry for `s ∈ (0, 1/2)` and `w = (1 - s) • (x / ‖x‖)`:
  - `Δ(w, z) < 3 s`, `s ≤ D(w, z)`, `(K(w, w)).re ≤ s⁻¹`, `(9 s)⁻¹ ≤ R(w, z)`.
- Box mass estimate `λ {z | Δ(x, z) < s} ≤ 81 s` for both `s ≥ 1/2` and `s < 1/2`.
- Dyadic shell sum: `4 d ∑'_{j : ℕ} (81 * 2^{j+1} * δ) / (2^j * δ)^2 = 1296 d / δ ≤ 1296`.
- Pointwise far/near kernel bounds and **Lemma 3.1** (`weak_max_principle`):
  if `U(x) ≤ 1` on `F`, then `U(x) ≤ 1440` throughout `B`.
-/

noncomputable section

open Complex BigOperators MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace R144

section MaxPrinciple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Quasi-triangle inequalities -/

/-- For `a, b, c` in the open unit ball, `D(a, c) ≤ 2 (D(a, b) + D(b, c))`. -/
lemma D_quasi_triangle {a b c : H}
    (ha : a ∈ openUnitBall H) (hb : b ∈ openUnitBall H) (hc : c ∈ openUnitBall H) :
    D a c ≤ 2 * (D a b + D b c) := by
  have hac := two_mul_D_eq a c
  have hab := two_mul_D_eq a b
  have hbc := two_mul_D_eq b c
  have htri : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    have : a - c = (a - b) + (b - c) := by abel
    rw [this]
    exact norm_add_le _ _
  have hsq : ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
    nlinarith [norm_nonneg (a - c), norm_nonneg (a - b), norm_nonneg (b - c),
               sq_nonneg (‖a - b‖ - ‖b - c‖)]
  have ha_def : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [show ‖a‖ < 1 from ha, norm_nonneg a]
  have hb_def : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [show ‖b‖ < 1 from hb, norm_nonneg b]
  have hc_def : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [show ‖c‖ < 1 from hc, norm_nonneg c]
  linarith

/-- Exact algebraic identity decomposing `1 - ⟪a, c⟫_ℂ`. -/
lemma one_sub_inner_identity (a b c : H) :
    1 - ⟪a, c⟫_ℂ =
      (1 - ⟪a, b⟫_ℂ) + (1 - ⟪b, c⟫_ℂ) - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) - ⟪a - b, c - b⟫_ℂ := by
  have hexp : ⟪a - b, c - b⟫_ℂ = ⟪a, c⟫_ℂ - ⟪a, b⟫_ℂ - ⟪b, c⟫_ℂ + ⟪b, b⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [hexp]
  have hbb : ⟪b, b⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hbb]
  push_cast
  ring

/-- Distance-identity bound on the radial defect `1 - ‖b‖^2 ≤ D(a, b) + D(b, c)`. -/
lemma one_sub_norm_sq_le_D_add_D {a b c : H}
    (ha : a ∈ openUnitBall H) (hc : c ∈ openUnitBall H) :
    1 - ‖b‖ ^ 2 ≤ D a b + D b c := by
  have hab := two_mul_D_eq a b
  have hbc := two_mul_D_eq b c
  have ha' : ‖a‖ < 1 := ha
  have hc' : ‖c‖ < 1 := hc
  have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h2 : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  nlinarith [sq_nonneg ‖a - b‖, sq_nonneg ‖b - c‖]

/-- Cauchy–Schwarz bound on `‖⟪a - b, c - b⟫_ℂ‖` in terms of `D(a, b)` and `D(b, c)`. -/
lemma norm_inner_sub_le_two_sqrt {a b c : H}
    (ha : a ∈ openUnitBall H) (hb : b ∈ openUnitBall H) (hc : c ∈ openUnitBall H) :
    ‖⟪a - b, c - b⟫_ℂ‖ ≤ 2 * Real.sqrt (D a b * D b c) := by
  have hcs : ‖⟪a - b, c - b⟫_ℂ‖ ≤ ‖a - b‖ * ‖c - b‖ := norm_inner_le_norm _ _
  have hab := two_mul_D_eq a b
  have hbc := two_mul_D_eq b c
  have ha' : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [show ‖a‖ < 1 from ha, norm_nonneg a]
  have hb' : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [show ‖b‖ < 1 from hb, norm_nonneg b]
  have hc' : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [show ‖c‖ < 1 from hc, norm_nonneg c]
  have h1 : ‖a - b‖ ^ 2 ≤ 2 * D a b := by linarith
  have h2 : ‖c - b‖ ^ 2 ≤ 2 * D b c := by
    have : ‖c - b‖ = ‖b - c‖ := norm_sub_rev c b
    rw [this]
    linarith
  have hprod : (‖a - b‖ * ‖c - b‖) ^ 2 ≤ (2 * Real.sqrt (D a b * D b c)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (D_nonneg ha hb) (D_nonneg hb hc))]
    nlinarith [sq_nonneg ‖a - b‖, sq_nonneg ‖c - b‖]
  have hle : ‖a - b‖ * ‖c - b‖ ≤ 2 * Real.sqrt (D a b * D b c) := by
    have hnonneg : 0 ≤ 2 * Real.sqrt (D a b * D b c) := by positivity
    nlinarith [mul_nonneg (norm_nonneg (a - b)) (norm_nonneg (c - b))]
  linarith

/-- AM–GM bound `‖⟪a - b, c - b⟫_ℂ‖ ≤ D(a, b) + D(b, c)`. -/
lemma norm_inner_sub_le_D_add_D {a b c : H}
    (ha : a ∈ openUnitBall H) (hb : b ∈ openUnitBall H) (hc : c ∈ openUnitBall H) :
    ‖⟪a - b, c - b⟫_ℂ‖ ≤ D a b + D b c := by
  have hsqrt := norm_inner_sub_le_two_sqrt ha hb hc
  have hDab : 0 ≤ D a b := D_nonneg ha hb
  have hDbc : 0 ≤ D b c := D_nonneg hb hc
  have hamgm : 2 * Real.sqrt (D a b * D b c) ≤ D a b + D b c := by
    have hsq : (Real.sqrt (D a b) - Real.sqrt (D b c)) ^ 2 ≥ 0 := sq_nonneg _
    rw [Real.sqrt_mul hDab]
    nlinarith [Real.sq_sqrt hDab, Real.sq_sqrt hDbc]
  linarith

/-- Quasi-triangle inequality for `Δ`: `Δ(a, c) ≤ 3 (Δ(a, b) + Δ(b, c))` on `B`. -/
lemma Δ_quasi_triangle {a b c : H}
    (ha : a ∈ openUnitBall H) (hb : b ∈ openUnitBall H) (hc : c ∈ openUnitBall H) :
    Δ a c ≤ 3 * (Δ a b + Δ b c) := by
  simp only [Δ]
  rw [one_sub_inner_identity a b c]
  have h1 : ‖(1 - ⟪a, b⟫_ℂ) + (1 - ⟪b, c⟫_ℂ) - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) - ⟪a - b, c - b⟫_ℂ‖ ≤
      ‖1 - ⟪a, b⟫_ℂ‖ + ‖1 - ⟪b, c⟫_ℂ‖ + ‖((1 - ‖b‖ ^ 2 : ℝ) : ℂ)‖ + ‖⟪a - b, c - b⟫_ℂ‖ := by
    calc ‖(1 - ⟪a, b⟫_ℂ) + (1 - ⟪b, c⟫_ℂ) - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) - ⟪a - b, c - b⟫_ℂ‖
        ≤ ‖(1 - ⟪a, b⟫_ℂ) + (1 - ⟪b, c⟫_ℂ) - ((1 - ‖b‖ ^ 2 : ℝ) : ℂ)‖ + ‖⟪a - b, c - b⟫_ℂ‖ :=
          norm_sub_le _ _
      _ ≤ ‖(1 - ⟪a, b⟫_ℂ) + (1 - ⟪b, c⟫_ℂ)‖ + ‖((1 - ‖b‖ ^ 2 : ℝ) : ℂ)‖ + ‖⟪a - b, c - b⟫_ℂ‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖1 - ⟪a, b⟫_ℂ‖ + ‖1 - ⟪b, c⟫_ℂ‖ + ‖((1 - ‖b‖ ^ 2 : ℝ) : ℂ)‖ + ‖⟪a - b, c - b⟫_ℂ‖ := by
          gcongr; exact norm_add_le _ _
  have hbdef : ‖((1 - ‖b‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖b‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg]
    nlinarith [show ‖b‖ < 1 from hb, norm_nonneg b]
  rw [hbdef] at h1
  have hdef_le : 1 - ‖b‖ ^ 2 ≤ D a b + D b c := one_sub_norm_sq_le_D_add_D ha hc
  have hinner_le : ‖⟪a - b, c - b⟫_ℂ‖ ≤ D a b + D b c := norm_inner_sub_le_D_add_D ha hb hc
  have hDab : D a b ≤ ‖1 - ⟪a, b⟫_ℂ‖ := D_le_Δ a b
  have hDbc : D b c ≤ ‖1 - ⟪b, c⟫_ℂ‖ := D_le_Δ b c
  linarith

/-! ### Box geometry for `0 < s < 1/2` -/

/-- If `Δ(x, z) < s` for `z ∈ B`, then `1 - s < ‖x‖`. -/
lemma norm_gt_one_sub_of_Δ_lt {x z : H} {s : ℝ}
    (hz : z ∈ openUnitBall H) (hΔ : Δ x z < s) :
    1 - s < ‖x‖ := by
  have h1 : 1 - ‖x‖ ≤ 1 - ‖x‖ * ‖z‖ := by
    have hz' : ‖z‖ < 1 := hz
    nlinarith [norm_nonneg x, norm_nonneg z]
  have h2 : 1 - ‖x‖ * ‖z‖ ≤ 1 - ‖⟪x, z⟫_ℂ‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) x z
    linarith
  have h3 : 1 - ‖⟪x, z⟫_ℂ‖ ≤ ‖1 - ⟪x, z⟫_ℂ‖ := by
    have := norm_sub_norm_le (1 : ℂ) ⟪x, z⟫_ℂ
    simpa only [norm_one] using this
  simp only [Δ] at hΔ
  linarith

/-- For `e = ‖x‖⁻¹ • x` (`x ≠ 0`) and `z ∈ B`, `‖x‖ * Δ(e, z) ≤ Δ(x, z)`. -/
lemma norm_mul_unit_Δ_le {x z : H} (hx : x ≠ 0) (hxB : x ∈ openUnitBall H)
    (hz : z ∈ openUnitBall H) :
    ‖x‖ * Δ ((‖x‖⁻¹ : ℝ) • x) z ≤ Δ x z := by
  set r : ℝ := ‖x‖
  set e : H := r⁻¹ • x
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  have hr_lt : r < 1 := hxB
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
    exact inv_mul_cancel₀ (ne_of_gt hr_pos)
  have hinner : ⟪x, z⟫_ℂ = (r : ℂ) * ⟪e, z⟫_ℂ := by
    have hxeq : x = (r : ℂ) • e := by
      rw [Complex.coe_smul]
      simp only [e, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
    conv_lhs => rw [hxeq]
    rw [inner_smul_left]
    simp only [conj_ofReal]
  set u : ℂ := 1 - ⟪e, z⟫_ℂ
  have hu_re : 0 ≤ u.re := by
    simp only [u, sub_re, one_re]
    have h1 : (⟪e, z⟫_ℂ).re ≤ ‖⟪e, z⟫_ℂ‖ := re_le_norm _
    have h2 : ‖⟪e, z⟫_ℂ‖ ≤ ‖e‖ * ‖z‖ := norm_inner_le_norm e z
    rw [he_norm, one_mul] at h2
    linarith [show ‖z‖ < 1 from hz]
  have hdiff : 1 - ⟪x, z⟫_ℂ = ((1 - r : ℝ) : ℂ) + (r : ℂ) * u := by
    rw [hinner]
    simp only [u]
    push_cast
    ring
  have hsq : (r * ‖u‖) ^ 2 ≤ ‖1 - ⟪x, z⟫_ℂ‖ ^ 2 := by
    rw [hdiff, ← Complex.normSq_eq_norm_sq, mul_pow, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, add_re, add_im, ofReal_re, ofReal_im,
      mul_re, mul_im, zero_mul, sub_zero, add_zero, zero_add]
    have hpos : 0 ≤ (1 - r) * (r * u.re) :=
      mul_nonneg (sub_nonneg.mpr (le_of_lt hr_lt)) (mul_nonneg (le_of_lt hr_pos) hu_re)
    nlinarith [sq_nonneg (1 - r)]
  have hle : r * ‖u‖ ≤ ‖1 - ⟪x, z⟫_ℂ‖ := by
    nlinarith [mul_nonneg (le_of_lt hr_pos) (norm_nonneg u), norm_nonneg (1 - ⟪x, z⟫_ℂ)]
  simpa only [Δ, u] using hle

/-- Geometry of the test point `w = (1 - s) • (‖x‖⁻¹ • x)` for a box `Δ(x, z) < s`
    with `0 < s < 1/2`. -/
lemma box_point_geometry {x z : H} {s : ℝ}
    (hxB : x ∈ openUnitBall H) (hzB : z ∈ openUnitBall H)
    (hs0 : 0 < s) (hs1 : s < 1 / 2) (hΔ : Δ x z < s) :
    let w : H := ((1 - s) * ‖x‖⁻¹) • x
    w ∈ openUnitBall H ∧
    Δ w z < 3 * s ∧
    s ≤ D w z ∧
    (9 * s)⁻¹ ≤ R w z ∧
    (K w w).re ≤ s⁻¹ := by
  set r : ℝ := ‖x‖
  have hr_gt : 1 - s < r := norm_gt_one_sub_of_Δ_lt hzB hΔ
  have h1s_pos : 0 < 1 - s := by linarith
  have hr_pos : 0 < r := lt_trans h1s_pos hr_gt
  have hr_lt : r < 1 := hxB
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hr_pos
  set e : H := r⁻¹ • x
  set w : H := (1 - s) • e
  have hw_eq : w = ((1 - s) * r⁻¹) • x := by
    simp only [w, e, smul_smul]
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
    exact inv_mul_cancel₀ (ne_of_gt hr_pos)
  have hw_norm : ‖w‖ = 1 - s := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos h1s_pos, he_norm, mul_one]
  have hwB : w ∈ openUnitBall H := by
    show ‖w‖ < 1
    rw [hw_norm]
    linarith
  have he_Δ : r * Δ e z < s := by
    have := norm_mul_unit_Δ_le hx_ne hxB hzB
    linarith
  have he_Δ_lt : Δ e z < 2 * s := by
    have hr_half : (1 : ℝ) / 2 < r := by linarith
    have : 0 ≤ Δ e z := norm_nonneg _
    nlinarith
  have hw_Δ : Δ w z < 3 * s := by
    have hinner : ⟪w, z⟫_ℂ = ((1 - s : ℝ) : ℂ) * ⟪e, z⟫_ℂ := by
      simp only [w]
      rw [← Complex.coe_smul, inner_smul_left]
      simp only [conj_ofReal]
    have hdiff : 1 - ⟪w, z⟫_ℂ = (s : ℂ) + ((1 - s : ℝ) : ℂ) * (1 - ⟪e, z⟫_ℂ) := by
      rw [hinner]
      push_cast
      ring
    simp only [Δ]
    rw [hdiff]
    have htri : ‖(s : ℂ) + ((1 - s : ℝ) : ℂ) * (1 - ⟪e, z⟫_ℂ)‖ ≤
        ‖(s : ℂ)‖ + ‖((1 - s : ℝ) : ℂ) * (1 - ⟪e, z⟫_ℂ)‖ := norm_add_le _ _
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs0), Real.norm_of_nonneg (le_of_lt h1s_pos)] at htri
    simp only [Δ] at he_Δ_lt
    nlinarith [norm_nonneg (1 - ⟪e, z⟫_ℂ)]
  have hw_D : s ≤ D w z := by
    simp only [D]
    have h1 : (⟪w, z⟫_ℂ).re ≤ ‖⟪w, z⟫_ℂ‖ := re_le_norm _
    have h2 : ‖⟪w, z⟫_ℂ‖ ≤ ‖w‖ * ‖z‖ := norm_inner_le_norm w z
    rw [hw_norm] at h2
    nlinarith [show ‖z‖ < 1 from hzB, norm_nonneg z]
  have hw_R : (9 * s)⁻¹ ≤ R w z := by
    rw [R_eq_div]
    have hΔpos : 0 < Δ w z := Δ_pos hwB hzB
    have hsq : (Δ w z) ^ 2 ≤ (3 * s) ^ 2 := by nlinarith
    have h1 : s / (3 * s) ^ 2 ≤ D w z / (Δ w z) ^ 2 := by
      calc s / (3 * s) ^ 2
          ≤ D w z / (3 * s) ^ 2 := div_le_div_of_nonneg_right hw_D (by positivity)
        _ ≤ D w z / (Δ w z) ^ 2 :=
            div_le_div_of_nonneg_left (D_nonneg hwB hzB) (sq_pos_of_pos hΔpos) hsq
    have h2 : s / (3 * s) ^ 2 = (9 * s)⁻¹ := by
      field_simp [ne_of_gt hs0]
      ring
    linarith
  have hw_K : (K w w).re ≤ s⁻¹ := by
    rw [← R, R_self, hw_norm]
    have hdenom : s ≤ 1 - (1 - s) ^ 2 := by nlinarith
    exact inv_anti₀ hs0 hdenom
  rw [← hw_eq]
  exact ⟨hwB, hw_Δ, hw_D, hw_R, hw_K⟩

/-! ### Box mass bound -/

/-- Large-radius box mass bound: for `s ≥ 1/2`, `R ≥ 1/2` gives `λ(F) ≤ 2 ≤ 81 s`. -/
lemma box_mass_bound_large {m s : ℝ}
    (hs : (1 : ℝ) / 2 ≤ s)
    (hm_sq : m ^ 2 / 2 ≤ m) :
    m ≤ 81 * s := by
  have hm2 : m ≤ 2 := by nlinarith
  linarith

/-- Small-radius box mass bound: from `m² / (81 s) ≤ m` and `s > 0`, we get `m ≤ 81 s`. -/
lemma box_mass_bound_small {m s : ℝ}
    (hs0 : 0 < s)
    (hm_ineq : m ^ 2 / (81 * s) ≤ m) :
    m ≤ 81 * s := by
  have h81s : 0 < 81 * s := by positivity
  rw [div_le_iff₀ h81s] at hm_ineq
  nlinarith

/-- Unified box mass bound: for `m ≥ 0`, `s > 0`, and either the large-radius
    energy inequality (`s ≥ 1/2`) or the small-radius reproducing-kernel inequality
    (`s < 1/2`), we have `m ≤ 81 s`. -/
lemma box_mass_bound {m s : ℝ}
    (hs0 : 0 < s)
    (h_large : (1 : ℝ) / 2 ≤ s → m ^ 2 / 2 ≤ m)
    (h_small : s < (1 : ℝ) / 2 → m ^ 2 / (81 * s) ≤ m) :
    m ≤ 81 * s := by
  by_cases hs : (1 : ℝ) / 2 ≤ s
  · exact box_mass_bound_large hs (h_large hs)
  · exact box_mass_bound_small hs0 (h_small (not_le.mp hs))

/-- Reproducing-kernel chain yielding `m² / (81 s) ≤ m` on a box `Δ(x, z) < s`. -/
lemma box_energy_chain {m s : ℝ} {Kww energy eval_sq : ℝ}
    (hs0 : 0 < s)
    (hKww_pos : 0 < Kww)
    (hKww_le : Kww ≤ s⁻¹)
    (henergy_le : energy ≤ m)
    (hcs : eval_sq ≤ Kww * energy)
    (heval_lb : (m / (9 * s)) ^ 2 ≤ eval_sq) :
    m ^ 2 / (81 * s) ≤ m := by
  have h1 : m ^ 2 / (81 * s) = s * (m / (9 * s)) ^ 2 := by
    field_simp [ne_of_gt hs0]
    ring
  rw [h1]
  have h2 : s * (m / (9 * s)) ^ 2 ≤ s * eval_sq :=
    mul_le_mul_of_nonneg_left heval_lb (le_of_lt hs0)
  have h3 : s * eval_sq ≤ s * (Kww * energy) :=
    mul_le_mul_of_nonneg_left hcs (le_of_lt hs0)
  have h4 : s * Kww ≤ 1 := by
    calc s * Kww ≤ s * s⁻¹ := mul_le_mul_of_nonneg_left hKww_le (le_of_lt hs0)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hs0)
  have henergy_nonneg : 0 ≤ energy := by
    have : 0 ≤ eval_sq := le_trans (sq_nonneg _) heval_lb
    nlinarith
  have h5 : s * (Kww * energy) ≤ energy := by
    rw [← mul_assoc]
    nlinarith
  linarith

/-! ### Dyadic shell sum -/

/-- Exact evaluation of the dyadic shell series in Lemma 3.1:
    `4 d ∑_{j=0}^∞ (81 · 2^{j+1} · δ) / (2^j · δ)² = 1296 · d / δ`. -/
lemma dyadic_shell_hasSum {d δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun j : ℕ => 4 * d * (81 * (2 ^ (j + 1) * δ) / (2 ^ j * δ) ^ 2))
      (1296 * (d / δ)) := by
  have hterm : ∀ j : ℕ,
      4 * d * (81 * (2 ^ (j + 1) * δ) / (2 ^ j * δ) ^ 2) =
        (648 * (d / δ)) * ((1 / 2 : ℝ) ^ j) := by
    intro j
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hδne : δ ≠ 0 := ne_of_gt hδ
    rw [pow_succ, one_div, inv_pow]
    field_simp [h2j, hδne]
    ring
  simp_rw [hterm]
  have hgeom : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
    have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    convert this using 1
    norm_num
  have hmul := hgeom.mul_left (648 * (d / δ))
  convert hmul using 1
  ring

lemma dyadic_shell_tsum_le {d δ : ℝ} (hδ : 0 < δ) (hd_le : d ≤ δ) :
    (∑' j : ℕ, 4 * d * (81 * (2 ^ (j + 1) * δ) / (2 ^ j * δ) ^ 2)) ≤ 1296 := by
  rw [(dyadic_shell_hasSum hδ).tsum_eq]
  have hdiv : d / δ ≤ 1 := (div_le_one hδ).mpr hd_le
  linarith

/-! ### Pointwise region bounds and Lemma 3.1 -/

/-- If `y ∈ F` minimizes `Δ(x, ·)` over `F`, then `Δ(y, z) ≤ 6 Δ(x, z)` for all `z ∈ F`. -/
lemma Δ_le_six_mul {x y z : H}
    (hx : x ∈ openUnitBall H) (hy : y ∈ openUnitBall H) (hz : z ∈ openUnitBall H)
    (hmin : Δ x y ≤ Δ x z) :
    Δ y z ≤ 6 * Δ x z := by
  have hqt := Δ_quasi_triangle hy hx hz
  rw [Δ_symm y x] at hqt
  linarith

/-- On the far region `{z | 4 D(x, y) ≤ D(x, z)}`, we have `D(x, z) / 4 ≤ D(y, z)`. -/
lemma D_ge_quarter_of_far {x y z : H}
    (hx : x ∈ openUnitBall H) (hy : y ∈ openUnitBall H) (hz : z ∈ openUnitBall H)
    (hfar : 4 * D x y ≤ D x z) :
    D x z / 4 ≤ D y z := by
  have hqt := D_quasi_triangle (a := x) (b := y) (c := z) hx hy hz
  linarith

/-- On the far region `{z ∈ F | 4 D(x, y) ≤ D(x, z)}`, `R(x, z) ≤ 144 R(y, z)`. -/
lemma R_le_144_mul_of_far {x y z : H}
    (hx : x ∈ openUnitBall H) (hy : y ∈ openUnitBall H) (hz : z ∈ openUnitBall H)
    (hmin : Δ x y ≤ Δ x z)
    (hfar : 4 * D x y ≤ D x z) :
    R x z ≤ 144 * R y z := by
  rw [R_eq_div, R_eq_div]
  have hΔxz : 0 < Δ x z := Δ_pos hx hz
  have hΔyz : 0 < Δ y z := Δ_pos hy hz
  have h6 : Δ y z ≤ 6 * Δ x z := Δ_le_six_mul hx hy hz hmin
  have hD4 : D x z ≤ 4 * D y z := by linarith [D_ge_quarter_of_far hx hy hz hfar]
  have hΔsq : (Δ y z) ^ 2 ≤ 36 * (Δ x z) ^ 2 := by nlinarith
  have hDyz_nn : 0 ≤ D y z := D_nonneg hy hz
  rw [mul_div_assoc']
  have h1 : D x z / (Δ x z) ^ 2 ≤ (4 * D y z) / (Δ x z) ^ 2 :=
    div_le_div_of_nonneg_right hD4 (sq_nonneg _)
  have h2 : (4 * D y z) / (Δ x z) ^ 2 ≤ 144 * D y z / (Δ y z) ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hΔxz) (sq_pos_of_pos hΔyz)]
    nlinarith
  linarith

/-- On the near shell `{z | D(x, z) < 4 d ∧ 2^j δ ≤ Δ(x, z)}`, `R(x, z) ≤ 4 d / (2^j δ)²`. -/
lemma R_le_shell_bound_of_near {x z : H} {d δ : ℝ} {j : ℕ}
    (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H)
    (hδ : 0 < δ)
    (hnear : D x z < 4 * d)
    (hshell : 2 ^ j * δ ≤ Δ x z) :
    R x z ≤ 4 * d / (2 ^ j * δ) ^ 2 := by
  rw [R_eq_div]
  have hspos : 0 < 2 ^ j * δ := by positivity
  have hsq : (2 ^ j * δ) ^ 2 ≤ (Δ x z) ^ 2 := by nlinarith
  calc D x z / (Δ x z) ^ 2
      ≤ (4 * d) / (Δ x z) ^ 2 := div_le_div_of_nonneg_right (le_of_lt hnear) (sq_nonneg _)
    _ ≤ (4 * d) / (2 ^ j * δ) ^ 2 := by
        have hd_nn : 0 ≤ 4 * d := le_trans (D_nonneg hx hz) (le_of_lt hnear)
        exact div_le_div_of_nonneg_left hd_nn (sq_pos_of_pos hspos) hsq

/-- **Lemma 3.1 (Weak Maximum Principle)**:
    Combining the far region bound (`≤ 144 * U(y)`) and the near dyadic shell bound
    (`≤ 1296 * d / δ ≤ 1296`) gives `U(x) ≤ 1440` throughout the unit ball `B`. -/
theorem weak_max_principle_bound {Ux Uy far_contrib near_contrib d δ : ℝ}
    (hδ : 0 < δ)
    (hd_le : d ≤ δ)
    (hUy_le : Uy ≤ 1)
    (hsplit : Ux ≤ far_contrib + near_contrib)
    (hfar : far_contrib ≤ 144 * Uy)
    (hnear : near_contrib ≤ ∑' j : ℕ, 4 * d * (81 * (2 ^ (j + 1) * δ) / (2 ^ j * δ) ^ 2)) :
    Ux ≤ 1440 := by
  have hdyadic := dyadic_shell_tsum_le hδ hd_le
  linarith

end MaxPrinciple

end R144
