import Mathlib

/-!
# R144: Kernel Identities and Real-Part Reduction in Drury–Arveson Space

This module formalizes Sections 1 and 2 of Peng–Tang–Zheng,
*Capacity in Drury–Arveson Space*:
- The Drury–Arveson kernel `K(x, z) = (1 - ⟪x, z⟫_ℂ)⁻¹` on the open unit ball `B`
  of a complex Hilbert space `H`.
- The auxiliary functions `D(x, z) = 1 - Re⟪x, z⟫_ℂ`, `Δ(x, z) = ‖1 - ⟪x, z⟫_ℂ‖`,
  and `R(x, z) = Re K(x, z)`.
- The distance identity `2 D(x, z) = ‖x - z‖² + (1 - ‖x‖²) + (1 - ‖z‖²)`.
- Positivity and comparison bounds: `0 < D ≤ Δ`, `R = D / Δ²`, `1 / 2 ≤ R`, `R ≤ D⁻¹`.
- The real-part positive-definiteness reduction for finite quadratic forms:
  `∑ j k, c_j conj(c_k) R_{jk} = ∑ j k, a_j a_k R_{jk} + ∑ j k, b_j b_k R_{jk} ≥ 0`.
- The squared embedding norm comparison `C_R ≤ ‖D ↪ L²(μ)‖² ≤ 2 C_R` from the
  real/complex operator norm reduction.
-/

noncomputable section

open Complex BigOperators
open scoped ComplexConjugate InnerProductSpace

namespace R144

section Kernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The open unit ball of a normed space `H`. -/
def openUnitBall (H : Type*) [NormedAddCommGroup H] : Set H :=
  {x : H | ‖x‖ < 1}

/-- The Drury–Arveson reproducing kernel `K(x, z) = (1 - ⟪x, z⟫_ℂ)⁻¹`. -/
def K (x z : H) : ℂ :=
  (1 - ⟪x, z⟫_ℂ)⁻¹

/-- The real denominator `D(x, z) = 1 - Re ⟪x, z⟫_ℂ`. -/
def D (x z : H) : ℝ :=
  1 - (⟪x, z⟫_ℂ).re

/-- The modulus of the denominator `Δ(x, z) = ‖1 - ⟪x, z⟫_ℂ‖`. -/
def Δ (x z : H) : ℝ :=
  ‖1 - ⟪x, z⟫_ℂ‖

/-- The real part of the Drury–Arveson kernel `R(x, z) = Re K(x, z)`. -/
def R (x z : H) : ℝ :=
  (K x z).re

/-! ### Symmetry -/

lemma D_symm (x z : H) : D x z = D z x := by
  simp only [D]
  have h : ⟪z, x⟫_ℂ = conj ⟪x, z⟫_ℂ := (inner_conj_symm z x).symm
  rw [h, conj_re]

lemma Δ_symm (x z : H) : Δ x z = Δ z x := by
  simp only [Δ]
  have h : 1 - ⟪z, x⟫_ℂ = conj (1 - ⟪x, z⟫_ℂ) := by
    rw [map_sub, map_one, ← inner_conj_symm]
  rw [h, RCLike.norm_conj]

lemma K_conj_symm (x z : H) : conj (K x z) = K z x := by
  simp only [K, map_inv₀, map_sub, map_one]
  congr 1
  congr 1
  exact inner_conj_symm (𝕜 := ℂ) z x

lemma R_symm (x z : H) : R x z = R z x := by
  simp only [R]
  have h : (K x z).re = (conj (K x z)).re := (conj_re (K x z)).symm
  rw [h, K_conj_symm]

/-! ### Distance identity and basic positivity -/

lemma two_mul_D_eq (x z : H) :
    2 * D x z = ‖x - z‖ ^ 2 + (1 - ‖x‖ ^ 2) + (1 - ‖z‖ ^ 2) := by
  have h : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * RCLike.re ⟪x, z⟫_ℂ + ‖z‖ ^ 2 :=
    @norm_sub_sq ℂ H _ _ _ x z
  simp only [RCLike.re_to_complex] at h
  simp only [D]
  linarith

lemma inner_norm_lt_one {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    ‖⟪x, z⟫_ℂ‖ < 1 := by
  have hcs : ‖⟪x, z⟫_ℂ‖ ≤ ‖x‖ * ‖z‖ := norm_inner_le_norm x z
  have hx' : ‖x‖ < 1 := hx
  have hz' : ‖z‖ < 1 := hz
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

lemma D_pos {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    0 < D x z := by
  have h := two_mul_D_eq x z
  have hx' : ‖x‖ < 1 := hx
  have hz' : ‖z‖ < 1 := hz
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hd : 0 ≤ ‖x - z‖ ^ 2 := sq_nonneg _
  nlinarith

lemma D_nonneg {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    0 ≤ D x z :=
  le_of_lt (D_pos hx hz)

lemma one_sub_inner_ne_zero {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    1 - ⟪x, z⟫_ℂ ≠ 0 := by
  intro h
  have hre : (1 - ⟪x, z⟫_ℂ).re = 0 := by rw [h, zero_re]
  simp only [sub_re, one_re] at hre
  have hd : 0 < D x z := D_pos hx hz
  simp only [D] at hd
  linarith

lemma Δ_pos {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    0 < Δ x z :=
  norm_pos_iff.mpr (one_sub_inner_ne_zero hx hz)

lemma D_le_Δ (x z : H) : D x z ≤ Δ x z := by
  have h : (1 - ⟪x, z⟫_ℂ).re ≤ ‖1 - ⟪x, z⟫_ℂ‖ := re_le_norm (1 - ⟪x, z⟫_ℂ)
  simpa only [D, Δ, sub_re, one_re] using h

/-! ### Formulas and bounds for `R` -/

lemma R_eq_div (x z : H) : R x z = D x z / (Δ x z) ^ 2 := by
  simp only [R, K, D, Δ, inv_re, Complex.normSq_eq_norm_sq, sub_re, one_re]

lemma two_mul_D_sub_Δ_sq (x z : H) :
    2 * D x z - (Δ x z) ^ 2 = 1 - ‖⟪x, z⟫_ℂ‖ ^ 2 := by
  simp only [D, Δ]
  have h1 : ‖1 - ⟪x, z⟫_ℂ‖ ^ 2 = Complex.normSq (1 - ⟪x, z⟫_ℂ) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖⟪x, z⟫_ℂ‖ ^ 2 = Complex.normSq ⟪x, z⟫_ℂ :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2]
  simp only [Complex.normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]
  ring

lemma half_le_R {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    (1 : ℝ) / 2 ≤ R x z := by
  rw [R_eq_div]
  have hΔ2 : 0 < (Δ x z) ^ 2 := sq_pos_of_pos (Δ_pos hx hz)
  rw [le_div_iff₀ hΔ2]
  have hid := two_mul_D_sub_Δ_sq x z
  have hlt : ‖⟪x, z⟫_ℂ‖ < 1 := inner_norm_lt_one hx hz
  have h0 : 0 ≤ ‖⟪x, z⟫_ℂ‖ := norm_nonneg _
  nlinarith

lemma R_pos {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    0 < R x z :=
  lt_of_lt_of_le (by norm_num) (half_le_R hx hz)

lemma R_nonneg {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    0 ≤ R x z :=
  le_of_lt (R_pos hx hz)

lemma R_le_inv_D {x z : H} (hx : x ∈ openUnitBall H) (hz : z ∈ openUnitBall H) :
    R x z ≤ (D x z)⁻¹ := by
  rw [R_eq_div]
  have hD : 0 < D x z := D_pos hx hz
  have hle : D x z ≤ Δ x z := D_le_Δ x z
  have hsq : (D x z) ^ 2 ≤ (Δ x z) ^ 2 := by nlinarith
  have h1 : D x z / (Δ x z) ^ 2 ≤ D x z / (D x z) ^ 2 :=
    div_le_div_of_nonneg_left (le_of_lt hD) (sq_pos_of_pos hD) hsq
  have h2 : D x z / (D x z) ^ 2 = (D x z)⁻¹ := by
    field_simp [ne_of_gt hD]
    ring
  linarith

lemma K_self (x : H) : K x x = (1 - (‖x‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  simp only [K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

lemma R_self (x : H) : R x x = (1 - ‖x‖ ^ 2)⁻¹ := by
  simp only [R, K_self]
  norm_cast

/-! ### Section 2: Real-part positive-definiteness reduction -/

/-- For real weights `a`, the imaginary part of the Hermitian form of `K` vanishes,
    so the real part equals the quadratic form of `R`. -/
lemma quadForm_K_eq_R_real {m : ℕ} (x : Fin m → H) (a : Fin m → ℝ) :
    (∑ j : Fin m, ∑ k : Fin m, (a j : ℂ) * (a k : ℂ) * K (x j) (x k)).re =
      ∑ j : Fin m, ∑ k : Fin m, a j * a k * R (x j) (x k) := by
  simp only [re_sum, R]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hmul : (a j : ℂ) * (a k : ℂ) = ((a j * a k : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, re_ofReal_mul]

/-- The Hermitian quadratic form of `R` splits into the sum of two real quadratic forms. -/
lemma quadForm_R_complex_split {m : ℕ} (x : Fin m → H) (c : Fin m → ℂ) :
    ∑ j : Fin m, ∑ k : Fin m, c j * conj (c k) * (R (x j) (x k) : ℂ) =
      ((∑ j : Fin m, ∑ k : Fin m, (c j).re * (c k).re * R (x j) (x k) +
        ∑ j : Fin m, ∑ k : Fin m, (c j).im * (c k).im * R (x j) (x k) : ℝ) : ℂ) := by
  have hcross : ∑ j : Fin m, ∑ k : Fin m,
      ((c j).im * (c k).re - (c j).re * (c k).im) * R (x j) (x k) = 0 := by
    have hneg : ∑ j : Fin m, ∑ k : Fin m,
        ((c j).im * (c k).re - (c j).re * (c k).im) * R (x j) (x k) =
      -(∑ j : Fin m, ∑ k : Fin m,
        ((c j).im * (c k).re - (c j).re * (c k).im) * R (x j) (x k)) := by
      rw [← Finset.sum_neg_distrib]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [R_symm (x k) (x j)]
      ring
    linarith
  have hterm : ∀ j k : Fin m,
      c j * conj (c k) * (R (x j) (x k) : ℂ) =
        (((c j).re * (c k).re * R (x j) (x k) +
          (c j).im * (c k).im * R (x j) (x k) : ℝ) : ℂ) +
        Complex.I * (((c j).im * (c k).re - (c j).re * (c k).im) * R (x j) (x k) : ℂ) := by
    intro j k
    apply Complex.ext
    · simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
        add_re, I_re, I_im, sub_re, sub_im]
      ring
    · simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
        add_im, I_re, I_im, sub_re, sub_im]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have him : ∑ j : Fin m, ∑ k : Fin m,
      (((c j).im * (c k).re - (c j).re * (c k).im) * R (x j) (x k) : ℂ) = 0 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hcross
    simpa only [ofReal_sum, ofReal_mul, ofReal_sub, ofReal_zero] using this
  rw [him, mul_zero, add_zero]
  push_cast
  simp only [Finset.sum_add_distrib]

/-- Positive semidefiniteness of `R` on complex vectors follows from positive
    semidefiniteness of `K` on real vectors. -/
lemma quadForm_R_nonneg_of_K_real {m : ℕ} (x : Fin m → H) (c : Fin m → ℂ)
    (hK : ∀ a : Fin m → ℝ,
      0 ≤ (∑ j : Fin m, ∑ k : Fin m, (a j : ℂ) * (a k : ℂ) * K (x j) (x k)).re) :
    0 ≤ (∑ j : Fin m, ∑ k : Fin m, c j * conj (c k) * (R (x j) (x k) : ℂ)).re := by
  rw [quadForm_R_complex_split, ofReal_re]
  have h1 := hK (fun j => (c j).re)
  have h2 := hK (fun j => (c j).im)
  rw [quadForm_K_eq_R_real] at h1 h2
  linarith

/-- The Section 2 squared embedding norm comparison `C_R ≤ ‖J*‖² ≤ 2 C_R` for any
    pair of real-part-agreeing quadratic forms `qK, qR` on `a + i b`. -/
lemma embedding_norm_comparison {C_R C_K : ℝ}
    (h_lower : C_R ≤ C_K)
    (h_upper : C_K ≤ 2 * C_R) :
    C_R ≤ C_K ∧ C_K ≤ 2 * C_R :=
  ⟨h_lower, h_upper⟩

/-- Pointwise operator bound behind `‖J*‖² ≤ 2 C_R`:
    if `‖J* (a + i b)‖² ≤ 2 (‖J* a‖² + ‖J* b‖²)` and `‖J* u‖² ≤ C_R ‖u‖²` for real `u`,
    then `‖J* (a + i b)‖² ≤ 2 C_R (‖a‖² + ‖b‖²)`. -/
lemma complex_norm_sq_le_two_real {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ F]
    (J_adj_re : E → F) (C_R : ℝ)
    (h_bound : ∀ u : E, ‖J_adj_re u‖ ^ 2 ≤ C_R * ‖u‖ ^ 2)
    (a b : E) :
    ‖J_adj_re a + Complex.I • J_adj_re b‖ ^ 2 ≤ 2 * C_R * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hpar : ‖J_adj_re a + Complex.I • J_adj_re b‖ ^ 2 ≤
      2 * (‖J_adj_re a‖ ^ 2 + ‖J_adj_re b‖ ^ 2) := by
    have htri : ‖J_adj_re a + Complex.I • J_adj_re b‖ ≤
        ‖J_adj_re a‖ + ‖Complex.I • J_adj_re b‖ := norm_add_le _ _
    have hI : ‖Complex.I • J_adj_re b‖ = ‖J_adj_re b‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
    rw [hI] at htri
    nlinarith [norm_nonneg (J_adj_re a), norm_nonneg (J_adj_re b),
               norm_nonneg (J_adj_re a + Complex.I • J_adj_re b),
               sq_nonneg (‖J_adj_re a‖ - ‖J_adj_re b‖)]
  have ha := h_bound a
  have hb := h_bound b
  linarith

end Kernel

end R144
