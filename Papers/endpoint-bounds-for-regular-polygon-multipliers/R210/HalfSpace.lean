import Mathlib
import R210.Basic

/-!
# R210 Section 3: Cotlar Identity & Proposition 3.1 (Half-Space Cuts)

Formalizes:
1. Algebraic Cotlar multiplier identity for `hilbertSymbol s = -i sgn(s)`:
   whenever `η ≠ 0`, `ζ ≠ 0`, and `η + ζ ≠ 0`,
   `m(η + ζ) * (m(η) + m(ζ)) = m(η) * m(ζ) - 1`.
2. Half-space demodulation identity:
   `(1 - i * (-i * sgn s)) / 2 = if s < 0 then 1 else 0` for `s ≠ 0`.
3. Cauchy–Schwarz mixed-term bound and bootstrap absorption inequality for Proposition 3.1:
   if `F ≥ 0, E ≥ 0, L_M ≥ 0, C ≥ 0` and `F² ≤ C * L_M * (E² + E * F)`, then
   `F² ≤ 2 * C * L_M * E² + C² * L_M² * E²` and
   `F ≤ (C * L_M + √(2 * C * L_M)) * E`.
-/

noncomputable section

namespace R210

open scoped BigOperators

/-- Algebraic Cotlar multiplier identity (Section 3, eq. 3.2):
for `m(s) = -i sgn(s)` and `η, ζ, η + ζ ≠ 0`,
`m(η + ζ) * (m(η) + m(ζ)) = m(η) * m(ζ) - 1`. -/
theorem cotlar_multiplier_identity {η ζ : ℝ} (hη : η ≠ 0) (hζ : ζ ≠ 0) (hsum : η + ζ ≠ 0) :
    hilbertSymbol (η + ζ) * (hilbertSymbol η + hilbertSymbol ζ) =
      hilbertSymbol η * hilbertSymbol ζ - 1 := by
  rcases lt_or_gt_of_ne hη with hη_neg | hη_pos <;>
  rcases lt_or_gt_of_ne hζ with hζ_neg | hζ_pos
  · -- both negative: η + ζ < 0
    have hs : η + ζ < 0 := by linarith
    rw [hilbertSymbol_of_neg hs, hilbertSymbol_of_neg hη_neg, hilbertSymbol_of_neg hζ_neg]
    ring_nf; simp [Complex.I_sq]; norm_num
  · -- η < 0, ζ > 0: m(η) + m(ζ) = i + (-i) = 0, m(η)*m(ζ) - 1 = i*(-i) - 1 = 0
    rw [hilbertSymbol_of_neg hη_neg, hilbertSymbol_of_pos hζ_pos]
    ring_nf; simp [Complex.I_sq]
  · -- η > 0, ζ < 0: m(η) + m(ζ) = -i + i = 0, m(η)*m(ζ) - 1 = (-i)*i - 1 = 0
    rw [hilbertSymbol_of_pos hη_pos, hilbertSymbol_of_neg hζ_neg]
    ring_nf; simp [Complex.I_sq]
  · -- both positive: η + ζ > 0
    have hs : 0 < η + ζ := by linarith
    rw [hilbertSymbol_of_pos hs, hilbertSymbol_of_pos hη_pos, hilbertSymbol_of_pos hζ_pos]
    ring_nf; simp [Complex.I_sq]; norm_num

/-- Directional Hilbert transform Cotlar identity on `ℝ²` along normal `n`:
off the null hyperplanes `n · η = 0`, `n · ζ = 0`, `n · (η + ζ) = 0`,
`m_n(η + ζ) * (m_n(η) + m_n(ζ)) = m_n(η) * m_n(ζ) - 1`. -/
theorem cotlar_directional_identity (n η ζ : ℝ × ℝ)
    (hη : dot n η ≠ 0) (hζ : dot n ζ ≠ 0) (hsum : dot n (η.1 + ζ.1, η.2 + ζ.2) ≠ 0) :
    hilbertSymbol (dot n (η.1 + ζ.1, η.2 + ζ.2)) *
      (hilbertSymbol (dot n η) + hilbertSymbol (dot n ζ)) =
    hilbertSymbol (dot n η) * hilbertSymbol (dot n ζ) - 1 := by
  have hlin : dot n (η.1 + ζ.1, η.2 + ζ.2) = dot n η + dot n ζ := by
    simp [dot]; ring
  rw [hlin] at hsum ⊢
  exact cotlar_multiplier_identity hη hζ hsum

/-- Half-space demodulation identity (Section 3):
`(1 - i * (-i * sgn s)) / 2 = if s < 0 then 1 else 0` for all `s ≠ 0`. -/
theorem half_space_demodulation {s : ℝ} (hs : s ≠ 0) :
    (1 - Complex.I * hilbertSymbol s) / 2 = if s < 0 then (1 : ℂ) else 0 := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [hilbertSymbol_of_neg hneg, if_pos hneg]
    simp [Complex.I_mul_I]
  · rw [hilbertSymbol_of_pos hpos, if_neg (not_lt.mpr hpos.le)]
    simp [mul_neg, Complex.I_mul_I]

/-- Cauchy–Schwarz bound for the mixed term in Proposition 3.1 (Section 3, eq. 3.3):
for weighted nonnegative sequences `y, q, w`,
`2 * ∑ i, y i * q i * w i ≤ 2 * √(∑ i, y i ^ 2 * w i) * √(∑ i, q i ^ 2 * w i)`. -/
theorem mixed_term_cauchy_schwarz {ι : Type*} (s : Finset ι)
    (y q w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    2 * ∑ i ∈ s, y i * q i * w i ≤
      2 * Real.sqrt (∑ i ∈ s, y i ^ 2 * w i) * Real.sqrt (∑ i ∈ s, q i ^ 2 * w i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => y i * Real.sqrt (w i)) (fun i => q i * Real.sqrt (w i))
  have hlhs : ∑ i ∈ s, y i * Real.sqrt (w i) * (q i * Real.sqrt (w i)) =
      ∑ i ∈ s, y i * q i * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    calc y i * Real.sqrt (w i) * (q i * Real.sqrt (w i))
        = y i * q i * (Real.sqrt (w i) * Real.sqrt (w i)) := by ring
      _ = y i * q i * w i := by rw [hsq]
  have hrhs1 : ∑ i ∈ s, (y i * Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, y i ^ 2 * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hrhs2 : ∑ i ∈ s, (q i * Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, q i ^ 2 * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hnn1 : 0 ≤ ∑ i ∈ s, y i ^ 2 * w i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (hw i hi))
  have hnn2 : 0 ≤ ∑ i ∈ s, q i ^ 2 * w i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (hw i hi))
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul hnn1] at hsqrt
  have hle : ∑ i ∈ s, y i * q i * w i ≤
      Real.sqrt (∑ i ∈ s, y i ^ 2 * w i) * Real.sqrt (∑ i ∈ s, q i ^ 2 * w i) :=
    (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hsqrt)
  linarith

/-- Bootstrap absorption inequality (Proposition 3.1):
if `F ≥ 0, E ≥ 0, L_M ≥ 0, C ≥ 0` and `F² ≤ C * L_M * (E² + E * F)`, then
`F² ≤ 2 * C * L_M * E² + C² * L_M² * E²`. -/
theorem bootstrap_absorption_sq {F E L_M C : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hLM : 0 ≤ L_M) (hC : 0 ≤ C)
    (hboot : F ^ 2 ≤ C * L_M * (E ^ 2 + E * F)) :
    F ^ 2 ≤ 2 * C * L_M * E ^ 2 + C ^ 2 * L_M ^ 2 * E ^ 2 := by
  have hyoung : C * L_M * E * F ≤ F ^ 2 / 2 + C ^ 2 * L_M ^ 2 * E ^ 2 / 2 := by
    nlinarith [sq_nonneg (F - C * L_M * E)]
  linarith

/-- Bootstrap absorption linear bound (Proposition 3.1):
if `F ≥ 0, E ≥ 0, L_M ≥ 0, C ≥ 0` and `F² ≤ C * L_M * (E² + E * F)`, then
`F ≤ (C * L_M + √(2 * C * L_M)) * E`. -/
theorem bootstrap_absorption {F E L_M C : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hLM : 0 ≤ L_M) (hC : 0 ≤ C)
    (hboot : F ^ 2 ≤ C * L_M * (E ^ 2 + E * F)) :
    F ≤ (C * L_M + Real.sqrt (2 * C * L_M)) * E := by
  have hsq := bootstrap_absorption_sq hF hE hLM hC hboot
  have h2clm : 0 ≤ 2 * C * L_M := by positivity
  have hclm : 0 ≤ C * L_M := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * C * L_M) := Real.sqrt_nonneg _
  have hrhs_sq : F ^ 2 ≤ ((C * L_M + Real.sqrt (2 * C * L_M)) * E) ^ 2 := by
    calc F ^ 2
        ≤ 2 * C * L_M * E ^ 2 + C ^ 2 * L_M ^ 2 * E ^ 2 := hsq
      _ = ((C * L_M) ^ 2 + (Real.sqrt (2 * C * L_M)) ^ 2) * E ^ 2 := by
          rw [Real.sq_sqrt h2clm]; ring
      _ ≤ (C * L_M + Real.sqrt (2 * C * L_M)) ^ 2 * E ^ 2 := by
          have : 0 ≤ 2 * (C * L_M) * Real.sqrt (2 * C * L_M) := by positivity
          nlinarith
      _ = ((C * L_M + Real.sqrt (2 * C * L_M)) * E) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (C * L_M + Real.sqrt (2 * C * L_M)) * E := by positivity
  nlinarith

/-- Proposition 3.1 conclusion combining the bootstrap bound on `Q = H_j Y_j`
with demodulation `R_j A_j X_j = (Y_j - i Q_j) / 2`. -/
theorem prop_3_1_half_space_bound {Rnorm Ynorm F E L_M C : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hLM : 0 ≤ L_M) (hC : 0 ≤ C)
    (hdemod : Rnorm ≤ (Ynorm + F) / 2)
    (hY : Ynorm ≤ Real.sqrt (C * L_M) * E)
    (hboot : F ^ 2 ≤ C * L_M * (E ^ 2 + E * F)) :
    Rnorm ≤ ((Real.sqrt (C * L_M) + C * L_M + Real.sqrt (2 * C * L_M)) / 2) * E := by
  have hF_bd := bootstrap_absorption hF hE hLM hC hboot
  linarith

end R210
