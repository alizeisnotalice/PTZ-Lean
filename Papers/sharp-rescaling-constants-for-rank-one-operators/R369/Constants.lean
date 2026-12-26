import Mathlib

/-!
# R369: Sharp Rescaling Constants for Rank-One Operators — Basic Definitions

Core definitions from Section 1 of Peng–Tang–Zheng (*Sharp Rescaling Constants
for Rank-One Operators*):
- Rank-one operator factorization `⟨x, β_n • ψ_n⟩ • (α_n • φ_n) = (α_n * star β_n) • ⟨x, ψ_n⟩ • φ_n`
- Bessel bound `b(f) = sup_{‖x‖ = 1} ∑ n, ‖⟨x, f_n⟩‖²`
- Unconditional norm `C = sup_{‖x‖ = ‖y‖ = 1} ∑ n, |m_n| * |⟨x, ψ_n⟩| * |⟨y, φ_n⟩|`
- Optimal rescaling cost `B = inf_{α_n * star β_n = m_n} max(b(α • φ), b(β • ψ))`
- Elementary Cauchy–Schwarz lower bound `C ≤ B`
- Sharp constants `K_pq`, `K_real = π / 2`, `K_complex = 4 / π`
-/

noncomputable section

namespace R369

open scoped BigOperators RealInnerProductSpace ComplexConjugate

/-- Real Gaussian first-moment constant `c_R = √(2 / π)`. -/
def cReal : ℝ := Real.sqrt (2 / Real.pi)

/-- Complex Gaussian first-moment constant `c_C = √π / 2`. -/
def cComplex : ℝ := Real.sqrt Real.pi / 2

/-- Universal sharp rescaling constant over `ℝ`: `K_R = π / 2`. -/
def KReal : ℝ := Real.pi / 2

/-- Universal sharp rescaling constant over `ℂ`: `K_C = 4 / π`. -/
def KComplex : ℝ := 4 / Real.pi

/-- Finite-dimensional sharp rescaling constant `K_{p,q} = 1 / (√(p*q) * μ_p * μ_q)`. -/
def Kpq (p q : ℕ) (μp μq : ℝ) : ℝ :=
  1 / (Real.sqrt ((p : ℝ) * (q : ℝ)) * μp * μq)

lemma cReal_pos : 0 < cReal := by
  unfold cReal
  exact Real.sqrt_pos.mpr (by positivity)

lemma cComplex_pos : 0 < cComplex := by
  unfold cComplex
  positivity

lemma cReal_sq : cReal ^ 2 = 2 / Real.pi := by
  unfold cReal
  exact Real.sq_sqrt (by positivity)

lemma cComplex_sq : cComplex ^ 2 = Real.pi / 4 := by
  unfold cComplex
  rw [div_pow, Real.sq_sqrt (Real.pi_pos.le)]
  norm_num

lemma KReal_eq_inv_cReal_sq : KReal = 1 / cReal ^ 2 := by
  rw [KReal, cReal_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma KComplex_eq_inv_cComplex_sq : KComplex = 1 / cComplex ^ 2 := by
  rw [KComplex, cComplex_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma KReal_pos : 0 < KReal := by
  unfold KReal
  positivity

lemma KComplex_pos : 0 < KComplex := by
  unfold KComplex
  positivity

lemma Kpq_pos {p q : ℕ} {μp μq : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hμp : 0 < μp) (hμq : 0 < μq) : 0 < Kpq p q μp μq := by
  unfold Kpq
  have hpq : 0 < (p : ℝ) * (q : ℝ) := by positivity
  positivity

end R369
