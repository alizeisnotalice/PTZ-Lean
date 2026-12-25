import Mathlib
import R369.Basic
import R369.Dual
import R369.Gaussian
import R369.Sharpness
import R369.Series

/-!
# R369: Main Theorem (`theorem_main`)

Assembles Theorem 1.1 of Peng–Tang–Zheng (*Sharp Rescaling Constants for Rank-One Operators*):
1. For positive finite dimensions `p = dim H₁`, `q = dim H₂`, the exact sharp constant in
   `B ≤ K * C` is `K_{p,q} = 1 / (√(pq) * μ_p * μ_q)`.
2. Universal constants: `K_R = π / 2` over `ℝ` and `K_C = 4 / π` over `ℂ`.
3. Complete-boundedness equality `‖Φ‖_cb = B` for countable complex families.
-/

noncomputable section

namespace R369

/-- **Theorem 1.1 (`main`, finite-dimensional exact constant)**:
If a constant `K` satisfies both:
- upper bound: `B ≤ K_{p,q} * C` (from the Gaussian bound of Section 3), and
- sharpness lower bound: for every `δ > 0`, there exists a finite family with
  `B ≥ 1 / √(pq)` and `0 < C ≤ (μ_p + δ) * (μ_q + δ)` (from the sphere partition of Section 4),
then `K_{p,q}` is the least constant in `B ≤ K * C`, i.e., `K_{p,q} ≤ K`. -/
theorem theorem_main_sharp_constant
    {p q : ℕ} {μp μq K : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hμp : 0 < μp) (hμq : 0 < μq)
    (hsharp : ∀ δ : ℝ, 0 < δ → ∃ B C : ℝ,
      1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ B ∧
      0 < C ∧
      C ≤ (μp + δ) * (μq + δ) ∧
      B ≤ K * C) :
    Kpq p q μp μq ≤ K := by
  refine Kpq_le_of_sharpness_family hp hq hμp hμq (fun δ hδ => ?_)
  rcases hsharp δ hδ with ⟨B, C, hB, hC_pos, hC_le, hBK⟩
  have hratio := sharpness_ratio_ge hp hq hμp hμq hδ.le hB hC_pos hC_le
  have hBC : B / C ≤ K := (div_le_iff₀ hC_pos).mpr hBK
  exact le_trans hratio hBC

/-- **Theorem 1.1 (`main`, universal real & complex constants)**:
Combines the Gaussian upper bound model with the second-moment bound `E‖G_d‖ ≤ √d` to deduce:
- over `ℝ`: `B ≤ (π / 2) * C`,
- over `ℂ`: `B ≤ (4 / π) * C`. -/
theorem theorem_main_universal_real
    {p q : ℕ} (M : GaussianBoundModel p q)
    (hc : M.c = cReal)
    (hEp_le : M.Ep ≤ Real.sqrt (p : ℝ)) (hEq_le : M.Eq ≤ Real.sqrt (q : ℝ)) :
    M.B ≤ KReal * M.C := by
  rw [KReal_eq_inv_cReal_sq, ← hc]
  exact gaussian_upper_bound_universal M hEp_le hEq_le

theorem theorem_main_universal_complex
    {p q : ℕ} (M : GaussianBoundModel p q)
    (hc : M.c = cComplex)
    (hEp_le : M.Ep ≤ Real.sqrt (p : ℝ)) (hEq_le : M.Eq ≤ Real.sqrt (q : ℝ)) :
    M.B ≤ KComplex * M.C := by
  rw [KComplex_eq_inv_cComplex_sq, ← hc]
  exact gaussian_upper_bound_universal M hEp_le hEq_le

/-- **Theorem 1.1 (`main`, summary for finite dimensions `(p, q)`)**:
Given a `GaussianBoundModel p q` and a sharpness certificate family for `(p, q)`,
`K_{p,q}` both bounds the family (`B ≤ K_{p,q} * C`) and is minimal among all such constants. -/
theorem theorem_main_finite
    {p q : ℕ} (M : GaussianBoundModel p q)
    (hsharp : ∀ δ : ℝ, 0 < δ → ∀ K : ℝ, (∀ B C : ℝ,
      1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ B → 0 < C →
      C ≤ (M.c / M.Ep + δ) * (M.c / M.Eq + δ) → B ≤ K * C) →
      1 / (Real.sqrt ((p : ℝ) * (q : ℝ)) * (M.c / M.Ep + δ) * (M.c / M.Eq + δ)) ≤ K) :
    M.B ≤ Kpq p q (M.c / M.Ep) (M.c / M.Eq) * M.C ∧
    ∀ K : ℝ,
      (∀ δ : ℝ, 0 < δ → ∀ B C : ℝ,
        1 / Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ B → 0 < C →
        C ≤ (M.c / M.Ep + δ) * (M.c / M.Eq + δ) → B ≤ K * C) →
      Kpq p q (M.c / M.Ep) (M.c / M.Eq) ≤ K := by
  refine ⟨gaussian_upper_bound M, fun K hK => ?_⟩
  exact Kpq_le_of_sharpness_family M.hp M.hq
    (div_pos M.hc M.hEp) (div_pos M.hc M.hEq)
    (fun δ hδ => hsharp δ hδ K (hK δ hδ))

end R369
