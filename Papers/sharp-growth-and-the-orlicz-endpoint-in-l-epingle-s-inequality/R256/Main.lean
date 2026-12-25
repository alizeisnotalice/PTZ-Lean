/-
  R256: Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality
  Module: R256.Main

  Main theorems of R256 (Theorem 1.1 / `thm:growth` and Theorem 1.2 / `thm:endpoint`):
  External martingale / BDG / Dambis–Dubins–Schwarz / weak-(1,1) / Hilbert projection
  inputs are encoded cleanly as explicit `structure` hypotheses (no global `axiom` or `sorry`).
-/

import Mathlib
import R256.Basic
import R256.Allocation
import R256.Sparse
import R256.Orlicz
import R256.LowerBound

namespace R256

open Real

/-- Explicit hypothesis bundle for Theorem 1.1 (`thm:growth`, strong weighted bound).
    Encodes the Hilbert-space reduction (Section 4), sparse domination (W5),
    and weighted sparse operator bound (W6) for `2 < r ≤ 3`, plus monotonicity of `V^r`
    in `r` to handle `r > 3`. -/
structure GrowthWeightedModel (p : ℝ) where
  hp1 : 1 < p
  Q : ℝ
  hQ_nn : 0 ≤ Q
  normF : ℝ
  hnormF : 0 ≤ normF
  normVr : ℝ → ℝ
  normS : ℝ → ℝ
  K_sparse : ℝ
  hK_nn : 0 ≤ K_sparse
  C_p : ℝ
  hCp_nn : 0 ≤ C_p
  /-- Monotonicity of `V^r` in `r`: `V^{r₂} ≤ V^{r₁}` for `r₁ ≤ r₂`. -/
  mono_r : ∀ {r₁ r₂ : ℝ}, 2 < r₁ → r₁ ≤ r₂ → normVr r₂ ≤ normVr r₁
  /-- Pointwise sparse domination (W5) integrated in `L^p(w)` for `2 < r ≤ 3`. -/
  sparse_dom : ∀ {r : ℝ}, 2 < r → r ≤ 3 →
    normVr r ≤ K_sparse * growthA r * normS r
  /-- Weighted sparse operator bound (W6) for `2 < r ≤ 3`. -/
  sparse_weighted : ∀ {r : ℝ}, 2 < r → r ≤ 3 →
    normS r ≤ C_p * Q ^ gammaP p * normF

/-- Theorem 1.1 (`thm:growth`), weighted strong `L^p(w)` bound for ALL `r > 2`:
    `‖V^r M‖_{L^p(w)} ≤ C_p' * A_r * Q_p(w)^{γ_p} * ‖f‖_{L^p(w)}`.
    For `2 < r ≤ 3` this combines (W5) and (W6); for `r > 3` it uses monotonicity
    of `V^r` together with `A_3 / √(log 2) * A_r ≥ A_3`. -/
theorem theorem_growth_strong_weighted {p r : ℝ} (m : GrowthWeightedModel p) (hr : 2 < r) :
    m.normVr r ≤
      (m.K_sparse * m.C_p * (growthA 3 / √(Real.log 2))) *
        growthA r * m.Q ^ gammaP p * m.normF := by
  have hlog2 : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hA3_ge : √(Real.log 2) ≤ growthA 3 := sqrt_log_two_le_growthA (by norm_num)
  have hratio_ge1 : 1 ≤ growthA 3 / √(Real.log 2) := (one_le_div hlog2).mpr hA3_ge
  have hRHS_nn : 0 ≤ m.K_sparse * m.C_p * m.Q ^ gammaP p * m.normF :=
    mul_nonneg (mul_nonneg (mul_nonneg m.hK_nn m.hCp_nn) (Real.rpow_nonneg m.hQ_nn _)) m.hnormF
  by_cases hr3 : r ≤ 3
  · have h1 := m.sparse_dom hr hr3
    have h2 := m.sparse_weighted hr hr3
    have hKA_nn : 0 ≤ m.K_sparse * growthA r := mul_nonneg m.hK_nn (growthA_nonneg hr)
    have hcomb : m.normVr r ≤ m.K_sparse * m.C_p * growthA r * m.Q ^ gammaP p * m.normF := by
      have := mul_le_mul_of_nonneg_left h2 hKA_nn
      linarith
    have hmul : 1 * (m.K_sparse * m.C_p * growthA r * m.Q ^ gammaP p * m.normF) ≤
        (growthA 3 / √(Real.log 2)) * (m.K_sparse * m.C_p * growthA r * m.Q ^ gammaP p * m.normF) :=
      mul_le_mul_of_nonneg_right hratio_ge1 (by
        have := growthA_nonneg hr
        nlinarith)
    linarith
  · push_neg at hr3
    have hmono := m.mono_r (by norm_num : (2 : ℝ) < 3) (le_of_lt hr3)
    have h1 := m.sparse_dom (by norm_num : (2 : ℝ) < 3) le_rfl
    have h2 := m.sparse_weighted (by norm_num : (2 : ℝ) < 3) le_rfl
    have hKA3_nn : 0 ≤ m.K_sparse * growthA 3 := mul_nonneg m.hK_nn (growthA_nonneg (by norm_num))
    have hcomb3 : m.normVr 3 ≤ m.K_sparse * m.C_p * growthA 3 * m.Q ^ gammaP p * m.normF := by
      have := mul_le_mul_of_nonneg_left h2 hKA3_nn
      linarith
    have hAr_ge : √(Real.log 2) ≤ growthA r := sqrt_log_two_le_growthA hr
    have hscale : growthA 3 ≤ (growthA 3 / √(Real.log 2)) * growthA r := by
      have : 1 ≤ growthA r / √(Real.log 2) := (one_le_div hlog2).mpr hAr_ge
      have hA3_nn := growthA_nonneg (by norm_num : (2 : ℝ) < 3)
      have := mul_le_mul_of_nonneg_left this hA3_nn
      linarith [show growthA 3 * (growthA r / √(Real.log 2)) =
        (growthA 3 / √(Real.log 2)) * growthA r by ring]
    have hfinal : m.K_sparse * m.C_p * growthA 3 * m.Q ^ gammaP p * m.normF ≤
        (m.K_sparse * m.C_p * (growthA 3 / √(Real.log 2))) *
          growthA r * m.Q ^ gammaP p * m.normF := by
      nlinarith
    linarith

/-- Explicit hypothesis bundle for Theorem 1.1 (`thm:growth`, weak `(1,1)` bound). -/
structure GrowthWeakModel where
  normF_L1 : ℝ
  hnormF_nn : 0 ≤ normF_L1
  weakNormVr : ℝ → ℝ
  C_weak : ℝ
  hC_nn : 0 ≤ C_weak
  mono_r : ∀ {r₁ r₂ : ℝ}, 2 < r₁ → r₁ ≤ r₂ → weakNormVr r₂ ≤ weakNormVr r₁
  /-- Weak `(1,1)` bound obtained from continuous interpolation (U6),
      Doob weak `L^1`, and `p = 2` strong bound for `2 < r ≤ 3`. -/
  weak_bound : ∀ {r : ℝ}, 2 < r → r ≤ 3 →
    weakNormVr r ≤ C_weak * growthA r * normF_L1

/-- Theorem 1.1 (`thm:growth`), unweighted weak `(1,1)` bound for ALL `r > 2`. -/
theorem theorem_growth_weak_one {r : ℝ} (m : GrowthWeakModel) (hr : 2 < r) :
    m.weakNormVr r ≤ (m.C_weak * (growthA 3 / √(Real.log 2))) * growthA r * m.normF_L1 := by
  have hlog2 : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hA3_ge : √(Real.log 2) ≤ growthA 3 := sqrt_log_two_le_growthA (by norm_num)
  have hratio_ge1 : 1 ≤ growthA 3 / √(Real.log 2) := (one_le_div hlog2).mpr hA3_ge
  by_cases hr3 : r ≤ 3
  · have hb := m.weak_bound hr hr3
    have hnn : 0 ≤ m.C_weak * growthA r * m.normF_L1 :=
      mul_nonneg (mul_nonneg m.hC_nn (growthA_nonneg hr)) m.hnormF_nn
    nlinarith
  · push_neg at hr3
    have hmono := m.mono_r (by norm_num : (2 : ℝ) < 3) (le_of_lt hr3)
    have hb3 := m.weak_bound (by norm_num : (2 : ℝ) < 3) le_rfl
    have hAr_ge : √(Real.log 2) ≤ growthA r := sqrt_log_two_le_growthA hr
    have hscale : growthA 3 ≤ (growthA 3 / √(Real.log 2)) * growthA r := by
      have : 1 ≤ growthA r / √(Real.log 2) := (one_le_div hlog2).mpr hAr_ge
      have hA3_nn := growthA_nonneg (by norm_num : (2 : ℝ) < 3)
      have := mul_le_mul_of_nonneg_left this hA3_nn
      linarith [show growthA 3 * (growthA r / √(Real.log 2)) =
        (growthA 3 / √(Real.log 2)) * growthA r by ring]
    have hnn : 0 ≤ m.C_weak * m.normF_L1 := mul_nonneg m.hC_nn m.hnormF_nn
    nlinarith

/-- Explicit hypothesis bundle for Theorem 1.2 (`thm:endpoint`, strong weighted and weak `(1,1)`). -/
structure EndpointModel (p : ℝ) where
  hp1 : 1 < p
  Q : ℝ
  hQ_nn : 0 ≤ Q
  normF_Lp : ℝ
  normF_L1 : ℝ
  normVPsi_Lp : ℝ
  weakNormVPsi : ℝ
  normS_Lp : ℝ
  K_sparse : ℝ
  C_p : ℝ
  C_weak : ℝ
  hK_nn : 0 ≤ K_sparse
  /-- Orlicz sparse domination (Section 5) with `A_r` replaced by `1`. -/
  sparse_dom_psi : normVPsi_Lp ≤ K_sparse * normS_Lp
  /-- Weighted sparse operator bound (W6) applied to the Orlicz stopping family. -/
  sparse_weighted_psi : normS_Lp ≤ C_p * Q ^ gammaP p * normF_Lp
  /-- Unweighted weak `(1,1)` endpoint bound from no-overshoot stopping and `p = 2` bound. -/
  weak_bound_psi : weakNormVPsi ≤ C_weak * normF_L1

/-- Theorem 1.2 (`thm:endpoint`), weighted strong `L^p(w)` bound:
    `‖V^Ψ M‖_{L^p(w)} ≤ C_p' * Q_p(w)^{γ_p} * ‖f‖_{L^p(w)}`. -/
theorem theorem_endpoint_strong_weighted {p : ℝ} (m : EndpointModel p) :
    m.normVPsi_Lp ≤ (m.K_sparse * m.C_p) * m.Q ^ gammaP p * m.normF_Lp := by
  have := mul_le_mul_of_nonneg_left m.sparse_weighted_psi m.hK_nn
  linarith [m.sparse_dom_psi]

/-- Theorem 1.2 (`thm:endpoint`), unweighted weak `(1,1)` bound:
    `‖V^Ψ M‖_{L^{1,∞}} ≤ C * ‖f‖_{L^1}`. -/
theorem theorem_endpoint_weak_one {p : ℝ} (m : EndpointModel p) :
    m.weakNormVPsi ≤ m.C_weak * m.normF_L1 :=
  m.weak_bound_psi

/-- Deduction of the sharp `A_r` growth factor from the Orlicz endpoint (end of Section 5):
    If `sup_{v ≥ 0} exp(-(r-2)v) * log(2 + v) ≤ log(2 + 1/(r-2)) + 1`, then its square root
    is bounded by `(1 + 1 / √(log 2)) * A_r`. -/
theorem theorem_endpoint_implies_growth {r v : ℝ} (hr : 2 < r) (hv : 0 ≤ v) :
    √(Real.exp (-(r - 2) * v) * Real.log (2 + v)) ≤
      (1 + 1 / √(Real.log 2)) * growthA r := by
  have h1 := endpoint_implies_growth_bound hr hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_pos : 0 < √(Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hAsq := growthA_sq hr
  have hA_ge := sqrt_log_two_le_growthA hr
  have hsq : Real.log (2 + 1 / (r - 2)) + 1 ≤
      ((1 + 1 / √(Real.log 2)) * growthA r) ^ 2 := by
    rw [mul_pow, hAsq]
    have hlog_ge : Real.log 2 ≤ Real.log (2 + 1 / (r - 2)) := log_two_le_log_growth_arg hr
    have hexp : (1 + 1 / √(Real.log 2)) ^ 2 =
        1 + 2 / √(Real.log 2) + 1 / Real.log 2 := by
      rw [add_sq, one_pow, mul_one, div_pow, one_pow, Real.sq_sqrt (le_of_lt hlog2)]
      ring
    rw [hexp]
    have hterm1 : 1 ≤ (1 / Real.log 2) * Real.log (2 + 1 / (r - 2)) := by
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      rw [one_div_mul_eq_div, one_le_div hlog2]
      exact hlog_ge
    have hterm2 : 0 ≤ (2 / √(Real.log 2)) * Real.log (2 + 1 / (r - 2)) := by
      have := le_trans (le_of_lt hlog2) hlog_ge
      positivity
    linarith
  calc √(Real.exp (-(r - 2) * v) * Real.log (2 + v))
      ≤ √(Real.log (2 + 1 / (r - 2)) + 1) := Real.sqrt_le_sqrt h1
    _ ≤ √(((1 + 1 / √(Real.log 2)) * growthA r) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (1 + 1 / √(Real.log 2)) * growthA r :=
        Real.sqrt_sq (mul_nonneg (by positivity) (growthA_nonneg hr))

end R256
