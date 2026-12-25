import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace R248.ActualSphereScalar
open MeasureTheory intervalIntegral
noncomputable section
/-! ### Section 2.1: Tangential coefficient bound and logarithmic integral -/

/-- Eigenvalue `Λ_l = l (l + d - 2)` of the spherical Laplacian on harmonics of degree `l`. -/
def tangentialLambda (d l : ℕ) : ℝ := (l : ℝ) * ((l : ℝ) + (d : ℝ) - 2)

/-- Exact evaluation of `∫_{1/2}^{d/(d+1)} ρ^(2l) dρ`. -/
lemma integral_rho_pow (d l : ℕ) :
    ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) =
      (((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) - (1 / 2 : ℝ) ^ (2 * l + 1)) /
        (2 * (l : ℝ) + 1) := by
  rw [integral_pow]
  push_cast
  rfl

/-- Sharp upper bound on the integral `∫_{1/2}^{d/(d+1)} ρ^(2l) dρ`. -/
lemma integral_rho_pow_le (d l : ℕ) :
    ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤
      ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) / (2 * (l : ℝ) + 1) := by
  rw [integral_rho_pow]
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * l + 1) := by positivity
  have hden : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
  gcongr
  linarith

/-- Bernoulli-type bound: `(1 + l/d) * (d / (d + 1))^(2l + 1) ≤ 1` for `d ≥ 1`. -/
lemma one_add_div_mul_pow_le_one {d l : ℕ} (hd : 1 ≤ d) :
    (1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hbern : 1 + (2 * (l : ℝ) + 1) * (1 / (d : ℝ)) ≤ (1 + 1 / (d : ℝ)) ^ (2 * l + 1) := by
    have h := one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity] : (-2 : ℝ) ≤ 1 / (d : ℝ)) (2 * l + 1)
    push_cast at h
    exact h
  have hinv : 1 + 1 / (d : ℝ) = ((d : ℝ) + 1) / (d : ℝ) := by field_simp
  have hpow_pos : (0 : ℝ) < (((d : ℝ) + 1) / (d : ℝ)) ^ (2 * l + 1) := by positivity
  have hle : 1 + (l : ℝ) / (d : ℝ) ≤ (((d : ℝ) + 1) / (d : ℝ)) ^ (2 * l + 1) := by
    rw [← hinv]
    have : (l : ℝ) / (d : ℝ) ≤ (2 * (l : ℝ) + 1) * (1 / (d : ℝ)) := by
      rw [mul_one_div]
      gcongr
      linarith
    linarith
  have hprod : ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) =
      ((((d : ℝ) + 1) / (d : ℝ)) ^ (2 * l + 1))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hprod]
  exact (mul_inv_le_iff₀ hpow_pos).mpr (by simpa using hle)

/-- Sharp tangential coefficient bound: for `d ≥ 2` and `l ≥ 1`,
`(Λ_l / d) * ∫_{1/2}^{d/(d+1)} ρ^(2l) dρ ≤ (1/2) * (1 + l/d) * (d/(d+1))^(2l+1)`. -/
theorem tangential_coeff_bound_sharp {d l : ℕ} (hd : 2 ≤ d) (hl : 1 ≤ l) :
    (tangentialLambda d l / (d : ℝ)) *
        ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤
      (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlam_nonneg : 0 ≤ tangentialLambda d l := by
    unfold tangentialLambda
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : (0 : ℝ) ≤ (l : ℝ) + (d : ℝ) - 2 := by linarith
    positivity
  have h1 : (tangentialLambda d l / (d : ℝ)) *
        ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤
      (tangentialLambda d l / (d : ℝ)) *
        (((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) / (2 * (l : ℝ) + 1)) := by
    gcongr
    exact integral_rho_pow_le d l
  have hfrac : (l : ℝ) / (2 * (l : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hnonneg : 0 ≤ ((l : ℝ) + (d : ℝ) - 2) / (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (by linarith) (le_of_lt hd_pos)
  have hld : ((l : ℝ) + (d : ℝ) - 2) / (d : ℝ) ≤ 1 + (l : ℝ) / (d : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have : (1 + (l : ℝ) / (d : ℝ)) * (d : ℝ) = (d : ℝ) + (l : ℝ) := by field_simp
    rw [this]
    linarith
  have hlam_bound : tangentialLambda d l / ((d : ℝ) * (2 * (l : ℝ) + 1)) ≤
      (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) := by
    unfold tangentialLambda
    calc (l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) / ((d : ℝ) * (2 * (l : ℝ) + 1))
        = ((l : ℝ) / (2 * (l : ℝ) + 1)) * (((l : ℝ) + (d : ℝ) - 2) / (d : ℝ)) := by
            field_simp [ne_of_gt hd_pos, ne_of_gt (by positivity : (0 : ℝ) < 2 * (l : ℝ) + 1)]
            left; ring
      _ ≤ (1 / 2 : ℝ) * (((l : ℝ) + (d : ℝ) - 2) / (d : ℝ)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) := by gcongr
  calc (tangentialLambda d l / (d : ℝ)) *
          ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l)
      ≤ (tangentialLambda d l / (d : ℝ)) *
          (((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) / (2 * (l : ℝ) + 1)) := h1
    _ = (tangentialLambda d l / ((d : ℝ) * (2 * (l : ℝ) + 1))) *
          ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) := by
          field_simp [ne_of_gt hd_pos, ne_of_gt (by positivity : (0 : ℝ) < 2 * (l : ℝ) + 1)]
          left; ring
    _ ≤ (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) *
          ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) := by gcongr

/-- Uniform tangential coefficient bound: for `d ≥ 2` and `l ≥ 1`,
`(Λ_l / d) * ∫_{1/2}^{d/(d+1)} ρ^(2l) dρ ≤ 1`. -/
theorem tangential_coeff_bound {d l : ℕ} (hd : 2 ≤ d) (hl : 1 ≤ l) :
    (tangentialLambda d l / (d : ℝ)) *
        ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l) ≤ 1 := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  calc (tangentialLambda d l / (d : ℝ)) *
          ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), ρ ^ (2 * l)
      ≤ (1 / 2 : ℝ) * (1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1) :=
        tangential_coeff_bound_sharp hd hl
    _ = (1 / 2 : ℝ) * ((1 + (l : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ (2 * l + 1)) := by
        ring
    _ ≤ (1 / 2 : ℝ) * 1 := by
        gcongr
        exact one_add_div_mul_pow_le_one hd1
    _ ≤ 1 := by norm_num

/-- Exact evaluation of the radial log integral `∫_{1/2}^{d/(d+1)} (1 - ρ)⁻¹ dρ = log((d+1)/2)`. -/
theorem integral_one_sub_rho_inv {d : ℕ} (hd : 2 ≤ d) :
    ∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), (1 - ρ)⁻¹ =
      Real.log (((d : ℝ) + 1) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsub : ∀ ρ ∈ Set.uIcc (1 / 2 : ℝ) ((d : ℝ) / ((d : ℝ) + 1)), 1 - ρ ≠ 0 := by
    intro ρ hρ
    have hle_end : (1 / 2 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hd1_pos]
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    rw [Set.uIcc_of_le hle_end] at hρ
    have : (d : ℝ) / ((d : ℝ) + 1) < 1 := (div_lt_one hd1_pos).mpr (by linarith)
    linarith [hρ.2]
  have hderiv : ∀ ρ ∈ Set.uIcc (1 / 2 : ℝ) ((d : ℝ) / ((d : ℝ) + 1)),
      HasDerivAt (fun x => -Real.log (1 - x)) (1 - ρ)⁻¹ ρ := by
    intro ρ hρ
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) ρ := by
      simpa using (hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - ρ)) ρ :=
      h1.log (hsub ρ hρ)
    simpa [neg_div] using h2.neg
  have hcont : ContinuousOn (fun ρ : ℝ => (1 - ρ)⁻¹)
      (Set.uIcc (1 / 2 : ℝ) ((d : ℝ) / ((d : ℝ) + 1))) := by
    intro ρ hρ
    exact (continuousAt_const.sub continuousAt_id).inv₀ (hsub ρ hρ) |>.continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have h1 : 1 - (d : ℝ) / ((d : ℝ) + 1) = ((d : ℝ) + 1)⁻¹ := by field_simp
  have h2 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, h2, Real.log_inv, Real.log_inv, neg_neg, neg_neg,
      Real.log_div (ne_of_gt hd1_pos) (by norm_num)]

/-- Upper bound `log((d+1)/2) ≤ log(d+2)` for all `d : ℕ`. -/
theorem log_half_succ_le_log_add_two (d : ℕ) :
    Real.log (((d : ℝ) + 1) / 2) ≤ Real.log ((d : ℝ) + 2) := by
  apply Real.log_le_log
  · positivity
  · linarith

end
end R248.ActualSphereScalar
