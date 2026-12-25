import Mathlib

open Real MeasureTheory intervalIntegral

namespace R248.Spherical

/-! ### Section 2: Spherical potentials and the beta mixture change of variables -/

/-- The denominator `D_ρ(t) = 1 - 2 ρ t + ρ²` appearing in the spherical Poisson
and potential kernels. -/
noncomputable def D_rho (ρ t : ℝ) : ℝ := 1 - 2 * ρ * t + ρ ^ 2

/-- The beta-integral substitution `z(v) = (1 - v)(1 - ρ² v) / v`. -/
noncomputable def z_sub (ρ v : ℝ) : ℝ := (1 - v) * (1 - ρ ^ 2 * v) / v

/-- Expanded form of `z_sub`: `z(v) = v⁻¹ - (1 + ρ²) + ρ² v`. -/
lemma z_sub_eq_expanded {ρ v : ℝ} (hv : v ≠ 0) :
    z_sub ρ v = v⁻¹ - (1 + ρ ^ 2) + ρ ^ 2 * v := by
  unfold z_sub
  field_simp [hv]
  ring

/-- Key algebraic identity in Eq. (2.1): `D_ρ(t) + z(v) = D_{ρ v}(t) / v`. -/
theorem D_rho_add_z_sub {ρ t v : ℝ} (hv : v ≠ 0) :
    D_rho ρ t + z_sub ρ v = D_rho (ρ * v) t / v := by
  unfold D_rho z_sub
  field_simp [hv]
  ring

/-- Derivative of the substitution `z(v)`: `dz/dv = -(1 - ρ² v²) / v²`. -/
theorem hasDerivAt_z_sub {ρ v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (z_sub ρ) (-(1 - ρ ^ 2 * v ^ 2) / v ^ 2) v := by
  have heq : z_sub ρ =ᶠ[nhds v] fun x => x⁻¹ - (1 + ρ ^ 2) + ρ ^ 2 * x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hv] with x hx
    exact z_sub_eq_expanded hx
  have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv
  have h2 : HasDerivAt (fun _ : ℝ => (1 + ρ ^ 2 : ℝ)) 0 v := hasDerivAt_const v _
  have h3 : HasDerivAt (fun x : ℝ => ρ ^ 2 * x) (ρ ^ 2 * 1) v :=
    (hasDerivAt_id v).const_mul (ρ ^ 2)
  have h := (h1.sub h2).add h3
  have hval : -(v ^ 2)⁻¹ - 0 + ρ ^ 2 * 1 = -(1 - ρ ^ 2 * v ^ 2) / v ^ 2 := by
    field_simp [hv]
    ring
  rw [hval] at h
  exact h.congr_of_eventuallyEq heq

/-- Positivity of `z(v)` for `0 ≤ ρ < 1` and `0 < v < 1`. -/
lemma z_sub_pos {ρ v : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < z_sub ρ v := by
  unfold z_sub
  have h1 : 0 < 1 - v := sub_pos.mpr hv1
  have h2 : ρ ^ 2 * v < 1 := by
    have : ρ ^ 2 < 1 := by nlinarith
    nlinarith
  have h3 : 0 < 1 - ρ ^ 2 * v := sub_pos.mpr h2
  positivity

/-- Positivity of `D_ρ(t)` for `0 ≤ ρ < 1` and `-1 ≤ t ≤ 1`. -/
lemma D_rho_pos {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : |t| ≤ 1) :
    0 < D_rho ρ t := by
  unfold D_rho
  have ht1 : t ≤ 1 := (abs_le.mp ht).2
  have h : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * t + ρ ^ 2 := by nlinarith
  have hpos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  linarith

/-- Exact integrand factorization for the beta mixture identity (Eq. 2.1):
`z^(-1/2) * |dz/dv| / (D_ρ + z)^(d/2)`
`= v^((d-3)/2) * (1 - v)^(-1/2) / √(1 - ρ² v) * ((1 - (ρ v)²) / D_{ρ v}^(d/2))`. -/
theorem mixture_integrand_factorization {ρ t v d : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hv0 : 0 < v) (hv1 : v < 1) (ht : |t| ≤ 1) :
    (z_sub ρ v) ^ (-(1 / 2 : ℝ)) * |-(1 - ρ ^ 2 * v ^ 2) / v ^ 2| /
        (D_rho ρ t + z_sub ρ v) ^ (d / 2) =
      v ^ ((d - 3) / 2) * (1 - v) ^ (-(1 / 2 : ℝ)) / Real.sqrt (1 - ρ ^ 2 * v) *
        ((1 - (ρ * v) ^ 2) / (D_rho (ρ * v) t) ^ (d / 2)) := by
  have hvne : v ≠ 0 := ne_of_gt hv0
  have h1mv : 0 < 1 - v := sub_pos.mpr hv1
  have hρsq : ρ ^ 2 < 1 := by nlinarith
  have h1mrv : 0 < 1 - ρ ^ 2 * v := by nlinarith
  have h1mrv2 : 0 < 1 - ρ ^ 2 * v ^ 2 := by
    have hv2 : v ^ 2 < 1 := by nlinarith
    nlinarith
  have hρv0 : 0 ≤ ρ * v := mul_nonneg hρ0 (le_of_lt hv0)
  have hρv1 : ρ * v < 1 := by nlinarith
  have hDpv : 0 < D_rho (ρ * v) t := D_rho_pos hρv0 hρv1 ht
  -- Rewrite |dz/dv|
  have habs : |-(1 - ρ ^ 2 * v ^ 2) / v ^ 2| = (1 - ρ ^ 2 * v ^ 2) / v ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos h1mrv2, abs_of_pos (sq_pos_of_pos hv0)]
  -- Rewrite z^(-1/2)
  have hz_rpow : (z_sub ρ v) ^ (-(1 / 2 : ℝ)) =
      (1 - v) ^ (-(1 / 2 : ℝ)) * (1 - ρ ^ 2 * v) ^ (-(1 / 2 : ℝ)) * v ^ (1 / 2 : ℝ) := by
    unfold z_sub
    rw [Real.div_rpow (mul_nonneg (le_of_lt h1mv) (le_of_lt h1mrv)) (le_of_lt hv0),
        Real.mul_rpow (le_of_lt h1mv) (le_of_lt h1mrv),
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hv0)]
    norm_num
  -- Rewrite (D_ρ + z)^(d/2)
  have hD_add_rpow : (D_rho ρ t + z_sub ρ v) ^ (d / 2) =
      (D_rho (ρ * v) t) ^ (d / 2) / v ^ (d / 2) := by
    rw [D_rho_add_z_sub hvne, Real.div_rpow (le_of_lt hDpv) (le_of_lt hv0)]
  -- Rewrite 1 / sqrt(1 - ρ² v)
  have hsqrt : (1 - ρ ^ 2 * v) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - ρ ^ 2 * v))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt h1mrv)]
  -- Combine powers of v: v^(1/2) * v^(-2) * v^(d/2) = v^((d-3)/2)
  have hv_pow : v ^ (1 / 2 : ℝ) / v ^ 2 * v ^ (d / 2) = v ^ ((d - 3) / 2) := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_sub hv0, ← Real.rpow_add hv0]
    congr 1
    push_cast
    ring
  rw [habs, hz_rpow, hD_add_rpow, hsqrt]
  have hmul_sq : (ρ * v) ^ 2 = ρ ^ 2 * v ^ 2 := by ring
  rw [hmul_sq]
  have h1 : (1 - v) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (1 - ρ ^ 2 * v))⁻¹ * v ^ (1 / 2 : ℝ) *
      ((1 - ρ ^ 2 * v ^ 2) / v ^ 2) / ((D_rho (ρ * v) t) ^ (d / 2) / v ^ (d / 2)) =
      (v ^ (1 / 2 : ℝ) / v ^ 2 * v ^ (d / 2)) * (1 - v) ^ (-(1 / 2 : ℝ)) /
        Real.sqrt (1 - ρ ^ 2 * v) *
        ((1 - ρ ^ 2 * v ^ 2) / (D_rho (ρ * v) t) ^ (d / 2)) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr h1mrv), ne_of_gt (Real.rpow_pos_of_pos hDpv _),
                ne_of_gt (Real.rpow_pos_of_pos hv0 _), hvne]
    ring
  rw [h1, hv_pow]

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

end R248.Spherical
