import Mathlib

open Real MeasureTheory intervalIntegral

namespace R248.HeatCube

/-! ### Section 3: Interval heat boundary and posterior variance bound -/

/-- Posterior variance upper bound from Section 3:
`Var(Y | X = x) = 2 t (1 - ((1 - m) ν(1) + (1 + m) ν(-1))) ≤ 2 t`
when `-1 < m < 1` and `ν(±1) ≥ 0`. -/
theorem posterior_variance_le {t m ν_pos ν_neg : ℝ}
    (ht : 0 < t) (hm1 : -1 < m) (hm2 : m < 1)
    (hνp : 0 ≤ ν_pos) (hνn : 0 ≤ ν_neg) :
    2 * t * (1 - ((1 - m) * ν_pos + (1 + m) * ν_neg)) ≤ 2 * t := by
  have hbdry : 0 ≤ (1 - m) * ν_pos + (1 + m) * ν_neg := by
    have h1 : 0 < 1 - m := sub_pos.mpr hm2
    have h2 : 0 < 1 + m := by linarith
    positivity
  nlinarith

/-- Nonnegativity of `κ_t = 1/(2t) - Var(Y | X = x)/(4t²)` whenever `Var(Y | X = x) ≤ 2t`. -/
theorem kappa_nonneg_of_var_le {t varY : ℝ} (ht : 0 < t) (hvar : varY ≤ 2 * t) :
    0 ≤ 1 / (2 * t) - varY / (4 * t ^ 2) := by
  have h : 1 / (2 * t) - varY / (4 * t ^ 2) = (2 * t - varY) / (4 * t ^ 2) := by
    field_simp [ne_of_gt ht]
    ring
  rw [h]
  exact div_nonneg (sub_nonneg.mpr hvar) (by positivity)

/-- Combined posterior variance bound: `κ_t(x) ≥ 0` directly from `-1 < m < 1` and `ν(±1) ≥ 0`. -/
theorem kappa_nonneg {t m ν_pos ν_neg : ℝ}
    (ht : 0 < t) (hm1 : -1 < m) (hm2 : m < 1)
    (hνp : 0 ≤ ν_pos) (hνn : 0 ≤ ν_neg) :
    0 ≤ 1 / (2 * t) - (2 * t * (1 - ((1 - m) * ν_pos + (1 + m) * ν_neg))) / (4 * t ^ 2) :=
  kappa_nonneg_of_var_le ht (posterior_variance_le ht hm1 hm2 hνp hνn)

/-! ### Section 4: Commutator / weighted divergence algebraic identity (Eq. 4.1) -/

/-- Weighted adjoint operator `L_i h = -∂_i h - (∂_i log w_t) * h` for a separable
weight `log w_t(x) = ∑ j, φ_j(x_j)`. Here `d_i` represents `∂_i` and `φ'` represents `∂_i φ_i`. -/
def adjointOp {d : ℕ} (partDeriv : Fin d → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (φ' : Fin d → ℝ → ℝ) (i : Fin d) (h : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -partDeriv i h x - φ' i (x i) * h x

/-- Algebraic commutator identity (Eq. 4.1):
for commuting partial derivatives `∂_j ∂_i h = ∂_i ∂_j h` and a separable weight
`∂_j (φ'_i(x_i)) = δ_{ij} φ''_j(x_j)` with `κ_j = -φ''_j`,
we have `∂_j (L_i h) = L_i (∂_j h) + δ_{ij} κ_j(x_j) h`. -/
theorem commutator_identity {d : ℕ}
    (partDeriv : Fin d → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ)
    (φ' φ'' : Fin d → ℝ → ℝ)
    (h : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ)
    (i j : Fin d)
    (hneg : partDeriv j (fun y => -partDeriv i h y) x = -partDeriv j (partDeriv i h) x)
    (hsub : partDeriv j (fun y => -partDeriv i h y - φ' i (y i) * h y) x =
      partDeriv j (fun y => -partDeriv i h y) x - partDeriv j (fun y => φ' i (y i) * h y) x)
    (hmul : partDeriv j (fun y => φ' i (y i) * h y) x =
      partDeriv j (fun y => φ' i (y i)) x * h x + φ' i (x i) * partDeriv j h x)
    (hcomm : partDeriv j (partDeriv i h) x = partDeriv i (partDeriv j h) x)
    (hsep : partDeriv j (fun y => φ' i (y i)) x = if i = j then φ'' j (x j) else 0) :
    partDeriv j (adjointOp partDeriv φ' i h) x =
      adjointOp partDeriv φ' i (partDeriv j h) x +
        if i = j then (-φ'' j (x j)) * h x else 0 := by
  unfold adjointOp
  rw [hsub, hneg, hmul, hcomm, hsep]
  split_ifs <;> ring

/-- 1D instantiation of the commutator identity using Mathlib's `deriv`:
for `L h = -h' - φ' * h`, `(L h)' = L (h') + (-φ'') * h`. -/
theorem commutator_identity_1d {φ' h : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ' x)
    (hh : DifferentiableAt ℝ h x)
    (hh' : DifferentiableAt ℝ (deriv h) x) :
    deriv (fun y => -deriv h y - φ' y * h y) x =
      (-deriv (deriv h) x - φ' x * deriv h x) + (-deriv φ' x) * h x := by
  have h1 : HasDerivAt (fun y => -deriv h y) (-deriv (deriv h) x) x :=
    hh'.hasDerivAt.neg
  have h2 : HasDerivAt (fun y => φ' y * h y) (deriv φ' x * h x + φ' x * deriv h x) x :=
    hφ.hasDerivAt.mul hh.hasDerivAt
  have h3 := h1.sub h2
  rw [h3.deriv]
  ring

/-! ### Section 4: Small-time Gaussian tail integral, mid-time log cost, large-time tail -/

/-- Change of variables `u = c / (d² t)` in the small-time Gaussian tail integral:
`√d * ∫ t in Ioo 0 (d^(-3)), exp(-c / (d² t)) / t = √d * ∫ u in Ioi (c * d), exp(-u) / u`. -/
theorem small_time_gaussian_cov {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Real.sqrt d * ∫ t in Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ))),
        Real.exp (-c / (d ^ 2 * t)) / t =
      Real.sqrt d * ∫ u in Set.Ioi (c * d), Real.exp (-u) / u := by
  congr 1
  have hcd : 0 < c * d := mul_pos hc hd
  -- Use `u = c / (d² t)` via `integral_image_eq_integral_abs_deriv_smul`
  let α : ℝ := c / d ^ 2
  have hα : 0 < α := by positivity
  have hbd : α * (d ^ (-(3 : ℝ)))⁻¹ = c * d := by
    change (c / d ^ 2) * (d ^ (-(3 : ℝ)))⁻¹ = c * d
    rw [← Real.rpow_neg (le_of_lt hd), neg_neg]
    have hd3 : d ^ (3 : ℝ) = d ^ 3 := by exact_mod_cast Real.rpow_natCast d 3
    rw [hd3]
    field_simp [ne_of_gt hd]
    ring
  -- Map `t ↦ (c / d²) / t` from `Ioo 0 (d^(-3))` to `Ioi (c * d)` using `integral_image_eq_integral_abs_deriv_smul`
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ))),
      HasDerivWithinAt (fun x : ℝ => α / x) (-α / t ^ 2) (Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ)))) t := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt ht.1
    have h := (hasDerivAt_inv htne).const_mul α
    have heq : (fun x : ℝ => α * x⁻¹) = fun x : ℝ => α / x := by ext x; ring
    rw [heq] at h
    convert h.hasDerivWithinAt using 1
    field_simp [htne]
  have hinj : Set.InjOn (fun x : ℝ => α / x) (Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ)))) := by
    intro x hx y hy hxy
    have hxne : x ≠ 0 := ne_of_gt hx.1
    have hyne : y ≠ 0 := ne_of_gt hy.1
    have hαne : α ≠ 0 := ne_of_gt hα
    have hmul : α * y = α * x := by
      have h1 : α / x * (x * y) = α / y * (x * y) := congrArg (· * (x * y)) hxy
      have hl : α / x * (x * y) = α * y := by field_simp [hxne]; ring
      have hr : α / y * (x * y) = α * x := by field_simp [hyne]; ring
      linarith
    exact (mul_left_cancel₀ hαne hmul).symm
  have himg : (fun x : ℝ => α / x) '' Set.Ioo (0 : ℝ) (d ^ (-(3 : ℝ))) = Set.Ioi (c * d) := by
    ext u
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [Set.mem_Ioi]
      have h1 : α / d ^ (-(3 : ℝ)) < α / t :=
        div_lt_div_of_pos_left hα ht0 ht1
      calc c * d = α * (d ^ (-(3 : ℝ)))⁻¹ := hbd.symm
        _ = α / d ^ (-(3 : ℝ)) := by ring
        _ < α / t := h1
    · intro hu
      simp only [Set.mem_Ioi] at hu
      have hu0 : 0 < u := lt_trans hcd hu
      refine ⟨α / u, ⟨div_pos hα hu0, ?_⟩, ?_⟩
      · have h1 : α / u < α / (c * d) := div_lt_div_of_pos_left hα hcd hu
        have h2 : α / (c * d) = d ^ (-(3 : ℝ)) := by
          have : d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ := by
            rw [Real.rpow_neg (le_of_lt hd)]
            congr 1
            exact_mod_cast Real.rpow_natCast d 3
          rw [this]
          change (c / d ^ 2) / (c * d) = (d ^ 3)⁻¹
          field_simp [ne_of_gt hc, ne_of_gt hd]
          ring
        linarith
      · field_simp [ne_of_gt hα, ne_of_gt hu0]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun u : ℝ => Real.exp (-u) / u)
  rw [himg] at hcov
  rw [hcov]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 : 0 < t := ht.1
  have htne : t ≠ 0 := ne_of_gt ht0
  simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hα, abs_of_pos (sq_pos_of_pos ht0)]
  rw [show -(α / t) = -c / (d ^ 2 * t) by change -(c / d ^ 2 / t) = _; ring]
  field_simp [htne, ne_of_gt hα]
  ring

/-- Small-time Gaussian tail upper bound:
`√d * ∫ u in Ioi (c * d), exp(-u) / u ≤ (c * √d)⁻¹ * exp(-c * d)` for `c > 0`, `d > 0`. -/
theorem small_time_gaussian_bound {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Real.sqrt d * ∫ u in Set.Ioi (c * d), Real.exp (-u) / u ≤
      (c * Real.sqrt d)⁻¹ * Real.exp (-(c * d)) := by
  have hcd : 0 < c * d := mul_pos hc hd
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi (c * d)) := by
    have h := integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (c * d)
    simpa using h
  have hbound : ∫ u in Set.Ioi (c * d), Real.exp (-u) / u ≤
      (c * d)⁻¹ * ∫ u in Set.Ioi (c * d), Real.exp (-u) := by
    rw [← MeasureTheory.integral_const_mul]
    have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u) / u)
        (volume.restrict (Set.Ioi (c * d))) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.div
        continuousOn_id (fun u hu => ne_of_gt (lt_trans hcd hu))).aestronglyMeasurable measurableSet_Ioi
    have hle : ∀ u ∈ Set.Ioi (c * d), Real.exp (-u) / u ≤ (c * d)⁻¹ * Real.exp (-u) := by
      intro u hu
      have hu_gt : c * d < u := hu
      have hu0 : 0 < u := lt_trans hcd hu_gt
      have hinv_le : u⁻¹ ≤ (c * d)⁻¹ := by
        have h : u⁻¹ * u ≤ (c * d)⁻¹ * u := by
          rw [inv_mul_cancel₀ (ne_of_gt hu0)]
          calc (1 : ℝ) = (c * d)⁻¹ * (c * d) := (inv_mul_cancel₀ (ne_of_gt hcd)).symm
            _ ≤ (c * d)⁻¹ * u := mul_le_mul_of_nonneg_left (le_of_lt hu_gt) (by positivity)
        exact le_of_mul_le_mul_right h hu0
      calc Real.exp (-u) / u
          = u⁻¹ * Real.exp (-u) := by ring
        _ ≤ (c * d)⁻¹ * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hinv_le (Real.exp_nonneg _)
    have hint_lhs : IntegrableOn (fun u : ℝ => Real.exp (-u) / u) (Set.Ioi (c * d)) := by
      refine (hint_exp.const_mul (c * d)⁻¹).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := lt_trans hcd hu
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (le_of_lt hu0))]
      exact hle u hu
    exact MeasureTheory.setIntegral_mono_on hint_lhs (hint_exp.const_mul (c * d)⁻¹)
      measurableSet_Ioi hle
  have heval : ∫ u in Set.Ioi (c * d), Real.exp (-u) = Real.exp (-(c * d)) := by
    have h := integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) (c * d)
    simpa using h
  rw [heval] at hbound
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  calc Real.sqrt d * ∫ u in Set.Ioi (c * d), Real.exp (-u) / u
      ≤ Real.sqrt d * ((c * d)⁻¹ * Real.exp (-(c * d))) := by gcongr
    _ = (c * Real.sqrt d)⁻¹ * Real.exp (-(c * d)) := by
        have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd)
        field_simp [ne_of_gt hc, ne_of_gt hsd]
        rw [mul_comm (Real.sqrt d) (Real.exp _), mul_assoc, mul_left_comm (Real.sqrt d) c, hsq]

/-- Mid-time Cauchy–Schwarz cost: `∫_{d^(-3)}^1 t⁻¹ dt = 3 * log d` for `d ≥ 1`. -/
theorem mid_time_log_integral {d : ℝ} (hd : 1 ≤ d) :
    ∫ t in d ^ (-(3 : ℝ))..1, t⁻¹ = 3 * Real.log d := by
  have hd_pos : 0 < d := by linarith
  have hlow_pos : 0 < d ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  have hlow_le : d ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd (by norm_num)
  have h0_not : (0 : ℝ) ∉ Set.uIcc (d ^ (-(3 : ℝ))) 1 := by
    rw [Set.uIcc_of_le hlow_le]
    intro h
    linarith [h.1]
  rw [integral_inv h0_not, one_div, Real.log_inv, Real.log_rpow hd_pos]
  ring

/-- Mid-time Cauchy–Schwarz square-root cost bound: `√(3 * log d) ≤ √(3 * log (d + 2))`. -/
theorem mid_time_sqrt_log_le {d : ℝ} (hd : 1 ≤ d) :
    Real.sqrt (3 * Real.log d) ≤ Real.sqrt (3 * Real.log (d + 2)) := by
  apply Real.sqrt_le_sqrt
  gcongr
  linarith

/-- Large-time integrable tail: `∫_1^∞ t^(-3/2) dt = 2`. -/
theorem large_time_tail_integral :
    ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) = 2 := by
  rw [integral_Ioi_rpow_of_lt (show (-(3 / 2 : ℝ)) < -1 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
  norm_num

end R248.HeatCube
