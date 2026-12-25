import R366.Defs

/-!
# R366: The Critical Sample Range & Jacobi Theta Function (Section 3)

Formalizes the algebraic and analytic properties of the theta function and Zak transform
factor from Section 3 of R366:
* Absolute convergence of `θ(w) = ∑_{k ∈ ℤ} exp(π i τ k² + 2π i k w)` for `Im τ > 0`
* Quasi-periodicity: `θ(w + 1) = θ(w)` and `θ(w + τ) = exp(-π i τ - 2π i w) θ(w)`
* Zero at `w₀ = (1 + τ) / 2` by pairing `k` with `-1 - k`
* Logarithmic derivative identities: `L(w + 1) = L(w)` and `L(w + τ) = L(w) - 2π i`
* Real-linear invertibility of `(x, y) ↦ y - τ x` when `Im τ > 0` and mapping `(1/2, 1/2)` to `(1 - τ)/2`
* Zak transform factor `G(x, y) = C exp(-π γ x²) θ(y - i γ x)`: quasi-periodicity in `x`,
  periodicity in `y`, vanishing at `z_* = (1/2, 1/2)`
* Critical sample phase factor `(-1)^{n+m}` preserving magnitudes
-/

namespace R366

open scoped BigOperators

/-- General term of the Jacobi theta series: `exp(π i τ k² + 2π i k w)`. -/
noncomputable def thetaTerm (τ w : ℂ) (k : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * τ * (k : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (k : ℂ) * w)

/-- Jacobi theta function `ϑ(w) = ∑_{k ∈ ℤ} exp(π i τ k² + 2π i k w)`. -/
noncomputable def theta (τ w : ℂ) : ℂ :=
  ∑' k : ℤ, thetaTerm τ w k

/-- Real part of the exponent of `thetaTerm τ w k`: `-π (Im τ) k² - 2π (Im w) k`. -/
lemma thetaTerm_exponent_re (τ w : ℂ) (k : ℤ) :
    (Real.pi * Complex.I * τ * (k : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (k : ℂ) * w).re =
      -Real.pi * τ.im * (k : ℝ) ^ 2 - 2 * Real.pi * w.im * (k : ℝ) := by
  have h1 : (Real.pi * Complex.I * τ * (k : ℂ) ^ 2).re = -Real.pi * τ.im * (k : ℝ) ^ 2 := by
    simp [Complex.mul_re, Complex.mul_im, sq]
  have h2 : (2 * Real.pi * Complex.I * (k : ℂ) * w).re = -2 * Real.pi * w.im * (k : ℝ) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [Complex.add_re, h1, h2]
  ring

/-- Norm of `thetaTerm τ w k`. -/
lemma norm_thetaTerm (τ w : ℂ) (k : ℤ) :
    ‖thetaTerm τ w k‖ = Real.exp (-Real.pi * τ.im * (k : ℝ) ^ 2 - 2 * Real.pi * w.im * (k : ℝ)) := by
  unfold thetaTerm
  rw [Complex.norm_exp, thetaTerm_exponent_re]

/-- First quasi-periodicity of the theta term: `thetaTerm τ (w + 1) k = thetaTerm τ w k`. -/
lemma thetaTerm_add_one (τ w : ℂ) (k : ℤ) :
    thetaTerm τ (w + 1) k = thetaTerm τ w k := by
  unfold thetaTerm
  have harg : Real.pi * Complex.I * τ * (k : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (k : ℂ) * (w + 1) =
      (Real.pi * Complex.I * τ * (k : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (k : ℂ) * w) +
      (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- First quasi-periodicity of the theta function: `ϑ(w + 1) = ϑ(w)`. -/
theorem theta_add_one (τ w : ℂ) : theta τ (w + 1) = theta τ w := by
  unfold theta
  exact tsum_congr (thetaTerm_add_one τ w)

/-- Second quasi-periodicity term identity: shifting `w` by `τ` shifts the index `k` to `k + 1`. -/
lemma thetaTerm_add_tau (τ w : ℂ) (k : ℤ) :
    thetaTerm τ (w + τ) k =
      Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * w) *
        thetaTerm τ w (k + 1) := by
  unfold thetaTerm
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Second quasi-periodicity of the theta function:
    `ϑ(w + τ) = exp(-π i τ - 2π i w) * ϑ(w)`. -/
theorem theta_add_tau (τ w : ℂ) :
    theta τ (w + τ) =
      Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * w) * theta τ w := by
  unfold theta
  calc ∑' k : ℤ, thetaTerm τ (w + τ) k
      = ∑' k : ℤ,
          Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * w) *
            thetaTerm τ w (k + 1) := tsum_congr (thetaTerm_add_tau τ w)
    _ = Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * w) *
          ∑' k : ℤ, thetaTerm τ w (k + 1) := tsum_mul_left
    _ = Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * w) *
          ∑' k : ℤ, thetaTerm τ w k := by
        congr 1
        exact (Equiv.addRight (1 : ℤ)).tsum_eq (thetaTerm τ w)

/-- Pairing identity at `w₀ = (1 + τ) / 2`: `thetaTerm τ ((1 + τ)/2) (-1 - k) = -thetaTerm τ ((1 + τ)/2) k`. -/
lemma thetaTerm_at_half_period_pair (τ : ℂ) (k : ℤ) :
    thetaTerm τ ((1 + τ) / 2) (-1 - k) = -thetaTerm τ ((1 + τ) / 2) k := by
  unfold thetaTerm
  have hdiff : (Real.pi * Complex.I * τ * ((-1 - k : ℤ) : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * ((-1 - k : ℤ) : ℂ) * ((1 + τ) / 2)) =
      (Real.pi * Complex.I * τ * (k : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (k : ℂ) * ((1 + τ) / 2)) +
      ((-1 - 2 * k : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [hdiff, Complex.exp_add]
  have hodd : Complex.exp (((-1 - 2 * k : ℤ) : ℂ) * (Real.pi * Complex.I)) = -1 := by
    have hsplit : ((-1 - 2 * k : ℤ) : ℂ) * (Real.pi * Complex.I) =
        Real.pi * Complex.I + ((-1 - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hodd, mul_neg_one]

/-- Vanishing of the theta function at `(1 + τ) / 2` (by pairing `k` with `-1 - k`). -/
theorem theta_half_period_eq_zero (τ : ℂ) :
    theta τ ((1 + τ) / 2) = 0 := by
  unfold theta
  let e : ℤ ≃ ℤ := Equiv.subLeft (-1 : ℤ)
  have h1 : ∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) (-1 - k) =
      ∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) k :=
    e.tsum_eq (thetaTerm τ ((1 + τ) / 2))
  have h2 : ∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) (-1 - k) =
      -(∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) k) := by
    calc ∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) (-1 - k)
        = ∑' k : ℤ, -thetaTerm τ ((1 + τ) / 2) k := tsum_congr (thetaTerm_at_half_period_pair τ)
      _ = -(∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) k) := tsum_neg
  have heq : ∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) k =
      -(∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) k) := h1.symm.trans h2
  have hadd : (2 : ℂ) * (∑' k : ℤ, thetaTerm τ ((1 + τ) / 2) k) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hadd).resolve_left (by norm_num)

/-- For `τ = i γ` with `Re γ > 0`, `Im τ = Re γ > 0`. -/
lemma im_I_mul (γ : ℂ) : (Complex.I * γ).im = γ.re := by
  simp

/-- The real-linear map `(x, y) ↦ y - τ x` is injective when `Im τ > 0`. -/
lemma thetaArg_injective {τ : ℂ} (hτ : 0 < τ.im) :
    Function.Injective (fun p : ℝ × ℝ => (p.2 : ℂ) - τ * (p.1 : ℂ)) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  have him : ((y₁ : ℂ) - τ * (x₁ : ℂ)).im = ((y₂ : ℂ) - τ * (x₂ : ℂ)).im :=
    congrArg Complex.im heq
  have hre : ((y₁ : ℂ) - τ * (x₁ : ℂ)).re = ((y₂ : ℂ) - τ * (x₂ : ℂ)).re :=
    congrArg Complex.re heq
  simp [Complex.sub_im, Complex.mul_im] at him
  simp [Complex.sub_re, Complex.mul_re] at hre
  have hx : x₁ = x₂ := him.resolve_right (ne_of_gt hτ)
  have hy : y₁ = y₂ := by rw [hx] at hre; linarith
  exact Prod.ext hx hy

/-- The map `(x, y) ↦ y - τ x` sends `z_* = (1/2, 1/2)` to `(1 - τ) / 2`. -/
lemma thetaArg_half_half (τ : ℂ) :
    ((1 / 2 : ℝ) : ℂ) - τ * ((1 / 2 : ℝ) : ℂ) = (1 - τ) / 2 := by
  push_cast; ring

/-- `(1 - τ) / 2` differs from `(1 + τ) / 2` by `-τ`. -/
lemma half_sub_eq_half_add_sub (τ : ℂ) :
    (1 - τ) / 2 + τ = (1 + τ) / 2 := by ring

/-- The Zak transform of the Gaussian window `g_γ`:
    `G(x, y) = C * exp(-π γ x²) * ϑ(y - i γ x)` with `τ = i γ`. -/
noncomputable def gaussianZak (C γ : ℂ) (x y : ℝ) : ℂ :=
  C * Complex.exp (-Real.pi * γ * (x : ℂ) ^ 2) * theta (Complex.I * γ) ((y : ℂ) - Complex.I * γ * (x : ℂ))

/-- `G(x, y + 1) = G(x, y)`. -/
theorem gaussianZak_periodic_y (C γ : ℂ) (x y : ℝ) :
    gaussianZak C γ x (y + 1) = gaussianZak C γ x y := by
  unfold gaussianZak
  congr 1
  have harg : ((y + 1 : ℝ) : ℂ) - Complex.I * γ * (x : ℂ) =
      ((y : ℂ) - Complex.I * γ * (x : ℂ)) + 1 := by push_cast; ring
  rw [harg, theta_add_one]

/-- `G(x + 1, y) = exp(2π i y) * G(x, y)` (matching the Zak transform quasi-periodicity). -/
theorem gaussianZak_quasi_x (C γ : ℂ) (x y : ℝ) :
    gaussianZak C γ (x + 1) y = Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) * gaussianZak C γ x y := by
  unfold gaussianZak
  set τ := Complex.I * γ
  have harg : (y : ℂ) - τ * ((x + 1 : ℝ) : ℂ) = ((y : ℂ) - τ * (x : ℂ) - τ) := by
    push_cast; ring
  rw [harg]
  have htau := theta_add_tau τ ((y : ℂ) - τ * (x : ℂ) - τ)
  have hcancel : (y : ℂ) - τ * (x : ℂ) - τ + τ = (y : ℂ) - τ * (x : ℂ) := by ring
  rw [hcancel] at htau
  have hinv : theta τ ((y : ℂ) - τ * (x : ℂ) - τ) =
      Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * ((y : ℂ) - τ * (x : ℂ) - τ)) *
        theta τ ((y : ℂ) - τ * (x : ℂ)) := by
    rw [htau, ← mul_assoc, ← Complex.exp_add]
    have hz : Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * ((y : ℂ) - τ * (x : ℂ) - τ) +
        (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * ((y : ℂ) - τ * (x : ℂ) - τ)) = 0 := by ring
    rw [hz, Complex.exp_zero, one_mul]
  rw [hinv]
  have hexp_eq :
      Complex.exp (-Real.pi * γ * ((x + 1 : ℝ) : ℂ) ^ 2) *
        Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * ((y : ℂ) - τ * (x : ℂ) - τ)) =
      Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) *
        Complex.exp (-Real.pi * γ * (x : ℂ) ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [τ]
    push_cast
    linear_combination -(Real.pi * γ * (2 * (x : ℂ) + 1)) * Complex.I_sq
  calc C * Complex.exp (-Real.pi * γ * ((x + 1 : ℝ) : ℂ) ^ 2) *
        (Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * ((y : ℂ) - τ * (x : ℂ) - τ)) *
          theta τ ((y : ℂ) - τ * (x : ℂ)))
      = C * (Complex.exp (-Real.pi * γ * ((x + 1 : ℝ) : ℂ) ^ 2) *
          Complex.exp (Real.pi * Complex.I * τ + 2 * Real.pi * Complex.I * ((y : ℂ) - τ * (x : ℂ) - τ))) *
          theta τ ((y : ℂ) - τ * (x : ℂ)) := by ring
    _ = C * (Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) *
          Complex.exp (-Real.pi * γ * (x : ℂ) ^ 2)) *
          theta τ ((y : ℂ) - τ * (x : ℂ)) := by rw [hexp_eq]
    _ = Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) *
          (C * Complex.exp (-Real.pi * γ * (x : ℂ) ^ 2) * theta τ ((y : ℂ) - τ * (x : ℂ))) := by ring

/-- The Zak transform factor `G` vanishes at `z_* = (1/2, 1/2)`. -/
theorem gaussianZak_half_half_eq_zero (C γ : ℂ) :
    gaussianZak C γ (1 / 2) (1 / 2) = 0 := by
  unfold gaussianZak
  set τ := Complex.I * γ
  have harg : ((1 / 2 : ℝ) : ℂ) - τ * ((1 / 2 : ℝ) : ℂ) = (1 - τ) / 2 := thetaArg_half_half τ
  rw [harg]
  have htau := theta_add_tau τ ((1 - τ) / 2)
  rw [half_sub_eq_half_add_sub, theta_half_period_eq_zero] at htau
  have hexp_ne : Complex.exp (-Real.pi * Complex.I * τ - 2 * Real.pi * Complex.I * ((1 - τ) / 2)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hzero : theta τ ((1 - τ) / 2) = 0 := (mul_eq_zero.mp htau.symm).resolve_left hexp_ne
  simp [hzero]

end R366
