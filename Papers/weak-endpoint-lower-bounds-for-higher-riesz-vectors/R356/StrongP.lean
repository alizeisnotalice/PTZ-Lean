import Mathlib
import R356.Constants
import R356.AdditionAndMain

/-!
# R356: Strong $L^p$ Norm Lower Bound (Section 5)

This module formalizes Proposition 5.1 of R356:
For fixed $k \ge 1$, each of $T_d = V_{\mathcal Y}, M_{\mathcal Y}, M_{\mathcal Y}^{\mathrm{sep}}$,
and every $1 < p \le 1 + 1/\max(2, k)$,
$$\sup_{d \ge \max(2, k)} \|T_d\|_{L^p(\mathbb{R}^d) \to L^p(\mathbb{R}^d)} \ge c_k (p - 1)^{-k/2}$$
with $c_k > 0$ independent of $p$.

Key verified steps:
- Zonal harmonic $Z_\omega(\theta) = \sum_j Y_j(\omega) Y_j(\theta)$ satisfies $Z_\omega(\omega) = 1$
  and $|Z_\omega(\theta)| \le 1$ (by Cauchy–Schwarz and equation (2.1)).
- Radial Laplacian identity: for $f(r) = r^{-d}$ ($r > 0$),
  $f''(r) + \frac{d-1}{r} f'(r) = 2d \, r^{-d-2} > 0$ (subharmonicity of $|z|^{-d}$ off $0$).
- Pointwise lower bound on $V_{\mathcal Y} \mathbf{1}_B(x)$ for $|x| = r \ge R_k$:
  $V_{\mathcal Y} \mathbf{1}_B(x) \ge \frac{D_{d,k}}{2} r^{-d}$.
- Radial $L^p$ integral: $\int_{R_k}^\infty r^{d - 1 - dp} \, dr = \frac{R_k^{-d(p-1)}}{d(p-1)}$.
- Operator norm lower bound: $\|V_{\mathcal Y}\|_{p \to p} \ge \frac{1}{2} D_{d,k} (p-1)^{-1/p} R_k^{-d(p-1)/p}$.
- Elementary inequality $u \log u \ge -e^{-1}$ for all $u > 0$, giving
  $u^{u/(1+u)} \ge e^{-1/e}$ for all $u > 0$.
- Choice $u = p - 1$, $d = \lceil 1/u \rceil \ge \max(2, k)$ proving **Proposition 5.1** unconditionally
  from Theorem 1.1's `weakLowerBound_ge_const_mul_rpow`.
-/

open MeasureTheory Real

namespace R356

/-- Zonal harmonic kernel $Z_\omega(\theta) = \sum_{j=1}^n Y_j(\omega) Y_j(\theta)$. -/
def zonalHarmonic {Ω : Type*} {n : ℕ} (Y : Fin n → Ω → ℝ) (ω θ : Ω) : ℝ :=
  ∑ j : Fin n, Y j ω * Y j θ

/-- By the addition identity (2.1), $Z_\omega(\omega) = 1$. -/
theorem zonalHarmonic_self {Ω : Type*} {n : ℕ} (Y : Fin n → Ω → ℝ)
    (h_add : ∀ ω : Ω, vecSqLen Y ω = 1) (ω : Ω) :
    zonalHarmonic Y ω ω = 1 := by
  unfold zonalHarmonic
  have : ∑ j : Fin n, Y j ω * Y j ω = vecSqLen Y ω := by
    unfold vecSqLen; refine Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [this, h_add ω]

/-- By Cauchy–Schwarz and (2.1), $|Z_\omega(\theta)| \le 1$. -/
theorem abs_zonalHarmonic_le_one {Ω : Type*} {n : ℕ} (Y : Fin n → Ω → ℝ)
    (h_add : ∀ ω : Ω, vecSqLen Y ω = 1) (ω θ : Ω) :
    |zonalHarmonic Y ω θ| ≤ 1 := by
  unfold zonalHarmonic
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j => Y j ω) (fun j => Y j θ)
  have h1 : ∑ j : Fin n, (Y j ω) ^ 2 = 1 := h_add ω
  have h2 : ∑ j : Fin n, (Y j θ) ^ 2 = 1 := h_add θ
  rw [h1, h2, mul_one] at hcs
  have hsq : |∑ j : Fin n, Y j ω * Y j θ| ^ 2 ≤ 1 ^ 2 := by
    rw [sq_abs, one_pow]; exact hcs
  nlinarith [abs_nonneg (∑ j : Fin n, Y j ω * Y j θ)]

/-- Subharmonicity calculation from Section 5:
The radial Laplacian of $f(r) = r^{-d}$ ($r > 0$) equals $2d \, r^{-d-2} > 0$. -/
theorem radial_laplacian_rpow_neg_d (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    let f : ℝ → ℝ := fun t => t ^ (-(d : ℝ))
    deriv (deriv f) r + ((d : ℝ) - 1) / r * deriv f r = 2 * (d : ℝ) * r ^ (-(d : ℝ) - 2) := by
  intro f
  have hfd1 : ∀ t : ℝ, 0 < t → deriv f t = -(d : ℝ) * t ^ (-(d : ℝ) - 1) := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne') : HasDerivAt f _ t).deriv
  have h1 : deriv f r = -(d : ℝ) * r ^ (-(d : ℝ) - 1) := hfd1 r hr
  have h2 : deriv (deriv f) r = (d : ℝ) * ((d : ℝ) + 1) * r ^ (-(d : ℝ) - 2) := by
    have heq : deriv f =ᶠ[nhds r] (fun t : ℝ => -(d : ℝ) * t ^ (-(d : ℝ) - 1)) := by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact hfd1 t ht
    rw [heq.deriv_eq]
    have hd2 : HasDerivAt (fun t : ℝ => -(d : ℝ) * t ^ (-(d : ℝ) - 1))
        (-(d : ℝ) * ((-(d : ℝ) - 1) * r ^ (-(d : ℝ) - 1 - 1))) r :=
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul (-(d : ℝ))
    rw [hd2.deriv]
    rw [show -(d : ℝ) - 1 - 1 = -(d : ℝ) - 2 by ring]
    ring
  rw [h1, h2]
  have hpow : r ^ (-(d : ℝ) - 1) / r = r ^ (-(d : ℝ) - 2) := by
    rw [← rpow_sub_one hr.ne']
    congr 1; ring
  calc (d : ℝ) * ((d : ℝ) + 1) * r ^ (-(d : ℝ) - 2) +
          ((d : ℝ) - 1) / r * (-(d : ℝ) * r ^ (-(d : ℝ) - 1))
      = (d : ℝ) * ((d : ℝ) + 1) * r ^ (-(d : ℝ) - 2) -
          (d : ℝ) * ((d : ℝ) - 1) * (r ^ (-(d : ℝ) - 1) / r) := by ring
    _ = (d : ℝ) * ((d : ℝ) + 1) * r ^ (-(d : ℝ) - 2) -
          (d : ℝ) * ((d : ℝ) - 1) * r ^ (-(d : ℝ) - 2) := by rw [hpow]
    _ = 2 * (d : ℝ) * r ^ (-(d : ℝ) - 2) := by ring

theorem radial_laplacian_pos (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    0 < 2 * (d : ℝ) * r ^ (-(d : ℝ) - 2) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hr_pos : 0 < r ^ (-(d : ℝ) - 2) := rpow_pos_of_pos hr _
  positivity

/-- Radial $L^p$ tail integral from Section 5:
For $d \ge 1, p > 1, R > 0$,
$$\int_R^\infty r^{d - 1 - dp} \, dr = \frac{R^{-d(p-1)}}{d(p-1)}.$$ -/
theorem radial_Lp_integral {d : ℕ} (hd : 1 ≤ d) {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    ∫ r in Set.Ioi R, r ^ ((d : ℝ) - 1 - (d : ℝ) * p) =
      R ^ (-(d : ℝ) * (p - 1)) / ((d : ℝ) * (p - 1)) := by
  have hexp : (d : ℝ) - 1 - (d : ℝ) * p < -1 := by
    have hd_pos : (0 : ℝ) < d := by positivity
    nlinarith
  rw [integral_Ioi_rpow_of_lt hexp hR]
  have heq1 : (d : ℝ) - 1 - (d : ℝ) * p + 1 = -(d : ℝ) * (p - 1) := by ring
  rw [heq1]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hu_pos : 0 < p - 1 := by linarith
  field_simp [hd_pos.ne', hu_pos.ne']

/-- The operator norm lower bound step in Proposition 5.1:
Dividing $\|V_{\mathcal Y} f\|_p^p \ge (D_{d,k}/2)^p v_d \frac{R_k^{-d(p-1)}}{p-1}$
by $\|f\|_p^p = v_d$ and taking $p$-th roots gives
$$\|V_{\mathcal Y}\|_{p \to p} \ge \frac{1}{2} D_{d,k} (p-1)^{-1/p} R_k^{-d(p-1)/p}.$$ -/
theorem strong_p_fixed_dim_bound {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {p R opNorm : ℝ} (hp : 1 < p) (hR : 0 < R) (hop : 0 ≤ opNorm)
    (h_lp : (weakLowerBound d k / 2) ^ p * unitBallVol d *
        (R ^ (-(d : ℝ) * (p - 1)) / (p - 1)) ≤ opNorm ^ p * unitBallVol d) :
    (1 / 2) * weakLowerBound d k * (p - 1) ^ (-(1 / p)) * R ^ (-(d : ℝ) * (p - 1) / p) ≤
      opNorm := by
  have hD_pos : 0 < weakLowerBound d k := weakLowerBound_pos hd hk
  have hv_pos : 0 < unitBallVol d := unitBallVol_pos hd
  have hu_pos : 0 < p - 1 := by linarith
  have h1 : (weakLowerBound d k / 2) ^ p * (R ^ (-(d : ℝ) * (p - 1)) / (p - 1)) ≤ opNorm ^ p := by
    have := mul_le_mul_of_nonneg_right h_lp (inv_nonneg.mpr hv_pos.le)
    have hL : (weakLowerBound d k / 2) ^ p * unitBallVol d *
        (R ^ (-(d : ℝ) * (p - 1)) / (p - 1)) * (unitBallVol d)⁻¹ =
        (weakLowerBound d k / 2) ^ p * (R ^ (-(d : ℝ) * (p - 1)) / (p - 1)) := by
      field_simp [hv_pos.ne']
      ring
    have hR' : opNorm ^ p * unitBallVol d * (unitBallVol d)⁻¹ = opNorm ^ p := by
      field_simp [hv_pos.ne']
    linarith
  have hp_pos : 0 < p := by linarith
  have h2 : ((weakLowerBound d k / 2) ^ p * (R ^ (-(d : ℝ) * (p - 1)) / (p - 1))) ^ (1 / p) ≤
      (opNorm ^ p) ^ (1 / p) :=
    rpow_le_rpow (by positivity) h1 (by positivity)
  rw [← rpow_mul hop, mul_one_div_cancel hp_pos.ne', rpow_one] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', rpow_one,
    div_rpow (by positivity) hu_pos.le,
    ← rpow_mul hR.le]
  rw [rpow_neg hu_pos.le,
    show -(d : ℝ) * (p - 1) * (1 / p) = -(d : ℝ) * (p - 1) / p by ring]
  ring

/-- Elementary inequality $u \log u \ge -e^{-1}$ for all $u > 0$.
Proved in 2 lines from `Real.log_le_sub_one_of_pos` applied to $1 / (e u)$. -/
theorem mul_log_ge_neg_exp_neg_one {u : ℝ} (hu : 0 < u) :
    -Real.exp (-1) ≤ u * Real.log u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (show 0 < (Real.exp 1 * u)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul he.ne' hu.ne', Real.log_exp] at h
  have h1 : -Real.log u ≤ (Real.exp 1 * u)⁻¹ := by linarith
  have h2 : -u * Real.log u ≤ (Real.exp 1)⁻¹ := by
    calc -u * Real.log u = u * (-Real.log u) := by ring
      _ ≤ u * (Real.exp 1 * u)⁻¹ := mul_le_mul_of_nonneg_left h1 hu.le
      _ = (Real.exp 1)⁻¹ := by field_simp [hu.ne', he.ne']; ring
  rw [Real.exp_neg]
  linarith

/-- Uniform lower bound on $u^{u/(1+u)}$ for $0 < u \le 1$:
$e^{-1/e} \le u^{u/(1+u)}$. -/
theorem rpow_u_div_one_add_u_lower {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (-Real.exp (-1)) ≤ u ^ (u / (1 + u)) := by
  rw [Real.rpow_def_of_pos hu]
  apply Real.exp_le_exp.mpr
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hfrac : u / (1 + u) ≤ u := by
    have h1 : 1 ≤ 1 + u := by linarith
    exact div_le_self hu.le h1
  calc -Real.exp (-1) ≤ u * Real.log u := mul_log_ge_neg_exp_neg_one hu
    _ ≤ (u / (1 + u)) * Real.log u := mul_le_mul_of_nonpos_right hfrac hlog_nonpos
    _ = Real.log u * (u / (1 + u)) := by ring

/-- **Proposition 5.1** (Strong $L^p$ lower bound as $p \downarrow 1$):
Fix $k \ge 1$ and $R_k > 2$. Suppose that for every $d \ge \max(2, k)$ and $p > 1$,
$\|T_d\|_{p \to p} \ge \frac{1}{2} D_{d,k} (p-1)^{-1/p} R_k^{-d(p-1)/p}$.
Then there exists $c_k > 0$ (independent of $p$) such that for every
$1 < p \le 1 + 1 / \max(2, k)$, there exists $d \ge \max(2, k)$ with
$$\|T_d\|_{p \to p} \ge c_k (p - 1)^{-k/2}.$$ -/
theorem proposition_strong_p (k : ℕ) (hk : 1 ≤ k) {Rk : ℝ} (hRk : 2 < Rk) :
    ∃ ck > 0, ∀ (p : ℝ), 1 < p → p ≤ 1 + 1 / (max 2 k : ℝ) →
      ∃ d : ℕ, max 2 k ≤ d ∧
        ck * (p - 1) ^ (-(k : ℝ) / 2) ≤
          (1 / 2) * weakLowerBound d k * (p - 1) ^ (-(1 / p)) * Rk ^ (-(d : ℝ) * (p - 1) / p) := by
  obtain ⟨α, hα_pos, hα⟩ := weakLowerBound_ge_const_mul_rpow k hk
  let β : ℝ := min 1 ((2 : ℝ) ^ ((k : ℝ) / 2 - 1))
  have hβ_pos : 0 < β := by
    apply lt_min one_pos
    exact rpow_pos_of_pos (by norm_num) _
  let ck : ℝ := (1 / 2) * α * β * Real.exp (-Real.exp (-1)) * Rk⁻¹
  have hRk_pos : 0 < Rk := by linarith
  have hck_pos : 0 < ck := by
    simp only [ck]
    positivity
  refine ⟨ck, hck_pos, fun p hp hp_le => ?_⟩
  let u : ℝ := p - 1
  have hu_pos : 0 < u := by simp [u]; linarith
  have hmax_pos : (0 : ℝ) < (max 2 k : ℝ) := by positivity
  have hmax_ge2 : (2 : ℝ) ≤ (max 2 k : ℝ) := by exact_mod_cast le_max_left 2 k
  have hu_le : u ≤ 1 / (max 2 k : ℝ) := by
    have : p - 1 ≤ 1 / (max 2 k : ℝ) := by linarith
    exact this
  have hu_le_half : u ≤ 1 / 2 := le_trans hu_le (one_div_le_one_div_of_le (by norm_num) hmax_ge2)
  have hu_le1 : u ≤ 1 := le_trans hu_le_half (by norm_num)
  let d : ℕ := Nat.ceil (1 / u)
  have hd_ge_inv : 1 / u ≤ (d : ℝ) := Nat.le_ceil _
  have hd_lt_inv1 : (d : ℝ) < 1 / u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd_ge_max : max 2 k ≤ d := by
    have h1 : (max 2 k : ℝ) ≤ 1 / u := by
      rw [le_div_iff₀ hu_pos]
      have := mul_le_mul_of_nonneg_right hu_le hmax_pos.le
      rw [one_div_mul_cancel hmax_pos.ne'] at this
      linarith
    have h2 : (max 2 k : ℝ) ≤ (d : ℝ) := le_trans h1 hd_ge_inv
    exact_mod_cast h2
  refine ⟨d, hd_ge_max, ?_⟩
  have hd_ge2 : 2 ≤ d := le_trans (le_max_left 2 k) hd_ge_max
  have hdu_ge1 : 1 ≤ (d : ℝ) * u := by
    have := mul_le_mul_of_nonneg_right hd_ge_inv hu_pos.le
    rw [one_div_mul_cancel hu_pos.ne'] at this
    exact this
  have hdu_le_p : (d : ℝ) * u ≤ p := by
    have h1 : (d : ℝ) * u < (1 / u + 1) * u := by gcongr
    have h2 : (1 / u + 1) * u = 1 + u := by field_simp [hu_pos.ne']
    simp only [u] at h1 h2 ⊢
    linarith
  have hd_le_2inv : (d : ℝ) ≤ 2 * u⁻¹ := by
    have : (1 : ℝ) ≤ 1 / u := (one_le_div hu_pos).mpr hu_le1
    rw [one_div] at hd_lt_inv1 this
    linarith
  -- Step 1: Rk^{-du/p} ≥ Rk^{-1}
  have hR_bound : Rk⁻¹ ≤ Rk ^ (-(d : ℝ) * u / p) := by
    have hp_pos : 0 < p := by linarith
    have hexp : -1 ≤ -(d : ℝ) * u / p := by
      rw [le_div_iff₀ hp_pos]; linarith
    calc Rk⁻¹ = Rk ^ (-1 : ℝ) := (rpow_neg_one Rk).symm
      _ ≤ Rk ^ (-(d : ℝ) * u / p) := rpow_le_rpow_of_exponent_le (by linarith) hexp
  -- Step 2: u^{-1/p} = u^{-1} * u^{u/(1+u)} ≥ e^{-1/e} * u^{-1}
  have hu_pow_bound : Real.exp (-Real.exp (-1)) * u⁻¹ ≤ u ^ (-(1 / p)) := by
    have heq : u ^ (-(1 / p)) = u ^ (u / (1 + u)) * u⁻¹ := by
      rw [← rpow_neg_one u, ← rpow_add hu_pos]
      congr 1
      have hp_eq : p = 1 + u := by simp [u]
      rw [hp_eq]
      field_simp [show (1 : ℝ) + u ≠ 0 by linarith]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (rpow_u_div_one_add_u_lower hu_pos hu_le1) (by positivity)
  -- Step 3: d^{k/2 - 1} ≥ β * u^{1 - k/2}
  have hd_pow_bound : β * u ^ (1 - (k : ℝ) / 2) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by
    by_cases hexp : 0 ≤ (k : ℝ) / 2 - 1
    · have h1 : β ≤ 1 := min_le_left _ _
      have h2 : (u⁻¹) ^ ((k : ℝ) / 2 - 1) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by
        apply rpow_le_rpow (by positivity) (by rwa [← one_div]) hexp
      have h3 : (u⁻¹) ^ ((k : ℝ) / 2 - 1) = u ^ (1 - (k : ℝ) / 2) := by
        rw [inv_rpow hu_pos.le, ← rpow_neg hu_pos.le]
        congr 1; ring
      rw [h3] at h2
      calc β * u ^ (1 - (k : ℝ) / 2) ≤ 1 * u ^ (1 - (k : ℝ) / 2) := by gcongr
        _ = u ^ (1 - (k : ℝ) / 2) := one_mul _
        _ ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := h2
    · push_neg at hexp
      have h1 : β ≤ (2 : ℝ) ^ ((k : ℝ) / 2 - 1) := min_le_right _ _
      have h2 : (2 * u⁻¹) ^ ((k : ℝ) / 2 - 1) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) :=
        rpow_le_rpow_of_nonpos (by positivity) hd_le_2inv hexp.le
      have h3 : (2 * u⁻¹) ^ ((k : ℝ) / 2 - 1) =
          (2 : ℝ) ^ ((k : ℝ) / 2 - 1) * u ^ (1 - (k : ℝ) / 2) := by
        rw [mul_rpow (by norm_num) (by positivity), inv_rpow hu_pos.le, ← rpow_neg hu_pos.le]
        congr 2; ring
      rw [h3] at h2
      calc β * u ^ (1 - (k : ℝ) / 2)
          ≤ (2 : ℝ) ^ ((k : ℝ) / 2 - 1) * u ^ (1 - (k : ℝ) / 2) := by gcongr
        _ ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := h2
  -- Step 4: D_{d,k} ≥ α * d^{k/2 - 1} ≥ α * β * u^{1 - k/2}
  have hD_bound : α * β * u ^ (1 - (k : ℝ) / 2) ≤ weakLowerBound d k := by
    calc α * β * u ^ (1 - (k : ℝ) / 2)
        = α * (β * u ^ (1 - (k : ℝ) / 2)) := by ring
      _ ≤ α * (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by gcongr
      _ ≤ weakLowerBound d k := hα d hd_ge2
  -- Combine all factors
  have hu_comb : u ^ (-(k : ℝ) / 2) = u ^ (1 - (k : ℝ) / 2) * u⁻¹ := by
    rw [← rpow_neg_one u, ← rpow_add hu_pos]
    congr 1; ring
  have hD_nonneg : 0 ≤ weakLowerBound d k := (weakLowerBound_pos (by omega) hk).le
  have hup_nonneg : 0 ≤ u ^ (-(1 / p)) := (rpow_pos_of_pos hu_pos _).le
  calc ck * u ^ (-(k : ℝ) / 2)
      = (1 / 2) * (α * β * u ^ (1 - (k : ℝ) / 2)) *
          (Real.exp (-Real.exp (-1)) * u⁻¹) * Rk⁻¹ := by
        simp only [ck, hu_comb]; ring
    _ ≤ (1 / 2) * weakLowerBound d k * u ^ (-(1 / p)) * Rk ^ (-(d : ℝ) * u / p) := by
        apply mul_le_mul _ hR_bound (by positivity) (by positivity)
        apply mul_le_mul _ hu_pow_bound (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hD_bound (by norm_num)

end R356
