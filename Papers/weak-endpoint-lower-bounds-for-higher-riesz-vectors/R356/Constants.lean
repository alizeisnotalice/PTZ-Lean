import Mathlib

/-!
# R356: Constants and Gamma Function Bounds

This module formalizes the geometric and singular-integral constants from Section 1–2 of
*Weak Endpoint Lower Bounds for Higher Riesz Vectors* (R356):
- `sphereArea d`: $S_d = \frac{2 \pi^{d/2}}{\Gamma(d/2)}$
- `unitBallVol d`: $v_d = \frac{S_d}{d}$
- `kernelConst d k`: $c_{d,k} = \frac{\Gamma((d+k)/2)}{\pi^{d/2} \Gamma(k/2)}$
- `weakLowerBound d k`: $D_{d,k} = \frac{2 \Gamma((d+k)/2)}{d \Gamma(d/2) \Gamma(k/2)}$

It proves exact algebraic identities, positivity, explicit even-$k$ product formulas,
and the uniform asymptotic lower bound $D_{d,k} \ge \alpha_k d^{k/2 - 1}$ for all $d \ge 2$
(via exact recursion for even $k$ and the elementary Gamma-ratio lower bound
$\Gamma(z + 1/2) / \Gamma(z) \ge \sqrt{z / 2}$ or Cauchy–Schwarz / log-convexity).
-/

open Real

namespace R356

/-- Surface area of the unit sphere $S^{d-1}$ in $\mathbb{R}^d$:
$S_d = \frac{2\pi^{d/2}}{\Gamma(d/2)}$. -/
noncomputable def sphereArea (d : ℕ) : ℝ :=
  2 * π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2)

/-- Volume of the unit ball $B^d$ in $\mathbb{R}^d$:
$v_d = S_d / d$. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  sphereArea d / d

/-- Normalization constant of the degree-$k$ higher Riesz kernel in $\mathbb{R}^d$:
$c_{d,k} = \frac{\Gamma((d+k)/2)}{\pi^{d/2} \Gamma(k/2)}$. -/
noncomputable def kernelConst (d k : ℕ) : ℝ :=
  Gamma (((d : ℝ) + k) / 2) / (π ^ ((d : ℝ) / 2) * Gamma ((k : ℝ) / 2))

/-- The weak $(1,1)$ lower bound constant in Theorem 1.1:
$D_{d,k} = \frac{2\Gamma((d+k)/2)}{d \Gamma(d/2) \Gamma(k/2)}$. -/
noncomputable def weakLowerBound (d k : ℕ) : ℝ :=
  2 * Gamma (((d : ℝ) + k) / 2) / ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma ((k : ℝ) / 2))

theorem sphereArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereArea d := by
  unfold sphereArea
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hG : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos hd_pos
  have hpi : 0 < π ^ ((d : ℝ) / 2) := rpow_pos_of_pos pi_pos _
  positivity

theorem unitBallVol_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitBallVol d := by
  unfold unitBallVol
  have hS := sphereArea_pos hd
  have hd_pos : (0 : ℝ) < d := by positivity
  positivity

theorem kernelConst_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) : 0 < kernelConst d k := by
  unfold kernelConst
  have h1 : 0 < Gamma (((d : ℝ) + k) / 2) := Gamma_pos_of_pos (by positivity)
  have h2 : 0 < π ^ ((d : ℝ) / 2) := rpow_pos_of_pos pi_pos _
  have h3 : 0 < Gamma ((k : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  positivity

theorem weakLowerBound_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) : 0 < weakLowerBound d k := by
  unfold weakLowerBound
  have h1 : 0 < Gamma (((d : ℝ) + k) / 2) := Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Gamma ((k : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hd_pos : (0 : ℝ) < d := by positivity
  positivity

/-- Identity $S_d = d \cdot v_d$. -/
theorem sphereArea_eq_d_mul_vol {d : ℕ} (hd : 1 ≤ d) :
    sphereArea d = (d : ℝ) * unitBallVol d := by
  unfold unitBallVol
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Key constant identity from Lemma 2.1: $\frac{c_{d,k} S_d}{d} = D_{d,k}$. -/
theorem kernelConst_mul_sphereArea_div_d {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    kernelConst d k * sphereArea d / d = weakLowerBound d k := by
  unfold kernelConst sphereArea weakLowerBound
  have hpi : π ^ ((d : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hGd : Gamma ((d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGk : Gamma ((k : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Equivalent form used in Proposition 5.1: $c_{d,k} v_d = D_{d,k}$. -/
theorem kernelConst_mul_vol {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    kernelConst d k * unitBallVol d = weakLowerBound d k := by
  rw [unitBallVol, ← mul_div_assoc, kernelConst_mul_sphereArea_div_d hd hk]

/-- Exact value at $k = 2$: $D_{d,2} = 1$ for all $d \ge 1$. -/
theorem weakLowerBound_k_two {d : ℕ} (hd : 1 ≤ d) :
    weakLowerBound d 2 = 1 := by
  unfold weakLowerBound
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have hdk : ((d : ℝ) + (2 : ℕ)) / 2 = (d : ℝ) / 2 + 1 := by push_cast; ring
  rw [h2, Gamma_one, hdk, Gamma_add_one (by positivity)]
  have hGd : Gamma ((d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Exact value at $k = 4$: $D_{d,4} = (d + 2) / 2$ for all $d \ge 1$. -/
theorem weakLowerBound_k_four {d : ℕ} (hd : 1 ≤ d) :
    weakLowerBound d 4 = ((d : ℝ) + 2) / 2 := by
  unfold weakLowerBound
  have h4 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  have hG2 : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, mul_one]
  have hdk : ((d : ℝ) + (4 : ℕ)) / 2 = ((d : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [h4, hG2, hdk, Gamma_add_one (by positivity), Gamma_add_one (by positivity)]
  have hGd : Gamma ((d : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Stepping identity for the Gamma ratio:
$\frac{\Gamma(z + m)}{\Gamma(z)} = \prod_{j=0}^{m-1} (z + j)$. -/
theorem gamma_add_nat_eq_prod (z : ℝ) (hz : 0 < z) :
    ∀ m : ℕ, Gamma (z + m) = Gamma z * ∏ j ∈ Finset.range m, (z + j)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity),
      gamma_add_nat_eq_prod z hz m, Finset.prod_range_succ]
    ring

/-- Lower bound for even shift of Gamma: $\Gamma(z + m) \ge z^m \Gamma(z)$ for $z > 0$. -/
theorem gamma_add_nat_ge_pow_mul (z : ℝ) (hz : 0 < z) (m : ℕ) :
    z ^ m * Gamma z ≤ Gamma (z + m) := by
  rw [gamma_add_nat_eq_prod z hz m, mul_comm]
  gcongr
  calc z ^ m = ∏ _j ∈ Finset.range m, z := by simp
    _ ≤ ∏ j ∈ Finset.range m, (z + j) := by
      refine Finset.prod_le_prod (fun _ _ => hz.le) (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])

/-- For every even $k = 2m$ ($m \ge 1$) and $d \ge 1$, the exact leading lower bound holds:
$D_{d, 2m} \ge \frac{2^{1-m}}{\Gamma(m)} d^{m-1}$. -/
theorem weakLowerBound_even_ge {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    2 ^ (1 - (m : ℤ)) / Gamma (m : ℝ) * (d : ℝ) ^ ((m : ℝ) - 1) ≤ weakLowerBound d (2 * m) := by
  unfold weakLowerBound
  have hd_pos : (0 : ℝ) < d := by positivity
  have hz_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hGd : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos hz_pos
  have hGm : 0 < Gamma (m : ℝ) := Gamma_pos_of_pos (by positivity)
  have h1 : (((d : ℝ) + ((2 * m : ℕ) : ℝ)) / 2) = (d : ℝ) / 2 + m := by push_cast; ring
  have h2 : (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) := by push_cast; ring
  rw [h1, h2]
  have hstep := gamma_add_nat_ge_pow_mul ((d : ℝ) / 2) hz_pos m
  have hbound : 2 * (((d : ℝ) / 2) ^ m * Gamma ((d : ℝ) / 2)) /
      ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (m : ℝ)) ≤
      2 * Gamma ((d : ℝ) / 2 + m) / ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (m : ℝ)) := by
    gcongr
  refine le_trans ?_ hbound
  have hGd_ne : Gamma ((d : ℝ) / 2) ≠ 0 := hGd.ne'
  have hGm_ne : Gamma (m : ℝ) ≠ 0 := hGm.ne'
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hrpow : (d : ℝ) ^ ((m : ℝ) - 1) = (d : ℝ) ^ m / (d : ℝ) := by
    rw [rpow_sub hd_pos, rpow_natCast, rpow_one]
  rw [hrpow]
  have hzpow : (2 : ℝ) ^ (1 - (m : ℤ)) = 2 / (2 : ℝ) ^ m := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  rw [hzpow, div_pow]
  apply le_of_eq
  have : Gamma ((d : ℝ) * (1 / 2)) ≠ 0 := by rwa [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring]
  field_simp [this, hGd_ne, hGm_ne, hd_ne]
  ring

/-- A clean lower bound on the shift-by-$1/2$ ratio:
for $z > 0$, if we pass a uniform lower bound $\Gamma(z + 1/2) \ge \gamma \sqrt{z} \Gamma(z)$
(which holds for all $z \ge 1$ by log-convexity/Gautschi's inequality: $\gamma = 1/\sqrt{2}$),
we get the full odd-$k$ lower bound. -/
theorem weakLowerBound_odd_ge {d m : ℕ} (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 ≤ γ)
    (hhalf : γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2) ≤ Gamma ((d : ℝ) / 2 + 1 / 2)) :
    γ * 2 ^ (1 - ((2 * m + 1 : ℕ) : ℝ) / 2) / Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) *
      (d : ℝ) ^ ((((2 * m + 1 : ℕ) : ℝ) / 2) - 1) ≤ weakLowerBound d (2 * m + 1) := by
  unfold weakLowerBound
  have hd_pos : (0 : ℝ) < d := by positivity
  have hz_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hGd : 0 < Gamma ((d : ℝ) / 2) := Gamma_pos_of_pos hz_pos
  have hGk : 0 < Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have h1 : (((d : ℝ) + ((2 * m + 1 : ℕ) : ℝ)) / 2) = ((d : ℝ) / 2 + 1 / 2) + m := by
    push_cast; ring
  rw [h1]
  have hstep1 := gamma_add_nat_ge_pow_mul ((d : ℝ) / 2 + 1 / 2) (by positivity) m
  have hstep2 : ((d : ℝ) / 2) ^ m ≤ ((d : ℝ) / 2 + 1 / 2) ^ m := by
    gcongr; linarith
  have hnum : ((d : ℝ) / 2) ^ m * (γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2)) ≤
      Gamma (((d : ℝ) / 2 + 1 / 2) + m) := by
    calc ((d : ℝ) / 2) ^ m * (γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2))
        ≤ ((d : ℝ) / 2 + 1 / 2) ^ m * Gamma ((d : ℝ) / 2 + 1 / 2) := by
          exact mul_le_mul hstep2 hhalf (by positivity) (by positivity)
      _ ≤ Gamma (((d : ℝ) / 2 + 1 / 2) + m) := hstep1
  have hbound : 2 * (((d : ℝ) / 2) ^ m * (γ * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2))) /
      ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (((2 * m + 1 : ℕ) : ℝ) / 2)) ≤
      2 * Gamma (((d : ℝ) / 2 + 1 / 2) + m) /
      ((d : ℝ) * Gamma ((d : ℝ) / 2) * Gamma (((2 * m + 1 : ℕ) : ℝ) / 2)) := by
    gcongr
  refine le_trans ?_ hbound
  have hpow_d : (d : ℝ) ^ ((((2 * m + 1 : ℕ) : ℝ) / 2) - 1) =
      (d : ℝ) ^ m * Real.sqrt (d : ℝ) / (d : ℝ) := by
    rw [rpow_sub hd_pos, rpow_one]
    congr 1
    rw [show (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 by push_cast; ring,
      rpow_add hd_pos, rpow_natCast, Real.sqrt_eq_rpow]
  have hpow_2 : (2 : ℝ) ^ (1 - ((2 * m + 1 : ℕ) : ℝ) / 2) =
      2 / ((2 : ℝ) ^ m * Real.sqrt 2) := by
    rw [rpow_sub (by norm_num : (0 : ℝ) < 2), rpow_one]
    congr 1
    rw [show (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 by push_cast; ring,
      rpow_add (by norm_num : (0 : ℝ) < 2), rpow_natCast, Real.sqrt_eq_rpow]
  rw [hpow_d, hpow_2, div_pow, Real.sqrt_div hd_pos.le]
  have hGd_ne : Gamma ((d : ℝ) / 2) ≠ 0 := hGd.ne'
  have hGk_ne : Gamma (((2 * m + 1 : ℕ) : ℝ) / 2) ≠ 0 := hGk.ne'
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply le_of_eq
  have : Gamma ((d : ℝ) * (1 / 2)) ≠ 0 := by rwa [show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring]
  field_simp [this, hGd_ne, hGk_ne, hd_ne, hsq2]
  ring

/-- Gautschi-type lower bound for the half-step Gamma ratio at $z = d/2$ ($d \ge 2$):
for every $d \ge 2$, $\frac{\Gamma(d/2 + 1/2)}{\Gamma(d/2)} \ge \frac{1}{\sqrt{2}} \sqrt{d/2}$.
Proved by induction on $d$ with base cases $d = 2$ and $d = 3$, using $\Gamma(z+1) = z\Gamma(z)$! -/
theorem gamma_half_step_lower :
    ∀ d : ℕ, 2 ≤ d →
      (1 / Real.sqrt 2) * Real.sqrt ((d : ℝ) / 2) * Gamma ((d : ℝ) / 2) ≤
        Gamma ((d : ℝ) / 2 + 1 / 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [h1, Gamma_one, Real.sqrt_one, mul_one, mul_one]
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hsq2_pos]
    have h : 1 ≤ Real.sqrt π * Real.sqrt 2 / 2 := by
      have h2pi : (2 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
      have hprod : 4 ≤ π * 2 := by linarith
      have hsq : Real.sqrt 4 ≤ Real.sqrt (π * 2) := Real.sqrt_le_sqrt hprod
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul Real.pi_pos.le] at hsq
      linarith
    linarith
  | 3, _ => by
    have hG32 : Gamma (((3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt π := by
      rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num,
        Gamma_add_one (by norm_num), Gamma_one_half_eq]
    have hG2 : Gamma (((3 : ℕ) : ℝ) / 2 + 1 / 2) = 1 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 / 2 = 1 + 1 by norm_num,
        Gamma_add_one one_ne_zero, Gamma_one, mul_one]
    rw [hG32, hG2]
    have hpi_lt : π < 4 := Real.pi_lt_four
    have hsq_bound : Real.sqrt (((3 : ℕ) : ℝ) / 2) * Real.sqrt π ≤ 2 * Real.sqrt 2 := by
      have hl : Real.sqrt (((3 : ℕ) : ℝ) / 2) * Real.sqrt π = Real.sqrt (3 / 2 * π) := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have hr : 2 * Real.sqrt 2 = Real.sqrt 8 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hl, hr]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc (1 / Real.sqrt 2) * Real.sqrt (((3 : ℕ) : ℝ) / 2) * ((1 / 2 : ℝ) * Real.sqrt π)
        = (Real.sqrt (((3 : ℕ) : ℝ) / 2) * Real.sqrt π) / (2 * Real.sqrt 2) := by
          field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ ≤ (2 * Real.sqrt 2) / (2 * Real.sqrt 2) := by gcongr
      _ = 1 := div_self (by positivity)
  | n + 4, _ => by
    have hd2 : 2 ≤ n + 2 := by omega
    have ih := gamma_half_step_lower (n + 2) hd2
    have hshift : (((n + 4 : ℕ) : ℝ) / 2) = (((n + 2 : ℕ) : ℝ) / 2) + 1 := by push_cast; ring
    have hd_pos : (0 : ℝ) < (((n + 2 : ℕ) : ℝ) / 2) := by positivity
    rw [hshift, show (((n + 2 : ℕ) : ℝ) / 2) + 1 + 1 / 2 = ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) + 1 by ring,
      Gamma_add_one (by positivity), Gamma_add_one (by positivity)]
    have hsq_step : Real.sqrt ((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2) ≤
        ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) * Real.sqrt (((n + 2 : ℕ) : ℝ) / 2) := by
      have hsq : ((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2) ^ 2 ≤
          ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) ^ 2 * (((n + 2 : ℕ) : ℝ) / 2) := by
        nlinarith [hd_pos]
      have h1 : Real.sqrt (((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2) ^ 2) ≤
          Real.sqrt (((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) ^ 2 * (((n + 2 : ℕ) : ℝ) / 2)) :=
        Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h1
      exact h1
    have hG_pos : 0 < Gamma (((n + 2 : ℕ) : ℝ) / 2) := Gamma_pos_of_pos hd_pos
    have hsq2_pos : 0 < 1 / Real.sqrt 2 := by positivity
    calc (1 / Real.sqrt 2) * Real.sqrt ((((n + 2 : ℕ) : ℝ) / 2) + 1) *
            ((((n + 2 : ℕ) : ℝ) / 2) * Gamma (((n + 2 : ℕ) : ℝ) / 2))
        = (1 / Real.sqrt 2) *
            (Real.sqrt ((((n + 2 : ℕ) : ℝ) / 2) + 1) * (((n + 2 : ℕ) : ℝ) / 2)) *
            Gamma (((n + 2 : ℕ) : ℝ) / 2) := by ring
      _ ≤ (1 / Real.sqrt 2) *
            (((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) * Real.sqrt (((n + 2 : ℕ) : ℝ) / 2)) *
            Gamma (((n + 2 : ℕ) : ℝ) / 2) := by gcongr
      _ = ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) *
            ((1 / Real.sqrt 2) * Real.sqrt (((n + 2 : ℕ) : ℝ) / 2) *
              Gamma (((n + 2 : ℕ) : ℝ) / 2)) := by ring
      _ ≤ ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) * Gamma ((((n + 2 : ℕ) : ℝ) / 2) + 1 / 2) := by
          gcongr

/-- Unconditional uniform lower bound for all $k \ge 1$ and $d \ge 2$:
there exists $\alpha_k > 0$ (independent of $d$) such that
$$D_{d,k} \ge \alpha_k d^{k/2 - 1}.$$ -/
theorem weakLowerBound_ge_const_mul_rpow (k : ℕ) (hk : 1 ≤ k) :
    ∃ α > 0, ∀ d : ℕ, 2 ≤ d → α * (d : ℝ) ^ ((k : ℝ) / 2 - 1) ≤ weakLowerBound d k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- k = m + m = 2*m
    have hm : 1 ≤ m := by omega
    refine ⟨2 ^ (1 - (m : ℤ)) / Gamma (m : ℝ), by
      have := Gamma_pos_of_pos (show (0 : ℝ) < m by positivity)
      positivity, ?_⟩
    intro d hd
    have h := weakLowerBound_even_ge (d := d) (m := m) (by omega) hm
    rw [show m + m = 2 * m by ring]
    simpa [show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring] using h
  · -- k = 2*m + 1
    refine ⟨(1 / Real.sqrt 2) * 2 ^ (1 - ((2 * m + 1 : ℕ) : ℝ) / 2) /
      Gamma (((2 * m + 1 : ℕ) : ℝ) / 2), by
      have := Gamma_pos_of_pos (show (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) / 2 by positivity)
      positivity, ?_⟩
    intro d hd
    exact weakLowerBound_odd_ge (by omega) (by positivity) (gamma_half_step_lower d hd)

end R356
