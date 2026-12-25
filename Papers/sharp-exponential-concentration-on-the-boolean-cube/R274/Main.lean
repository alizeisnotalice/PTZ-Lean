import R274.Basic
import R274.AlternatingSplit
import R274.RootBlocks
import R274.TerminalBlock
import R274.CoreBounds
import R274.Symmetrization
import R274.Entropy
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
open Finset Filter Topology

namespace R274

/-! ## Main Theorem (Equation 1): Finite-dimensional bounds on `N_{n, d}` -/

/-- Main Upper Bound (right inequality of Equation (1) in R274):
    For `0 ≤ d ≤ n`, every complex Walsh polynomial `f : {0, 1}^n → ℂ` of degree at most `d`,
    and every `x₀ ∈ {0, 1}^n`,
    `‖f(x₀)‖ ≤ (n + 2)^17 * D_{n, ⌈d/2⌉} * (2^{-n} ∑_x ‖f(x)‖)`. -/
theorem main_upper_bound {n d : ℕ} (hd : d ≤ n)
    {f : (Fin n → Bool) → ℂ} (hf : HasDegreeLe n d f) (x₀ : Fin n → Bool) :
    ‖f x₀‖ ≤
      ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) *
        (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ‖f x‖) := by
  obtain ⟨r, hr_mono, hr_mem, hmin⟩ := exists_root_minimizer_le hd hf
  have h1 := hmin x₀
  have h2 := root_poly_L1_lower_bound hr_mono hr_mem
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hL1_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
  have hmul : ‖f x₀‖ * (2 : ℝ) ^ n ≤
      ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) * ∑ x : Fin n → Bool, ‖f x‖ := by
    calc ‖f x₀‖ * (2 : ℝ) ^ n
        ≤ ‖f x₀‖ * (((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) *
            ∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)|) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) *
            (‖f x₀‖ * ∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)|) := by ring
      _ ≤ ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) * ∑ x : Fin n → Bool, ‖f x‖ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hdiv : ‖f x₀‖ ≤
      (((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) * ∑ x : Fin n → Bool, ‖f x‖) / (2 : ℝ) ^ n :=
    (le_div_iff₀ h2n_pos).mpr hmul
  calc ‖f x₀‖
      ≤ (((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) * ∑ x : Fin n → Bool, ‖f x‖) / (2 : ℝ) ^ n := hdiv
    _ = ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) *
          (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ‖f x‖) := by
        rw [div_eq_mul_inv]; ring

/-- The extremal `L^∞ / L^1` ratio `N_{n, d}` for complex degree-`d` Walsh polynomials on `{0, 1}^n`:
    `N_{n, d} = sup_{0 ≠ f, deg f ≤ d} ‖f‖_∞ / (2^{-n} ∑_x |f(x)|)`. -/
noncomputable def N (n d : ℕ) : ℝ :=
  sSup { q : ℝ | ∃ (f : (Fin n → Bool) → ℂ) (x₀ : Fin n → Bool),
    HasDegreeLe n d f ∧ f x₀ ≠ 0 ∧
    q = ‖f x₀‖ / (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ‖f x‖) }

private lemma sum_norm_pos_of_ne_zero {n : ℕ} {f : (Fin n → Bool) → ℂ} {x₀ : Fin n → Bool}
    (hx₀ : f x₀ ≠ 0) :
    0 < ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ‖f x‖ := by
  have h1 : 0 < ‖f x₀‖ := norm_pos_iff.mpr hx₀
  have h2 : ‖f x₀‖ ≤ ∑ x : Fin n → Bool, ‖f x‖ :=
    Finset.single_le_sum (fun x _ => norm_nonneg (f x)) (Finset.mem_univ x₀)
  have h3 : 0 < ∑ x : Fin n → Bool, ‖f x‖ := lt_of_lt_of_le h1 h2
  positivity

/-- Equation (1) of R274:
    For every `n ≥ 0` and `0 ≤ d ≤ n`,
    `D_{n, ⌊d/2⌋} ≤ N_{n, d} ≤ (n + 2)^17 * D_{n, ⌈d/2⌉}`. -/
theorem eq1_bounds {n d : ℕ} (hd : d ≤ n) :
    (D n (d / 2) : ℝ) ≤ N n d ∧
    N n d ≤ ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) := by
  let S : Set ℝ := { q : ℝ | ∃ (f : (Fin n → Bool) → ℂ) (x₀ : Fin n → Bool),
    HasDegreeLe n d f ∧ f x₀ ≠ 0 ∧
    q = ‖f x₀‖ / (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ‖f x‖) }
  have hS_bdd : BddAbove S := by
    refine ⟨((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ), ?_⟩
    rintro q ⟨f, x₀, hf, hx₀, rfl⟩
    have hpos := sum_norm_pos_of_ne_zero hx₀
    rw [div_le_iff₀ hpos]
    exact main_upper_bound hd hf x₀
  have hD_mem : (D n (d / 2) : ℝ) ∈ S := by
    obtain ⟨f, hf_deg, hf0_ne, _, hratio⟩ := lower_bound_witness n d
    refine ⟨f, zeroVec n, hf_deg, hf0_ne, ?_⟩
    have hpos := sum_norm_pos_of_ne_zero hf0_ne
    rw [eq_div_iff (ne_of_gt hpos)]
    exact hratio.symm
  constructor
  · exact le_csSup hS_bdd hD_mem
  · exact csSup_le ⟨(D n (d / 2) : ℝ), hD_mem⟩ (fun q hq => by
      rcases hq with ⟨f, x₀, hf, hx₀, rfl⟩
      have hpos := sum_norm_pos_of_ne_zero hx₀
      rw [div_le_iff₀ hpos]
      exact main_upper_bound hd hf x₀)

/-! ## Polyanskiy–Samorodnitsky Conjecture (PS) -/

/-- Non-asymptotic logarithmic form of the Polyanskiy–Samorodnitsky conjecture:
    for all `n ≥ 1` and `0 ≤ d ≤ n`,
    `|log N_{n, d} - n * H(d / (2n))| ≤ 20 * log(n + 2)`. -/
theorem polyanskiy_samorodnitsky_log_bound {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n) :
    |Real.log (N n d) - (n : ℝ) * binEntropy ((d : ℝ) / (2 * n))| ≤
      20 * Real.log ((n : ℝ) + 2) := by
  have ⟨hlow, hup⟩ := eq1_bounds hd
  have hD_floor_pos : (0 : ℝ) < (D n (d / 2) : ℝ) := by exact_mod_cast D_pos n (d / 2)
  have hD_ceil_pos : (0 : ℝ) < (D n ((d + 1) / 2) : ℝ) := by exact_mod_cast D_pos n ((d + 1) / 2)
  have hN_pos : 0 < N n d := lt_of_lt_of_le hD_floor_pos hlow
  have hlog_low : Real.log (D n (d / 2)) ≤ Real.log (N n d) :=
    Real.log_le_log hD_floor_pos hlow
  have hlog_up : Real.log (N n d) ≤
      17 * Real.log ((n : ℝ) + 2) + Real.log (D n ((d + 1) / 2)) := by
    have h1 := Real.log_le_log hN_pos hup
    rw [Real.log_mul (by positivity) (ne_of_gt hD_ceil_pos), Real.log_pow] at h1
    exact h1
  have hent_low := log_D_floor_lower n d hn hd
  have hent_up := log_D_ceil_upper n d hn hd
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rw [abs_le]
  constructor <;> linarith

/-- Elementary helper: `Real.log (n + 2) / n → 0` as `n → ∞`. -/
private lemma tendsto_log_add_two_div_atTop :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, 1 ≤ n →
      0 ≤ Real.log ((n : ℝ) + 2) / (n : ℝ) ∧
      Real.log ((n : ℝ) + 2) / (n : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    constructor
    · exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hn_pos)
    · -- log(x) = 2 * log(√x) ≤ 2 * √x; for x = n + 2 ≤ 3 * n, √(n+2) ≤ 2 * √n
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by
        have hpos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
        have hsq : (Real.sqrt ((n : ℝ) + 2)) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by linarith)
        have h1 : Real.log (Real.sqrt ((n : ℝ) + 2)) ≤ Real.sqrt ((n : ℝ) + 2) - 1 :=
          Real.log_le_sub_one_of_pos hpos
        have h2 : Real.log ((n : ℝ) + 2) = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by
          rw [← hsq, Real.log_pow]; norm_num
        linarith
      have hsqrt_le : Real.sqrt ((n : ℝ) + 2) ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (n : ℝ) + 2 ≤ 4 * (n : ℝ) := by linarith
        calc Real.sqrt ((n : ℝ) + 2)
            ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt 4 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (n : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hnum : Real.log ((n : ℝ) + 2) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
      rw [div_le_div_iff₀ hn_pos hsqrt_pos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      nlinarith [hnum, hsq]
  have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
      (fun n => (Real.sqrt_eq_rpow (n : ℝ)).symm)
  have hzero_up : Tendsto (fun n : ℕ => 4 / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop hsqrt_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_up ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hbound n hn).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (hbound n hn).2

/-- **Polyanskiy–Samorodnitsky Conjecture (PS)** (main asymptotic theorem of R274):
    For any sequence `d_n ∈ {0, ..., n}` with `d_n / n → θ ∈ [0, 1]`,
    `(1 / n) * log N_{n, d_n} → H(θ / 2)`. -/
theorem polyanskiy_samorodnitsky_conjecture {d : ℕ → ℕ} (hd : ∀ n, d n ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (nhds θ)) :
    Tendsto (fun n : ℕ => Real.log (N n (d n)) / (n : ℝ)) atTop (nhds (binEntropy (θ / 2))) := by
  have h_half : Tendsto (fun n : ℕ => (d n : ℝ) / (2 * (n : ℝ))) atTop (nhds (θ / 2)) := by
    have h1 : Tendsto (fun n : ℕ => ((d n : ℝ) / (n : ℝ)) / 2) atTop (nhds (θ / 2)) :=
      hlim.div_const 2
    refine h1.congr (fun n => ?_)
    ring
  have h_ent : Tendsto (fun n : ℕ => binEntropy ((d n : ℝ) / (2 * (n : ℝ)))) atTop
      (nhds (binEntropy (θ / 2))) := by
    have hθ_mem : θ / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h_within : Tendsto (fun n : ℕ => (d n : ℝ) / (2 * (n : ℝ))) atTop (nhdsWithin (θ / 2) (Set.Icc 0 1)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h_half, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
      have hd_le : (d n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd n
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith
    exact (continuousOn_binEntropy (θ / 2) hθ_mem).tendsto.comp h_within
  have h_err : Tendsto (fun n : ℕ => 20 * (Real.log ((n : ℝ) + 2) / (n : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_log_add_two_div_atTop.const_mul 20
  have h_low : Tendsto (fun n : ℕ => binEntropy ((d n : ℝ) / (2 * (n : ℝ))) -
      20 * (Real.log ((n : ℝ) + 2) / (n : ℝ))) atTop (nhds (binEntropy (θ / 2))) := by
    simpa using h_ent.sub h_err
  have h_up : Tendsto (fun n : ℕ => binEntropy ((d n : ℝ) / (2 * (n : ℝ))) +
      20 * (Real.log ((n : ℝ) + 2) / (n : ℝ))) atTop (nhds (binEntropy (θ / 2))) := by
    simpa using h_ent.add h_err
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_up ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbound := polyanskiy_samorodnitsky_log_bound hn (hd n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have h1 := (abs_le.mp hbound).1
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hn_pos)
    have hsimp1 : (Real.log (N n (d n)) - (n : ℝ) * binEntropy ((d n : ℝ) / (2 * (n : ℝ)))) / (n : ℝ) =
        Real.log (N n (d n)) / (n : ℝ) - binEntropy ((d n : ℝ) / (2 * (n : ℝ))) := by
      field_simp [hn_pos.ne']
    have hsimp2 : -(20 * Real.log ((n : ℝ) + 2)) / (n : ℝ) =
        -(20 * (Real.log ((n : ℝ) + 2) / (n : ℝ))) := by ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbound := polyanskiy_samorodnitsky_log_bound hn (hd n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have h2 := (abs_le.mp hbound).2
    have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hn_pos)
    have hsimp1 : (Real.log (N n (d n)) - (n : ℝ) * binEntropy ((d n : ℝ) / (2 * (n : ℝ)))) / (n : ℝ) =
        Real.log (N n (d n)) / (n : ℝ) - binEntropy ((d n : ℝ) / (2 * (n : ℝ))) := by
      field_simp [hn_pos.ne']
    have hsimp2 : 20 * Real.log ((n : ℝ) + 2) / (n : ℝ) =
        20 * (Real.log ((n : ℝ) + 2) / (n : ℝ)) := by ring
    linarith

end R274
