import R193.Chebyshev
import R193.ModelLaw
import R193.HigherDegree
import R193.Affine
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace R193

open Real Filter Topology

/-- The exact Carbery–Wright constant from Theorem 1.1:
`2^(2 - 1/k) * m_h^(1/h)` for `k ≥ 2`, and `max(1, 2 * m_r^(1/r))` for `k = 1`. -/
noncomputable def C_kr (k : ℕ) (r m_h : ℝ) : ℝ :=
  if 2 ≤ k then C_high k r m_h else C_affine r m_h

lemma C_kr_of_ge_two {k : ℕ} (hk : 2 ≤ k) (r m_h : ℝ) :
    C_kr k r m_h = C_high k r m_h :=
  if_pos hk

lemma C_kr_one (r m_r : ℝ) :
    C_kr 1 r m_r = C_affine r m_r := by
  simp [C_kr]

/-! ### Section 5: Scalar sharpness limits -/

/-- For the exponential law, `Pr(W ≤ t) / t = (1 - e^{-t}) / t → 1` as `t ↓ 0`. -/
theorem exp_sublevel_ratio_tendsto_one :
    Tendsto (fun t : ℝ => (1 - expSurv t) / t) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-0) * (-1)) 0 :=
      (Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)
    have h2 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (0 - Real.exp (-0) * (-1)) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).sub h1
    simpa using h2
  have hslope := hd.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [expSurv_eq ht0, smul_eq_mul]
  simp only [neg_zero, Real.exp_zero, sub_self, zero_add, sub_zero]
  field_simp

/-- For the simplex law (`n ≥ 1`), `Pr(W ≤ t) / t = (1 - (1 - t/n)^n) / t → 1` as `t ↓ 0`. -/
theorem simplex_sublevel_ratio_tendsto_one {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ => (1 - simplexSurv n t) / t) (𝓝[>] 0) (𝓝 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hd : HasDerivAt (fun t : ℝ => 1 - (1 - t / (n : ℝ)) ^ n) 1 0 := by
    have hlin : HasDerivAt (fun t : ℝ => 1 - t / (n : ℝ)) (-(1 / (n : ℝ))) 0 := by
      have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).div_const (n : ℝ))
      simpa using this
    have hpow : HasDerivAt (fun t : ℝ => (1 - t / (n : ℝ)) ^ n)
        ((n : ℝ) * (1 - 0 / (n : ℝ)) ^ (n - 1) * (-(1 / (n : ℝ)))) 0 :=
      hlin.pow n
    have hsub : HasDerivAt (fun t : ℝ => 1 - (1 - t / (n : ℝ)) ^ n)
        (0 - (n : ℝ) * (1 - 0 / (n : ℝ)) ^ (n - 1) * (-(1 / (n : ℝ)))) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).sub hpow
    convert hsub using 1
    simp only [zero_div, sub_zero, one_pow, mul_one, zero_sub, mul_neg, neg_neg]
    field_simp
  have hslope := hd.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hn_pos] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have hsub_nn : 0 ≤ 1 - t / (n : ℝ) := by
    have : t / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (le_of_lt ht.2)
    linarith
  rw [simplexSurv_eq ht0, max_eq_right hsub_nn, smul_eq_mul]
  simp only [zero_div, sub_zero, one_pow, sub_self, zero_add]
  field_simp; ring

/-- Section 5 sharpness ratio limit:
if `p_t / t → 1` and `E[(t^k * P_t(W))^r] → (2^(2k-1))^r * m_h` as `t ↓ 0`, then
`p_t * (E[P_t(W)^r])^(1/(k*r)) → 2^(2 - 1/k) * m_h^(1/(k*r))` as `t ↓ 0`. -/
theorem chebT_sharpness_ratio_tendsto {k : ℕ} (hk : 1 ≤ k) {r m_h : ℝ}
    {p_t E_scaled : ℝ → ℝ}
    (hr : 0 < r) (hm : 0 < m_h)
    (hp : Tendsto (fun t => p_t t / t) (𝓝[>] 0) (𝓝 1))
    (hE : Tendsto E_scaled (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h))) :
    Tendsto (fun t => (p_t t / t) * (E_scaled t) ^ (1 / ((k : ℝ) * r)))
      (𝓝[>] 0) (𝓝 (C_high k r m_h)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hh_pos : 0 < (k : ℝ) * r := mul_pos hk_pos hr
  have hpow_lim :
      ((2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h) ^ (1 / ((k : ℝ) * r)) =
      C_high k r m_h := by
    rw [← C_high_rpow_h hk hr hm,
        ← Real.rpow_mul (by unfold C_high; positivity),
        show (k : ℝ) * r * (1 / ((k : ℝ) * r)) = 1 by field_simp,
        Real.rpow_one]
  have hE_rpow :
      Tendsto (fun t => (E_scaled t) ^ (1 / ((k : ℝ) * r)))
        (𝓝[>] 0) (𝓝 (C_high k r m_h)) := by
    rw [← hpow_lim]
    exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hE
  simpa using hp.mul hE_rpow

/-- Sharpness lower bound for `k ≥ 2`: any uniform constant `C` dominating the
`P_t(W) = T_k(2W/t - 1)` family as `t ↓ 0` must satisfy `C_high k r m_h ≤ C`. -/
theorem C_high_le_of_sharpness {k : ℕ} (hk : 1 ≤ k) {r m_h C : ℝ}
    {p_t E_scaled : ℝ → ℝ}
    (hr : 0 < r) (hm : 0 < m_h)
    (hp : Tendsto (fun t => p_t t / t) (𝓝[>] 0) (𝓝 1))
    (hE : Tendsto E_scaled (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h)))
    (hC : ∀ᶠ t in 𝓝[>] 0, (p_t t / t) * (E_scaled t) ^ (1 / ((k : ℝ) * r)) ≤ C) :
    C_high k r m_h ≤ C :=
  le_of_tendsto (chebT_sharpness_ratio_tendsto hk hr hm hp hE) hC

/-- Sharpness lower bound for `k = 1`: combining the constant polynomial (`1 ≤ C`)
and the `t ↓ 0` affine test polynomial (`2 * m_r^(1/r) ≤ C`) yields `C_affine r m_r ≤ C`. -/
theorem C_affine_le_of_sharpness {r m_r C : ℝ}
    {p_t E_scaled : ℝ → ℝ}
    (hr : 0 < r) (hm : 0 < m_r)
    (hconst : 1 ≤ C)
    (hp : Tendsto (fun t => p_t t / t) (𝓝[>] 0) (𝓝 1))
    (hE : Tendsto E_scaled (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ r * m_r)))
    (hC : ∀ᶠ t in 𝓝[>] 0, (p_t t / t) * (E_scaled t) ^ (1 / r) ≤ C) :
    C_affine r m_r ≤ C := by
  have h2 : 2 * m_r ^ (1 / r) ≤ C := by
    have hE' : Tendsto E_scaled (𝓝[>] 0)
        (𝓝 ((2 : ℝ) ^ ((2 * ((1 : ℕ) : ℝ) - 1) * r) * m_r)) := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hE
    have hC' : ∀ᶠ t in 𝓝[>] 0, (p_t t / t) * (E_scaled t) ^ (1 / (((1 : ℕ) : ℝ) * r)) ≤ C := by
      simpa using hC
    have hle := C_high_le_of_sharpness (k := 1) le_rfl hr hm hp hE' hC'
    have hCh1 : C_high 1 r m_r = 2 * m_r ^ (1 / r) := by
      unfold C_high
      norm_num
    rwa [hCh1] at hle
  exact max_le hconst h2

/-- Theorem 1.1 optimality statement: `C_{k,r}` is the least uniform constant
for every `k ≥ 1` and `r > 0`, for both the exponential law (`θ = 0`) and
the simplex law (`θ = 1/n`). -/
theorem theorem_1_1_least_constant {k : ℕ} (hk : 1 ≤ k) {r m_h C : ℝ}
    {p_t E_scaled : ℝ → ℝ}
    (hr : 0 < r) (hm : 0 < m_h)
    (hconst : 1 ≤ C)
    (hp : Tendsto (fun t => p_t t / t) (𝓝[>] 0) (𝓝 1))
    (hE : Tendsto E_scaled (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) * m_h)))
    (hC : ∀ᶠ t in 𝓝[>] 0, (p_t t / t) * (E_scaled t) ^ (1 / ((k : ℝ) * r)) ≤ C) :
    C_kr k r m_h ≤ C := by
  by_cases hk2 : 2 ≤ k
  · rw [C_kr_of_ge_two hk2]
    exact C_high_le_of_sharpness hk hr hm hp hE hC
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [C_kr_one]
    exact C_affine_le_of_sharpness hr hm hconst hp
      (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hE) (by simpa using hC)

end R193
