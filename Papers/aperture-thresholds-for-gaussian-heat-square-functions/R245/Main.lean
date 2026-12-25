import Mathlib
import R245.Subcaloric
import R245.GaussianLower

/-!
# R245: Remaining Exponents (`p = 2`, `p > 2`) and Main Theorem 2.1

This module formalizes Section 6 and Theorem 2.1 of *Aperture Thresholds for Gaussian Heat
Square Functions* (Peng, Tang, Zheng), packaging the analytic heat-semigroup and Gaussian
hypercontractivity identities as explicit structure fields.
-/

namespace R245

open Real

/-- For `p = 2`, the heat energy identity `‖S_λ f‖_2^2 = (1/2) ‖f‖_2^2` gives
`‖S_λ f‖_2 = (1 / √2) ‖f‖_2`. -/
theorem p_eq_two_norm {normS normF : ℝ} (hS : 0 ≤ normS) (hF : 0 ≤ normF)
    (henergy : normS ^ 2 = (1 / 2 : ℝ) * normF ^ 2) :
    normS = (1 / Real.sqrt 2) * normF := by
  have hrhs_nonneg : 0 ≤ (1 / Real.sqrt 2) * normF := by positivity
  have hsq : normS ^ 2 = ((1 / Real.sqrt 2) * normF) ^ 2 := by
    rw [henergy, mul_pow, one_div (Real.sqrt 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  nlinarith [hsq, hS, hrhs_nonneg]

/-- For `p > 2`, the conjugate exponent of `q = p / 2` satisfies `q' / (q' - 1) = q`. -/
lemma conj_maximal_const {q : ℝ} (hq : 1 < q) :
    let q' := q / (q - 1)
    q' / (q' - 1) = q := by
  intro q'
  dsimp [q']
  have hq1 : q - 1 ≠ 0 := by linarith
  field_simp [hq1]

/-- Section 6 duality step for `p > 2`:
With `q = p / 2 > 1`, `q' = q / (q - 1)`, and nonnegative `g` with `‖g‖_{q'} = 1`,
combining `∫ (S_λ f)^2 g ≤ ‖(S₀ f)^2‖_q * ‖M_H g‖_{q'}` and the dimension-free heat
maximal bound `‖M_H g‖_{q'} ≤ (q' / (q' - 1)) * 1` gives
`∫ (S_λ f)^2 g ≤ q * ‖S₀ f‖_p^2`. -/
theorem duality_step_p_gt_two {p intS2g normS0 normMHg : ℝ}
    (hp : 2 < p) (hnormS0 : 0 ≤ normS0) (hnormMHg : 0 ≤ normMHg)
    (hholder : intS2g ≤ normS0 ^ 2 * normMHg)
    (hmax : normMHg ≤ (p / 2 / (p / 2 - 1)) / (p / 2 / (p / 2 - 1) - 1)) :
    intS2g ≤ (p / 2) * normS0 ^ 2 := by
  have hq : 1 < p / 2 := by linarith
  have hconst : (p / 2 / (p / 2 - 1)) / (p / 2 / (p / 2 - 1) - 1) = p / 2 :=
    conj_maximal_const hq
  rw [hconst] at hmax
  calc intS2g
      ≤ normS0 ^ 2 * normMHg := hholder
    _ ≤ normS0 ^ 2 * (p / 2) := mul_le_mul_of_nonneg_left hmax (sq_nonneg normS0)
    _ = (p / 2) * normS0 ^ 2 := mul_comm _ _

/-- Vertical square function comparison `S₀ f ≤ √2 * S₁ f` from `S₀(f)^2 ≤ 2 * S₁(f)^2`. -/
theorem vertical_step_p_gt_two {S0 S1 : ℝ} (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1)
    (hle : S0 ^ 2 ≤ 2 * S1 ^ 2) :
    S0 ≤ Real.sqrt 2 * S1 := by
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * S1 := by positivity
  have hsq : S0 ^ 2 ≤ (Real.sqrt 2 * S1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hle
  nlinarith

/-- Package of analytic heat-semigroup and hypercontractivity inputs for Theorem 2.1
(no global axioms). -/
structure HeatSquareFunctionData (p : ℝ) where
  /-- Operator norm `‖S_λ‖_{p → p}` in dimension `d`. -/
  opNorm : ℕ → ℝ → ℝ
  opNorm_nonneg : ∀ d lam, 0 ≤ opNorm d lam
  /-- Subcritical upper-bound input (Sections 3–4): Nelson hypercontractivity + Doob maximal
  inequality + subcaloric energy Eq. (6) + Hölder. -/
  subcritical_bound_data : ∀ (d : ℕ) (lam p0 : ℝ),
    1 < p → p < 2 → 0 ≤ lam →
    1 + lam / (1 + lam) < p0 → p0 < p →
    ∃ FstarQ energy : ℝ,
      0 ≤ FstarQ ∧ 0 ≤ energy ∧
      FstarQ ≤ ((p / p0) / (p / p0 - 1)) ^ (p / p0) ∧
      energy ≤ (eta p lam)⁻¹ ∧
      (opNorm d lam) ^ p ≤ FstarQ ^ (1 - p / 2) * energy ^ (p / 2)
  /-- Critical Gaussian test-function lower bound input (Section 5, Eq. (7)). -/
  critical_shell_data :
    1 < p → p < 2 →
    ∃ D0 : ℕ, 64 ≤ (D0 : ℝ) ∧ ∀ d ≥ D0,
      let c := cParam (lambdaStar p)
      let C_p := c * (4 / p) + c ^ 2 * (2 / p)
      let c_p := Real.exp (-C_p) / (2 * p * (1 + c) ^ 2)
      (7 / 8 : ℝ) * (c_p * Real.sqrt (d : ℝ)) ^ (p / 2) ≤ (opNorm d (lambdaStar p)) ^ p
  /-- Supercritical Gaussian test-function lower bound input (Section 5, Eq. (7)). -/
  supercritical_shell_data : ∀ lam : ℝ,
    1 < p → p < 2 → lambdaStar p < lam →
    ∃ (t0 t1 α D0 : ℝ), 0 < t0 ∧ t0 < t1 ∧ 0 < α ∧ 64 ≤ D0 ∧
      ∀ d : ℕ, D0 ≤ (d : ℝ) →
        (7 / 8 : ℝ) *
          (((t1 - t0) * (d : ℝ) / (2 * p * (1 + cParam lam * t1) ^ 2)) *
            Real.exp ((α / 2) * (d : ℝ))) ^ (p / 2) ≤ (opNorm d lam) ^ p

/-- **Theorem 2.1 (subcritical explicit upper bound)**:
For `1 < p < 2`, `0 ≤ λ < λ_*(p)`, and `1 + λ/(1+λ) < p₀ < p`, with `r = p/p₀`, `q = p/2`,
`‖S_λ‖_{p→p} ≤ (r/(r-1))^((1-q)/p₀) * η(p, λ)^(-1/2)` uniformly in dimension `d`. -/
theorem theorem_2_1_subcritical {p lam p0 : ℝ} (h : HeatSquareFunctionData p)
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam)
    (hp0_lo : 1 + lam / (1 + lam) < p0) (hp0_hi : p0 < p) (d : ℕ) :
    let r := p / p0
    let q := p / 2
    h.opNorm d lam ≤ (r / (r - 1)) ^ ((1 - q) / p0) * (eta p lam) ^ (-(1 / 2 : ℝ)) := by
  intro r q
  rcases h.subcritical_bound_data d lam p0 hp1 hp2 hlam hp0_lo hp0_hi with
    ⟨FstarQ, energy, hFQ, hen, hmax, hsub, hholder⟩
  have h1 := upper_bound_constant (normS := h.opNorm d lam) (normF := 1)
    hp1 hp2 hlam hp0_lo hp0_hi (h.opNorm_nonneg d lam) (by norm_num) hFQ hen
    (by simpa [Real.one_rpow] using hmax)
    (by simpa [Real.one_rpow] using hsub)
    hholder
  simpa [mul_one] using h1

/-- **Theorem 2.1 (critical lower bound)**:
At `λ = λ_*(p)` with `1 < p < 2`, there exist `c_p > 0` and `D₀` such that for all `d ≥ D₀`,
`‖S_{λ_*}‖_{p→p} ≥ c_p * d^(1/4)`. -/
theorem theorem_2_1_critical {p : ℝ} (h : HeatSquareFunctionData p)
    (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ (c_p : ℝ) (D0 : ℕ), 0 < c_p ∧ ∀ d ≥ D0,
      c_p * (d : ℝ) ^ (1 / 4 : ℝ) ≤ h.opNorm d (lambdaStar p) := by
  rcases h.critical_shell_data hp1 hp2 with ⟨D0, hD0, hshell⟩
  let c := cParam (lambdaStar p)
  let C_p := c * (4 / p) + c ^ 2 * (2 / p)
  let c_int := Real.exp (-C_p) / (2 * p * (1 + c) ^ 2)
  have hc_pos : 0 < c := cParam_pos (le_of_lt (lambdaStar_pos hp1 hp2))
  have hc_int_pos : 0 < c_int := by dsimp [c_int]; positivity
  let c_out := (7 / 8 : ℝ) ^ (1 / p) * Real.sqrt c_int
  have hc_out_pos : 0 < c_out := by dsimp [c_out]; positivity
  refine ⟨c_out, D0, hc_out_pos, ?_⟩
  intro d hd
  have hd_pos : 0 < (d : ℝ) := by
    have : (64 : ℝ) ≤ (d : ℝ) := le_trans hD0 (by exact_mod_cast hd)
    linarith
  exact critical_ratio_lower (by linarith) hd_pos hc_int_pos (h.opNorm_nonneg d (lambdaStar p))
    (hshell d hd)

/-- **Theorem 2.1 (supercritical exponential lower bound)**:
For `1 < p < 2` and `λ > λ_*(p)`, there exist `c, c' > 0` and `D₀` such that for all `d ≥ D₀`,
`‖S_λ‖_{p→p} ≥ c * exp(c' * d)`. -/
theorem theorem_2_1_supercritical {p lam : ℝ} (h : HeatSquareFunctionData p)
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : lambdaStar p < lam) :
    ∃ (c c' : ℝ) (D0 : ℝ), 0 < c ∧ 0 < c' ∧ ∀ d : ℕ, D0 ≤ (d : ℝ) →
      c * Real.exp (c' * (d : ℝ)) ≤ h.opNorm d lam := by
  rcases h.supercritical_shell_data lam hp1 hp2 hlam with ⟨t0, t1, α, D0, ht0, ht01, hα, hD0, hshell⟩
  have hp_pos : 0 < p := by linarith
  have hlam_nonneg : 0 ≤ lam := le_trans (le_of_lt (lambdaStar_pos hp1 hp2)) (le_of_lt hlam)
  have hc_param_pos : 0 < cParam lam := cParam_pos hlam_nonneg
  let K0 := (t1 - t0) / (2 * p * (1 + cParam lam * t1) ^ 2)
  have hK0_pos : 0 < K0 := by
    dsimp [K0]
    exact div_pos (by linarith) (mul_pos (by linarith) (pow_pos (by nlinarith) 2))
  let c := (7 / 8 : ℝ) ^ (1 / p) * Real.sqrt K0
  let c' := α / 4
  have hc_pos : 0 < c := mul_pos (rpow_pos_of_pos (by norm_num) _) (Real.sqrt_pos.mpr hK0_pos)
  refine ⟨c, c', D0, hc_pos, by dsimp [c']; positivity, ?_⟩
  intro d hd
  have hd_ge1 : 1 ≤ (d : ℝ) := by linarith
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hbase : K0 * Real.exp ((α / 2) * (d : ℝ)) ≤
      ((t1 - t0) * (d : ℝ) / (2 * p * (1 + cParam lam * t1) ^ 2)) *
        Real.exp ((α / 2) * (d : ℝ)) := by
    have heq : (t1 - t0) * (d : ℝ) / (2 * p * (1 + cParam lam * t1) ^ 2) = K0 * (d : ℝ) := by
      dsimp [K0]; ring
    rw [heq]
    have hK : K0 ≤ K0 * (d : ℝ) := le_mul_of_one_le_right (le_of_lt hK0_pos) hd_ge1
    exact mul_le_mul_of_nonneg_right hK (le_of_lt (Real.exp_pos _))
  have hpow : (7 / 8 : ℝ) * (K0 * Real.exp ((α / 2) * (d : ℝ))) ^ (p / 2) ≤
      (h.opNorm d lam) ^ p :=
    le_trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hbase (by positivity)) (by norm_num))
      (hshell d hd)
  have hrt := rpow_le_rpow (by positivity) hpow (show 0 ≤ 1 / p by positivity)
  have hlhs : ((7 / 8 : ℝ) * (K0 * Real.exp ((α / 2) * (d : ℝ))) ^ (p / 2)) ^ (1 / p) =
      c * Real.exp (c' * (d : ℝ)) := by
    rw [mul_rpow (by norm_num) (rpow_nonneg (by positivity) _),
        ← rpow_mul (by positivity),
        show p / 2 * (1 / p) = (1 / 2 : ℝ) by field_simp [ne_of_gt hp_pos]; ring,
        mul_rpow (le_of_lt hK0_pos) (le_of_lt (Real.exp_pos _)),
        ← Real.sqrt_eq_rpow,
        ← Real.exp_mul]
    dsimp [c, c']
    ring_nf
  have hrhs : ((h.opNorm d lam) ^ p) ^ (1 / p) = h.opNorm d lam := by
    rw [← rpow_mul (h.opNorm_nonneg d lam), mul_one_div_cancel (ne_of_gt hp_pos), rpow_one]
  linarith [hrt, hlhs, hrhs]

/-- **Theorem 2.1 (exact uniform-boundedness characterization)**:
For `1 < p < 2` and `λ ≥ 0`, `‖S_λ‖_{p→p}` is uniformly bounded over `d : ℕ` if and only if
`λ < λ_*(p)`. -/
theorem theorem_2_1_iff {p lam : ℝ} (h : HeatSquareFunctionData p)
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam) :
    (∃ C : ℝ, ∀ d : ℕ, h.opNorm d lam ≤ C) ↔ lam < lambdaStar p := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hnot
    push_neg at hnot
    rcases hnot.eq_or_lt with rfl | hgt
    · rcases theorem_2_1_critical h hp1 hp2 with ⟨c_p, D0, hc_p, hlow⟩
      have hexists_d : ∃ d : ℕ, D0 ≤ d ∧ C / c_p < (d : ℝ) ^ (1 / 4 : ℝ) := by
        let M := max (max (C / c_p) 0 + 1) 1
        refine ⟨max D0 (Nat.ceil (M ^ 4)), le_max_left _ _, ?_⟩
        have hd_ge : M ^ 4 ≤ ((max D0 (Nat.ceil (M ^ 4)) : ℕ) : ℝ) := by
          calc M ^ 4
              ≤ (Nat.ceil (M ^ 4) : ℝ) := Nat.le_ceil _
            _ ≤ ((max D0 (Nat.ceil (M ^ 4)) : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
        have hM_nonneg : 0 ≤ M := by positivity
        have hpow : M ≤ (((max D0 (Nat.ceil (M ^ 4)) : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
          have := rpow_le_rpow (by positivity) hd_ge (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          have h4 : (M ^ 4) ^ (1 / 4 : ℝ) = M := by
            rw [← Real.rpow_natCast M 4, ← rpow_mul hM_nonneg]
            norm_num
          linarith
        have hlt : C / c_p < M := by
          dsimp [M]
          have : C / c_p ≤ max (C / c_p) 0 := le_max_left _ _
          have : max (C / c_p) 0 + 1 ≤ max (max (C / c_p) 0 + 1) 1 := le_max_left _ _
          linarith
        exact lt_of_lt_of_le hlt hpow
      rcases hexists_d with ⟨d, hd, hlt⟩
      have h1 := hlow d hd
      have h2 := hC d
      have h3 : C < c_p * (d : ℝ) ^ (1 / 4 : ℝ) := by
        have := (div_lt_iff₀ hc_p).mp hlt
        linarith
      linarith
    · rcases theorem_2_1_supercritical h hp1 hp2 hgt with ⟨c, c', D0, hc, hc', hlow⟩
      have hexists_d : ∃ d : ℕ, D0 ≤ (d : ℝ) ∧ C < c * Real.exp (c' * (d : ℝ)) := by
        let M := max D0 (max ((C / c) / c') 0 + 1 / c')
        refine ⟨Nat.ceil M, le_trans (le_max_left _ _) (Nat.le_ceil M), ?_⟩
        have hd_ge : (C / c) / c' < (Nat.ceil M : ℝ) := by
          have h1 : max ((C / c) / c') 0 + 1 / c' ≤ M := le_max_right _ _
          have h2 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
          have h3 : (C / c) / c' ≤ max ((C / c) / c') 0 := le_max_left _ _
          have h4 : 0 < 1 / c' := div_pos one_pos hc'
          linarith
        have hlin : C / c < c' * (Nat.ceil M : ℝ) := by
          have := (div_lt_iff₀ hc').mp hd_ge
          linarith
        have hpos_arg : 0 < c' * (Nat.ceil M : ℝ) := by
          have h1 : 0 < 1 / c' := div_pos one_pos hc'
          have h2 : 1 / c' ≤ max ((C / c) / c') 0 + 1 / c' := by
            linarith [le_max_right ((C / c) / c') 0]
          have h3 : max ((C / c) / c') 0 + 1 / c' ≤ (Nat.ceil M : ℝ) :=
            le_trans (le_max_right _ _) (Nat.le_ceil M)
          exact mul_pos hc' (by linarith)
        have hexp : c' * (Nat.ceil M : ℝ) < Real.exp (c' * (Nat.ceil M : ℝ)) := by
          linarith [Real.add_one_lt_exp (ne_of_gt hpos_arg)]
        have hlt : C / c < Real.exp (c' * (Nat.ceil M : ℝ)) := lt_trans hlin hexp
        have := (div_lt_iff₀ hc).mp hlt
        linarith
      rcases hexists_d with ⟨d, hd, hlt⟩
      linarith [hlow d hd, hC d, hlt]
  · intro hlt
    have hthresh : 1 + lam / (1 + lam) < p :=
      (hypercontractivity_threshold_iff hp1 hp2 hlam).mpr hlt
    let p0 := (1 + lam / (1 + lam) + p) / 2
    have hp0_lo : 1 + lam / (1 + lam) < p0 := by dsimp [p0]; linarith
    have hp0_hi : p0 < p := by dsimp [p0]; linarith
    refine ⟨((p / p0) / (p / p0 - 1)) ^ ((1 - p / 2) / p0) * (eta p lam) ^ (-(1 / 2 : ℝ)), ?_⟩
    intro d
    exact theorem_2_1_subcritical h hp1 hp2 hlam hp0_lo hp0_hi d

end R245
