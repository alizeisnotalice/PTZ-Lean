import Mathlib
import R367.Schatten

/-!
# R367 Section 4: Disjoint Energy Intervals

Formalization of Section 4 of *Critical Growth in Orthonormal Strichartz Estimates on the Line*
by Y. Peng, H. Tang, and Z. Zheng.

Contents:
1. Energy intervals `I_j = [√(2j), √(2j+1)]` for `j ≥ 1`:
   - Exact rationalization: `|I_j| = 1 / (√(2j+1) + √(2j))`.
   - Two-sided bounds: `1 / (4√j) ≤ |I_j| ≤ 1 / (2√j)`.
   - Pairwise disjointness of `I_j` for distinct `j ≥ 1`.
2. Pointwise Schrödinger evolution lower bound at `x = 0`, `t ∈ [0, 1]`:
   `(2π |I_j|)^{-1/2} ∫_{I_j} cos(t(ξ² - 2j)) dξ ≥ (cos 1 / √(2π)) * √|I_j|`.
3. Dual sequence lower bound via optimal test vector `λ_j = j^{-1/(2(β-1))}`.
4. Quantitative lower bounds on `∑_{j=1}^N j^{-q/2}`:
   - Endpoint `q = 2`: `√(log(1 + N))`.
   - Sub-endpoint `2 < q ≤ 3`: via integral comparison `∫_1^{N+1} x^{-1-h} dx = (1 - e^{-h log(N+1)}) / h`,
     elementary concavity bound `1 - e^{-z} ≥ (1 - e^{-1}) min(z, 1)`, and
     `min(log(N+1), 1/h)^{1/q} ≥ c * min(log(N+1), 1/h)^{1/2}`.
-/

noncomputable section

open Real Finset BigOperators MeasureTheory Set

namespace R367

/-! ### 1. Energy intervals `I_j = [√(2j), √(2j+1)]` -/

/-- The `j`-th energy interval `I_j = [√(2j), √(2j+1)]`. -/
def energyInterval (j : ℕ) : Set ℝ :=
  Icc (Real.sqrt (2 * j)) (Real.sqrt (2 * j + 1))

/-- Length of the `j`-th energy interval `I_j`. -/
def energyIntervalLen (j : ℕ) : ℝ :=
  Real.sqrt (2 * j + 1) - Real.sqrt (2 * j)

/-- Exact rationalization of the interval length:
`|I_j| = 1 / (√(2j+1) + √(2j))`. -/
theorem energyIntervalLen_eq (j : ℕ) :
    energyIntervalLen j = (Real.sqrt (2 * j + 1) + Real.sqrt (2 * j))⁻¹ := by
  have hsum_pos : 0 < Real.sqrt (2 * j + 1) + Real.sqrt (2 * j) := by
    have : 0 < Real.sqrt (2 * j + 1) := Real.sqrt_pos.mpr (by positivity)
    linarith [Real.sqrt_nonneg (2 * j)]
  simp only [energyIntervalLen]
  apply eq_inv_of_mul_eq_one_left
  have h1 : Real.sqrt (2 * j + 1) * Real.sqrt (2 * j + 1) = 2 * j + 1 :=
    Real.mul_self_sqrt (by positivity)
  have h2 : Real.sqrt (2 * j) * Real.sqrt (2 * j) = 2 * j :=
    Real.mul_self_sqrt (by positivity)
  nlinarith

/-- Strict positivity of `|I_j|`. -/
lemma energyIntervalLen_pos (j : ℕ) : 0 < energyIntervalLen j := by
  rw [energyIntervalLen_eq]
  apply inv_pos.mpr
  have : 0 < Real.sqrt (2 * j + 1) := Real.sqrt_pos.mpr (by positivity)
  linarith [Real.sqrt_nonneg (2 * j)]

/-- Two-sided bound for `j ≥ 1`: `1 / (4√j) ≤ |I_j| ≤ 1 / (2√j)`. -/
theorem energyIntervalLen_bounds {j : ℕ} (hj : 1 ≤ j) :
    (4 * Real.sqrt j)⁻¹ ≤ energyIntervalLen j ∧ energyIntervalLen j ≤ (2 * Real.sqrt j)⁻¹ := by
  rw [energyIntervalLen_eq]
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hsqrtj_pos : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by linarith)
  have hsum_pos : 0 < Real.sqrt (2 * j + 1) + Real.sqrt (2 * j) := by
    have : 0 < Real.sqrt (2 * j + 1) := Real.sqrt_pos.mpr (by linarith)
    linarith [Real.sqrt_nonneg (2 * j)]
  have hhi : Real.sqrt (2 * j + 1) + Real.sqrt (2 * j) ≤ 4 * Real.sqrt j := by
    have h1 : Real.sqrt (2 * j + 1) ≤ 2 * Real.sqrt j := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt j)]
      apply Real.sqrt_le_sqrt
      have hsq : (2 * Real.sqrt j) ^ 2 = 4 * (j : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      linarith
    have h2 : Real.sqrt (2 * j) ≤ 2 * Real.sqrt j := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt j)]
      apply Real.sqrt_le_sqrt
      have hsq : (2 * Real.sqrt j) ^ 2 = 4 * (j : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
      linarith
    linarith
  have hlo : 2 * Real.sqrt j ≤ Real.sqrt (2 * j + 1) + Real.sqrt (2 * j) := by
    have h1 : Real.sqrt j ≤ Real.sqrt (2 * j) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt j ≤ Real.sqrt (2 * j + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  constructor
  · exact inv_anti₀ hsum_pos hhi
  · exact inv_anti₀ (by positivity) hlo

/-- Distinct energy intervals `I_i` and `I_j` are pairwise disjoint. -/
theorem energyInterval_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (energyInterval i) (energyInterval j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  simp only [energyInterval, Set.mem_Icc] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : 2 * (i : ℝ) + 1 < 2 * (j : ℝ) := by
      have : i + 1 ≤ j := hlt
      have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast this
      linarith
    have hsqrt_lt : Real.sqrt (2 * (i : ℝ) + 1) < Real.sqrt (2 * (j : ℝ)) :=
      Real.sqrt_lt_sqrt (by positivity) hstep
    linarith [hxi.2, hxj.1, hsqrt_lt]
  · have hstep : 2 * (j : ℝ) + 1 < 2 * (i : ℝ) := by
      have : j + 1 ≤ i := hgt
      have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast this
      linarith
    have hsqrt_lt : Real.sqrt (2 * (j : ℝ) + 1) < Real.sqrt (2 * (i : ℝ)) :=
      Real.sqrt_lt_sqrt (by positivity) hstep
    linarith [hxj.2, hxi.1, hsqrt_lt]

/-! ### 2. Pointwise evolution lower bound on `I_j` for `t ∈ [0, 1]` -/

/-- For `t ∈ [0, 1]` and `ξ ∈ I_j`, `cos(t(ξ² - 2j)) ≥ cos(1)`. -/
lemma cos_phase_lower_on_interval {j : ℕ} {t ξ : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hξ : ξ ∈ energyInterval j) :
    Real.cos 1 ≤ Real.cos (t * (ξ ^ 2 - 2 * j)) := by
  simp only [energyInterval, Set.mem_Icc] at hξ
  have hsq_lo : 2 * (j : ℝ) ≤ ξ ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hξ.1
    rw [Real.mul_self_sqrt (by positivity)] at this
    linarith [sq ξ]
  have hsq_hi : ξ ^ 2 ≤ 2 * (j : ℝ) + 1 := by
    have := mul_self_le_mul_self (le_trans (Real.sqrt_nonneg _) hξ.1) hξ.2
    rw [Real.mul_self_sqrt (by positivity)] at this
    linarith [sq ξ]
  have hphase_lo : 0 ≤ t * (ξ ^ 2 - 2 * j) := mul_nonneg ht.1 (by linarith)
  have hphase_hi : t * (ξ ^ 2 - 2 * j) ≤ 1 := by nlinarith [ht.1, ht.2]
  have h1_lt_pi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  exact Real.strictAntiOn_cos.antitoneOn ⟨hphase_lo, by linarith⟩ ⟨by norm_num, h1_lt_pi⟩ hphase_hi

/-- **Section 4 pointwise evolution lower bound**:
`(2π |I_j|)^{-1/2} ∫_{I_j} cos(t(ξ² - 2j)) dξ ≥ (cos(1) / √(2π)) * √|I_j|` for `t ∈ [0, 1]`. -/
theorem evolution_pointwise_lower {j : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Real.cos 1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (energyIntervalLen j) ≤
      (1 / Real.sqrt (2 * Real.pi * energyIntervalLen j)) *
        ∫ ξ in Icc (Real.sqrt (2 * j)) (Real.sqrt (2 * j + 1)),
          Real.cos (t * (ξ ^ 2 - 2 * j)) := by
  set a := Real.sqrt (2 * (j : ℝ))
  set b := Real.sqrt (2 * (j : ℝ) + 1)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hlen_pos : 0 < energyIntervalLen j := energyIntervalLen_pos j
  have hconst_int : ∫ _ in Icc a b, Real.cos 1 = (b - a) * Real.cos 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hint_le : (b - a) * Real.cos 1 ≤
      ∫ ξ in Icc a b, Real.cos (t * (ξ ^ 2 - 2 * j)) := by
    rw [← hconst_int]
    apply MeasureTheory.setIntegral_mono_on
    · exact integrableOn_const (hs := by simp [Real.volume_Icc])
    · exact (Real.continuous_cos.comp
        (continuous_const.mul ((continuous_pow 2).sub continuous_const))).continuousOn.integrableOn_Icc
    · exact measurableSet_Icc
    · intro ξ hξ; exact cos_phase_lower_on_interval ht hξ
  have hpref_pos : 0 < 1 / Real.sqrt (2 * Real.pi * energyIntervalLen j) := by positivity
  calc (Real.cos 1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (energyIntervalLen j)
      = (1 / Real.sqrt (2 * Real.pi * energyIntervalLen j)) * (energyIntervalLen j * Real.cos 1) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have h2 : 0 < Real.sqrt (energyIntervalLen j) := Real.sqrt_pos.mpr hlen_pos
        have hsq : Real.sqrt (energyIntervalLen j) * Real.sqrt (energyIntervalLen j) = energyIntervalLen j :=
          Real.mul_self_sqrt (le_of_lt hlen_pos)
        field_simp [ne_of_gt h1, ne_of_gt h2]
        linear_combination Real.cos 1 * Real.sqrt 2 * Real.sqrt Real.pi * hsq
    _ ≤ (1 / Real.sqrt (2 * Real.pi * energyIntervalLen j)) *
        ∫ ξ in Icc a b, Real.cos (t * (ξ ^ 2 - 2 * j)) :=
        mul_le_mul_of_nonneg_left hint_le (le_of_lt hpref_pos)

/-! ### 3. Optimal dual sequence lower bound -/

/-- Attainment of the dual sequence supremum in Section 4:
For `β > 1`, `q = β / (β - 1)`, and `N ≥ 1`, there exists `λ ≥ 0` with `‖λ‖_{ℓ^β} = 1`
such that `∑_{j=0}^{N-1} λ_j (j+1)^{-1/2} = (∑_{j=0}^{N-1} (j+1)^{-q/2})^{1/q}`. -/
theorem dual_seq_attainment {β : ℝ} (hβ : 1 < β) {N : ℕ} (hN : 1 ≤ N) :
    let q := β / (β - 1)
    let S := ∑ j ∈ range N, ((j : ℝ) + 1) ^ (-q / 2)
    ∃ lam : ℕ → ℝ,
      (∀ j, 0 ≤ lam j) ∧
      (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) = 1 ∧
      ∑ j ∈ range N, lam j * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = S ^ (1 / q) := by
  intro q S
  have hβ_pos : 0 < β := by linarith
  have hbm1 : 0 < β - 1 := by linarith
  have hq_pos : 0 < q := by simp only [q]; positivity
  have hS_pos : 0 < S := by
    apply Finset.sum_pos
    · intro j _; positivity
    · exact ⟨0, Finset.mem_range.mpr hN⟩
  refine ⟨fun j => S ^ (-(1 / β)) * ((j : ℝ) + 1) ^ (-(q / (2 * β))), ?_, ?_, ?_⟩
  · intro j; positivity
  · have hsum : ∑ j ∈ range N, (S ^ (-(1 / β)) * ((j : ℝ) + 1) ^ (-(q / (2 * β)))) ^ β = 1 := by
      have hterm : ∀ j ∈ range N,
          (S ^ (-(1 / β)) * ((j : ℝ) + 1) ^ (-(q / (2 * β)))) ^ β =
          S⁻¹ * ((j : ℝ) + 1) ^ (-q / 2) := by
        intro j _
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (le_of_lt hS_pos),
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
        have e1 : -(1 / β) * β = -1 := by field_simp [ne_of_gt hβ_pos]
        have e2 : -(q / (2 * β)) * β = -q / 2 := by field_simp [ne_of_gt hβ_pos]; ring
        rw [e1, e2, Real.rpow_neg_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt hS_pos)
    rw [hsum, Real.one_rpow]
  · have hterm : ∀ j ∈ range N,
        S ^ (-(1 / β)) * ((j : ℝ) + 1) ^ (-(q / (2 * β))) * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) =
        S ^ (-(1 / β)) * ((j : ℝ) + 1) ^ (-q / 2) := by
      intro j _
      rw [mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      congr 2
      simp only [q]
      field_simp [ne_of_gt hβ_pos, ne_of_gt hbm1]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change S ^ (-(1 / β)) * S = S ^ (1 / q)
    rw [← Real.rpow_add_one (ne_of_gt hS_pos)]
    congr 1
    simp only [q]
    field_simp [ne_of_gt hβ_pos, ne_of_gt hbm1]
    ring

/-! ### 4. Quantitative lower bounds for `∑_{j=1}^N j^{-q/2}` -/

/-- Elementary exponential lower bound (Section 4):
For all `z ≥ 0`, `1 - e^{-z} ≥ (1 - e^{-1}) * min(z, 1)`. -/
theorem one_sub_exp_neg_ge {z : ℝ} (hz : 0 ≤ z) :
    (1 - Real.exp (-1)) * min z 1 ≤ 1 - Real.exp (-z) := by
  by_cases hz1 : z ≤ 1
  · rw [min_eq_left hz1]
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by linarith : 0 ≤ 1 - z) hz (by ring)
    simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at h
    linarith
  · push_neg at hz1
    rw [min_eq_right (le_of_lt hz1), mul_one]
    have : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Integral comparison lower bound for `h > 0`:
`(j+1)^{-1-h} ≥ (j^{-h} - (j+1)^{-h}) / h` for `j ≥ 1`. -/
lemma rpow_neg_one_sub_ge_telescope {h : ℝ} (hh : 0 < h) (j : ℕ) :
    (((j : ℝ) + 1) ^ (-h) - ((j : ℝ) + 2) ^ (-h)) / h ≤ ((j : ℝ) + 1) ^ (-(1 + h)) := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  let f : ℝ → ℝ := fun x => -x ^ (-h) / h
  have hderiv : ∀ x ∈ Icc ((j : ℝ) + 1) ((j : ℝ) + 2), HasDerivAt f (x ^ (-(1 + h))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hj1 hx.1
    have h1 := (Real.hasDerivAt_rpow_const (p := -h) (Or.inl (ne_of_gt hx_pos))).neg.div_const h
    convert h1 using 1
    have : -h - 1 = -(1 + h) := by ring
    rw [this]
    field_simp [ne_of_gt hh]
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-(1 + h)))
    (by linarith : (j : ℝ) + 1 < (j : ℝ) + 2)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
  have hmono : c ^ (-(1 + h)) ≤ ((j : ℝ) + 1) ^ (-(1 + h)) :=
    Real.rpow_le_rpow_of_nonpos hj1 (le_of_lt hc.1) (by linarith)
  have hslope : f ((j : ℝ) + 2) - f ((j : ℝ) + 1) =
      (((j : ℝ) + 1) ^ (-h) - ((j : ℝ) + 2) ^ (-h)) / h := by
    simp only [f]; ring
  have hdenom : ((j : ℝ) + 2) - ((j : ℝ) + 1) = 1 := by ring
  rw [hdenom, div_one, hslope] at hmv
  linarith

/-- Lower bound for `∑_{j=1}^N j^{-1-h}` (`h > 0`):
`∑_{j=0}^{N-1} (j+1)^{-1-h} ≥ (1 - exp(-h * log(1+N))) / h`. -/
theorem pseries_sum_ge {h : ℝ} (hh : 0 < h) (N : ℕ) :
    (1 - Real.exp (-h * Real.log (1 + (N : ℝ)))) / h ≤
      ∑ j ∈ range N, ((j : ℝ) + 1) ^ (-(1 + h)) := by
  have htele : (1 - ((N : ℝ) + 1) ^ (-h)) / h ≤
      ∑ j ∈ range N, ((j : ℝ) + 1) ^ (-(1 + h)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := rpow_neg_one_sub_ge_telescope hh N
      push_cast at hstep ⊢
      have hadd : (1 - ((N : ℝ) + 1) ^ (-h)) / h +
          (((N : ℝ) + 1) ^ (-h) - ((N : ℝ) + 2) ^ (-h)) / h =
          (1 - ((N : ℝ) + 2) ^ (-h)) / h := by ring
      rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
      linarith
  have heq : ((N : ℝ) + 1) ^ (-h) = Real.exp (-h * Real.log (1 + (N : ℝ))) := by
    rw [show (N : ℝ) + 1 = 1 + (N : ℝ) by ring, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 + (N : ℝ))]
    congr 1; ring
  rwa [heq] at htele

/-- Lower bound `h^{h/q} ≥ exp(-1/(2e))` for `0 < h` and `q = 2 + 2h`.
Uses the elementary inequality `log(1/(eh)) ≤ 1/(eh) - 1`, i.e., `h * log h ≥ -1/e`. -/
lemma h_pow_h_div_q_lower {h : ℝ} (hh_pos : 0 < h) :
    let q := 2 + 2 * h
    Real.exp (-1 / (2 * Real.exp 1)) ≤ h ^ (h / q) := by
  intro q
  have hq_gt : 2 < q := by simp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  rw [Real.rpow_def_of_pos hh_pos]
  apply Real.exp_le_exp.mpr
  have hxlog : -(1 / Real.exp 1) ≤ h * Real.log h := by
    have hpos : 0 < 1 / (Real.exp 1 * h) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hlog_eq : Real.log (1 / (Real.exp 1 * h)) = -1 - Real.log h := by
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hh_pos),
        Real.log_exp]
      ring
    rw [hlog_eq] at hlog
    have hmul : h * (-1 - Real.log h) ≤ h * (1 / (Real.exp 1 * h) - 1) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hh_pos)
    have hrhs : h * (1 / (Real.exp 1 * h) - 1) = 1 / Real.exp 1 - h := by
      field_simp [ne_of_gt hh_pos, ne_of_gt (Real.exp_pos 1)]
      ring
    rw [hrhs] at hmul
    linarith
  have hdiv : -(1 / (2 * Real.exp 1)) ≤ (h * Real.log h) / q := by
    calc -(1 / (2 * Real.exp 1))
        = -(1 / Real.exp 1) / 2 := by ring
      _ ≤ -(1 / Real.exp 1) / q := by
          rw [div_le_div_iff₀ (by norm_num) hq_pos]
          have : 0 < 1 / Real.exp 1 := by positivity
          nlinarith
      _ ≤ (h * Real.log h) / q := div_le_div_of_nonneg_right hxlog (le_of_lt hq_pos)
  have heq1 : -1 / (2 * Real.exp 1) = -(1 / (2 * Real.exp 1)) := by ring
  have heq2 : Real.log h * (h / q) = (h * Real.log h) / q := by ring
  linarith

/-- **Section 4 quantitative lower bound for `(∑_{j=1}^N j^{-q/2})^{1/q}`**:
Uniformly for `N ≥ 1` and `2 < q ≤ 3`:
`(∑_{j=0}^{N-1} (j+1)^{-q/2})^{1/q} ≥ (1 - e^{-1})^{1/2} * exp(-1/(2e)) * √(min(log(1+N), 2/(q-2)))`. -/
theorem energy_sum_lower_bound {q : ℝ} (hq2 : 2 < q) (hq3 : q ≤ 3) {N : ℕ} (hN : 1 ≤ N) :
    let M := min (Real.log (1 + (N : ℝ))) (2 / (q - 2))
    Real.sqrt (1 - Real.exp (-1)) * Real.exp (-1 / (2 * Real.exp 1)) * Real.sqrt M ≤
      (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-q / 2)) ^ (1 / q) := by
  intro M
  set h := (q - 2) / 2
  have hh_pos : 0 < h := by simp only [h]; linarith
  have hq_eq : q = 2 + 2 * h := by simp only [h]; ring
  have hM_eq : M = min (Real.log (1 + (N : ℝ))) (1 / h) := by
    simp only [M, h]; congr 1; field_simp [ne_of_gt hh_pos]
  have hlog_pos : 0 < Real.log (1 + (N : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hM_pos : 0 < M := by rw [hM_eq]; exact lt_min hlog_pos (by positivity)
  have h1e_pos : 0 < 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have h1e_le1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  -- Step 1: ∑ j^{-q/2} ≥ (1 - e^{-1}) * M
  have hsum_ge : (1 - Real.exp (-1)) * M ≤ ∑ j ∈ range N, ((j : ℝ) + 1) ^ (-q / 2) := by
    have h1 := pseries_sum_ge hh_pos N
    have h2 : (1 - Real.exp (-1)) * min (h * Real.log (1 + (N : ℝ))) 1 ≤
        1 - Real.exp (-h * Real.log (1 + (N : ℝ))) := by
      simpa [neg_mul] using one_sub_exp_neg_ge (mul_nonneg (le_of_lt hh_pos) (le_of_lt hlog_pos))
    have hmin_div : min (h * Real.log (1 + (N : ℝ))) 1 / h = M := by
      rw [hM_eq]
      by_cases hle : h * Real.log (1 + (N : ℝ)) ≤ 1
      · rw [min_eq_left hle, mul_div_cancel_left₀ _ (ne_of_gt hh_pos), min_eq_left]
        exact (le_div_iff₀ hh_pos).mpr (by linarith)
      · push_neg at hle
        rw [min_eq_right (le_of_lt hle), min_eq_right]
        exact (div_le_iff₀ hh_pos).mpr (by linarith)
    have hexp_eq : -q / 2 = -(1 + h) := by simp only [h]; ring
    rw [hexp_eq]
    calc (1 - Real.exp (-1)) * M
        = ((1 - Real.exp (-1)) * min (h * Real.log (1 + (N : ℝ))) 1) / h := by
          rw [← hmin_div]; ring
      _ ≤ (1 - Real.exp (-h * Real.log (1 + (N : ℝ)))) / h :=
          div_le_div_of_nonneg_right h2 (le_of_lt hh_pos)
      _ ≤ ∑ j ∈ range N, ((j : ℝ) + 1) ^ (-(1 + h)) := h1
  -- Step 2: Take the q-th root
  have hroot : ((1 - Real.exp (-1)) * M) ^ (1 / q) ≤
      (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-q / 2)) ^ (1 / q) :=
    Real.rpow_le_rpow (by positivity) hsum_ge (by positivity)
  -- Step 3: Compare (1 - e^{-1})^{1/q} ≥ (1 - e^{-1})^{1/2} and M^{1/q} = M^{-h/q} * M^{1/2}
  have hc1 : Real.sqrt (1 - Real.exp (-1)) ≤ (1 - Real.exp (-1)) ^ (1 / q) := by
    rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_ge h1e_pos h1e_le1
    rw [one_div_le_one_div (by linarith) (by norm_num)]
    linarith
  have hc2 : Real.exp (-1 / (2 * Real.exp 1)) * Real.sqrt M ≤ M ^ (1 / q) := by
    have hM_le_invh : M ≤ h⁻¹ := by rw [hM_eq]; rw [← one_div]; exact min_le_right _ _
    have hpow_ge : h ^ (h / q) ≤ M ^ (-(h / q)) := by
      have : (h⁻¹) ^ (-(h / q)) = h ^ (h / q) := by
        rw [Real.inv_rpow (le_of_lt hh_pos), Real.rpow_neg (le_of_lt hh_pos), inv_inv]
      rw [← this]
      have hneg : -(h / q) ≤ 0 := neg_nonpos.mpr (div_nonneg (le_of_lt hh_pos) (by linarith))
      exact Real.rpow_le_rpow_of_nonpos hM_pos hM_le_invh hneg
    have hM_split : M ^ (-(h / q)) * Real.sqrt M = M ^ (1 / q) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM_pos]
      congr 1
      rw [hq_eq]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < 2 + 2 * h)]
      ring
    calc Real.exp (-1 / (2 * Real.exp 1)) * Real.sqrt M
        ≤ h ^ (h / q) * Real.sqrt M :=
          mul_le_mul_of_nonneg_right
            (by rw [hq_eq]; exact h_pow_h_div_q_lower hh_pos)
            (Real.sqrt_nonneg M)
      _ ≤ M ^ (-(h / q)) * Real.sqrt M :=
          mul_le_mul_of_nonneg_right hpow_ge (Real.sqrt_nonneg M)
      _ = M ^ (1 / q) := hM_split
  calc Real.sqrt (1 - Real.exp (-1)) * Real.exp (-1 / (2 * Real.exp 1)) * Real.sqrt M
      = Real.sqrt (1 - Real.exp (-1)) * (Real.exp (-1 / (2 * Real.exp 1)) * Real.sqrt M) := by ring
    _ ≤ (1 - Real.exp (-1)) ^ (1 / q) * M ^ (1 / q) :=
        mul_le_mul hc1 hc2 (by positivity) (by positivity)
    _ = ((1 - Real.exp (-1)) * M) ^ (1 / q) := by
        rw [Real.mul_rpow (le_of_lt h1e_pos) (le_of_lt hM_pos)]
    _ ≤ (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-q / 2)) ^ (1 / q) := hroot

/-- Endpoint `q = 2` lower bound: `√(log(1 + N)) ≤ (∑_{j=0}^{N-1} (j+1)^{-1})^{1/2}`. -/
theorem energy_sum_lower_endpoint (N : ℕ) :
    Real.sqrt (Real.log (1 + (N : ℝ))) ≤
      (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-(1 : ℝ))) ^ (1 / (2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  · have h := harmonic_sum_ge_log N
    convert h using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_neg_one]
  · norm_num

end R367
