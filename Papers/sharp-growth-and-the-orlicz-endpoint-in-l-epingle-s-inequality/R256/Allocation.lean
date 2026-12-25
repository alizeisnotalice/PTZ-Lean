/-
  R256: Sharp Growth and the Orlicz Endpoint in Lépingle's Inequality
  Module: R256.Allocation

  Section 2: Unweighted scalar estimates by interval length:
  - Dyadic scale assignment h ∈ (2^{-(k+1)}, 2^{-k}]
  - Deterministic interval allocation (U1): |B_t - B_s|^r ≤ 2 h Z_r(x)^r
    and summed variation bound ∑_j |B_{t_j} - B_{s_j}|^r ≤ 2 ∫_0^1 Z_r(x)^r dx
  - Union-bound series estimate (U2):
    ∑' k, exp(-c u^2 2^{kε/r}) ≤ exp(-c u^2) (1 + r / (c (log 2) u^2 ε))
  - Good-λ stopping-time absorption (U4)
  - Short-interval V^r interpolation inequality
-/

import Mathlib
import R256.Basic

namespace R256

open Real MeasureTheory

/-- Every interval length `h ∈ (0, 1]` lies in `(2^{-(k+1)}, 2^{-k}]` for some `k : ℕ`. -/
lemma exists_dyadic_scale {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∃ k : ℕ, (2 : ℝ) ^ (-(k + 1 : ℤ)) < h ∧ h ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  have hinv_ge : 1 ≤ h⁻¹ := (one_le_inv₀ hh0).mpr hh1
  have hlog_nn : 0 ≤ Real.log h⁻¹ / Real.log 2 :=
    div_nonneg (Real.log_nonneg hinv_ge) (le_of_lt (Real.log_pos (by norm_num)))
  refine ⟨Nat.floor (Real.log h⁻¹ / Real.log 2), ?_, ?_⟩
  · set k := Nat.floor (Real.log h⁻¹ / Real.log 2)
    have hlt : Real.log h⁻¹ / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log h⁻¹ < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    have h2 : h⁻¹ < (2 : ℝ) ^ (k + 1) := by
      have hexp := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (inv_pos.mpr hh0)] at hexp
      have : Real.exp (((k : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (k + 1) := by
        rw [show ((k : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (k + 1)) by
          rw [Real.log_pow]; push_cast; ring]
        exact Real.exp_log (by positivity)
      linarith
    have hpow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
      rw [zpow_neg, show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rw [hpow]
    exact inv_lt_of_inv_lt₀ hh0 h2
  · set k := Nat.floor (Real.log h⁻¹ / Real.log 2)
    have hle : (k : ℝ) ≤ Real.log h⁻¹ / Real.log 2 := Nat.floor_le hlog_nn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (k : ℝ) * Real.log 2 ≤ Real.log h⁻¹ := (le_div_iff₀ hlog2).mp hle
    have h2 : (2 : ℝ) ^ k ≤ h⁻¹ := by
      have hexp := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (inv_pos.mpr hh0)] at hexp
      have : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
        rw [show (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) by rw [Real.log_pow]]
        exact Real.exp_log (by positivity)
      linarith
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hpow]
    exact (le_inv_of_le_inv₀ (by positivity) h2)

/-- Pointwise interval allocation inequality (U1):
    If `h = t - s ∈ (2^{-(k+1)}, 2^{-k}]`, `d ≤ 2^{-k/2} * O_k`, and
    `2^{-k(r-2)/(2r)} * O_k ≤ Z`, then `d^r ≤ 2 * h * Z^r`. -/
theorem interval_allocation_pointwise {r h d Ok Z : ℝ} {k : ℕ}
    (hr : 2 < r) (hh_lo : (2 : ℝ) ^ (-(k + 1 : ℤ)) < h)
    (hd0 : 0 ≤ d) (hOk0 : 0 ≤ Ok)
    (hd : d ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) * Ok)
    (hZ : (2 : ℝ) ^ (-(k : ℝ) * (r - 2) / (2 * r)) * Ok ≤ Z) :
    d ^ r ≤ 2 * h * Z ^ r := by
  have hr_pos : 0 < r := by linarith
  have h1 : d ^ r ≤ ((2 : ℝ) ^ (-(k : ℝ) / 2) * Ok) ^ r :=
    Real.rpow_le_rpow hd0 hd (le_of_lt hr_pos)
  have h2 : ((2 : ℝ) ^ (-(k : ℝ) / 2) * Ok) ^ r =
      (2 : ℝ) ^ (-(k : ℝ)) * ((2 : ℝ) ^ (-(k : ℝ) * (r - 2) / (2 * r)) * Ok) ^ r := by
    rw [Real.mul_rpow (by positivity) hOk0, Real.mul_rpow (by positivity) hOk0]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hrne]
    ring
  have h3 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 2 * h := by
    have hpow : (2 : ℝ) ^ (-(k : ℝ)) = 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      have : (2 : ℝ) ^ (-(k : ℝ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [← Real.rpow_intCast]; push_cast; rfl
      rw [this]
      have hsplit : (-(k : ℤ)) = 1 + (-(k + 1 : ℤ)) := by omega
      rw [hsplit, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith
  have hZ0 : 0 ≤ (2 : ℝ) ^ (-(k : ℝ) * (r - 2) / (2 * r)) * Ok := by positivity
  have h4 : ((2 : ℝ) ^ (-(k : ℝ) * (r - 2) / (2 * r)) * Ok) ^ r ≤ Z ^ r :=
    Real.rpow_le_rpow hZ0 hZ (le_of_lt hr_pos)
  calc d ^ r
      ≤ ((2 : ℝ) ^ (-(k : ℝ) / 2) * Ok) ^ r := h1
    _ = (2 : ℝ) ^ (-(k : ℝ)) * ((2 : ℝ) ^ (-(k : ℝ) * (r - 2) / (2 * r)) * Ok) ^ r := h2
    _ ≤ (2 * h) * Z ^ r := by
        exact mul_le_mul h3 h4 (Real.rpow_nonneg hZ0 r) (by linarith [show (0:ℝ) < (2:ℝ)^(-(k:ℝ)) by positivity])

/-- Finite-partition integral form of (U1):
    For any finite collection of pairwise disjoint intervals `(s_j, t_j) ⊆ [0, 1]`
    with `d_j^r ≤ 2 * (t_j - s_j) * Z_r(x)^r` on `[s_j, t_j]` and `Z_r(x) ≥ 0` integrable on `[0, 1]`,
    we have `∑_j d_j^r ≤ 2 * ∫ x in (0)..1, Z_r(x)^r`. -/
theorem interval_allocation_sum_integral {m : ℕ} {s t d : Fin m → ℝ} {Zr : ℝ → ℝ} {r : ℝ}
    (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, t j ≤ 1) (hst : ∀ j, s j < t j)
    (hstep : ∀ j, ∀ x ∈ Set.Icc (s j) (t j), d j ^ r ≤ 2 * (t j - s j) * Zr x ^ r)
    (hdisj : Pairwise fun i j => Disjoint (Set.Ioo (s i) (t i)) (Set.Ioo (s j) (t j)))
    (hZr_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Zr x)
    (hZr_int : IntegrableOn (fun x => Zr x ^ r) (Set.Icc 0 1)) :
    ∑ j : Fin m, d j ^ r ≤ 2 * ∫ x in Set.Icc (0 : ℝ) 1, Zr x ^ r := by
  have hsingle : ∀ j : Fin m, d j ^ r ≤ 2 * ∫ x in Set.Ioo (s j) (t j), Zr x ^ r := by
    intro j
    have hsub : Set.Ioo (s j) (t j) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨le_trans (hs j) (le_of_lt hx.1), le_trans (le_of_lt hx.2) (ht j)⟩
    have hint_j : IntegrableOn (fun x => Zr x ^ r) (Set.Ioo (s j) (t j)) :=
      hZr_int.mono_set hsub
    have hlen : (volume (Set.Ioo (s j) (t j))).toReal = t j - s j := by
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hst j])]
    have hconst_int : IntegrableOn (fun _ : ℝ => d j ^ r) (Set.Ioo (s j) (t j)) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hle_int : ∫ x in Set.Ioo (s j) (t j), d j ^ r ≤
        ∫ x in Set.Ioo (s j) (t j), 2 * (t j - s j) * Zr x ^ r := by
      apply setIntegral_mono_on hconst_int (hint_j.const_mul _) measurableSet_Ioo
      intro x hx
      exact hstep j x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, hlen,
        MeasureTheory.integral_const_mul] at hle_int
    have hpos_len : 0 < t j - s j := by linarith [hst j]
    nlinarith
  calc ∑ j : Fin m, d j ^ r
      ≤ ∑ j : Fin m, 2 * ∫ x in Set.Ioo (s j) (t j), Zr x ^ r :=
        Finset.sum_le_sum (fun j _ => hsingle j)
    _ = 2 * ∑ j : Fin m, ∫ x in Set.Ioo (s j) (t j), Zr x ^ r := by
        rw [← Finset.mul_sum]
    _ = 2 * ∫ x in ⋃ j : Fin m, Set.Ioo (s j) (t j), Zr x ^ r := by
        congr 1
        symm
        have hbi : ∀ (S : Finset (Fin m)),
            ∫ x in ⋃ j ∈ S, Set.Ioo (s j) (t j), Zr x ^ r =
              ∑ j ∈ S, ∫ x in Set.Ioo (s j) (t j), Zr x ^ r := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            have hdisj_a : Disjoint (Set.Ioo (s a) (t a)) (⋃ j ∈ S, Set.Ioo (s j) (t j)) :=
              Set.disjoint_iUnion₂_right.mpr (fun j hj => hdisj (fun heq => ha (heq ▸ hj)))
            have hmeas_S : MeasurableSet (⋃ j ∈ S, Set.Ioo (s j) (t j)) :=
              S.measurableSet_biUnion (fun j _ => measurableSet_Ioo)
            have hint_a : IntegrableOn (fun x => Zr x ^ r) (Set.Ioo (s a) (t a)) :=
              hZr_int.mono_set (fun x hx => ⟨le_trans (hs a) (le_of_lt hx.1),
                le_trans (le_of_lt hx.2) (ht a)⟩)
            have hint_S : IntegrableOn (fun x => Zr x ^ r) (⋃ j ∈ S, Set.Ioo (s j) (t j)) :=
              hZr_int.mono_set (Set.iUnion₂_subset fun j _ x hx =>
                ⟨le_trans (hs j) (le_of_lt hx.1), le_trans (le_of_lt hx.2) (ht j)⟩)
            rw [MeasureTheory.setIntegral_union hdisj_a hmeas_S hint_a hint_S, ih]
        simpa using hbi Finset.univ
    _ ≤ 2 * ∫ x in Set.Icc (0 : ℝ) 1, Zr x ^ r := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply setIntegral_mono_set hZr_int
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact Real.rpow_nonneg (hZr_nn x hx) r
        · exact HasSubset.Subset.eventuallyLE (Set.iUnion_subset fun j x hx =>
            ⟨le_trans (hs j) (le_of_lt hx.1), le_trans (le_of_lt hx.2) (ht j)⟩)

/-- Union-bound geometric series estimate (U2):
    For `c > 0`, `u ≥ 1`, `ε > 0`, `r > 0`,
    `∑' k : ℕ, exp (-c * u^2 * 2^{kε/r}) ≤ exp (-c * u^2) * (1 + r / (c * log 2 * u^2 * ε))`. -/
theorem union_bound_series {c u ε r : ℝ}
    (hc : 0 < c) (hu : 1 ≤ u) (hε : 0 < ε) (hr : 0 < r) :
    ∑' k : ℕ, Real.exp (-c * u ^ 2 * (2 : ℝ) ^ ((k : ℝ) * ε / r)) ≤
      Real.exp (-c * u ^ 2) * (1 + r / (c * Real.log 2 * u ^ 2 * ε)) := by
  set α := c * Real.log 2 * u ^ 2 * ε / r with hα_def
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu2 : 0 < u ^ 2 := by nlinarith
  have hα_pos : 0 < α := by positivity
  have hq_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_nn : 0 ≤ Real.exp (-α) := le_of_lt (Real.exp_pos (-α))
  have hterm : ∀ k : ℕ,
      Real.exp (-c * u ^ 2 * (2 : ℝ) ^ ((k : ℝ) * ε / r)) ≤
        Real.exp (-c * u ^ 2) * (Real.exp (-α)) ^ k := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlin := two_rpow_ge_linear (k := k) (le_of_lt hε) hr
    have hcu2 : 0 ≤ c * u ^ 2 := by positivity
    have hmul : c * u ^ 2 * (1 + Real.log 2 * (k : ℝ) * ε / r) ≤
        c * u ^ 2 * (2 : ℝ) ^ ((k : ℝ) * ε / r) :=
      mul_le_mul_of_nonneg_left hlin hcu2
    have heq : -c * u ^ 2 + (k : ℝ) * -α =
        -(c * u ^ 2 * (1 + Real.log 2 * (k : ℝ) * ε / r)) := by
      rw [hα_def]; ring
    linarith
  have hsumm_rhs : Summable (fun k : ℕ => Real.exp (-c * u ^ 2) * (Real.exp (-α)) ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
  have hsumm_lhs : Summable (fun k : ℕ =>
      Real.exp (-c * u ^ 2 * (2 : ℝ) ^ ((k : ℝ) * ε / r))) :=
    Summable.of_nonneg_of_le (fun k => le_of_lt (Real.exp_pos _)) hterm hsumm_rhs
  calc ∑' k : ℕ, Real.exp (-c * u ^ 2 * (2 : ℝ) ^ ((k : ℝ) * ε / r))
      ≤ ∑' k : ℕ, Real.exp (-c * u ^ 2) * (Real.exp (-α)) ^ k :=
        hsumm_lhs.tsum_le_tsum hterm hsumm_rhs
    _ = Real.exp (-c * u ^ 2) * ∑' k : ℕ, (Real.exp (-α)) ^ k := by rw [tsum_mul_left]
    _ = Real.exp (-c * u ^ 2) * (1 - Real.exp (-α))⁻¹ := by
        rw [tsum_geometric_of_lt_one hq_nn hq_lt]
    _ ≤ Real.exp (-c * u ^ 2) * (1 + α⁻¹) := by
        exact mul_le_mul_of_nonneg_left (inv_one_sub_exp_neg_le hα_pos) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-c * u ^ 2) * (1 + r / (c * Real.log 2 * u ^ 2 * ε)) := by
        rw [hα_def, inv_div]

/-- Corollary of (U2) in the form `C * ε⁻¹ * exp (-c * u^2)` for `u ≥ 1`, `0 < r ≤ 3`. -/
theorem union_bound_simplified {c u ε r : ℝ}
    (hc : 0 < c) (hu : 1 ≤ u) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr0 : 0 < r) (hr3 : r ≤ 3) :
    ∑' k : ℕ, Real.exp (-c * u ^ 2 * (2 : ℝ) ^ ((k : ℝ) * ε / r)) ≤
      (1 + 3 / (c * Real.log 2)) * ε⁻¹ * Real.exp (-c * u ^ 2) := by
  have h0 := union_bound_series hc hu hε0 hr0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hfrac : r / (c * Real.log 2 * u ^ 2 * ε) ≤ 3 / (c * Real.log 2) * ε⁻¹ := by
    have h1 : r / (c * Real.log 2 * u ^ 2 * ε) ≤ 3 / (c * Real.log 2 * ε) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ c * Real.log 2 * ε := by positivity
      nlinarith
    calc r / (c * Real.log 2 * u ^ 2 * ε)
        ≤ 3 / (c * Real.log 2 * ε) := h1
      _ = 3 / (c * Real.log 2) * ε⁻¹ := by
          field_simp [ne_of_gt hc, ne_of_gt hlog2, ne_of_gt hε0]
  have hone : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hbound : 1 + r / (c * Real.log 2 * u ^ 2 * ε) ≤ (1 + 3 / (c * Real.log 2)) * ε⁻¹ := by
    nlinarith
  calc ∑' k : ℕ, Real.exp (-c * u ^ 2 * (2 : ℝ) ^ ((k : ℝ) * ε / r))
      ≤ Real.exp (-c * u ^ 2) * (1 + r / (c * Real.log 2 * u ^ 2 * ε)) := h0
    _ ≤ Real.exp (-c * u ^ 2) * ((1 + 3 / (c * Real.log 2)) * ε⁻¹) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos _))
    _ = (1 + 3 / (c * Real.log 2)) * ε⁻¹ * Real.exp (-c * u ^ 2) := by ring

/-- Good-λ stopping-time absorption step (U4):
    If `2^{-p} * EU ≤ (A / δ)^p * Eτ + C * δ^2 * EU` and `C * δ^2 ≤ 2^{-p-1}`,
    then `EU ≤ 2^{p+1} * (A / δ)^p * Eτ`. -/
theorem good_lambda_absorption {p A δ C EU Eτ : ℝ}
    (hEU : 0 ≤ EU) (habs : C * δ ^ 2 ≤ (2 : ℝ) ^ (-p - 1))
    (hineq : (2 : ℝ) ^ (-p) * EU ≤ (A / δ) ^ p * Eτ + C * δ ^ 2 * EU) :
    EU ≤ (2 : ℝ) ^ (p + 1) * (A / δ) ^ p * Eτ := by
  have hpow_half : (2 : ℝ) ^ (-p) - (2 : ℝ) ^ (-p - 1) = (2 : ℝ) ^ (-p - 1) := by
    have : (2 : ℝ) ^ (-p) = 2 * (2 : ℝ) ^ (-p - 1) := by
      have heq : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-p - 1) = (2 : ℝ) ^ (-p) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [Real.rpow_one] at heq
      exact heq.symm
    linarith
  have hstep : (2 : ℝ) ^ (-p - 1) * EU ≤ (A / δ) ^ p * Eτ := by
    have hsub : ((2 : ℝ) ^ (-p) - (2 : ℝ) ^ (-p - 1)) * EU = (2 : ℝ) ^ (-p - 1) * EU := by
      rw [hpow_half]
    have : C * δ ^ 2 * EU ≤ (2 : ℝ) ^ (-p - 1) * EU := mul_le_mul_of_nonneg_right habs hEU
    linarith
  have hmul : (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ (-p - 1) * EU) ≤
      (2 : ℝ) ^ (p + 1) * ((A / δ) ^ p * Eτ) :=
    mul_le_mul_of_nonneg_left hstep (by positivity)
  have hcancel : (2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (-p - 1) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  calc EU = (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ (-p - 1) * EU) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (2 : ℝ) ^ (p + 1) * ((A / δ) ^ p * Eτ) := hmul
    _ = (2 : ℝ) ^ (p + 1) * (A / δ) ^ p * Eτ := by ring

/-- Short-interval `V^r` interpolation inequality from Section 2:
    `∑_j d_j^r ≤ osc^{r - r_0} * ∑_j d_j^{r_0}` when `0 ≤ d_j ≤ osc` and `r_0 < r`. -/
theorem short_interval_interpolation {m : ℕ} {d : Fin m → ℝ} {osc r r₀ : ℝ}
    (hr₀ : 0 < r₀) (hrr : r₀ < r)
    (hd0 : ∀ j, 0 ≤ d j) (hd_le : ∀ j, d j ≤ osc) :
    ∑ j : Fin m, d j ^ r ≤ osc ^ (r - r₀) * ∑ j : Fin m, d j ^ r₀ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hsplit : d j ^ r = d j ^ (r - r₀) * d j ^ r₀ := by
    by_cases h : d j = 0
    · simp [h, Real.zero_rpow (by linarith : r ≠ 0), Real.zero_rpow (by linarith : r - r₀ ≠ 0)]
    · rw [← Real.rpow_add (lt_of_le_of_ne (hd0 j) (Ne.symm h))]
      congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (hd0 j) (hd_le j) (by linarith))
    (Real.rpow_nonneg (hd0 j) r₀)

end R256
