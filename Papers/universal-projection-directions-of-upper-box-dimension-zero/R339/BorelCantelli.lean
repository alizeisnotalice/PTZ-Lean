import Mathlib
import R339.BoxDim

/-!
# R339 Section 5: Excluding Bad Projections via Borel–Cantelli & Mass Binning

Formalizes Section 5 of Peng–Tang–Zheng
(*Universal Projection Directions of Upper Box Dimension Zero*):
- Dyadic cover count bound: `∑_{j ≥ J} n_j * 2^{-j u} < 1` implies `n_j ≤ 2^{j u}`;
- Tail-mass pigeonhole: if `m ≤ ∑_{j ≥ J} p_j` and `∑_{j ≥ J} j^{-2} < m`,
  then some `j ≥ J` satisfies `p_j ≥ j^{-2}`;
- Mass-binning & Frostman cardinality bounds:
  `|P_θ| ≥ (c_d / 2) * j^{-3} * |P|` and `|P ∩ B(x,r)| ≤ (2 C_σ / c_d) * j^3 * r^t * |P|`;
- Contradiction between CSWZ lower bound `c_1 * δ^{(u+t)/2}` and upper bound `C_2 * δ^{-u}`;
- Borel–Cantelli nullity of `limsup G_j` when `μ(G_j) ≤ j^{-2}` for all large `j`.
-/

namespace R339

open Filter MeasureTheory

noncomputable section

/-- Dyadic cover cardinality bound (Section 5, Eq. (5.1)):
if `n_j ≥ 0` for all `j` and `∑' k, n (J + k) * 2^{-((J + k) : ℝ) * u} < 1`
(summable), then for every `j ≥ J`, `n j ≤ 2^{j * u}`. -/
lemma dyadic_cover_count_le {n : ℕ → ℝ} {u : ℝ} {J : ℕ}
    (hn : ∀ j, 0 ≤ n j)
    (hsumm : Summable (fun k : ℕ => n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u)))
    (hsum_lt : (∑' k : ℕ, n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u)) < 1)
    {j : ℕ} (hj : J ≤ j) :
    n j ≤ (2 : ℝ) ^ ((j : ℝ) * u) := by
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u) := by
    intro k
    exact mul_nonneg (hn _) (Real.rpow_nonneg (by norm_num) _)
  have hle_sum : n j * (2 : ℝ) ^ (-(j : ℝ) * u) ≤
      ∑' k : ℕ, n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u) := by
    have hk : J + (j - J) = j := Nat.add_sub_of_le hj
    have h := hsumm.le_tsum (j - J) (fun k _ => hterm_nonneg k)
    simpa [hk] using h
  have hlt1 : n j * (2 : ℝ) ^ (-(j : ℝ) * u) ≤ 1 := le_of_lt (lt_of_le_of_lt hle_sum hsum_lt)
  have hpow_pos : 0 < (2 : ℝ) ^ ((j : ℝ) * u) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hlt1 (le_of_lt hpow_pos)
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_mul, neg_add_cancel,
    Real.rpow_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Tail-mass pigeonhole (Section 5): if `m ≤ ∑' k, p (J + k)` and
`∑' k, ((J + k : ℕ) : ℝ)^(-2) < m`, then there exists `j ≥ J` such that
`((j : ℝ) ^ 2)⁻¹ ≤ p j`. -/
lemma exists_scale_capturing_inv_sq_mass {p : ℕ → ℝ} {m : ℝ} {J : ℕ}
    (hp_summ : Summable (fun k : ℕ => p (J + k)))
    (hinv_summ : Summable (fun k : ℕ => (((J + k : ℕ) : ℝ) ^ 2)⁻¹))
    (hm_le : m ≤ ∑' k : ℕ, p (J + k))
    (htail_lt : (∑' k : ℕ, (((J + k : ℕ) : ℝ) ^ 2)⁻¹) < m) :
    ∃ j ≥ J, (((j : ℝ) ^ 2)⁻¹) ≤ p j := by
  by_contra hall
  push_neg at hall
  have hsum_le : (∑' k : ℕ, p (J + k)) ≤ ∑' k : ℕ, (((J + k : ℕ) : ℝ) ^ 2)⁻¹ := by
    apply hp_summ.tsum_le_tsum _ hinv_summ
    intro k
    exact le_of_lt (hall (J + k) (Nat.le_add_right J k))
  linarith

/-- Mass-binning lower bound on `|P_θ|` relative to `|P|` (Section 5, Eq. (5.2)):
if `|P| ≤ 1 / a` and `c_d * j^{-3} ≤ 2 * a * |P_θ|` (with `a > 0`), then
`(c_d / 2) * j^{-3} * |P| ≤ |P_θ|`. -/
lemma mass_bin_subset_fraction {cardP cardPθ a cd jinv3 : ℝ}
    (ha : 0 < a) (hcd : 0 ≤ cd) (hj : 0 ≤ jinv3)
    (hP_ub : cardP ≤ 1 / a)
    (hPθ_lb : cd * jinv3 ≤ 2 * a * cardPθ) :
    (cd / 2) * jinv3 * cardP ≤ cardPθ := by
  have h1 : cd * jinv3 / (2 * a) ≤ cardPθ := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : (cd / 2) * jinv3 * cardP ≤ (cd / 2) * jinv3 * (1 / a) :=
    mul_le_mul_of_nonneg_left hP_ub (mul_nonneg (by linarith) hj)
  have h3 : (cd / 2) * jinv3 * (1 / a) = cd * jinv3 / (2 * a) := by
    field_simp [ne_of_gt ha]
  linarith

/-- Mass-binning Frostman spatial estimate (Section 5, Eq. (5.2)–(5.3)):
if `c_d / (2 * a * j^3) ≤ |P|` and `a * |P ∩ B| ≤ C_σ * r^t` (with `a, c_d, j^3 > 0`),
then `|P ∩ B| ≤ (2 * C_σ / c_d) * j^3 * r^t * |P|`. -/
lemma mass_bin_frostman_bound {cardP cardPB a cd Cσ rt j3 : ℝ}
    (ha : 0 < a) (hcd : 0 < cd) (hj3 : 0 < j3) (hCσrt : 0 ≤ Cσ * rt)
    (hP_lb : cd / (2 * a * j3) ≤ cardP)
    (hPB_ub : a * cardPB ≤ Cσ * rt) :
    cardPB ≤ (2 * Cσ / cd) * j3 * rt * cardP := by
  have hPB_div : cardPB ≤ Cσ * rt / a := by
    rw [le_div_iff₀ ha]
    linarith
  have hmul : (2 * Cσ / cd) * j3 * rt * (cd / (2 * a * j3)) ≤
      (2 * Cσ / cd) * j3 * rt * cardP := by
    have hcoeff : 0 ≤ (2 * Cσ / cd) * j3 * rt := by
      have hrewrite : (2 * Cσ / cd) * j3 * rt = (2 * j3 / cd) * (Cσ * rt) := by ring
      rw [hrewrite]
      exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hcd)) hCσrt
    exact mul_le_mul_of_nonneg_left hP_lb hcoeff
  have hcancel : (2 * Cσ / cd) * j3 * rt * (cd / (2 * a * j3)) = Cσ * rt / a := by
    field_simp [ne_of_gt ha, ne_of_gt hcd, ne_of_gt hj3]
    ring
  linarith

/-- Contradiction at large scale `j` between the CSWZ lower bound
`c_1 * 2^{j * (u + t) / 2}` and the bad-projection upper bound
`C_2 * 2^{j * u}` whenever `u < t` and `c_1 > 0`. -/
theorem cswz_projection_contradiction {u t c1 C2 : ℝ}
    (hut : u < t) (hc1 : 0 < c1) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      C2 * (2 : ℝ) ^ ((j : ℝ) * u) < c1 * (2 : ℝ) ^ ((j : ℝ) * ((u + t) / 2)) := by
  have hgap : 0 < (t - u) / 2 := by linarith
  have hbase : 1 < (2 : ℝ) ^ ((t - u) / 2) := Real.one_lt_rpow (by norm_num) hgap
  have htend : Tendsto (fun j : ℕ => ((2 : ℝ) ^ ((t - u) / 2)) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨J, hJ⟩ := htend (C2 / c1 + 1)
  refine ⟨J, fun j hj => ?_⟩
  have h1 : C2 / c1 < ((2 : ℝ) ^ ((t - u) / 2)) ^ j := by linarith [hJ j hj]
  have hpow_eq : ((2 : ℝ) ^ ((t - u) / 2)) ^ j = (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hpow_eq] at h1
  have h2 : C2 < c1 * (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) := by
    have hmul' := (div_lt_iff₀ hc1).mp h1
    linarith
  have hpos_u : 0 < (2 : ℝ) ^ ((j : ℝ) * u) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_lt_mul_of_pos_right h2 hpos_u
  have hexp : (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) * (2 : ℝ) ^ ((j : ℝ) * u) =
      (2 : ℝ) ^ ((j : ℝ) * ((u + t) / 2)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    C2 * (2 : ℝ) ^ ((j : ℝ) * u)
        < c1 * (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) * (2 : ℝ) ^ ((j : ℝ) * u) := hmul
    _ = c1 * ((2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) * (2 : ℝ) ^ ((j : ℝ) * u)) := mul_assoc _ _ _
    _ = c1 * (2 : ℝ) ^ ((j : ℝ) * ((u + t) / 2)) := by rw [hexp]

/-- First Borel–Cantelli criterion for `G_j`: for a finite measure `μ`, if
`μ (G_j) ≤ (j^2)⁻¹` for all sufficiently large `j`, then `μ (limsup G_j atTop) = 0`. -/
theorem bad_projections_limsup_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : ℕ → Set Ω)
    (hG : ∀ᶠ j : ℕ in atTop, μ (G j) ≤ ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹)) :
    μ (Filter.limsup G atTop) = 0 := by
  apply measure_limsup_atTop_eq_zero
  rw [eventually_atTop] at hG
  obtain ⟨J, hJ⟩ := hG
  have hreal_summ : Summable (fun j : ℕ => (((j : ℝ) ^ 2)⁻¹)) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hterm_le : ∀ j : ℕ, μ (G j) ≤
      (if j < J then μ (G j) else 0) + ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹) := by
    intro j
    by_cases hj : j < J
    · simp only [hj, ↓reduceIte]; exact le_self_add
    · simp only [hj, ↓reduceIte, zero_add]
      exact hJ j (Nat.le_of_not_lt hj)
  have hsum_le : (∑' j : ℕ, μ (G j)) ≤
      (∑' j : ℕ, (if j < J then μ (G j) else 0)) +
      (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹)) := by
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum hterm_le
  have hhead_ne_top : (∑' j : ℕ, (if j < J then μ (G j) else 0)) ≠ ⊤ := by
    rw [tsum_eq_sum (s := Finset.range J) (fun j hj => by
      simp [Finset.mem_range] at hj
      simp [Nat.not_lt.mpr hj])]
    exact ENNReal.sum_ne_top.mpr (fun j _ => by
      split_ifs
      · exact measure_ne_top μ (G j)
      · exact ENNReal.zero_ne_top)
  have htail_ne_top : (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hreal_summ]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hhead_ne_top, htail_ne_top⟩) hsum_le

end

end R339
