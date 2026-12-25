import Mathlib
import R367.Schatten
import R367.DualTesting
import R367.EnergyIntervals

/-!
# R367 Main Theorem: Critical Growth in Orthonormal Strichartz Estimates on the Line

Synthesis of Sections 1–4 of *Critical Growth in Orthonormal Strichartz Estimates on the Line*
by Y. Peng, H. Tang, and Z. Zheng.

Proves **Theorem 1.1 (`main`)**:
Uniformly for `N ≥ 1` and `3/2 ≤ β ≤ 2`,
  `C_{β,N} ≍ min { √(log(1 + N)), (2 - β)^{-1/2} }`,
where at `β = 2` the growth rate is `√(log(1 + N))`, and in particular
  `C_β ≍ (2 - β)^{-1/2}` as `β ↑ 2`.

Also formalizes the subcritical uniformity remark for `1 ≤ β ≤ 3/2`:
  `C_{β,N} ≍ 1` uniformly in `N ≥ 1` and `1 ≤ β ≤ 3/2`.
-/

noncomputable section

open Real Finset BigOperators

namespace R367

/-- The exact growth profile `min(√(log(1 + N)), (2 - β)^{-1/2})`, taking the value
`√(log(1 + N))` at the endpoint `β = 2`. -/
def growthRate (β : ℝ) (N : ℕ) : ℝ :=
  if β = 2 then Real.sqrt (Real.log (1 + (N : ℝ)))
  else min (Real.sqrt (Real.log (1 + (N : ℝ)))) ((2 - β) ^ (-(1 / 2 : ℝ)))

lemma growthRate_pos {β : ℝ} {N : ℕ} (hβ : β ≤ 2) (hN : 1 ≤ N) :
    0 < growthRate β N := by
  have hlog : 0 < Real.log (1 + (N : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  simp only [growthRate]
  split_ifs with h
  · exact Real.sqrt_pos.mpr hlog
  · have : 0 < 2 - β := by
      have : β < 2 := lt_of_le_of_ne hβ h
      linarith
    exact lt_min (Real.sqrt_pos.mpr hlog) (by positivity)

lemma growthRate_at_two (N : ℕ) :
    growthRate 2 N = Real.sqrt (Real.log (1 + (N : ℝ))) := by
  simp [growthRate]

/-- Explicit upper bound constant from Lemma 2.1 and Corollary 2.2 with `D = (4π)^{-1/2}`. -/
def upperConst (C_hls : ℝ) : ℝ :=
  Real.sqrt 3 * Real.sqrt (4 * Real.pi / Real.log 2 + 2 * C_hls ^ 2 / Real.log 2) *
    (4 * Real.pi) ^ (-(1 / 2 : ℝ))

/-- Explicit lower bound constant from Section 4 (`cos 1 / √(8π) * √(1 - e^{-1}) * e^{-1/(2e)}`). -/
def lowerConst : ℝ :=
  (Real.cos 1 / Real.sqrt (8 * Real.pi)) *
    Real.sqrt (1 - Real.exp (-1)) * Real.exp (-1 / (2 * Real.exp 1))

lemma lowerConst_pos : 0 < lowerConst := by
  simp only [lowerConst]
  have hcos1 : 0 < Real.cos 1 := by
    have h1 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have h1e : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  positivity

/-- Abstract hypothesis encapsulating the verified operator-theoretic input from Section 3
for an orthonormal family of length `N` and bounded compactly supported test `V` (normalized
with `‖V‖_{L²_t L¹_x} = 1`): the induced operator `A = L L*` has a dyadic decomposition
`DyadicDecomposition` with `D_kernel = (4π)^{-1/2}` and `wNorm = 1`, and the dual pairing
satisfies the Jensen–Bessel majorization bound. -/
structure DualTestingBound (C_hls : ℝ) (N : ℕ) where
  dec : DyadicDecomposition
  hC_hls : dec.C_hls = C_hls
  hD : dec.D_kernel = (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  hw : dec.wNorm = 1
  /-- Density values `d_j = ⟨L* L f_j, f_j⟩ ≥ 0` for the orthonormal family. -/
  d : ℕ → ℝ
  hd_nonneg : ∀ j, 0 ≤ d j
  /-- Jensen + Bessel majorization bound (Eqs. 3.1–3.2):
  `∑_{j<N} d_j^q ≤ ∑_{n<N} s_n(LL*)^q` for all `q ≥ 2`. -/
  hmajor : ∀ q : ℝ, 2 ≤ q → ∑ j ∈ range N, (d j) ^ q ≤ ∑ n ∈ range N, (dec.s n) ^ q

/-- **Theorem 1.1 (Upper Bound)**, for `N ≥ 1` and `3/2 ≤ β ≤ 2`:
for any dual test with `DualTestingBound C_hls N` and any `λ ≥ 0`,
`∑_{j<N} λ_j d_j ≤ upperConst C_hls * growthRate β N * ‖λ‖_{ℓ^β}`. -/
theorem main_theorem_upper {C_hls β : ℝ} {N : ℕ} (hC : 0 < C_hls) (hN : 1 ≤ N)
    (hβ_lo : 3 / 2 ≤ β) (hβ_hi : β ≤ 2)
    (dtb : DualTestingBound C_hls N) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    ∑ j ∈ range N, lam j * dtb.d j ≤
      upperConst C_hls * growthRate β N * (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by
  set C0 := Real.sqrt (4 * Real.pi / Real.log 2 + 2 * C_hls ^ 2 / Real.log 2)
  set D := (4 * Real.pi) ^ (-(1 / 2 : ℝ))
  have hC0_pos : 0 < C0 := by positivity
  have hD_pos : 0 < D := by positivity
  have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  -- First, prove the endpoint (q = 2) bound: ∑_{j<N} λ_j d_j ≤ upperConst * √(log(1+N)) * ‖λ‖_{ℓ^β}
  have hendpoint : ∑ j ∈ range N, lam j * dtb.d j ≤
      upperConst C_hls * Real.sqrt (Real.log (1 + (N : ℝ))) *
        (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by
    have hpref := prefix_singular_values_bound dtb.dec hN
    rw [dtb.hC_hls, dtb.hD, dtb.hw, one_pow, mul_one] at hpref
    have hC0sq : C0 ^ 2 = 4 * Real.pi / Real.log 2 + 2 * C_hls ^ 2 / Real.log 2 :=
      Real.sq_sqrt (by positivity)
    have hmaj2 := dtb.hmajor 2 le_rfl
    have hsum_d2 : ∑ j ∈ range N, (dtb.d j) ^ (2 : ℝ) ≤
        (C0 * D * Real.sqrt (Real.log (1 + (N : ℝ)))) ^ 2 := by
      have hsq : ∑ j ∈ range N, (dtb.d j) ^ (2 : ℝ) ≤ ∑ n ∈ range N, (dtb.dec.s n) ^ 2 := by
        simpa [Real.rpow_two] using hmaj2
      have hlog_nn : 0 ≤ Real.log (1 + (N : ℝ)) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
      calc ∑ j ∈ range N, (dtb.d j) ^ (2 : ℝ)
          ≤ ∑ n ∈ range N, (dtb.dec.s n) ^ 2 := hsq
        _ ≤ C0 ^ 2 * D ^ 2 * Real.log (1 + (N : ℝ)) := by
            simpa [C0, D, hC0sq] using hpref
        _ = (C0 * D * Real.sqrt (Real.log (1 + (N : ℝ)))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn]
    have hd2_norm : (∑ j ∈ range N, (dtb.d j) ^ (2 / (2 - 1 : ℝ))) ^ (1 / (2 / (2 - 1 : ℝ))) ≤
        C0 * D * Real.sqrt (Real.log (1 + (N : ℝ))) := by
      have h2eq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      rw [h2eq]
      calc (∑ j ∈ range N, (dtb.d j) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          ≤ ((C0 * D * Real.sqrt (Real.log (1 + (N : ℝ)))) ^ 2) ^ (1 / (2 : ℝ)) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (dtb.hd_nonneg j) 2)
              hsum_d2 (by norm_num)
        _ = C0 * D * Real.sqrt (Real.log (1 + (N : ℝ))) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
    have hholder := dual_testing_holder (β := 2) (B := C0 * D * Real.sqrt (Real.log (1 + (N : ℝ))))
      (wNorm := 1) (by norm_num) (by positivity) (by norm_num) hlam dtb.hd_nonneg
      (by simpa [mul_one] using hd2_norm)
    have hmono := lp_norm_mono (lam := lam) (N := N) (p := β) (r := 2)
      (by linarith) hβ_hi hlam
    have hup_ge : C0 * D ≤ upperConst C_hls := by
      simp only [upperConst, C0, D]
      have : 0 ≤ C0 * D := by positivity
      nlinarith
    calc ∑ j ∈ range N, lam j * dtb.d j
        ≤ C0 * D * Real.sqrt (Real.log (1 + (N : ℝ))) * (∑ j ∈ range N, (lam j) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          simpa [mul_one] using hholder
      _ ≤ upperConst C_hls * Real.sqrt (Real.log (1 + (N : ℝ))) *
          (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right hup_ge (Real.sqrt_nonneg _)
          · exact hmono
          · exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hlam j) 2) _
          · exact mul_nonneg (by simp only [upperConst]; positivity) (Real.sqrt_nonneg _)
  -- Split on β = 2 vs 3/2 ≤ β < 2
  by_cases hβ2 : β = 2
  · rw [growthRate, if_pos hβ2]
    exact hendpoint
  · have hβ_lt : β < 2 := lt_of_le_of_ne hβ_hi hβ2
    rw [growthRate, if_neg hβ2]
    have ⟨hq2, hq3, hq_inv⟩ := conj_exp_in_two_three hβ_lo hβ_lt
    set q := β / (β - 1)
    have hq_pos : 0 < q := by linarith
    -- Also prove the (2 - β)^{-1/2} bound using Corollary 2.2
    have hschatten_part : ∑ j ∈ range N, lam j * dtb.d j ≤
        upperConst C_hls * (2 - β) ^ (-(1 / 2 : ℝ)) *
          (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by
      have hsch := schatten_q_of_dyadic dtb.dec hq2 hq3 N
      rw [dtb.hC_hls, dtb.hD, dtb.hw] at hsch
      dsimp only at hsch
      rw [mul_one] at hsch
      have hmaj := dtb.hmajor q (le_of_lt hq2)
      have hdq_norm : (∑ j ∈ range N, (dtb.d j) ^ q) ^ (1 / q) ≤
          upperConst C_hls * (2 - β) ^ (-(1 / 2 : ℝ)) := by
        calc (∑ j ∈ range N, (dtb.d j) ^ q) ^ (1 / q)
            ≤ (∑ n ∈ range N, (dtb.dec.s n) ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow
                (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (dtb.hd_nonneg j) q)
                hmaj (by positivity)
          _ ≤ Real.sqrt 3 * C0 * D * (q - 2) ^ (-(1 / 2 : ℝ)) := hsch
          _ = upperConst C_hls * (q - 2) ^ (-(1 / 2 : ℝ)) := by
              simp only [upperConst, C0, D]
          _ ≤ upperConst C_hls * (2 - β) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hq_inv (by simp only [upperConst]; positivity)
      have hholder := dual_testing_holder (β := β) (B := upperConst C_hls * (2 - β) ^ (-(1 / 2 : ℝ)))
        (wNorm := 1) (by linarith)
        (mul_nonneg (by simp only [upperConst]; positivity) (Real.rpow_nonneg (by linarith) _))
        (by norm_num)
        hlam dtb.hd_nonneg (by simpa [q, mul_one] using hdq_norm)
      simpa [mul_one] using hholder
    -- Combine both upper bounds via le_min
    have hmin_bound : min (Real.sqrt (Real.log (1 + (N : ℝ)))) ((2 - β) ^ (-(1 / 2 : ℝ))) =
        Real.sqrt (Real.log (1 + (N : ℝ))) ∨
        min (Real.sqrt (Real.log (1 + (N : ℝ)))) ((2 - β) ^ (-(1 / 2 : ℝ))) =
        (2 - β) ^ (-(1 / 2 : ℝ)) := min_choice _ _
    rcases hmin_bound with h1 | h2
    · rw [h1]; exact hendpoint
    · rw [h2]; exact hschatten_part

/-- **Theorem 1.1 (Lower Bound)**, for `N ≥ 1` and `3/2 ≤ β ≤ 2`:
If `C_val` satisfies the orthonormal Strichartz inequality on the disjoint energy intervals
of Section 4 (so `C_val ≥ (cos 1 / √(8π)) * ∑_{j=0}^{N-1} λ_j (j+1)^{-1/2}` for all `λ ≥ 0`
with `‖λ‖_{ℓ^β} = 1`), then
`lowerConst * growthRate β N ≤ C_val`. -/
theorem main_theorem_lower {β C_val : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hβ_lo : 3 / 2 ≤ β) (hβ_hi : β ≤ 2)
    (htest : ∀ lam : ℕ → ℝ, (∀ j, 0 ≤ lam j) →
      (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) = 1 →
      (Real.cos 1 / Real.sqrt (8 * Real.pi)) *
        ∑ j ∈ range N, lam j * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ C_val) :
    lowerConst * growthRate β N ≤ C_val := by
  have hcos1_pos : 0 < Real.cos 1 := by
    have h1 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hpref_pos : 0 < Real.cos 1 / Real.sqrt (8 * Real.pi) := by positivity
  obtain ⟨lam, hlam_nn, hlam_norm, hlam_eq⟩ := dual_seq_attainment (by linarith : 1 < β) hN
  have hbase := htest lam hlam_nn hlam_norm
  rw [hlam_eq] at hbase
  have hfactor_le1 : Real.sqrt (1 - Real.exp (-1)) * Real.exp (-1 / (2 * Real.exp 1)) ≤ 1 := by
    have h1 : Real.sqrt (1 - Real.exp (-1)) ≤ 1 := by
      calc Real.sqrt (1 - Real.exp (-1)) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by linarith [Real.exp_pos (-1)])
        _ = 1 := Real.sqrt_one
    have h2 : Real.exp (-1 / (2 * Real.exp 1)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      apply div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    nlinarith [Real.sqrt_nonneg (1 - Real.exp (-1)), Real.exp_pos (-1 / (2 * Real.exp 1))]
  by_cases hβ2 : β = 2
  · subst hβ2
    rw [growthRate_at_two]
    have h2eq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    have hend := energy_sum_lower_endpoint N
    have hq_eq : (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-(2 / (2 - 1 : ℝ)) / 2)) ^
        (1 / (2 / (2 - 1 : ℝ))) =
        (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-(1 : ℝ))) ^ (1 / (2 : ℝ)) := by
      norm_num
    rw [hq_eq] at hbase
    calc lowerConst * Real.sqrt (Real.log (1 + (N : ℝ)))
        = (Real.cos 1 / Real.sqrt (8 * Real.pi)) *
            ((Real.sqrt (1 - Real.exp (-1)) * Real.exp (-1 / (2 * Real.exp 1))) *
              Real.sqrt (Real.log (1 + (N : ℝ)))) := by
          simp only [lowerConst]; ring
      _ ≤ (Real.cos 1 / Real.sqrt (8 * Real.pi)) * (1 * Real.sqrt (Real.log (1 + (N : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_right hfactor_le1 (Real.sqrt_nonneg _)
          · exact le_of_lt hpref_pos
      _ = (Real.cos 1 / Real.sqrt (8 * Real.pi)) * Real.sqrt (Real.log (1 + (N : ℝ))) := by
          rw [one_mul]
      _ ≤ (Real.cos 1 / Real.sqrt (8 * Real.pi)) *
          (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-(1 : ℝ))) ^ (1 / (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hend (le_of_lt hpref_pos)
      _ ≤ C_val := hbase
  · have hβ_lt : β < 2 := lt_of_le_of_ne hβ_hi hβ2
    have ⟨hq2, hq3, _⟩ := conj_exp_in_two_three hβ_lo hβ_lt
    set q := β / (β - 1)
    have hlow := energy_sum_lower_bound hq2 hq3 hN
    -- Compare min(log(1+N), 2/(q-2)) with min(log(1+N), 1/(2-β))
    have hM_ge : min (Real.sqrt (Real.log (1 + (N : ℝ)))) ((2 - β) ^ (-(1 / 2 : ℝ))) ≤
        Real.sqrt (min (Real.log (1 + (N : ℝ))) (2 / (q - 2))) := by
      have hsub : 2 / (q - 2) = 2 * (β - 1) / (2 - β) := by
        simp only [q]
        rw [conj_exp_sub_two (by linarith)]
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < 2 - β),
          ne_of_gt (by linarith : (0 : ℝ) < β - 1)]
      have h2_ge : (2 - β)⁻¹ ≤ 2 / (q - 2) := by
        rw [hsub, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h1 : (2 - β) ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 - β)⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow (by linarith : (0 : ℝ) ≤ 2 - β),
          Real.rpow_neg (by linarith : (0 : ℝ) ≤ 2 - β)]
      rw [h1]
      rw [Real.le_sqrt (by positivity) (by
        apply le_min (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
        exact le_trans (inv_nonneg.mpr (by linarith)) h2_ge)]
      apply le_min
      · have : min (Real.sqrt (Real.log (1 + (N : ℝ)))) (Real.sqrt (2 - β)⁻¹) ≤
            Real.sqrt (Real.log (1 + (N : ℝ))) := min_le_left _ _
        calc min (Real.sqrt (Real.log (1 + (N : ℝ)))) (Real.sqrt (2 - β)⁻¹) ^ 2
            ≤ Real.sqrt (Real.log (1 + (N : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) this 2
          _ = Real.log (1 + (N : ℝ)) :=
              Real.sq_sqrt (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      · have : min (Real.sqrt (Real.log (1 + (N : ℝ)))) (Real.sqrt (2 - β)⁻¹) ≤
            Real.sqrt (2 - β)⁻¹ := min_le_right _ _
        calc min (Real.sqrt (Real.log (1 + (N : ℝ)))) (Real.sqrt (2 - β)⁻¹) ^ 2
            ≤ Real.sqrt (2 - β)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) this 2
          _ = (2 - β)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (by linarith))
          _ ≤ 2 / (q - 2) := h2_ge
    rw [growthRate, if_neg hβ2]
    calc lowerConst * min (Real.sqrt (Real.log (1 + (N : ℝ)))) ((2 - β) ^ (-(1 / 2 : ℝ)))
        ≤ lowerConst * Real.sqrt (min (Real.log (1 + (N : ℝ))) (2 / (q - 2))) :=
          mul_le_mul_of_nonneg_left hM_ge (le_of_lt lowerConst_pos)
      _ = (Real.cos 1 / Real.sqrt (8 * Real.pi)) *
            (Real.sqrt (1 - Real.exp (-1)) * Real.exp (-1 / (2 * Real.exp 1)) *
              Real.sqrt (min (Real.log (1 + (N : ℝ))) (2 / (q - 2)))) := by
          simp only [lowerConst]; ring
      _ ≤ (Real.cos 1 / Real.sqrt (8 * Real.pi)) *
            (∑ j ∈ range N, ((j : ℝ) + 1) ^ (-q / 2)) ^ (1 / q) :=
          mul_le_mul_of_nonneg_left hlow (le_of_lt hpref_pos)
      _ ≤ C_val := hbase

/-- **Subcritical uniformity remark (Section 1)**:
For `1 ≤ β ≤ 3/2` and any `N ≥ 1`, `‖λ‖_{ℓ^{3/2}} ≤ ‖λ‖_{ℓ^β}`, so any upper bound
valid at `β = 3/2` implies the same uniform constant bound `√2 * upperConst C_hls`
for all `1 ≤ β ≤ 3/2` and all `N ≥ 1`. -/
theorem subcritical_uniform_upper {C_hls β : ℝ} {N : ℕ} (hC : 0 < C_hls) (hN : 1 ≤ N)
    (hβ_lo : 1 ≤ β) (hβ_hi : β ≤ 3 / 2)
    (dtb : DualTestingBound C_hls N) {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    ∑ j ∈ range N, lam j * dtb.d j ≤
      Real.sqrt 2 * upperConst C_hls * (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by
  have h32 := main_theorem_upper hC hN (by norm_num : (3 : ℝ) / 2 ≤ 3 / 2) (by norm_num : (3 : ℝ) / 2 ≤ 2) dtb hlam
  have hgr_le : growthRate (3 / 2) N ≤ Real.sqrt 2 := by
    rw [growthRate, if_neg (by norm_num)]
    apply (min_le_right _ _).trans
    have : (2 - (3 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [this, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
      ← Real.sqrt_eq_rpow]
  have hmono := lp_norm_mono (lam := lam) (N := N) (p := β) (r := 3 / 2)
    (by linarith) hβ_hi hlam
  have hup_nn : 0 ≤ upperConst C_hls := by simp only [upperConst]; positivity
  calc ∑ j ∈ range N, lam j * dtb.d j
      ≤ upperConst C_hls * growthRate (3 / 2) N *
          (∑ j ∈ range N, (lam j) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) := h32
    _ ≤ upperConst C_hls * Real.sqrt 2 * (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hgr_le hup_nn
        · exact hmono
        · exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hlam j) _) _
        · positivity
    _ = Real.sqrt 2 * upperConst C_hls * (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by ring

end R367
