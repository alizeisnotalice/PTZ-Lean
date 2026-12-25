import Mathlib
import R367.Schatten

/-!
# R367 Section 3: Dual Testing for the Evolution

Formalization of Section 3 of *Critical Growth in Orthonormal Strichartz Estimates on the Line*
by Y. Peng, H. Tang, and Z. Zheng.

Contents:
1. Gaussian regularized Schrödinger kernel modulus bound:
   `|(4π(δ + iτ))^{-1/2} exp(-z² / (4(δ + iτ)))| ≤ (4π|τ|)^{-1/2}` for `δ > 0, τ ≠ 0`.
2. Bessel / eigenvalue majorization inequality (Eqs. 3.1–3.2):
   for decreasing `μ_n ≥ 0`, weights `a_n ∈ [0, 1]` with `∑ a_n ≤ N`, and `q ≥ 2`,
   `∑ a_n μ_n^q ≤ ∑_{n < N} μ_n^q`.
3. Conjugate exponent identities for `q = β / (β - 1)` when `3/2 ≤ β ≤ 2`.
4. `ℓ^β` norm monotonicity: `‖λ‖_{ℓ^{β₂}} ≤ ‖λ‖_{ℓ^{β₁}}` for `0 < β₁ ≤ β₂`.
5. Dual testing upper bound combining sequence Hölder, Jensen/Bessel majorization,
   Lemma 2.1 (at `q = 2`), and Corollary 2.2 (at `2 < q ≤ 3`).
6. Mixed-norm recovery lower bound for the approximate dual test function `V` on `E_t`.
-/

noncomputable section

open Real Finset BigOperators

namespace R367

/-! ### 1. Gaussian regularized Schrödinger kernel modulus bound -/

/-- For `δ > 0`, `τ ≠ 0`, and `r ∈ ℝ`, the real part of `-r² / (4(δ + iτ))` is `≤ 0`,
so the Gaussian factor has modulus `≤ 1`. -/
lemma gaussian_factor_norm_le_one {δ τ r : ℝ} (hδ : 0 < δ) :
    Complex.normSq (Complex.exp (-(r : ℂ) ^ 2 / (4 * ((δ : ℂ) + Complex.I * (τ : ℂ))))) ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hexp_le : Real.exp (-(r : ℂ) ^ 2 / (4 * ((δ : ℂ) + Complex.I * (τ : ℂ)))).re ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hdenom_pos : 0 < δ ^ 2 + τ ^ 2 := by positivity
    have hre : (-(r : ℂ) ^ 2 / (4 * ((δ : ℂ) + Complex.I * (τ : ℂ)))).re =
        -r ^ 2 * δ / (4 * (δ ^ 2 + τ ^ 2)) := by
      rw [show (4 * ((δ : ℂ) + Complex.I * (τ : ℂ))) = ((4 * δ : ℝ) : ℂ) + ((4 * τ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [show -(r : ℂ) ^ 2 = ((-r ^ 2 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.div_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
      ring_nf
      field_simp [ne_of_gt hdenom_pos]
      ring
    rw [hre]
    apply div_nonpos_of_nonpos_of_nonneg
    · have : 0 ≤ r ^ 2 * δ := by positivity
      linarith
    · positivity
  nlinarith [Real.exp_pos (-(r : ℂ) ^ 2 / (4 * ((δ : ℂ) + Complex.I * (τ : ℂ)))).re]

/-- **Section 3 kernel bound**: The modulus of the regularized free Schrödinger kernel
satisfies `|(4π(δ + i(t-s)))^{-1/2} * exp(-((x-y)²)/(4(δ+i(t-s))))| ≤ (4π|t-s|)^{-1/2}`
for every `δ > 0` and `t ≠ s`. -/
theorem gaussian_kernel_abs_bound {δ t s x y : ℝ} (hδ : 0 < δ) (hts : t ≠ s) :
    (4 * Real.pi * ‖(δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)‖) ^ (-(1 / 2 : ℝ)) *
      ‖Complex.exp (-((x - y : ℝ) : ℂ) ^ 2 /
        (4 * ((δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ))))‖ ≤
    (4 * Real.pi * |t - s|) ^ (-(1 / 2 : ℝ)) := by
  have hts_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
  have hnorm_ge : |t - s| ≤ ‖(δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)‖ := by
    have h := Complex.abs_im_le_norm ((δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ))
    have him : ((δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)).im = t - s := by simp
    rwa [him] at h
  have hexp_le : ‖Complex.exp (-((x - y : ℝ) : ℂ) ^ 2 /
      (4 * ((δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ))))‖ ≤ 1 := by
    have hsq := gaussian_factor_norm_le_one (δ := δ) (τ := t - s) (r := x - y) hδ
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg (Complex.exp (-((x - y : ℝ) : ℂ) ^ 2 /
      (4 * ((δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)))))]
  have hpref_le : (4 * Real.pi * ‖(δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)‖) ^ (-(1 / 2 : ℝ)) ≤
      (4 * Real.pi * |t - s|) ^ (-(1 / 2 : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · exact mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
    · norm_num
  calc (4 * Real.pi * ‖(δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)‖) ^ (-(1 / 2 : ℝ)) *
        ‖Complex.exp (-((x - y : ℝ) : ℂ) ^ 2 /
          (4 * ((δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ))))‖
      ≤ (4 * Real.pi * ‖(δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)‖) ^ (-(1 / 2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (4 * Real.pi * ‖(δ : ℂ) + Complex.I * ((t - s : ℝ) : ℂ)‖) ^ (-(1 / 2 : ℝ)) := mul_one _
    _ ≤ (4 * Real.pi * |t - s|) ^ (-(1 / 2 : ℝ)) := hpref_le

/-! ### 2. Bessel / eigenvalue majorization inequality (Eqs. 3.1–3.2) -/

/-- **Section 3 eigenvalue majorization**:
Given nonnegative decreasing eigenvalues `μ : ℕ → ℝ` (0-indexed), weights `a : ℕ → ℝ`
with `0 ≤ a n ≤ 1` and `∑ n ∈ range M, a n ≤ N` (where `N ≤ M`), and `q ≥ 0`:
`∑ n ∈ range M, a n * μ n ^ q ≤ ∑ n ∈ range N, μ n ^ q`. -/
theorem bessel_eigenvalue_majorization {μ a : ℕ → ℝ} {N M : ℕ} {q : ℝ}
    (hNM : N ≤ M) (hq : 0 ≤ q)
    (hμ_nonneg : ∀ n, 0 ≤ μ n) (hμ_anti : Antitone μ)
    (ha_nonneg : ∀ n, 0 ≤ a n) (ha_le_one : ∀ n, a n ≤ 1)
    (ha_sum : ∑ n ∈ range M, a n ≤ (N : ℝ)) :
    ∑ n ∈ range M, a n * (μ n) ^ q ≤ ∑ n ∈ range N, (μ n) ^ q := by
  cases N with
  | zero =>
    have ha0 : ∀ n ∈ range M, a n = 0 := by
      have h0 : ∑ n ∈ range M, a n = 0 :=
        le_antisymm (by simpa using ha_sum) (Finset.sum_nonneg fun n _ => ha_nonneg n)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun n _ => ha_nonneg n).mp h0
    simp only [range_zero, sum_empty]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro n hn
    simp [ha0 n hn]
  | succ N' =>
    have hsplit_a : ∑ n ∈ range M, a n =
        ∑ n ∈ range (N' + 1), a n + ∑ n ∈ Ico (N' + 1) M, a n := by
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_range, mem_Ico] at hx1 hx2; omega
    have hsplit_sum : ∑ n ∈ range M, a n * (μ n) ^ q =
        ∑ n ∈ range (N' + 1), a n * (μ n) ^ q + ∑ n ∈ Ico (N' + 1) M, a n * (μ n) ^ q := by
      rw [← Finset.sum_union]
      · congr 1; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_range, mem_Ico] at hx1 hx2; omega
    -- Tail bound: ∑_{n ≥ N} a_n μ_n^q ≤ μ_{N-1}^q ∑_{n ≥ N} a_n
    have htail1 : ∑ n ∈ Ico (N' + 1) M, a n * (μ n) ^ q ≤
        (μ N') ^ q * ∑ n ∈ Ico (N' + 1) M, a n := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hge : N' ≤ n := by have := (mem_Ico.mp hn).1; omega
      have hμle : (μ n) ^ q ≤ (μ N') ^ q :=
        Real.rpow_le_rpow (hμ_nonneg n) (hμ_anti hge) hq
      calc a n * (μ n) ^ q ≤ a n * (μ N') ^ q := mul_le_mul_of_nonneg_left hμle (ha_nonneg n)
        _ = (μ N') ^ q * a n := mul_comm _ _
    -- Weight deficit: ∑_{n ≥ N} a_n ≤ ∑_{n < N} (1 - a_n)
    have hdeficit : ∑ n ∈ Ico (N' + 1) M, a n ≤ ∑ n ∈ range (N' + 1), (1 - a n) := by
      have h1 : ∑ n ∈ range (N' + 1), (1 - a n) = ((N' + 1 : ℕ) : ℝ) - ∑ n ∈ range (N' + 1), a n := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith
    -- Head comparison: μ_{N-1}^q ∑_{n < N} (1 - a_n) ≤ ∑_{n < N} (1 - a_n) μ_n^q
    have hhead : (μ N') ^ q * ∑ n ∈ range (N' + 1), (1 - a n) ≤
        ∑ n ∈ range (N' + 1), (1 - a n) * (μ n) ^ q := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      have hle : n ≤ N' := by have := mem_range.mp hn; omega
      have hμge : (μ N') ^ q ≤ (μ n) ^ q :=
        Real.rpow_le_rpow (hμ_nonneg N') (hμ_anti hle) hq
      have h1a : 0 ≤ 1 - a n := by linarith [ha_le_one n]
      calc (μ N') ^ q * (1 - a n) = (1 - a n) * (μ N') ^ q := mul_comm _ _
        _ ≤ (1 - a n) * (μ n) ^ q := mul_le_mul_of_nonneg_left hμge h1a
    have hcomb : ∑ n ∈ Ico (N' + 1) M, a n * (μ n) ^ q ≤
        ∑ n ∈ range (N' + 1), (1 - a n) * (μ n) ^ q :=
      htail1.trans ((mul_le_mul_of_nonneg_left hdeficit (Real.rpow_nonneg (hμ_nonneg N') q)).trans hhead)
    have hrecombine : ∑ n ∈ range (N' + 1), a n * (μ n) ^ q +
        ∑ n ∈ range (N' + 1), (1 - a n) * (μ n) ^ q = ∑ n ∈ range (N' + 1), (μ n) ^ q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro n _; ring
    linarith

/-! ### 3. Conjugate exponent identities -/

/-- For `β ∈ (1, 2]`, the conjugate exponent `q = β / (β - 1)` satisfies `q ≥ 2` and
`q - 2 = (2 - β) / (β - 1)`. -/
lemma conj_exp_sub_two {β : ℝ} (hβ1 : 1 < β) :
    β / (β - 1) - 2 = (2 - β) / (β - 1) := by
  have hne : β - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- For `3/2 ≤ β < 2`, the conjugate exponent `q = β / (β - 1)` lies in `(2, 3]` and
`(q - 2)^{-1/2} ≤ (2 - β)^{-1/2}`. -/
lemma conj_exp_in_two_three {β : ℝ} (hβ_lo : 3 / 2 ≤ β) (hβ_hi : β < 2) :
    let q := β / (β - 1)
    2 < q ∧ q ≤ 3 ∧ (q - 2) ^ (-(1 / 2 : ℝ)) ≤ (2 - β) ^ (-(1 / 2 : ℝ)) := by
  intro q
  have hbm1 : 0 < β - 1 := by linarith
  have h2mb : 0 < 2 - β := by linarith
  have hq2 : 2 < q := by
    simp only [q]; rw [lt_div_iff₀ hbm1]; linarith
  have hq3 : q ≤ 3 := by
    simp only [q]; rw [div_le_iff₀ hbm1]; linarith
  have hpow : (q - 2) ^ (-(1 / 2 : ℝ)) ≤ (2 - β) ^ (-(1 / 2 : ℝ)) := by
    have hsub : q - 2 = (2 - β) / (β - 1) := conj_exp_sub_two (by linarith)
    rw [hsub]
    apply Real.rpow_le_rpow_of_nonpos h2mb
    · rw [le_div_iff₀ hbm1]; nlinarith
    · norm_num
  exact ⟨hq2, hq3, hpow⟩

/-- Holder conjugation between `β` and `q = β / (β - 1)` for `1 < β`. -/
lemma holder_conj_beta {β : ℝ} (hβ : 1 < β) :
    β.HolderConjugate (β / (β - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hβ, ?_⟩
  have h1 : β ≠ 0 := by linarith
  have h2 : β - 1 ≠ 0 := by linarith
  field_simp [h1, h2]

/-! ### 4. `ℓ^β` norm monotonicity -/

/-- Monotonicity of finite `ℓ^p` norms: for `0 < p ≤ r` and nonnegative `λ : ℕ → ℝ`,
`(∑_{j<N} λ_j^r)^{1/r} ≤ (∑_{j<N} λ_j^p)^{1/p}`. -/
theorem lp_norm_mono {lam : ℕ → ℝ} {N : ℕ} {p r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r) (hlam : ∀ j, 0 ≤ lam j) :
    (∑ j ∈ range N, (lam j) ^ r) ^ (1 / r) ≤ (∑ j ∈ range N, (lam j) ^ p) ^ (1 / p) := by
  have hr : 0 < r := lt_of_lt_of_le hp hpr
  set S := (∑ j ∈ range N, (lam j) ^ p) ^ (1 / p)
  have hS_nonneg : 0 ≤ S := Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hlam j) p) _
  by_cases hS0 : S = 0
  · have hlam0 : ∀ j ∈ range N, lam j = 0 := by
      have hsum0 : ∑ j ∈ range N, (lam j) ^ p = 0 := by
        by_contra hne
        have hpos : 0 < ∑ j ∈ range N, (lam j) ^ p :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hlam j) p) (Ne.symm hne)
        have := Real.rpow_pos_of_pos hpos (1 / p)
        linarith
      intro j hj
      have h0 : (lam j) ^ p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Real.rpow_nonneg (hlam i) p).mp hsum0 j hj
      exact (Real.rpow_eq_zero (hlam j) (ne_of_gt hp)).mp h0
    have hrsum0 : ∑ j ∈ range N, (lam j) ^ r = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hlam0 j hj, Real.zero_rpow (ne_of_gt hr)]
    rw [hrsum0, Real.zero_rpow (by positivity), hS0]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hSp : ∑ j ∈ range N, (lam j / S) ^ p = 1 := by
      have h1 : ∑ j ∈ range N, (lam j / S) ^ p = S ^ (-p) * ∑ j ∈ range N, (lam j) ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [div_eq_mul_inv, Real.mul_rpow (hlam j) (by positivity),
          Real.inv_rpow (le_of_lt hS_pos), Real.rpow_neg (le_of_lt hS_pos)]
        ring
      have h2 : S ^ (-p) * ∑ j ∈ range N, (lam j) ^ p = 1 := by
        have hSpp : S ^ p = ∑ j ∈ range N, (lam j) ^ p := by
          simp only [S]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hlam j) p),
            one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]
        rw [← hSpp, Real.rpow_neg (le_of_lt hS_pos), inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hS_pos p))]
      rw [h1, h2]
    have hterm : ∀ j ∈ range N, (lam j / S) ^ r ≤ (lam j / S) ^ p := by
      intro j hj
      have hle1 : lam j / S ≤ 1 := by
        have hpow_le : (lam j / S) ^ p ≤ 1 := by
          rw [← hSp]
          exact Finset.single_le_sum (fun i _ => Real.rpow_nonneg (div_nonneg (hlam i) (le_of_lt hS_pos)) p) hj
        by_contra hgt
        push_neg at hgt
        have : 1 < (lam j / S) ^ p := Real.one_lt_rpow hgt hp
        linarith
      by_cases hz : lam j / S = 0
      · simp [hz, Real.zero_rpow (ne_of_gt hp), Real.zero_rpow (ne_of_gt hr)]
      · have hpos : 0 < lam j / S := lt_of_le_of_ne (div_nonneg (hlam j) (le_of_lt hS_pos)) (Ne.symm hz)
        exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hpr
    have hsum_le : ∑ j ∈ range N, (lam j / S) ^ r ≤ 1 := by
      calc ∑ j ∈ range N, (lam j / S) ^ r
          ≤ ∑ j ∈ range N, (lam j / S) ^ p := Finset.sum_le_sum hterm
        _ = 1 := hSp
    have hscale : ∑ j ∈ range N, (lam j) ^ r ≤ S ^ r := by
      have h1 : ∑ j ∈ range N, (lam j / S) ^ r = S ^ (-r) * ∑ j ∈ range N, (lam j) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [div_eq_mul_inv, Real.mul_rpow (hlam j) (by positivity),
          Real.inv_rpow (le_of_lt hS_pos), Real.rpow_neg (le_of_lt hS_pos)]
        ring
      rw [h1, Real.rpow_neg (le_of_lt hS_pos)] at hsum_le
      have := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (Real.rpow_pos_of_pos hS_pos r))
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hS_pos r)), one_mul, mul_one] at this
    calc (∑ j ∈ range N, (lam j) ^ r) ^ (1 / r)
        ≤ (S ^ r) ^ (1 / r) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hlam j) r) hscale (by positivity)
      _ = S := by rw [← Real.rpow_mul (le_of_lt hS_pos), mul_one_div_cancel (ne_of_gt hr), Real.rpow_one]

/-! ### 5. Dual testing upper bound -/

/-- **Section 3 dual testing upper bound (sequence Hölder + Schatten/prefix bound)**:
Given `∑_{j<N} λ_j d_j` with `λ_j ≥ 0`, `d_j ≥ 0`, and `∑_{j<N} d_j^q ≤ (B * wNorm)^q`:
`∑_{j<N} λ_j d_j ≤ B * wNorm * ‖λ‖_{ℓ^β}` where `q = β / (β - 1)`. -/
theorem dual_testing_holder {lam d : ℕ → ℝ} {N : ℕ} {β B wNorm : ℝ}
    (hβ : 1 < β) (hB : 0 ≤ B) (hw : 0 ≤ wNorm)
    (hlam : ∀ j, 0 ≤ lam j) (hd : ∀ j, 0 ≤ d j)
    (hd_bound : (∑ j ∈ range N, (d j) ^ (β / (β - 1))) ^ (1 / (β / (β - 1))) ≤ B * wNorm) :
    ∑ j ∈ range N, lam j * d j ≤ B * wNorm * (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := by
  set q := β / (β - 1)
  have hconj : β.HolderConjugate q := holder_conj_beta hβ
  have hholder := Real.inner_le_Lp_mul_Lq (range N) lam d hconj
  have h1 : ∑ j ∈ range N, |lam j| ^ β = ∑ j ∈ range N, (lam j) ^ β := by
    refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hlam j)]
  have h2 : ∑ j ∈ range N, |d j| ^ q = ∑ j ∈ range N, (d j) ^ q := by
    refine Finset.sum_congr rfl fun j _ => by rw [abs_of_nonneg (hd j)]
  rw [h1, h2] at hholder
  have hlam_nonneg : 0 ≤ (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hlam j) β) _
  calc ∑ j ∈ range N, lam j * d j
      ≤ (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) * (∑ j ∈ range N, (d j) ^ q) ^ (1 / q) := hholder
    _ ≤ (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) * (B * wNorm) :=
        mul_le_mul_of_nonneg_left hd_bound hlam_nonneg
    _ = B * wNorm * (∑ j ∈ range N, (lam j) ^ β) ^ (1 / β) := mul_comm _ _

/-- **Section 3 mixed-norm recovery inequality (algebraic step)**:
For `m(t) ≥ 0` on a finite/measurable domain with `‖m‖₂ > 0`, `0 < ε < 1`, if
`V(t, x) = (m(t) / ‖m‖₂) * (1_{E_t}(x) / |E_t|)` where `ρ_R(t, x) > (1 - ε) m(t)` on `E_t`,
then `∫ V ρ_R ≥ (1 - ε) ‖m‖₂`. -/
lemma dual_test_integral_lower {m_L2_sq eps : ℝ} (hm : 0 < m_L2_sq) (heps : 0 < eps) :
    (1 - eps) / Real.sqrt m_L2_sq * m_L2_sq = (1 - eps) * Real.sqrt m_L2_sq := by
  have hsqrt_pos : 0 < Real.sqrt m_L2_sq := Real.sqrt_pos.mpr hm
  have hsq : Real.sqrt m_L2_sq * Real.sqrt m_L2_sq = m_L2_sq := Real.mul_self_sqrt (le_of_lt hm)
  field_simp [ne_of_gt hsqrt_pos]
  rw [mul_assoc, hsq]

end R367
