import Mathlib

/-!
# R367 Section 2: A Bound for the First Singular Values

Formalization of Section 2 of *Critical Growth in Orthonormal Strichartz Estimates on the Line*
by Y. Peng, H. Tang, and Z. Zheng.

Contents:
1. Schur kernel integral identity: `∫ v in Ioi 0, v^(-1/2) * (u + v)^(-1) = π * u^(-1/2)` for `u > 0`.
2. Telescoping dyadic equal-mass partition model and Lemma 2.1 (`prefix_singular_values_bound`).
3. Harmonic partial sum lower bound: `∑ n ∈ Icc 1 N, (1 : ℝ) / n ≥ Real.log (1 + N)`.
4. Abel summation by parts (`abel_majorization`) and discrete Hölder majorization.
5. `p`-series integral comparison: `∑ n ∈ Icc 1 N, (n : ℝ)^(-r) ≤ 1 + (r - 1)^(-1)` for `r > 1`.
6. Corollary 2.2 (`schatten_q_bound`): `‖A‖_{S^q} ≤ C * D * ‖w‖₂ * (q - 2)^(-1/2)` for `2 < q ≤ 3`.
-/

noncomputable section

open Real Finset BigOperators MeasureTheory Set

namespace R367

/-! ### 1. Schur kernel integral identity -/

/-- Exact Schur integral on `(0, ∞)` used for the off-diagonal Hilbert-Schmidt bound:
`∫_{0}^{∞} v^{-1/2} (u + v)^{-1} dv = π u^{-1/2}` for `u > 0`.
Proved via the substitution `v = u z²`, `dv = 2 u z dz`, reducing to
`∫_{0}^{∞} (1 + z²)^{-1} dz = π / 2`. -/
theorem schur_kernel_integral {u : ℝ} (hu : 0 < u) :
    ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * (u + v)⁻¹ = Real.pi * u ^ (-(1 / 2 : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hinv_arctan : ∫ z in Set.Ioi (0 : ℝ), (1 + z ^ 2)⁻¹ = Real.pi / 2 := by
    have htend : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (fun x _ => by simpa [one_div] using Real.hasDerivAt_arctan x)
      (integrableOn_Ioi_deriv_of_nonneg (a := (0 : ℝ))
        (continuousAt_arctan.continuousWithinAt)
        (fun x _ => by simpa [one_div] using Real.hasDerivAt_arctan x)
        (fun x _ => by positivity)
        htend)
      htend
    simpa [Real.arctan_zero] using h1
  -- Change of variables v = u * z^2 via f(z) = u * z^2 on Set.Ioi 0
  have hcov : ∫ v in Set.Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * (u + v)⁻¹ =
      ∫ z in Set.Ioi (0 : ℝ), (2 * u * z) • ((u * z ^ 2) ^ (-(1 / 2 : ℝ)) * (u + u * z ^ 2)⁻¹) := by
    have himg : (fun z : ℝ => u * z ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact mul_pos hu (sq_pos_of_pos hz)
      · intro hv
        refine ⟨Real.sqrt (v / u), Real.sqrt_pos.mpr (div_pos hv hu), ?_⟩
        dsimp only
        rw [Real.sq_sqrt (le_of_lt (div_pos hv hu)), mul_div_cancel₀ _ (ne_of_gt hu)]
    have hderiv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun z : ℝ => u * z ^ 2) (2 * u * z) (Set.Ioi 0) z := by
      intro z _
      have := (hasDerivAt_pow 2 z).const_mul u
      convert this.hasDerivWithinAt using 1
      ring
    have hinj : InjOn (fun z : ℝ => u * z ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro a ha b hb hab
      have ha' : 0 < a := ha
      have hb' : 0 < b := hb
      have hsq : a ^ 2 = b ^ 2 := mul_left_cancel₀ (ne_of_gt hu) hab
      nlinarith
    have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hderiv hinj (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * (u + v)⁻¹)
    rw [himg] at h
    rw [h]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi ?_
    intro z hz
    have hzpos : 0 < z := hz
    have hpos : 0 < 2 * u * z := by positivity
    dsimp only
    rw [abs_of_pos hpos]
  rw [hcov]
  have hcongr : ∀ z ∈ Set.Ioi (0 : ℝ),
      (2 * u * z) • ((u * z ^ 2) ^ (-(1 / 2 : ℝ)) * (u + u * z ^ 2)⁻¹) =
      (2 * u ^ (-(1 / 2 : ℝ))) * (1 + z ^ 2)⁻¹ := by
    intro z hz
    have hzpos : 0 < z := hz
    simp only [smul_eq_mul]
    rw [Real.mul_rpow (le_of_lt hu) (sq_nonneg z)]
    have hzpow : (z ^ 2) ^ (-(1 / 2 : ℝ)) = z⁻¹ := by
      rw [← Real.rpow_natCast z 2, ← Real.rpow_mul (le_of_lt hzpos)]
      norm_num
      rw [Real.rpow_neg_one]
    rw [hzpow]
    have hdenom : u + u * z ^ 2 = u * (1 + z ^ 2) := by ring
    rw [hdenom, mul_inv]
    field_simp [ne_of_gt hu, ne_of_gt hzpos]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [MeasureTheory.integral_const_mul, hinv_arctan]
  ring

/-! ### 2. Lemma 2.1: Bound for the first singular values -/

/-- Abstract operator decomposition data arising from the dyadic equal-mass partition
in Section 2 of R367:
- `D_kernel`: kernel constant `D ≥ 0`
- `wNorm`: `‖w‖₂ ≥ 0`
- `C_hls`: the 1D Hardy-Littlewood-Sobolev constant `C_hls > 0`
- `s`: singular values of `A` in decreasing order (0-indexed: `s 0 ≥ s 1 ≥ ... ≥ 0`)
- `op_Dm m`: operator norm bound `‖D_m‖_op` at depth `m`
- `hs_Hm m`: Hilbert-Schmidt norm squared `‖H_m‖_{S²}²` of `H_m = A - D_m`
- `s_Hm m n`: singular values of `H_m`
-/
structure DyadicDecomposition where
  D_kernel : ℝ
  hD : 0 ≤ D_kernel
  wNorm : ℝ
  hw : 0 ≤ wNorm
  C_hls : ℝ
  hC : 0 < C_hls
  s : ℕ → ℝ
  hs_nonneg : ∀ n, 0 ≤ s n
  hs_antitone : Antitone s
  op_Dm : ℕ → ℝ
  hop_Dm_nonneg : ∀ m, 0 ≤ op_Dm m
  hop_Dm_bound : ∀ m, op_Dm m ≤ C_hls * D_kernel * wNorm * (2 : ℝ) ^ (-(m : ℝ) / 2)
  hs_Hm : ℕ → ℝ
  hhs_Hm_bound : ∀ m, hs_Hm m ≤ m * Real.pi * D_kernel ^ 2 * wNorm ^ 2
  s_Hm : ℕ → ℕ → ℝ
  hs_Hm_nonneg : ∀ m n, 0 ≤ s_Hm m n
  hs_Hm_sum_sq : ∀ m N, ∑ n ∈ range N, (s_Hm m n) ^ 2 ≤ hs_Hm m
  s_approx : ∀ m n, s n ≤ s_Hm m n + op_Dm m

/-- **Lemma 2.1 (`prefix`)**, pointwise telescoping step:
`∑_{n < N} s_n(A)² ≤ 2 ‖H_m‖_{S²}² + 2 N ‖D_m‖_op²` for every depth `m`. -/
theorem prefix_sq_sum_le_split (dec : DyadicDecomposition) (m N : ℕ) :
    ∑ n ∈ range N, (dec.s n) ^ 2 ≤
      2 * dec.hs_Hm m + 2 * (N : ℝ) * (dec.op_Dm m) ^ 2 := by
  have hterm : ∀ n ∈ range N,
      (dec.s n) ^ 2 ≤ 2 * (dec.s_Hm m n) ^ 2 + 2 * (dec.op_Dm m) ^ 2 := by
    intro n _
    have h1 := dec.s_approx m n
    have h2 := dec.hs_nonneg n
    nlinarith [sq_nonneg (dec.s_Hm m n - dec.op_Dm m)]
  calc ∑ n ∈ range N, (dec.s n) ^ 2
      ≤ ∑ n ∈ range N, (2 * (dec.s_Hm m n) ^ 2 + 2 * (dec.op_Dm m) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ n ∈ range N, (dec.s_Hm m n) ^ 2 + 2 * (N : ℝ) * (dec.op_Dm m) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
    _ ≤ 2 * dec.hs_Hm m + 2 * (N : ℝ) * (dec.op_Dm m) ^ 2 := by
        linarith [dec.hs_Hm_sum_sq m N]

/-- Key arithmetic bound for `m = ⌈log₂(1 + N)⌉`:
`2^m ≥ 1 + N` and `m ≤ log₂(1 + N) + 1`. -/
theorem ceil_log2_bounds (N : ℕ) :
    let m : ℕ := Nat.ceil (Real.log (1 + (N : ℝ)) / Real.log 2)
    (1 + (N : ℝ)) ≤ (2 : ℝ) ^ m ∧
    (m : ℝ) ≤ Real.log (1 + (N : ℝ)) / Real.log 2 + 1 := by
  intro m
  have h1N : (1 : ℝ) ≤ 1 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hlog_nonneg : 0 ≤ Real.log (1 + (N : ℝ)) := Real.log_nonneg h1N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_nonneg : 0 ≤ Real.log (1 + (N : ℝ)) / Real.log 2 := div_nonneg hlog_nonneg (le_of_lt hlog2_pos)
  constructor
  · have hceil : Real.log (1 + (N : ℝ)) / Real.log 2 ≤ (m : ℝ) := Nat.le_ceil _
    have hmul : Real.log (1 + (N : ℝ)) ≤ (m : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hceil
    calc 1 + (N : ℝ)
        = Real.exp (Real.log (1 + (N : ℝ))) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((m : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = (Real.exp (Real.log 2)) ^ m := by
          rw [← Real.exp_nat_mul]
      _ = (2 : ℝ) ^ m := by rw [Real.exp_log (by norm_num)]
  · exact le_of_lt (Nat.ceil_lt_add_one hx_nonneg)

/-- Elementary lower bound `log 2 ≤ log (1 + N)` for `N ≥ 1`. -/
lemma log_two_le_log_one_add {N : ℕ} (hN : 1 ≤ N) :
    Real.log 2 ≤ Real.log (1 + (N : ℝ)) := by
  apply Real.log_le_log (by norm_num)
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- **Lemma 2.1 (`prefix`)**: For `N ≥ 1`, choosing `m = ⌈log₂(1 + N)⌉`,
`∑_{n < N} s_n(A)² ≤ (4π / log 2 + 2 C_hls² / log 2) * D² * ‖w‖₂² * log(1 + N)`. -/
theorem prefix_singular_values_bound (dec : DyadicDecomposition) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ range N, (dec.s n) ^ 2 ≤
      (4 * Real.pi / Real.log 2 + 2 * dec.C_hls ^ 2 / Real.log 2) *
        dec.D_kernel ^ 2 * dec.wNorm ^ 2 * Real.log (1 + (N : ℝ)) := by
  set m : ℕ := Nat.ceil (Real.log (1 + (N : ℝ)) / Real.log 2)
  have ⟨hpow_ge, hm_le⟩ := ceil_log2_bounds N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (1 + (N : ℝ)) := log_two_le_log_one_add hN
  have hlog_pos : 0 < Real.log (1 + (N : ℝ)) := lt_of_lt_of_le hlog2_pos hlog_ge
  have hsplit := prefix_sq_sum_le_split dec m N
  have hD2w2 : 0 ≤ dec.D_kernel ^ 2 * dec.wNorm ^ 2 := by positivity
  -- Bound the Hilbert-Schmidt term: 2 * hs_Hm m ≤ (4π / log 2) * D² * wNorm² * log(1+N)
  have hHS_part : 2 * dec.hs_Hm m ≤
      4 * Real.pi / Real.log 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * Real.log (1 + (N : ℝ)) := by
    have hm_bound : (m : ℝ) ≤ 2 * Real.log (1 + (N : ℝ)) / Real.log 2 := by
      have h1 : (1 : ℝ) ≤ Real.log (1 + (N : ℝ)) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr hlog_ge
      have h2 : 2 * Real.log (1 + (N : ℝ)) / Real.log 2 =
          2 * (Real.log (1 + (N : ℝ)) / Real.log 2) := by ring
      linarith
    calc 2 * dec.hs_Hm m
        ≤ 2 * ((m : ℝ) * Real.pi * dec.D_kernel ^ 2 * dec.wNorm ^ 2) := by
          linarith [dec.hhs_Hm_bound m]
      _ = 2 * Real.pi * (dec.D_kernel ^ 2 * dec.wNorm ^ 2) * (m : ℝ) := by ring
      _ ≤ 2 * Real.pi * (dec.D_kernel ^ 2 * dec.wNorm ^ 2) *
          (2 * Real.log (1 + (N : ℝ)) / Real.log 2) := by
          apply mul_le_mul_of_nonneg_left hm_bound (by positivity)
      _ = 4 * Real.pi / Real.log 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * Real.log (1 + (N : ℝ)) := by
          ring
  -- Bound the operator-norm term: 2 * N * (op_Dm m)² ≤ (2 C_hls² / log 2) * D² * wNorm² * log(1+N)
  have hOp_part : 2 * (N : ℝ) * (dec.op_Dm m) ^ 2 ≤
      2 * dec.C_hls ^ 2 / Real.log 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * Real.log (1 + (N : ℝ)) := by
    have hsq_op : (dec.op_Dm m) ^ 2 ≤
        dec.C_hls ^ 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * ((2 : ℝ) ^ m)⁻¹ := by
      have h1 := dec.hop_Dm_bound m
      have h2 := dec.hop_Dm_nonneg m
      have hsq : (dec.op_Dm m) ^ 2 ≤
          (dec.C_hls * dec.D_kernel * dec.wNorm * (2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ h2 h1 2
      have hpow2 : ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ) / 2)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have : (-(m : ℝ) / 2) * (2 : ℕ) = -(m : ℝ) := by push_cast; ring
        rw [this, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      calc (dec.op_Dm m) ^ 2
          ≤ (dec.C_hls * dec.D_kernel * dec.wNorm) ^ 2 * ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 := by
            linarith [show (dec.C_hls * dec.D_kernel * dec.wNorm * (2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 =
              (dec.C_hls * dec.D_kernel * dec.wNorm) ^ 2 * ((2 : ℝ) ^ (-(m : ℝ) / 2)) ^ 2 by ring]
        _ = dec.C_hls ^ 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * ((2 : ℝ) ^ m)⁻¹ := by
            rw [hpow2]; ring
    have hN_div : (N : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ 1 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [mul_inv_le_iff₀ hpos, one_mul]
      linarith
    have h1_le : (1 : ℝ) ≤ Real.log (1 + (N : ℝ)) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog_ge
    calc 2 * (N : ℝ) * (dec.op_Dm m) ^ 2
        ≤ 2 * (N : ℝ) * (dec.C_hls ^ 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * ((2 : ℝ) ^ m)⁻¹) := by
          apply mul_le_mul_of_nonneg_left hsq_op (by positivity)
      _ = 2 * dec.C_hls ^ 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * ((N : ℝ) * ((2 : ℝ) ^ m)⁻¹) := by
          ring
      _ ≤ 2 * dec.C_hls ^ 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left hN_div (by positivity)
      _ ≤ 2 * dec.C_hls ^ 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 *
          (Real.log (1 + (N : ℝ)) / Real.log 2) := by
          apply mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = 2 * dec.C_hls ^ 2 / Real.log 2 * dec.D_kernel ^ 2 * dec.wNorm ^ 2 * Real.log (1 + (N : ℝ)) := by
          ring
  linarith

/-! ### 3. Harmonic partial sum lower bound -/

/-- `log(1 + 1/x) ≤ 1/x` for `x > 0`, hence `log(n+2) - log(n+1) ≤ 1/(n+1)`. -/
lemma log_diff_le_inv (n : ℕ) :
    Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1)⁻¹ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [← Real.log_div (ne_of_gt hn2) (ne_of_gt hn1)]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hn2 hn1)
  have h2 : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = ((n : ℝ) + 1)⁻¹ := by
    field_simp [ne_of_gt hn1]
    ring
  linarith

/-- Harmonic partial sum lower bound: `∑_{n=0}^{N-1} 1/(n+1) ≥ log(1 + N)`. -/
theorem harmonic_sum_ge_log (N : ℕ) :
    Real.log (1 + (N : ℝ)) ≤ ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hdiff := log_diff_le_inv N
    push_cast at hdiff ⊢
    rw [show (1 : ℝ) + (N : ℝ) = (N : ℝ) + 1 by ring] at ih
    rw [show (1 : ℝ) + ((N : ℝ) + 1) = (N : ℝ) + 2 by ring]
    linarith

/-! ### 4. Abel summation by parts & discrete Hölder majorization -/

/-- Abel summation by parts (used in Corollary 2.2):
If `∑_{k=0}^{m} a_k ≤ ∑_{k=0}^{m} b_k` for all `m < N`, and `u : ℕ → ℝ` is nonnegative
and antitone (decreasing), then `∑_{n=0}^{N-1} a_n * u_n ≤ ∑_{n=0}^{N-1} b_n * u_n`. -/
theorem abel_majorization {a b u : ℕ → ℝ} {N : ℕ}
    (hsum : ∀ m < N, ∑ k ∈ range (m + 1), a k ≤ ∑ k ∈ range (m + 1), b k)
    (hu_nonneg : ∀ n < N, 0 ≤ u n)
    (hu_anti : ∀ n, n + 1 < N → u (n + 1) ≤ u n) :
    ∑ n ∈ range N, a n * u n ≤ ∑ n ∈ range N, b n * u n := by
  set S : ℕ → ℝ := fun m => ∑ k ∈ range m, (b k - a k)
  have hS_nonneg : ∀ m, 1 ≤ m → m ≤ N → 0 ≤ S m := by
    intro m hm1 hmN
    simp only [S]
    have h := hsum (m - 1) (by omega)
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub] at h
    rw [Finset.sum_sub_distrib]
    linarith
  have hdiff : ∑ n ∈ range N, (b n - a n) * u n =
      ∑ n ∈ range N, (S (n + 1) - S n) * u n := by
    refine Finset.sum_congr rfl ?_
    intro n _
    have : S (n + 1) - S n = b n - a n := by
      simp only [S, Finset.sum_range_succ]
      ring
    rw [this]
  have hnonneg : 0 ≤ ∑ n ∈ range N, (b n - a n) * u n := by
    rw [hdiff]
    cases N with
    | zero => simp
    | succ M =>
      have htelescope : ∀ k ≤ M,
          ∑ n ∈ range (k + 1), (S (n + 1) - S n) * u n =
          S (k + 1) * u k + ∑ n ∈ range k, S (n + 1) * (u n - u (n + 1)) := by
        intro k _
        induction k with
        | zero => simp [S]
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk (by omega), Finset.sum_range_succ]
          ring
      rw [htelescope M le_rfl]
      apply add_nonneg
      · exact mul_nonneg (hS_nonneg (M + 1) (by omega) (by omega)) (hu_nonneg M (by omega))
      · apply Finset.sum_nonneg
        intro n hn
        have hnM : n < M := Finset.mem_range.mp hn
        exact mul_nonneg (hS_nonneg (n + 1) (by omega) (by omega))
          (sub_nonneg.mpr (hu_anti n (by omega)))
  have hsub : ∑ n ∈ range N, (b n - a n) * u n =
      ∑ n ∈ range N, b n * u n - ∑ n ∈ range N, a n * u n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _; ring
  linarith

/-- Weighted `r`-power majorization (Corollary 2.2 core inequality):
For decreasing `a_n ≥ 0`, `b_n ≥ 0`, `r > 1`, if partial sums of `a` are dominated by `b`,
then `∑_{n<N} a_n^r ≤ ∑_{n<N} b_n^r`. -/
theorem rpower_majorization {a b : ℕ → ℝ} {N : ℕ} {r : ℝ} (hr : 1 < r)
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_anti : Antitone a)
    (hb_nonneg : ∀ n, 0 ≤ b n)
    (hsum : ∀ m < N, ∑ k ∈ range (m + 1), a k ≤ ∑ k ∈ range (m + 1), b k) :
    ∑ n ∈ range N, (a n) ^ r ≤ ∑ n ∈ range N, (b n) ^ r := by
  have hr_pos : 0 < r := by linarith
  have hrm1_pos : 0 < r - 1 := by linarith
  set r' : ℝ := r / (r - 1)
  have hconj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    simp only [r']
    field_simp [ne_of_gt hr_pos, ne_of_gt hrm1_pos]
  -- Step 1: Abel majorization with u_n = a_n^(r-1)
  have habel : ∑ n ∈ range N, (a n) ^ r ≤ ∑ n ∈ range N, b n * (a n) ^ (r - 1) := by
    have h1 := abel_majorization (a := a) (b := b) (u := fun n => (a n) ^ (r - 1)) hsum
      (fun n _ => Real.rpow_nonneg (ha_nonneg n) (r - 1))
      (fun n _ => Real.rpow_le_rpow (ha_nonneg (n + 1)) (ha_anti (Nat.le_succ n)) (le_of_lt hrm1_pos))
    have h2 : ∑ n ∈ range N, a n * (a n) ^ (r - 1) = ∑ n ∈ range N, (a n) ^ r := by
      refine Finset.sum_congr rfl ?_
      intro n _
      by_cases h0 : a n = 0
      · simp [h0, Real.zero_rpow (ne_of_gt hr_pos)]
      · have hpos : 0 < a n := lt_of_le_of_ne (ha_nonneg n) (Ne.symm h0)
        rw [← Real.rpow_one_add' (le_of_lt hpos) (by linarith)]
        congr 1; ring
    linarith
  -- Step 2: Discrete Hölder inequality
  have hholder : ∑ n ∈ range N, b n * (a n) ^ (r - 1) ≤
      (∑ n ∈ range N, (b n) ^ r) ^ (1 / r) *
      (∑ n ∈ range N, ((a n) ^ (r - 1)) ^ r') ^ (1 / r') := by
    exact Real.inner_le_Lp_mul_Lq (range N) b (fun n => (a n) ^ (r - 1)) hconj
      |>.trans_eq (by
        congr 2
        · refine Finset.sum_congr rfl ?_; intro n _; rw [abs_of_nonneg (hb_nonneg n)]
        · refine Finset.sum_congr rfl ?_; intro n _
          rw [abs_of_nonneg (Real.rpow_nonneg (ha_nonneg n) (r - 1))])
  -- Simplify ((a n)^(r-1))^r' = (a n)^r
  have hsimp : ∀ n, ((a n) ^ (r - 1)) ^ r' = (a n) ^ r := by
    intro n
    rw [← Real.rpow_mul (ha_nonneg n)]
    congr 1
    simp only [r']
    field_simp [ne_of_gt hrm1_pos]
  simp_rw [hsimp] at hholder
  set A := ∑ n ∈ range N, (a n) ^ r
  set B := ∑ n ∈ range N, (b n) ^ r
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (ha_nonneg n) r)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (hb_nonneg n) r)
  by_cases hA0 : A = 0
  · linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
    have hcomb : A ≤ B ^ (1 / r) * A ^ (1 / r') := habel.trans hholder
    have hsplit : A = A ^ (1 / r) * A ^ (1 / r') := by
      rw [← Real.rpow_add hA_pos]
      have : 1 / r + 1 / r' = 1 := by
        simp only [r']
        field_simp [ne_of_gt hr_pos, ne_of_gt hrm1_pos]
      rw [this, Real.rpow_one]
    have hAr'_pos : 0 < A ^ (1 / r') := Real.rpow_pos_of_pos hA_pos _
    have hAr_le : A ^ (1 / r) ≤ B ^ (1 / r) := by
      have hcomb' : A ^ (1 / r) * A ^ (1 / r') ≤ B ^ (1 / r) * A ^ (1 / r') := by
        linarith [hcomb, hsplit]
      exact le_of_mul_le_mul_right hcomb' hAr'_pos
    have := Real.rpow_le_rpow (Real.rpow_nonneg hA_nonneg _) hAr_le (le_of_lt hr_pos)
    rw [← Real.rpow_mul hA_nonneg, ← Real.rpow_mul hB_nonneg,
      one_div_mul_cancel (ne_of_gt hr_pos), Real.rpow_one, Real.rpow_one] at this
    exact this

/-! ### 5. p-series integral comparison -/

/-- For `r > 1` and `n ≥ 1`, `(n+1)^{-r} ≤ (n^{- (r-1)} - (n+1)^{-(r-1)}) / (r - 1)`. -/
lemma rpow_neg_le_telescope {r : ℝ} (hr : 1 < r) (n : ℕ) :
    ((n : ℝ) + 2) ^ (-r) ≤
      (((n : ℝ) + 1) ^ (1 - r) - ((n : ℝ) + 2) ^ (1 - r)) / (r - 1) := by
  have hrm1_pos : 0 < r - 1 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
  -- Mean value theorem on f(x) = -x^(1-r) / (r-1), f'(x) = x^(-r)
  let f : ℝ → ℝ := fun x => -x ^ (1 - r) / (r - 1)
  have hderiv : ∀ x ∈ Icc ((n : ℝ) + 1) ((n : ℝ) + 2), HasDerivAt f (x ^ (-r)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hn1 hx.1
    have h1 := (Real.hasDerivAt_rpow_const (p := 1 - r) (Or.inl (ne_of_gt hx_pos))).neg.div_const (r - 1)
    convert h1 using 1
    have : 1 - r - 1 = -r := by ring
    rw [this]
    field_simp [ne_of_gt hrm1_pos]
    ring
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-r)) (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
  have hc_pos : 0 < c := lt_of_lt_of_le hn1 (le_of_lt hc.1)
  have hmono : ((n : ℝ) + 2) ^ (-r) ≤ c ^ (-r) := by
    apply Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc.2) (by linarith)
  have hslope : f ((n : ℝ) + 2) - f ((n : ℝ) + 1) =
      (((n : ℝ) + 1) ^ (1 - r) - ((n : ℝ) + 2) ^ (1 - r)) / (r - 1) := by
    simp only [f]; ring
  have hdenom : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
  rw [hdenom, div_one, hslope] at hmv
  linarith

/-- `p`-series integral comparison: `∑_{n=0}^{N-1} (n+1)^{-r} ≤ 1 + (r - 1)^{-1}` for `r > 1`. -/
theorem pseries_sum_le {r : ℝ} (hr : 1 < r) (N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) ^ (-r) ≤ 1 + (r - 1)⁻¹ := by
  have hrm1_pos : 0 < r - 1 := by linarith
  cases N with
  | zero =>
    simp
    positivity
  | succ M =>
    have htele : ∀ k,
        ∑ n ∈ range (k + 1), ((n : ℝ) + 1) ^ (-r) ≤
          1 + (1 - ((k : ℝ) + 1) ^ (1 - r)) / (r - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep := rpow_neg_le_telescope hr k
        push_cast at hstep ⊢
        rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
        have hadd : (1 - ((k : ℝ) + 1) ^ (1 - r)) / (r - 1) +
            (((k : ℝ) + 1) ^ (1 - r) - ((k : ℝ) + 2) ^ (1 - r)) / (r - 1) =
            (1 - ((k : ℝ) + 2) ^ (1 - r)) / (r - 1) := by ring
        linarith
    have hM := htele M
    have hpos_term : 0 ≤ ((M : ℝ) + 1) ^ (1 - r) / (r - 1) := by positivity
    calc ∑ n ∈ range (M + 1), ((n : ℝ) + 1) ^ (-r)
        ≤ 1 + (1 - ((M : ℝ) + 1) ^ (1 - r)) / (r - 1) := hM
      _ ≤ 1 + 1 / (r - 1) := by
          have : (1 - ((M : ℝ) + 1) ^ (1 - r)) / (r - 1) =
              1 / (r - 1) - ((M : ℝ) + 1) ^ (1 - r) / (r - 1) := by ring
          linarith
      _ = 1 + (r - 1)⁻¹ := by rw [one_div]

/-! ### 6. Corollary 2.2: Schatten-`q` bound for `2 < q ≤ 3` -/

/-- **Corollary 2.2 (`sch`)**, finite-prefix form:
If `s : ℕ → ℝ` is nonnegative, decreasing, and satisfies `∑_{n<N} s_n² ≤ K² log(1 + N)`
for all `N ≥ 1`, then for `2 < q ≤ 3` and every `N : ℕ`:
`(∑_{n<N} s_n^q)^{1/q} ≤ √3 * K * (q - 2)^{-1/2}`. -/
theorem schatten_q_bound {s : ℕ → ℝ} {K q : ℝ}
    (hK : 0 ≤ K) (hq2 : 2 < q) (hq3 : q ≤ 3)
    (hs_nonneg : ∀ n, 0 ≤ s n) (hs_anti : Antitone s)
    (hprefix : ∀ N, 1 ≤ N → ∑ n ∈ range N, (s n) ^ 2 ≤ K ^ 2 * Real.log (1 + (N : ℝ)))
    (N : ℕ) :
    (∑ n ∈ range N, (s n) ^ q) ^ (1 / q) ≤ Real.sqrt 3 * K * (q - 2) ^ (-(1 / 2 : ℝ)) := by
  have hq_pos : 0 < q := by linarith
  have hqm2_pos : 0 < q - 2 := by linarith
  by_cases hK0 : K = 0
  · have hs0 : ∀ n, s n = 0 := by
      intro n
      have h := hprefix (n + 1) (by omega)
      rw [hK0] at h
      simp at h
      have hmem : n ∈ range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      have hle : (s n) ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun i _ => sq_nonneg (s i)) hmem).trans h
      nlinarith [sq_nonneg (s n)]
    have hsum0 : ∑ n ∈ range N, (s n) ^ q = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      rw [hs0 n, Real.zero_rpow (ne_of_gt hq_pos)]
    rw [hsum0, Real.zero_rpow (by positivity), hK0]
    simp
  have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
  set r : ℝ := q / 2
  have hr : 1 < r := by simp only [r]; linarith
  set a : ℕ → ℝ := fun n => (s n / K) ^ 2
  set b : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => sq_nonneg _
  have ha_anti : Antitone a := by
    intro i j hij
    simp only [a]
    apply pow_le_pow_left₀ (div_nonneg (hs_nonneg j) (le_of_lt hK_pos))
    exact div_le_div_of_nonneg_right (hs_anti hij) (le_of_lt hK_pos)
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n => by positivity
  have hsum_dom : ∀ m < N, ∑ k ∈ range (m + 1), a k ≤ ∑ k ∈ range (m + 1), b k := by
    intro m _
    have h1 : ∑ k ∈ range (m + 1), a k = (K ^ 2)⁻¹ * ∑ k ∈ range (m + 1), (s k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _; simp only [a]; field_simp [ne_of_gt hK_pos]
    calc ∑ k ∈ range (m + 1), a k
        = (K ^ 2)⁻¹ * ∑ k ∈ range (m + 1), (s k) ^ 2 := h1
      _ ≤ (K ^ 2)⁻¹ * (K ^ 2 * Real.log (1 + ((m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hprefix (m + 1) (by omega)) (by positivity)
      _ = Real.log (1 + ((m + 1 : ℕ) : ℝ)) := by field_simp [ne_of_gt hK_pos]
      _ ≤ ∑ k ∈ range (m + 1), b k := harmonic_sum_ge_log (m + 1)
  have hmaj : ∑ n ∈ range N, (a n) ^ r ≤ ∑ n ∈ range N, (b n) ^ r :=
    rpower_majorization hr ha_nonneg ha_anti hb_nonneg hsum_dom
  have hpser : ∑ n ∈ range N, (b n) ^ r ≤ 1 + 2 / (q - 2) := by
    have heq : ∑ n ∈ range N, (b n) ^ r = ∑ n ∈ range N, ((n : ℝ) + 1) ^ (-r) := by
      refine Finset.sum_congr rfl ?_
      intro n _
      simp only [b]
      rw [Real.inv_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), Real.rpow_neg (by positivity)]
    rw [heq]
    refine (pseries_sum_le hr N).trans_eq ?_
    simp only [r]
    field_simp [ne_of_gt hqm2_pos]
  have hscaled : ∑ n ∈ range N, (s n / K) ^ q ≤ 3 * (q - 2)⁻¹ := by
    have heq : ∀ n, (a n) ^ r = (s n / K) ^ q := by
      intro n
      simp only [a, r]
      rw [← Real.rpow_natCast (s n / K) 2,
        ← Real.rpow_mul (div_nonneg (hs_nonneg n) (le_of_lt hK_pos))]
      congr 1; push_cast; ring
    have h1 : 1 + 2 / (q - 2) ≤ 3 * (q - 2)⁻¹ := by
      have : (1 : ℝ) ≤ (q - 2)⁻¹ := by
        rw [one_le_inv₀ hqm2_pos]; linarith
      rw [div_eq_mul_inv]
      linarith
    calc ∑ n ∈ range N, (s n / K) ^ q
        = ∑ n ∈ range N, (a n) ^ r := by simp_rw [heq]
      _ ≤ ∑ n ∈ range N, (b n) ^ r := hmaj
      _ ≤ 1 + 2 / (q - 2) := hpser
      _ ≤ 3 * (q - 2)⁻¹ := h1
  -- Take the q-th root and compare exponents
  have hroot : (∑ n ∈ range N, (s n / K) ^ q) ^ (1 / q) ≤ (3 * (q - 2)⁻¹) ^ (1 / q) :=
    Real.rpow_le_rpow
      (Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (div_nonneg (hs_nonneg n) (le_of_lt hK_pos)) q))
      hscaled (by positivity)
  have hconst_le : (3 * (q - 2)⁻¹) ^ (1 / q) ≤ Real.sqrt 3 * (q - 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow (le_of_lt hqm2_pos), ← Real.rpow_neg (le_of_lt hqm2_pos)]
    apply mul_le_mul
    · rw [Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [one_div_le_one_div hq_pos (by norm_num)]
      linarith
    · apply Real.rpow_le_rpow_of_exponent_ge hqm2_pos (by linarith)
      rw [neg_le_neg_iff, one_div_le_one_div hq_pos (by norm_num)]
      linarith
    · positivity
    · positivity
  have hsum_eq : (∑ n ∈ range N, (s n / K) ^ q) ^ (1 / q) =
      K⁻¹ * (∑ n ∈ range N, (s n) ^ q) ^ (1 / q) := by
    have : ∑ n ∈ range N, (s n / K) ^ q = K ^ (-q) * ∑ n ∈ range N, (s n) ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [div_eq_mul_inv, Real.mul_rpow (hs_nonneg n) (by positivity),
        Real.inv_rpow (le_of_lt hK_pos), Real.rpow_neg (le_of_lt hK_pos)]
      ring
    rw [this, Real.mul_rpow (by positivity)
      (Finset.sum_nonneg (fun n _ => Real.rpow_nonneg (hs_nonneg n) q))]
    rw [← Real.rpow_mul (le_of_lt hK_pos)]
    have hneg : -q * (1 / q) = -1 := by field_simp [ne_of_gt hq_pos]
    rw [hneg, Real.rpow_neg_one]
  calc (∑ n ∈ range N, (s n) ^ q) ^ (1 / q)
      = K * (K⁻¹ * (∑ n ∈ range N, (s n) ^ q) ^ (1 / q)) := by
        field_simp [ne_of_gt hK_pos]
    _ = K * (∑ n ∈ range N, (s n / K) ^ q) ^ (1 / q) := by rw [hsum_eq]
    _ ≤ K * (Real.sqrt 3 * (q - 2) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hroot.trans hconst_le) (le_of_lt hK_pos)
    _ = Real.sqrt 3 * K * (q - 2) ^ (-(1 / 2 : ℝ)) := by ring

/-- **Corollary 2.2 (`sch`)** combined with Lemma 2.1 (`prefix_singular_values_bound`). -/
theorem schatten_q_of_dyadic (dec : DyadicDecomposition) {q : ℝ} (hq2 : 2 < q) (hq3 : q ≤ 3)
    (N : ℕ) :
    let C0 := Real.sqrt (4 * Real.pi / Real.log 2 + 2 * dec.C_hls ^ 2 / Real.log 2)
    (∑ n ∈ range N, (dec.s n) ^ q) ^ (1 / q) ≤
      Real.sqrt 3 * C0 * dec.D_kernel * dec.wNorm * (q - 2) ^ (-(1 / 2 : ℝ)) := by
  intro C0
  have hK : 0 ≤ C0 * dec.D_kernel * dec.wNorm := by
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) dec.hD) dec.hw
  have hpref : ∀ M, 1 ≤ M →
      ∑ n ∈ range M, (dec.s n) ^ 2 ≤ (C0 * dec.D_kernel * dec.wNorm) ^ 2 * Real.log (1 + (M : ℝ)) := by
    intro M hM
    have h1 := prefix_singular_values_bound dec hM
    have hC0sq : C0 ^ 2 = 4 * Real.pi / Real.log 2 + 2 * dec.C_hls ^ 2 / Real.log 2 :=
      Real.sq_sqrt (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    have hrhs : (C0 * dec.D_kernel * dec.wNorm) ^ 2 * Real.log (1 + (M : ℝ)) =
        (4 * Real.pi / Real.log 2 + 2 * dec.C_hls ^ 2 / Real.log 2) *
          dec.D_kernel ^ 2 * dec.wNorm ^ 2 * Real.log (1 + (M : ℝ)) := by
      rw [mul_pow, mul_pow, hC0sq]
    linarith
  simpa [mul_assoc] using schatten_q_bound hK hq2 hq3 dec.hs_nonneg dec.hs_antitone hpref N

end R367
