import R427.Threshold
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# R427 Section 2: Finite Alternating Templates

For `L = 100`, odd `N ≥ 3`, and integer `R ≥ 100`, define:
- `n_i = 100 * R ^ (N - 1 - i)` for `0 ≤ i < N`, and `n_N = 0`.
- `c_i = exp (-L * i / 2)`.
- `T_i(z) = c_i * z ^ n_i`.
- `p_1 = ∑_{i ≤ N, i even} T_i`, `p_2 = ∑_{i ≤ N, i odd} T_i`.
- `A_j = p_j(1)`, `P_j = p_j / A_j`, `F^(N) = (P_1, P_2) / √2`.

We prove the coefficient bounds (2.1), existence of `R` satisfying (2.2),
crossing time ordering, cell dominance, old-term bound (2.3), future-term bound (2.4),
and aggregate cell bounds (2.5).
-/

namespace R427

open Real Finset Complex

/-- Fixed spacing parameter `L = 100`. -/
def Lnat : ℕ := 100

noncomputable def Lval : ℝ := 100

lemma Lval_pos : 0 < Lval := by norm_num [Lval]

/-- Exponents `n_i = 100 * R^(N-1-i)` for `i < N`, and `n_N = 0`. -/
def expNat (N R i : ℕ) : ℕ :=
  if i < N then Lnat * R ^ (N - 1 - i) else 0

lemma expNat_eq_zero_at_N (N R : ℕ) : expNat N R N = 0 := by
  simp [expNat]

lemma expNat_antitone {N R i j : ℕ} (hR : 1 ≤ R) (hij : i ≤ j) :
    expNat N R j ≤ expNat N R i := by
  unfold expNat
  split_ifs with hj hi
  · apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right hR (by omega)
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

lemma expNat_succ_lt {N R i : ℕ} (hR : 2 ≤ R) (hi : i < N) :
    expNat N R (i + 1) < expNat N R i := by
  unfold expNat
  have hi_eq : i < N := hi
  rw [if_pos hi_eq]
  by_cases h1 : i + 1 < N
  · rw [if_pos h1]
    apply Nat.mul_lt_mul_of_pos_left
    · exact Nat.pow_lt_pow_right (by omega : 1 < R) (by omega)
    · norm_num [Lnat]
  · rw [if_neg h1]
    apply Nat.mul_pos (by norm_num [Lnat])
    exact pow_pos (by omega) _

/-- Monomial coefficient `c_i = exp (-L * i / 2)`. -/
noncomputable def coeff (i : ℕ) : ℝ :=
  Real.exp (-Lval * (i : ℝ) / 2)

lemma coeff_pos (i : ℕ) : 0 < coeff i := Real.exp_pos _

lemma coeff_zero : coeff 0 = 1 := by simp [coeff]

lemma coeff_ratio (i j : ℕ) :
    coeff i / coeff j = Real.exp (((j : ℝ) - (i : ℝ)) * Lval / 2) := by
  unfold coeff
  rw [← Real.exp_sub]
  congr 1; ring

/-- Complex monomial `T_i(z) = c_i * z^(n_i)`. -/
noncomputable def monomial (N R i : ℕ) (z : ℂ) : ℂ :=
  (coeff i : ℂ) * z ^ (expNat N R i)

lemma norm_monomial (N R i : ℕ) (z : ℂ) :
    ‖monomial N R i z‖ = coeff i * ‖z‖ ^ (expNat N R i) := by
  unfold monomial
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos i), norm_pow]

/-- Real modulus `|T_i(e^{-t})| = exp(-L * i / 2 - n_i * t)`. -/
noncomputable def modT (N R i : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-Lval * (i : ℝ) / 2 - (expNat N R i : ℝ) * t)

lemma modT_pos (N R i : ℕ) (t : ℝ) : 0 < modT N R i t := Real.exp_pos _

lemma norm_monomial_eq_modT (N R i : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ‖monomial N R i z‖ = modT N R i (-Real.log ‖z‖) := by
  rw [norm_monomial]
  unfold coeff modT
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [← Real.exp_log hnorm_pos, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; rw [Real.log_exp]; ring

/-- Alternating polynomial `p_1` (even indices `0 ≤ i ≤ N`). -/
noncomputable def polyP1 (N R : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ (range (N + 1)).filter Even, monomial N R i z

/-- Alternating polynomial `p_2` (odd indices `0 ≤ i ≤ N`). -/
noncomputable def polyP2 (N R : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ (range (N + 1)).filter Odd, monomial N R i z

/-- Normalization constants `A_1 = p_1(1)` and `A_2 = p_2(1)`. -/
noncomputable def normA1 (N : ℕ) : ℝ :=
  ∑ i ∈ (range (N + 1)).filter Even, coeff i

noncomputable def normA2 (N : ℕ) : ℝ :=
  ∑ i ∈ (range (N + 1)).filter Odd, coeff i

lemma normA1_ge_one (N : ℕ) : 1 ≤ normA1 N := by
  unfold normA1
  have h0 : 0 ∈ (range (N + 1)).filter Even := by
    simp [Nat.even_iff]
  calc (1 : ℝ) = coeff 0 := coeff_zero.symm
    _ ≤ ∑ i ∈ (range (N + 1)).filter Even, coeff i :=
      single_le_sum (fun i _ => le_of_lt (coeff_pos i)) h0

lemma normA2_ge_exp {N : ℕ} (hN : 1 ≤ N) : Real.exp (-Lval / 2) ≤ normA2 N := by
  unfold normA2
  have h1 : 1 ∈ (range (N + 1)).filter Odd := by
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by decide⟩
  calc Real.exp (-Lval / 2) = coeff 1 := by simp [coeff]
    _ ≤ ∑ i ∈ (range (N + 1)).filter Odd, coeff i :=
      single_le_sum (fun i _ => le_of_lt (coeff_pos i)) h1

lemma exp_neg_L_lt_half : Real.exp (-Lval) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : (2 : ℝ) < Real.exp Lval := by
    calc (2 : ℝ) < Real.exp 1 := h1
      _ ≤ Real.exp Lval := Real.exp_le_exp.mpr (by norm_num [Lval])
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp Lval := Real.exp_pos _
  rw [inv_lt_iff_one_lt_mul₀ hpos]
  linarith

lemma sum_geom_even_le (N : ℕ) :
    ∑ i ∈ (range (N + 1)).filter Even, coeff i ≤ 1 / (1 - Real.exp (-Lval)) := by
  have hr_pos : 0 ≤ Real.exp (-Lval) := le_of_lt (Real.exp_pos _)
  have hr_lt : Real.exp (-Lval) < 1 := by linarith [exp_neg_L_lt_half]
  have hsub : ∑ i ∈ (range (N + 1)).filter Even, coeff i ≤
      ∑ k ∈ range (N + 1), (Real.exp (-Lval)) ^ k := by
    have h1 : ∀ i ∈ (range (N + 1)).filter Even,
        coeff i = (Real.exp (-Lval)) ^ (i / 2) := by
      intro i hi
      simp only [mem_filter, Nat.even_iff] at hi
      unfold coeff
      rw [← Real.exp_nat_mul]
      congr 1
      have : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) = (i : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hi.2)
      rw [← this]; ring
    have hinj : Set.InjOn (fun i : ℕ => i / 2) ↑((range (N + 1)).filter Even) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_filter, Nat.even_iff] at ha hb
      dsimp only at hab
      omega
    calc ∑ i ∈ (range (N + 1)).filter Even, coeff i
        = ∑ i ∈ (range (N + 1)).filter Even, (Real.exp (-Lval)) ^ (i / 2) :=
          sum_congr rfl h1
      _ = ∑ k ∈ ((range (N + 1)).filter Even).image (fun i => i / 2), (Real.exp (-Lval)) ^ k := by
          symm; exact sum_image hinj
      _ ≤ ∑ k ∈ range (N + 1), (Real.exp (-Lval)) ^ k := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simp only [mem_image, mem_filter, mem_range] at hx ⊢
            rcases hx with ⟨a, ⟨ha, _⟩, rfl⟩
            omega
          · intro _ _ _; exact pow_nonneg hr_pos _
  have hgeom : ∑ k ∈ range (N + 1), (Real.exp (-Lval)) ^ k ≤ 1 / (1 - Real.exp (-Lval)) := by
    rw [geom_sum_eq (ne_of_lt hr_lt)]
    have hpos : 0 < 1 - Real.exp (-Lval) := by linarith
    have heq : (Real.exp (-Lval) ^ (N + 1) - 1) / (Real.exp (-Lval) - 1) =
        (1 - Real.exp (-Lval) ^ (N + 1)) / (1 - Real.exp (-Lval)) := by
      rw [div_eq_div_iff (ne_of_lt (sub_neg.mpr hr_lt)) (ne_of_gt hpos)]; ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
    linarith [pow_nonneg hr_pos (N + 1)]
  exact le_trans hsub hgeom

lemma normA1_lt_two (N : ℕ) : normA1 N < 2 := by
  have h := sum_geom_even_le N
  have hr := exp_neg_L_lt_half
  have hpos : 0 < 1 - Real.exp (-Lval) := by linarith
  have h2 : 1 / (1 - Real.exp (-Lval)) < 2 := by
    rw [div_lt_iff₀ hpos]; linarith
  exact lt_of_le_of_lt h h2

lemma normA2_lt_two_exp (N : ℕ) : normA2 N < 2 * Real.exp (-Lval / 2) := by
  unfold normA2
  have hpos_e : 0 < Real.exp (-Lval / 2) := Real.exp_pos _
  have hle : ∑ i ∈ (range (N + 1)).filter Odd, coeff i ≤
      Real.exp (-Lval / 2) * ∑ i ∈ (range (N + 1)).filter Even, coeff i := by
    rw [mul_sum]
    have hinj : Set.InjOn (fun i : ℕ => i - 1) ↑((range (N + 1)).filter Odd) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_filter, Nat.odd_iff] at ha hb
      dsimp only at hab
      omega
    have hmap : ∑ i ∈ (range (N + 1)).filter Odd, coeff i =
        ∑ i ∈ (range (N + 1)).filter Odd, Real.exp (-Lval / 2) * coeff (i - 1) := by
      apply sum_congr rfl
      intro i hi
      simp only [mem_filter, Nat.odd_iff] at hi
      unfold coeff
      rw [← Real.exp_add]
      congr 1
      have h1 : 1 ≤ i := by omega
      rw [Nat.cast_sub h1]
      ring
    rw [hmap]
    have himg : ∑ i ∈ (range (N + 1)).filter Odd, Real.exp (-Lval / 2) * coeff (i - 1) =
        ∑ j ∈ ((range (N + 1)).filter Odd).image (· - 1), Real.exp (-Lval / 2) * coeff j := by
      symm
      exact sum_image hinj
    rw [himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_image, mem_filter, mem_range, Nat.odd_iff, Nat.even_iff] at hj ⊢
      rcases hj with ⟨i, ⟨hiN, hodd⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · intro j _ _; exact mul_nonneg (le_of_lt hpos_e) (le_of_lt (coeff_pos j))
  have hA1 : normA1 N < 2 := normA1_lt_two N
  unfold normA1 at hA1
  nlinarith

/-- Normalized generators `P_1 = p_1 / A_1`, `P_2 = p_2 / A_2`. -/
noncomputable def normP1 (N R : ℕ) (z : ℂ) : ℂ := polyP1 N R z / (normA1 N : ℂ)
noncomputable def normP2 (N R : ℕ) (z : ℂ) : ℂ := polyP2 N R z / (normA2 N : ℂ)

/-- Pair norm `‖F^(N)(z)‖ = sqrt((|P_1(z)|^2 + |P_2(z)|^2) / 2)`. -/
noncomputable def pairNormF (N R : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt ((‖normP1 N R z‖ ^ 2 + ‖normP2 N R z‖ ^ 2) / 2)

lemma norm_polyP1_le (N R : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖polyP1 N R z‖ ≤ normA1 N := by
  unfold polyP1 normA1
  calc ‖∑ i ∈ (range (N + 1)).filter Even, monomial N R i z‖
      ≤ ∑ i ∈ (range (N + 1)).filter Even, ‖monomial N R i z‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ (range (N + 1)).filter Even, coeff i := by
        apply sum_le_sum; intro i _
        rw [norm_monomial]
        have : ‖z‖ ^ expNat N R i ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        nlinarith [coeff_pos i]

lemma norm_polyP2_le (N R : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖polyP2 N R z‖ ≤ normA2 N := by
  unfold polyP2 normA2
  calc ‖∑ i ∈ (range (N + 1)).filter Odd, monomial N R i z‖
      ≤ ∑ i ∈ (range (N + 1)).filter Odd, ‖monomial N R i z‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ (range (N + 1)).filter Odd, coeff i := by
        apply sum_le_sum; intro i _
        rw [norm_monomial]
        have : ‖z‖ ^ expNat N R i ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
        nlinarith [coeff_pos i]

lemma norm_P1_le_one (N R : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖normP1 N R z‖ ≤ 1 := by
  unfold normP1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < normA1 N := lt_of_lt_of_le (by norm_num) (normA1_ge_one N)
  rw [abs_of_pos hpos]
  exact (div_le_one hpos).mpr (norm_polyP1_le N R hz)

lemma norm_P2_le_one {N R : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖normP2 N R z‖ ≤ 1 := by
  unfold normP2
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < normA2 N := lt_of_lt_of_le (Real.exp_pos _) (normA2_ge_exp hN)
  rw [abs_of_pos hpos]
  exact (div_le_one hpos).mpr (norm_polyP2_le N R hz)

lemma pairNormF_le_one {N R : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    pairNormF N R z ≤ 1 := by
  unfold pairNormF
  apply Real.sqrt_le_one.mpr
  have h1 : ‖normP1 N R z‖ ^ 2 ≤ 1 := by nlinarith [norm_P1_le_one N R hz, norm_nonneg (normP1 N R z)]
  have h2 : ‖normP2 N R z‖ ^ 2 ≤ 1 := by nlinarith [norm_P2_le_one (R := R) hN hz, norm_nonneg (normP2 N R z)]
  linarith

/-- `σ_N(R) = N * exp((N - R + 1) * L / 2)`. -/
noncomputable def sigmaNR (N R : ℕ) : ℝ :=
  (N : ℝ) * Real.exp (((N : ℝ) - (R : ℝ) + 1) * Lval / 2)

lemma sigmaNR_pos {N R : ℕ} (hN : 0 < N) : 0 < sigmaNR N R := by
  unfold sigmaNR
  exact mul_pos (Nat.cast_pos.mpr hN) (Real.exp_pos _)

/-- Existence of `R ≥ 100` satisfying the gap condition (2.2):
`σ_N(R) ≤ 10^{-6} * (b_* / (1 + ψ(0))) * exp(-L / 2)`. -/
theorem exists_gap_R (ψ : MonotoneWeight) (hdiv : ψ.HasDivergentIntegral) (N : ℕ) :
    ∃ R : ℕ, 100 ≤ R ∧
      sigmaNR N R ≤ (1e-6 : ℝ) * (ψ (((N : ℝ) + 3) * Lval) / (1 + ψ 0)) *
        Real.exp (-Lval / 2) := by
  have hbstar : 0 < ψ (((N : ℝ) + 3) * Lval) :=
    ψ.pos_of_divergent hdiv (mul_nonneg (by positivity) (le_of_lt Lval_pos))
  have hdenom : 0 < 1 + ψ 0 := by linarith [ψ.nonneg 0 le_rfl]
  set target : ℝ := (1e-6 : ℝ) * (ψ (((N : ℝ) + 3) * Lval) / (1 + ψ 0)) *
    Real.exp (-Lval / 2)
  have htarget_pos : 0 < target :=
    mul_pos (mul_pos (by norm_num) (div_pos hbstar hdenom)) (Real.exp_pos _)
  by_cases hN0 : N = 0
  · refine ⟨100, le_rfl, ?_⟩
    simp [sigmaNR, hN0]
    exact le_of_lt htarget_pos
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    -- Need exp((N - R + 1) * 50) ≤ target / N, i.e., (N - R + 1) * 50 ≤ log(target / N)
    set bound : ℝ := (N : ℝ) + 1 - Real.log (target / (N : ℝ)) / (Lval / 2)
    refine ⟨max 100 (Nat.ceil bound), le_max_left _ _, ?_⟩
    set R : ℕ := max 100 (Nat.ceil bound)
    have hR_ge : bound ≤ (R : ℝ) :=
      le_trans (Nat.le_ceil bound) (by exact_mod_cast le_max_right 100 (Nat.ceil bound))
    unfold sigmaNR
    have hexp_le : ((N : ℝ) - (R : ℝ) + 1) * Lval / 2 ≤ Real.log (target / (N : ℝ)) := by
      have hL2 : 0 < Lval / 2 := by norm_num [Lval]
      have hmul : (N : ℝ) + 1 - (R : ℝ) ≤ Real.log (target / (N : ℝ)) / (Lval / 2) := by
        unfold bound at hR_ge; linarith
      have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hL2)
      rw [div_mul_cancel₀ _ (ne_of_gt hL2)] at hmul2
      linarith
    calc (N : ℝ) * Real.exp (((N : ℝ) - (R : ℝ) + 1) * Lval / 2)
        ≤ (N : ℝ) * Real.exp (Real.log (target / (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (le_of_lt hNpos)
      _ = (N : ℝ) * (target / (N : ℝ)) := by rw [Real.exp_log (div_pos htarget_pos hNpos)]
      _ = target := mul_div_cancel₀ target (ne_of_gt hNpos)

/-- Crossing time `x_i = L / (2 * (n_i - n_{i+1}))` for `0 ≤ i < N`. -/
noncomputable def crossingTime (N R i : ℕ) : ℝ :=
  Lval / (2 * ((expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ)))

lemma crossingTime_pos {N R i : ℕ} (hR : 2 ≤ R) (hi : i < N) :
    0 < crossingTime N R i := by
  unfold crossingTime
  have hlt : expNat N R (i + 1) < expNat N R i := expNat_succ_lt hR hi
  have hdiff : (0 : ℝ) < (expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ) := by
    have : (expNat N R (i + 1) : ℝ) < (expNat N R i : ℝ) := by exact_mod_cast hlt
    linarith
  exact div_pos Lval_pos (by linarith)

lemma crossingTime_strictMono {N R i : ℕ} (hR : 3 ≤ R) (hi : i + 1 < N) :
    crossingTime N R i < crossingTime N R (i + 1) := by
  unfold crossingTime
  have hlt1 : expNat N R (i + 1) < expNat N R i := expNat_succ_lt (by omega) (by omega)
  have hlt2 : expNat N R (i + 2) < expNat N R (i + 1) := expNat_succ_lt (by omega) hi
  have hd1 : (0 : ℝ) < (expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hlt1)
  have hd2 : (0 : ℝ) < (expNat N R (i + 1) : ℝ) - (expNat N R (i + 2) : ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast hlt2)
  have hden_lt : (expNat N R (i + 1) : ℝ) - (expNat N R (i + 2) : ℝ) <
      (expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ) := by
    -- n_i - n_{i+1} ≥ R * (n_{i+1} - n_{i+2}) > n_{i+1} - n_{i+2}
    unfold expNat
    rw [if_pos (by omega : i < N), if_pos hi]
    by_cases h2 : i + 2 < N
    · rw [if_pos h2]
      push_cast
      have hsub1 : N - 1 - i = (N - 1 - (i + 1)) + 1 := by omega
      have hsub2 : N - 1 - (i + 1) = (N - 1 - (i + 2)) + 1 := by omega
      rw [hsub1, hsub2]
      simp only [pow_succ]
      have hRpos : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hpow : (0 : ℝ) < (R : ℝ) ^ (N - 1 - (i + 2)) := by positivity
      have hL : (0 : ℝ) < (Lnat : ℝ) := by norm_num [Lnat]
      have hfac : (0 : ℝ) < (Lnat : ℝ) * (R : ℝ) ^ (N - 1 - (i + 2)) * ((R : ℝ) - 1) :=
        mul_pos (mul_pos hL hpow) (by linarith)
      nlinarith
    · rw [if_neg h2]
      push_cast
      have hsub1 : N - 1 - i = (N - 1 - (i + 1)) + 1 := by omega
      have hsub0 : N - 1 - (i + 1) = 0 := by omega
      rw [hsub1, hsub0]
      simp only [zero_add, pow_zero, pow_one, mul_one, CharP.cast_eq_zero, sub_zero]
      have hRpos : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hL : (0 : ℝ) < (Lnat : ℝ) := by norm_num [Lnat]
      have : (3 : ℝ) * (Lnat : ℝ) ≤ (Lnat : ℝ) * (R : ℝ) := by nlinarith
      linarith
  exact div_lt_div_of_pos_left Lval_pos (by linarith) (by linarith)

/-- Adjacent modulus ratio: `|T_i / T_{i+1}| = exp(L/2 - (n_i - n_{i+1}) * t)`. -/
lemma modT_adj_ratio (N R i : ℕ) (t : ℝ) :
    modT N R i t / modT N R (i + 1) t =
      Real.exp (Lval / 2 - ((expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ)) * t) := by
  unfold modT
  rw [← Real.exp_sub]
  congr 1; push_cast; ring

/-- On cell `j` (`x_{j-1} ≤ t ≤ x_j`), `T_j` dominates every adjacent monomial. -/
lemma modT_le_succ_of_le_crossing {N R i : ℕ} {t : ℝ} (hR : 2 ≤ R) (hi : i < N)
    (ht : crossingTime N R i ≤ t) :
    modT N R i t ≤ modT N R (i + 1) t := by
  have hdiv : modT N R i t / modT N R (i + 1) t ≤ 1 := by
    rw [modT_adj_ratio]
    apply Real.exp_le_one_iff.mpr
    have hdiff : (0 : ℝ) < (expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ) := by
      exact sub_pos.mpr (by exact_mod_cast expNat_succ_lt hR hi)
    unfold crossingTime at ht
    have : Lval ≤ t * (2 * ((expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ))) := by
      rwa [div_le_iff₀ (by linarith)] at ht
    linarith
  exact (div_le_one (modT_pos N R (i + 1) t)).mp hdiv

lemma modT_succ_le_of_crossing_le {N R i : ℕ} {t : ℝ} (hR : 2 ≤ R) (hi : i < N)
    (ht : t ≤ crossingTime N R i) :
    modT N R (i + 1) t ≤ modT N R i t := by
  have hge : 1 ≤ modT N R i t / modT N R (i + 1) t := by
    rw [modT_adj_ratio]
    apply Real.one_le_exp
    have hdiff : (0 : ℝ) < (expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ) := by
      exact sub_pos.mpr (by exact_mod_cast expNat_succ_lt hR hi)
    unfold crossingTime at ht
    have : t * (2 * ((expNat N R i : ℝ) - (expNat N R (i + 1) : ℝ))) ≤ Lval := by
      rwa [le_div_iff₀ (by linarith)] at ht
    linarith
  exact (one_le_div (modT_pos N R (i + 1) t)).mp hge

/-- Key upper bound on `n_j * x_j` for `j < N` and `R ≥ 100`: `n_j * x_j ≤ 0.51 * L`. -/
lemma expNat_mul_crossingTime_le {N R j : ℕ} (hR : 100 ≤ R) (hj : j < N) :
    (expNat N R j : ℝ) * crossingTime N R j ≤ 0.51 * Lval := by
  unfold crossingTime
  by_cases hj1 : j + 1 < N
  · have hratio : (expNat N R j : ℝ) /
        ((expNat N R j : ℝ) - (expNat N R (j + 1) : ℝ)) ≤ 1.02 := by
      unfold expNat
      rw [if_pos hj, if_pos hj1]
      push_cast
      have hsub : N - 1 - j = (N - 1 - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      have hRreal : (100 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hpow : (0 : ℝ) < (R : ℝ) ^ (N - 1 - (j + 1)) := by positivity
      have hL : (0 : ℝ) < (Lnat : ℝ) := by norm_num [Lnat]
      have hLP : (0 : ℝ) < (Lnat : ℝ) * (R : ℝ) ^ (N - 1 - (j + 1)) := mul_pos hL hpow
      have hden_pos : (0 : ℝ) < (Lnat : ℝ) * ((R : ℝ) ^ (N - 1 - (j + 1)) * (R : ℝ)) -
          (Lnat : ℝ) * (R : ℝ) ^ (N - 1 - (j + 1)) := by nlinarith
      rw [div_le_iff₀ hden_pos]
      nlinarith
    have hL2 : 0 < Lval / 2 := by norm_num [Lval]
    calc (expNat N R j : ℝ) * (Lval / (2 * ((expNat N R j : ℝ) - (expNat N R (j + 1) : ℝ))))
        = (Lval / 2) * ((expNat N R j : ℝ) /
            ((expNat N R j : ℝ) - (expNat N R (j + 1) : ℝ))) := by
            have hne : (expNat N R j : ℝ) - (expNat N R (j + 1) : ℝ) ≠ 0 := by
              exact ne_of_gt (sub_pos.mpr (by exact_mod_cast expNat_succ_lt (by omega : 2 ≤ R) hj))
            field_simp; ring
      _ ≤ (Lval / 2) * 1.02 := mul_le_mul_of_nonneg_left hratio (le_of_lt hL2)
      _ = 0.51 * Lval := by ring
  · have hn1 : expNat N R (j + 1) = 0 := by unfold expNat; rw [if_neg hj1]
    rw [hn1]
    simp only [CharP.cast_eq_zero, sub_zero]
    have hpos : (0 : ℝ) < (expNat N R j : ℝ) := by
      unfold expNat; rw [if_pos hj]; push_cast
      have hL : (0 : ℝ) < (Lnat : ℝ) := by norm_num [Lnat]
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      exact mul_pos hL (pow_pos hRpos _)
    have heq : (expNat N R j : ℝ) * (Lval / (2 * (expNat N R j : ℝ))) = 0.5 * Lval := by
      field_simp; ring
    rw [heq]
    nlinarith [Lval_pos]

/-- Future-term bound (2.4): for `j < N`, `q ≥ 2`, `t ≤ x_j`, and `R ≥ 100`,
`|T_{j+q}(e^{-t}) / T_j(e^{-t})| ≤ exp(-q * L / 2 + 0.51 * L)`. -/
lemma modT_future_ratio_le {N R j q : ℕ} {t : ℝ} (hR : 100 ≤ R) (hj : j < N)
    (ht : t ≤ crossingTime N R j) (ht0 : 0 ≤ t) :
    modT N R (j + q) t / modT N R j t ≤
      Real.exp (-(q : ℝ) * Lval / 2 + 0.51 * Lval) := by
  unfold modT
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have h1 : (expNat N R j : ℝ) * t ≤ 0.51 * Lval :=
    le_trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
      (expNat_mul_crossingTime_le hR hj)
  have h2 : 0 ≤ (expNat N R (j + q) : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
  push_cast
  linarith

/-- Old-term bound (2.3) pointwise: for `i ≤ j - 2` (i.e. `i + 2 ≤ j`), `j ≤ N`,
`R ≥ 100`, and `t ≥ x_{j-1}`, `|T_i / T_j| ≤ exp((N - R + 1) * L / 2)`. -/
lemma modT_old_ratio_le {N R i j : ℕ} {t : ℝ} (hR : 100 ≤ R) (hj : j ≤ N)
    (hij : i + 2 ≤ j) (ht : crossingTime N R (j - 1) ≤ t) :
    modT N R i t / modT N R j t ≤
      Real.exp (((N : ℝ) - (R : ℝ) + 1) * Lval / 2) := by
  unfold modT
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hjm1_lt : j - 1 < N := by omega
  have hdiff_pos : (0 : ℝ) < (expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ) := by
    have : (j - 1) + 1 = j := by omega
    rw [← this]
    exact sub_pos.mpr (by exact_mod_cast expNat_succ_lt (by omega : 2 ≤ R) hjm1_lt)
  have hni_sub_ge : (R : ℝ) * ((expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ)) ≤
      (expNat N R i : ℝ) - (expNat N R j : ℝ) := by
    have hni_ge_jm2 : expNat N R (j - 2) ≤ expNat N R i :=
      expNat_antitone (by omega) (by omega)
    have hjm2_ge : R * (expNat N R (j - 1) - expNat N R j) ≤
        expNat N R (j - 2) - expNat N R j := by
      unfold expNat
      have hjm2_lt : j - 2 < N := by omega
      rw [if_pos hjm2_lt, if_pos hjm1_lt]
      by_cases hjN : j < N
      · rw [if_pos hjN]
        have he1 : N - 1 - (j - 2) = (N - 1 - (j - 1)) + 1 := by omega
        have he2 : N - 1 - (j - 1) = (N - 1 - j) + 1 := by omega
        rw [he1, he2]
        simp only [pow_succ]
        have : Lnat * (R ^ (N - 1 - j) * R) - Lnat * R ^ (N - 1 - j) ≤
            Lnat * (R ^ (N - 1 - j) * R) := Nat.sub_le _ _
        calc R * (Lnat * (R ^ (N - 1 - j) * R) - Lnat * R ^ (N - 1 - j))
            = Lnat * (R ^ (N - 1 - j) * R * R) - Lnat * (R ^ (N - 1 - j) * R) := by
              rw [Nat.mul_sub_left_distrib]; ring_nf
          _ ≤ Lnat * (R ^ (N - 1 - j) * R * R) - Lnat * R ^ (N - 1 - j) := by
              apply Nat.sub_le_sub_left
              exact Nat.mul_le_mul_left Lnat (Nat.le_mul_of_pos_right _ (by omega))
      · rw [if_neg hjN]
        have he1 : N - 1 - (j - 2) = (N - 1 - (j - 1)) + 1 := by omega
        rw [he1, pow_succ]
        simp only [Nat.sub_zero]
        nlinarith
    have hnat : R * (expNat N R (j - 1) - expNat N R j) ≤ expNat N R i - expNat N R j :=
      le_trans hjm2_ge (Nat.sub_le_sub_right hni_ge_jm2 _)
    have hle1 : expNat N R j ≤ expNat N R (j - 1) := expNat_antitone (by omega) (by omega)
    have hle2 : expNat N R j ≤ expNat N R i := expNat_antitone (by omega) (by omega)
    have hcast : ((R * (expNat N R (j - 1) - expNat N R j) : ℕ) : ℝ) ≤
        ((expNat N R i - expNat N R j : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_sub hle2] at hcast
  have h1 : ((expNat N R i : ℝ) - (expNat N R j : ℝ)) * t ≥ (R : ℝ) * Lval / 2 := by
    have htc : Lval / (2 * ((expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ))) ≤ t := by
      unfold crossingTime at ht
      rwa [show (j - 1) + 1 = j by omega] at ht
    have hmul : (R : ℝ) * ((expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ)) * t ≥
        (R : ℝ) * Lval / 2 := by
      have : Lval ≤ t * (2 * ((expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ))) := by
        rwa [div_le_iff₀ (by linarith)] at htc
      nlinarith [show (0 : ℝ) < (R : ℝ) by exact_mod_cast (by omega : 0 < R)]
    have hle_t : (R : ℝ) * ((expNat N R (j - 1) : ℝ) - (expNat N R j : ℝ)) * t ≤
        ((expNat N R i : ℝ) - (expNat N R j : ℝ)) * t := by
      have ht0 : 0 ≤ t := by
        have hcp : 0 < crossingTime N R (j - 1) := crossingTime_pos (by omega) hjm1_lt
        linarith
      exact mul_le_mul_of_nonneg_right hni_sub_ge ht0
    linarith
  have hji : (j : ℝ) - (i : ℝ) ≤ (N : ℝ) + 1 := by
    have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    linarith [Nat.cast_nonneg (α := ℝ) i]
  nlinarith [Lval_pos]

/-- Sum of old ratios over `i ≤ j - 2` is bounded by `σ_N(R)` (equation (2.3)). -/
lemma sum_old_modT_ratio_le {N R j : ℕ} {t : ℝ} (hR : 100 ≤ R) (hj : j ≤ N)
    (ht : crossingTime N R (j - 1) ≤ t) :
    ∑ i ∈ (range (N + 1)).filter (fun i => i + 2 ≤ j), modT N R i t / modT N R j t ≤
      sigmaNR N R := by
  calc ∑ i ∈ (range (N + 1)).filter (fun i => i + 2 ≤ j), modT N R i t / modT N R j t
      ≤ ∑ _i ∈ (range (N + 1)).filter (fun i => i + 2 ≤ j),
          Real.exp (((N : ℝ) - (R : ℝ) + 1) * Lval / 2) := by
        apply sum_le_sum; intro i hi
        simp only [mem_filter] at hi
        exact modT_old_ratio_le hR hj hi.2 ht
    _ = (((range (N + 1)).filter (fun i => i + 2 ≤ j)).card : ℝ) *
          Real.exp (((N : ℝ) - (R : ℝ) + 1) * Lval / 2) := by
        simp [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * Real.exp (((N : ℝ) - (R : ℝ) + 1) * Lval / 2) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        have hcard : ((range (N + 1)).filter (fun i => i + 2 ≤ j)).card ≤ N := by
          calc ((range (N + 1)).filter (fun i => i + 2 ≤ j)).card
              ≤ (range N).card := by
                apply card_le_card
                intro i hi
                simp only [mem_filter, mem_range] at hi ⊢
                omega
            _ = N := card_range N
        exact_mod_cast hcard

/-- The key numerical constant used in (2.5): `0.99 / (4 * √2) > 1 / 6`. -/
lemma norm_const_gt_one_sixth : (1 : ℝ) / 6 < 0.99 / (4 * Real.sqrt 2) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1.42)]
    norm_num
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 6) (by linarith)]
  linarith

/-- Positive floor (2.6): if a continuous pair norm `‖F^(N)(z)‖` is everywhere
positive on the compact closed unit disk `Metric.closedBall (0 : ℂ) 1`, its
minimum is strictly positive. -/
theorem exists_pos_floor {f : ℂ → ℝ} (hf_cont : ContinuousOn f (Metric.closedBall 0 1))
    (hf_pos : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 < f z) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, μ ≤ f z := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨z0, hz0_mem, hz0_min⟩ := hcomp.exists_isMinOn hne hf_cont
  exact ⟨f z0, hf_pos z0 hz0_mem, fun z hz => hz0_min hz⟩

end R427
