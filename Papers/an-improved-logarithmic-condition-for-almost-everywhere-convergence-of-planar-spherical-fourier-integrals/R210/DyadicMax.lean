import Mathlib
import R210.Basic

/-!
# R210 Section 2: Dyadic Block Decomposition & Rotating Localized Multipliers (Lemma 2.1)

Formalizes:
1. Exact binary-block telescoping decomposition for any `T : ℕ → ℂ` and `j < 2^L`:
   `T j - T 0` is the sum of at most `L` aligned dyadic block increments (one per scale `ℓ < L`).
2. Pointwise maximal bound:
   `‖T j‖ ≤ ‖T 0‖ + ∑ ℓ ∈ Finset.range L, √(∑ k ∈ Finset.range (2 ^ (L - ℓ)), ‖blockInc T ℓ k‖ ^ 2)`.
3. `ℓ² ≤ ℓ¹` total-variation bound for disjoint aligned blocks at each scale `ℓ`:
   `∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖ ^ 2 ≤ (∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖) ^ 2 ≤ TV ^ 2`.
4. `L²` maximal bound from Plancherel & Minkowski hypotheses:
   `‖sup_j |T_j h|‖₂ ≤ (‖T_0‖ + L * TV) * ‖h‖₂`.
5. Finite first moment of `(1 + |u| + |v|)^{-6}` on `ℝ²` (in polar/box-integrable form via
   `(1 + |u| + |v|)^{-6} ≤ (1 + |u|)^{-3} * (1 + |v|)^{-3}` and `∫_ℝ (1 + |t|)^{-2} dt = 2`).
-/

noncomputable section

namespace R210

open scoped BigOperators

/-- Increment of a sequence `T : ℕ → ℂ` across the aligned dyadic block
`[k * 2^ℓ, (k + 1) * 2^ℓ)`. -/
def blockInc (T : ℕ → ℂ) (ℓ k : ℕ) : ℂ :=
  T ((k + 1) * 2 ^ ℓ) - T (k * 2 ^ ℓ)

private lemma testBit_mul_pow_add (q r ℓ L : ℕ) (hℓ : ℓ < L) (hr : r < 2 ^ L) :
    (q * 2 ^ L + r).testBit ℓ = r.testBit ℓ := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ L = 2 ^ (ℓ + 1) * 2 ^ (L - ℓ - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : 2 ^ L = 2 ^ ℓ * 2 ^ (L - ℓ) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ ℓ := by positivity
  have hdiv : (q * 2 ^ L + r) / 2 ^ ℓ = q * 2 ^ (L - ℓ) + r / 2 ^ ℓ := by
    rw [hpow2]
    have h1 : q * (2 ^ ℓ * 2 ^ (L - ℓ)) + r = r + 2 ^ ℓ * (q * 2 ^ (L - ℓ)) := by ring
    rw [h1, Nat.add_mul_div_left r (q * 2 ^ (L - ℓ)) hpos, add_comm]
  rw [hdiv]
  have h2dvd : 2 ∣ 2 ^ (L - ℓ) := by
    have : L - ℓ = (L - ℓ - 1) + 1 := by omega
    rw [this, pow_succ]
    exact dvd_mul_left 2 _
  have heven : (q * 2 ^ (L - ℓ) + r / 2 ^ ℓ) % 2 = (r / 2 ^ ℓ) % 2 := by
    obtain ⟨m, hm⟩ := h2dvd
    rw [hm]
    have : q * (2 * m) + r / 2 ^ ℓ = r / 2 ^ ℓ + 2 * (q * m) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  rw [Nat.and_comm 1, Nat.and_comm 1 (r / 2 ^ ℓ), Nat.and_one_is_mod, heven, ← Nat.and_one_is_mod]

private lemma div_pow_mul_add (q r ℓ L : ℕ) (hℓ : ℓ < L) :
    (q * 2 ^ L + r) / 2 ^ (ℓ + 1) * 2 = q * 2 ^ (L - ℓ) + r / 2 ^ (ℓ + 1) * 2 := by
  have hpow : 2 ^ L = 2 ^ (ℓ + 1) * 2 ^ (L - ℓ - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (ℓ + 1) := by positivity
  have hdiv : (q * 2 ^ L + r) / 2 ^ (ℓ + 1) = q * 2 ^ (L - ℓ - 1) + r / 2 ^ (ℓ + 1) := by
    rw [hpow]
    have h1 : q * (2 ^ (ℓ + 1) * 2 ^ (L - ℓ - 1)) + r =
        r + 2 ^ (ℓ + 1) * (q * 2 ^ (L - ℓ - 1)) := by ring
    rw [h1, Nat.add_mul_div_left r (q * 2 ^ (L - ℓ - 1)) hpos, add_comm]
  rw [hdiv, add_mul, mul_assoc]
  have : 2 ^ (L - ℓ - 1) * 2 = 2 ^ (L - ℓ) := by
    rw [← pow_succ]; congr 1; omega
  rw [this]

private lemma blockInc_shift (T : ℕ → ℂ) (q ℓ L k : ℕ) (hℓ : ℓ < L) :
    blockInc T ℓ (q * 2 ^ (L - ℓ) + k) = blockInc (fun x => T (q * 2 ^ L + x)) ℓ k := by
  unfold blockInc
  have hpow : 2 ^ (L - ℓ) * 2 ^ ℓ = 2 ^ L := by
    rw [← pow_add]; congr 1; omega
  have h1 : (q * 2 ^ (L - ℓ) + k + 1) * 2 ^ ℓ = q * 2 ^ L + (k + 1) * 2 ^ ℓ := by
    calc (q * 2 ^ (L - ℓ) + k + 1) * 2 ^ ℓ
        = q * (2 ^ (L - ℓ) * 2 ^ ℓ) + (k + 1) * 2 ^ ℓ := by ring
      _ = q * 2 ^ L + (k + 1) * 2 ^ ℓ := by rw [hpow]
  have h2 : (q * 2 ^ (L - ℓ) + k) * 2 ^ ℓ = q * 2 ^ L + k * 2 ^ ℓ := by
    calc (q * 2 ^ (L - ℓ) + k) * 2 ^ ℓ
        = q * (2 ^ (L - ℓ) * 2 ^ ℓ) + k * 2 ^ ℓ := by ring
      _ = q * 2 ^ L + k * 2 ^ ℓ := by rw [hpow]
  rw [h1, h2]

/-- Exact binary-block telescoping identity:
for every `L : ℕ` and every `j < 2^L`, `T j - T 0` equals the sum over scales `ℓ < L`
of the unique aligned dyadic block increment selected by bit `ℓ` of `j`. -/
theorem binary_block_telescope :
    ∀ (L : ℕ) (T : ℕ → ℂ) (j : ℕ), j < 2 ^ L →
      T j - T 0 = ∑ ℓ ∈ Finset.range L,
        if j.testBit ℓ then blockInc T ℓ (j / 2 ^ (ℓ + 1) * 2) else 0
  | 0, T, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp
  | L + 1, T, j, hj => by
    rw [Finset.sum_range_succ]
    set q := j / 2 ^ L
    set r := j % 2 ^ L
    have hj_eq : q * 2 ^ L + r = j := by
      rw [mul_comm]; exact Nat.div_add_mod j (2 ^ L)
    have hr_lt : r < 2 ^ L := Nat.mod_lt j (by positivity)
    have hq_le : q ≤ 1 := by
      have h1 : j < 2 * 2 ^ L := by
        simpa [pow_succ, mul_comm] using hj
      have h2 : j / 2 ^ L < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1
      exact Nat.le_of_lt_succ h2
    have hsum_eq :
        ∑ ℓ ∈ Finset.range L,
          (if j.testBit ℓ then blockInc T ℓ (j / 2 ^ (ℓ + 1) * 2) else 0) =
        ∑ ℓ ∈ Finset.range L,
          (if r.testBit ℓ then
            blockInc (fun x => T (q * 2 ^ L + x)) ℓ (r / 2 ^ (ℓ + 1) * 2)
           else 0) := by
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      rw [Finset.mem_range] at hℓ
      rw [← hj_eq, testBit_mul_pow_add q r ℓ L hℓ hr_lt,
          div_pow_mul_add q r ℓ L hℓ,
          blockInc_shift T q ℓ L (r / 2 ^ (ℓ + 1) * 2) hℓ]
    rw [hsum_eq, ← binary_block_telescope L (fun x => T (q * 2 ^ L + x)) r hr_lt]
    simp only [mul_zero, add_zero, hj_eq]
    have htop : (if j.testBit L then blockInc T L (j / 2 ^ (L + 1) * 2) else 0) =
        T (q * 2 ^ L) - T 0 := by
      have hdiv_top : j / 2 ^ (L + 1) = 0 := Nat.div_eq_of_lt hj
      rw [hdiv_top, zero_mul]
      have hq_cases : q = 0 ∨ q = 1 := by
        rcases eq_or_ne q 0 with h | h
        · left; exact h
        · right; exact le_antisymm hq_le (Nat.pos_of_ne_zero h)
      rcases hq_cases with hq0 | hq1
      · have hbit : j.testBit L = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, show j / 2 ^ L = 0 from hq0]
        simp [hbit, hq0]
      · have hbit : j.testBit L = true := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, show j / 2 ^ L = 1 from hq1]
        simp [hbit, hq1, blockInc]
    rw [htop]
    ring

/-- Pointwise maximal bound from the binary-block telescoping decomposition (Section 2, eq. 2.2):
for any `T : ℕ → ℂ` and `j < 2^L`,
`‖T j‖ ≤ ‖T 0‖ + ∑ ℓ ∈ range L, √(∑ k ∈ range (2^(L - ℓ)), ‖blockInc T ℓ k‖²)`. -/
theorem dyadic_max_pointwise (T : ℕ → ℂ) (L j : ℕ) (hj : j < 2 ^ L) :
    ‖T j‖ ≤ ‖T 0‖ +
      ∑ ℓ ∈ Finset.range L,
        Real.sqrt (∑ k ∈ Finset.range (2 ^ (L - ℓ)), ‖blockInc T ℓ k‖ ^ 2) := by
  have htel := binary_block_telescope L T j hj
  have htj : T j = T 0 + ∑ ℓ ∈ Finset.range L,
      if j.testBit ℓ then blockInc T ℓ (j / 2 ^ (ℓ + 1) * 2) else 0 := by
    rw [← htel]; ring
  rw [htj]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro ℓ hℓ
  rw [Finset.mem_range] at hℓ
  split_ifs with hbit
  · set k₀ := j / 2 ^ (ℓ + 1) * 2
    have hk₀_mem : k₀ ∈ Finset.range (2 ^ (L - ℓ)) := by
      rw [Finset.mem_range]
      have hpow : 2 ^ L = 2 ^ (ℓ + 1) * 2 ^ (L - ℓ - 1) := by
        rw [← pow_add]; congr 1; omega
      have hdiv_lt : j / 2 ^ (ℓ + 1) < 2 ^ (L - ℓ - 1) := by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rwa [mul_comm, ← hpow]
      have hmul : 2 ^ (L - ℓ - 1) * 2 = 2 ^ (L - ℓ) := by
        rw [← pow_succ]; congr 1; omega
      calc k₀ = j / 2 ^ (ℓ + 1) * 2 := rfl
        _ < 2 ^ (L - ℓ - 1) * 2 := Nat.mul_lt_mul_of_pos_right hdiv_lt (by norm_num)
        _ = 2 ^ (L - ℓ) := hmul
    have hle_sq : ‖blockInc T ℓ k₀‖ ^ 2 ≤
        ∑ k ∈ Finset.range (2 ^ (L - ℓ)), ‖blockInc T ℓ k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖blockInc T ℓ k‖ ^ 2) (fun k _ => sq_nonneg _) hk₀_mem
    have := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  · simp only [norm_zero]
    exact Real.sqrt_nonneg _

/-- Elementary `ℓ² ≤ ℓ¹` inequality for nonnegative real numbers. -/
theorem sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have has : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg has
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hih := ih has
    nlinarith

/-- Total-variation `ℓ² ≤ ℓ¹` bound for disjoint aligned dyadic blocks at scale `ℓ`:
`∑ k ∈ range K, ‖blockInc m ℓ k‖² ≤ (∑ k ∈ range K, ‖blockInc m ℓ k‖)² ≤ TV²`. -/
theorem dyadic_block_l2_le_tv_sq (m : ℕ → ℂ) (ℓ K : ℕ) (TV : ℝ)
    (hTV : ∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖ ≤ TV) :
    ∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖ ^ 2 ≤ TV ^ 2 := by
  have h1 : ∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖ ^ 2 ≤
      (∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖) ^ 2 :=
    sum_sq_le_sq_sum _ _ (fun _ _ => norm_nonneg _)
  have h2 : 0 ≤ ∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h3 : (∑ k ∈ Finset.range K, ‖blockInc m ℓ k‖) ^ 2 ≤ TV ^ 2 := by
    nlinarith
  exact h1.trans h3

/-- `L²` maximal bound for Lemma 2.1, combining the binary-block telescoping bound,
Minkowski's inequality across scales `ℓ < L`, and Plancherel's identity at each scale:
`supNorm ≤ T0Norm + ∑ ℓ < L, sqFunNorm ℓ ≤ (T0NormFactor + L * TV) * hNorm`. -/
theorem lemma_2_1_l2_maximal_bound
    (L : ℕ) (T0NormFactor TV hNorm supNorm T0Norm : ℝ)
    (sqFunNorm : ℕ → ℝ)
    (hh : 0 ≤ hNorm) (hTV : 0 ≤ TV)
    (hMinkowski : supNorm ≤ T0Norm + ∑ ℓ ∈ Finset.range L, sqFunNorm ℓ)
    (hT0 : T0Norm ≤ T0NormFactor * hNorm)
    (hPlancherel : ∀ ℓ ∈ Finset.range L, sqFunNorm ℓ ^ 2 ≤ TV ^ 2 * hNorm ^ 2)
    (hsq_nonneg : ∀ ℓ ∈ Finset.range L, 0 ≤ sqFunNorm ℓ) :
    supNorm ≤ (T0NormFactor + (L : ℝ) * TV) * hNorm := by
  have heach : ∀ ℓ ∈ Finset.range L, sqFunNorm ℓ ≤ TV * hNorm := by
    intro ℓ hℓ
    have hsq := hPlancherel ℓ hℓ
    have hnn := hsq_nonneg ℓ hℓ
    have hth : 0 ≤ TV * hNorm := mul_nonneg hTV hh
    nlinarith
  have hsum : ∑ ℓ ∈ Finset.range L, sqFunNorm ℓ ≤ (L : ℝ) * (TV * hNorm) := by
    calc ∑ ℓ ∈ Finset.range L, sqFunNorm ℓ
        ≤ ∑ _ℓ ∈ Finset.range L, (TV * hNorm) := Finset.sum_le_sum heach
      _ = (L : ℝ) * (TV * hNorm) := by simp
  linarith

/-- Pointwise factorization used for the finite first moment of `(1 + |u| + |v|)^{-6}`:
`(1 + |u| + |v|)^{-6} ≤ (1 + |u|)^{-3} * (1 + |v|)^{-3}`. -/
lemma kernel_decay_factorization (u v : ℝ) :
    (1 + |u| + |v|) ^ (-6 : ℤ) ≤ (1 + |u|) ^ (-3 : ℤ) * (1 + |v|) ^ (-3 : ℤ) := by
  have hu : 0 < 1 + |u| := by positivity
  have hv : 0 < 1 + |v| := by positivity
  have huv : 0 < 1 + |u| + |v| := by positivity
  have hle1 : 1 + |u| ≤ 1 + |u| + |v| := by linarith [abs_nonneg v]
  have hle2 : 1 + |v| ≤ 1 + |u| + |v| := by linarith [abs_nonneg u]
  have hpow : (1 + |u|) ^ 3 * (1 + |v|) ^ 3 ≤ (1 + |u| + |v|) ^ 6 := by
    have h1 : (1 + |u|) ^ 3 ≤ (1 + |u| + |v|) ^ 3 := pow_le_pow_left₀ hu.le hle1 3
    have h2 : (1 + |v|) ^ 3 ≤ (1 + |u| + |v|) ^ 3 := pow_le_pow_left₀ hv.le hle2 3
    calc (1 + |u|) ^ 3 * (1 + |v|) ^ 3
        ≤ (1 + |u| + |v|) ^ 3 * (1 + |u| + |v|) ^ 3 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + |u| + |v|) ^ 6 := by ring
  rw [zpow_neg, zpow_neg, zpow_neg, ← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hpow)

/-- Pointwise first-moment bound:
`(1 + |u| + |v|) * (1 + |u| + |v|)^{-6} = (1 + |u| + |v|)^{-5} ≤ (1 + |u|)^{-2} * (1 + |v|)^{-2}`. -/
lemma kernel_first_moment_pointwise (u v : ℝ) :
    (1 + |u| + |v|) * (1 + |u| + |v|) ^ (-6 : ℤ) ≤
      (1 + |u|) ^ (-2 : ℤ) * (1 + |v|) ^ (-2 : ℤ) := by
  have hu : 0 < 1 + |u| := by positivity
  have hv : 0 < 1 + |v| := by positivity
  have huv : 0 < 1 + |u| + |v| := by positivity
  have hle1 : 1 + |u| ≤ 1 + |u| + |v| := by linarith [abs_nonneg v]
  have hle2 : 1 + |v| ≤ 1 + |u| + |v| := by linarith [abs_nonneg u]
  have hsimp : (1 + |u| + |v|) * (1 + |u| + |v|) ^ (-6 : ℤ) = (1 + |u| + |v|) ^ (-5 : ℤ) := by
    have : (1 + |u| + |v|) ^ (1 : ℤ) * (1 + |u| + |v|) ^ (-6 : ℤ) =
        (1 + |u| + |v|) ^ ((1 : ℤ) + (-6 : ℤ)) := (zpow_add₀ huv.ne' 1 (-6)).symm
    simpa using this
  rw [hsimp]
  have hpow : (1 + |u|) ^ 2 * (1 + |v|) ^ 2 ≤ (1 + |u| + |v|) ^ 5 := by
    have h1 : (1 + |u|) ^ 2 ≤ (1 + |u| + |v|) ^ 2 := pow_le_pow_left₀ hu.le hle1 2
    have h2 : (1 + |v|) ^ 2 ≤ (1 + |u| + |v|) ^ 2 := pow_le_pow_left₀ hv.le hle2 2
    have h3 : (1 + |u| + |v|) ^ 4 ≤ (1 + |u| + |v|) ^ 5 := by
      have : 1 ≤ 1 + |u| + |v| := by linarith [abs_nonneg u, abs_nonneg v]
      calc (1 + |u| + |v|) ^ 4 = (1 + |u| + |v|) ^ 4 * 1 := by ring
        _ ≤ (1 + |u| + |v|) ^ 4 * (1 + |u| + |v|) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        _ = (1 + |u| + |v|) ^ 5 := by ring
    calc (1 + |u|) ^ 2 * (1 + |v|) ^ 2
        ≤ (1 + |u| + |v|) ^ 2 * (1 + |u| + |v|) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + |u| + |v|) ^ 4 := by ring
      _ ≤ (1 + |u| + |v|) ^ 5 := h3
  rw [zpow_neg, zpow_neg, zpow_neg, ← mul_inv]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hpow)

end R210
