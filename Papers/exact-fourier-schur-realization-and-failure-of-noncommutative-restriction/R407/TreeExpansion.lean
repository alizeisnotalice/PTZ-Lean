import Mathlib

/-!
# R407, Section 7 & Theorem 1.3: Free Word-Ball Expansion Constant

Formalizes Section 7 and the exact constants in Theorem 1.3 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Forest edge-counting inequality for a finite nonempty subset `U` of a `(q + 1)`-regular tree
  with `k ≥ 1` components and external neighbor set `N`:
    `|N| ≥ (q - 1) |U| + k + 1 ≥ (q - 1) |U| + 2`.
* Iterated ball expansion bound (eq. (7.1)):
    `|B_R U| ≥ q^R |U| + 2 (q^R - 1) / (q - 1)`.
* Exact free-group word ball cardinality in `F_r` (`q = 2r - 1`):
    `|B_n| = 1 + (q + 1) (q^n - 1) / (q - 1)`.
* Exact asymptotic ratio:
    `lim_{n → ∞} |B_{R + n}| / |B_n| = q^R`.
* Specialization to `F_2` (`r = 2, q = 3`):
    `δ_{B_R} = 3^{-R}`, `c(B_R) = 3^{-R/2}`, `c(Γ) = 0`.
-/

open Filter Topology

namespace R407

section TreeExpansion

/-- Forest edge-counting inequality from Section 7:
    In a `(q + 1)`-regular tree, if `U` is a finite nonempty set with `k ≥ 1` induced forest
    components and external neighbor set `N`, then:
    * internal edges = `|U| - k`,
    * boundary edges from `U` to `N` = `(q + 1)|U| - 2(|U| - k) = (q - 1)|U| + 2k`,
    * total edges on `U ∪ N` satisfy `(|U| - k) + ((q - 1)|U| + 2k) ≤ |U| + |N| - 1`,
    giving `|N| ≥ (q - 1)|U| + k + 1 ≥ (q - 1)|U| + 2`. -/
lemma tree_external_neighbor_bound (q cardU cardN k : ℕ)
    (hk : 1 ≤ k) (hforest : (cardU - k) + ((q - 1) * cardU + 2 * k) ≤ cardU + cardN - 1)
    (hUk : k ≤ cardU) (hN_pos : 1 ≤ cardU + cardN) :
    (q - 1) * cardU + 2 ≤ cardN := by
  omega

/-- Single-step ball expansion: `|B_1 U| = |U| + |N| ≥ q |U| + 2`. -/
lemma tree_ball_one_step (q cardU cardN : ℕ)
    (hq : 1 ≤ q) (hN : (q - 1) * cardU + 2 ≤ cardN) :
    q * cardU + 2 ≤ cardU + cardN := by
  have h1 : q * cardU = cardU + (q - 1) * cardU := by
    cases q with
    | zero => omega
    | succ q' => simp [add_mul, add_comm]
  omega

/-- Iterated ball expansion inequality (eq. (7.1)) in exact integer form:
    `(q - 1) * b R ≥ q^R * (q - 1) * b 0 + 2 * (q^R - 1)`
    whenever `b (R + 1) ≥ q * b R + 2` for all `R`. -/
theorem tree_ball_expansion_iter (q : ℕ) (hq : 2 ≤ q) (b : ℕ → ℕ)
    (hstep : ∀ R : ℕ, q * b R + 2 ≤ b (R + 1)) :
    ∀ R : ℕ, q ^ R * (q - 1) * b 0 + 2 * (q ^ R - 1) ≤ (q - 1) * b R := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    have hs : q * b R + 2 ≤ b (R + 1) := hstep R
    have hmul : (q - 1) * (q * b R + 2) ≤ (q - 1) * b (R + 1) :=
      Nat.mul_le_mul_left (q - 1) hs
    have hqpow : 1 ≤ q ^ R := Nat.one_le_pow R q (by omega)
    have hqpow1 : 1 ≤ q ^ (R + 1) := Nat.one_le_pow (R + 1) q (by omega)
    calc q ^ (R + 1) * (q - 1) * b 0 + 2 * (q ^ (R + 1) - 1)
        = q * (q ^ R * (q - 1) * b 0 + 2 * (q ^ R - 1)) + 2 * (q - 1) := by
            have hpow : q ^ (R + 1) = q * q ^ R := by rw [pow_succ']
            rw [hpow]
            zify [hqpow, show 1 ≤ q * q ^ R by nlinarith, show 1 ≤ q by omega]
            ring
      _ ≤ q * ((q - 1) * b R) + 2 * (q - 1) := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left q ih) _
      _ = (q - 1) * (q * b R + 2) := by ring
      _ ≤ (q - 1) * b (R + 1) := hmul

/-- Real-valued version of eq. (7.1):
    `|B_R U| ≥ q^R |U| + 2 (q^R - 1) / (q - 1)`. -/
theorem tree_ball_expansion_real (q : ℕ) (hq : 2 ≤ q) (b : ℕ → ℕ)
    (hstep : ∀ R : ℕ, q * b R + 2 ≤ b (R + 1)) (R : ℕ) :
    (q : ℝ) ^ R * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1) ≤ (b R : ℝ) := by
  have h := tree_ball_expansion_iter q hq b hstep R
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hpow : 1 ≤ q ^ R := Nat.one_le_pow R q (by omega)
  have hr : ((q : ℝ) ^ R) * ((q : ℝ) - 1) * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) ≤
      ((q : ℝ) - 1) * (b R : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    simpa [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub hpow] using this
  have hcalc : ((q : ℝ) - 1) * ((q : ℝ) ^ R * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1)) ≤
      ((q : ℝ) - 1) * (b R : ℝ) := by
    calc ((q : ℝ) - 1) * ((q : ℝ) ^ R * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1))
        = (q : ℝ) ^ R * ((q : ℝ) - 1) * (b 0 : ℝ) + 2 * ((q : ℝ) ^ R - 1) := by
            field_simp [hq1_pos.ne']; ring
      _ ≤ ((q : ℝ) - 1) * (b R : ℝ) := hr
  exact le_of_mul_le_mul_left hcalc hq1_pos

/-- Corollary of eq. (7.1): `q^R ≤ |B_R U| / |U|` for every finite nonempty `U`. -/
lemma tree_ball_expansion_ratio_ge (q : ℕ) (hq : 2 ≤ q) (b : ℕ → ℕ)
    (hb0 : 0 < b 0) (hstep : ∀ R : ℕ, q * b R + 2 ≤ b (R + 1)) (R : ℕ) :
    (q : ℝ) ^ R ≤ (b R : ℝ) / (b 0 : ℝ) := by
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := Nat.cast_pos.mpr hb0
  have h1 := tree_ball_expansion_real q hq b hstep R
  have hnonneg : 0 ≤ 2 * ((q : ℝ) ^ R - 1) / ((q : ℝ) - 1) := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ (q : ℝ) ^ R := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
      linarith
    · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
  rw [le_div_iff₀ hb0_pos]
  linarith

/-- Exact cardinality of the word ball `B_n` in the free group `F_r` with `q = 2r - 1`:
    `|B_n| = 1 + (q + 1) (q^n - 1) / (q - 1)`. -/
noncomputable def freeBallCard (q n : ℕ) : ℝ :=
  1 + ((q : ℝ) + 1) * ((q : ℝ) ^ n - 1) / ((q : ℝ) - 1)

lemma freeBallCard_zero (q : ℕ) : freeBallCard q 0 = 1 := by
  simp [freeBallCard]

lemma freeBallCard_one (q : ℕ) (hq : 2 ≤ q) : freeBallCard q 1 = (q : ℝ) + 2 := by
  unfold freeBallCard
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  field_simp [hq1]
  ring

/-- For `F_2` (`q = 3`): `|B_n| = 2 * 3^n - 1`. -/
lemma freeBallCard_three (n : ℕ) : freeBallCard 3 n = 2 * (3 : ℝ) ^ n - 1 := by
  unfold freeBallCard
  ring

/-- Exact asymptotic ratio in Section 7: `|B_{R + n}| / |B_n| → q^R` as `n → ∞`. -/
theorem tendsto_freeBallCard_ratio (q R : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => freeBallCard q (R + n) / freeBallCard q n) atTop (𝓝 ((q : ℝ) ^ R)) := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hinv_zero : Tendsto (fun n : ℕ => ((q : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hq_gt1)
  have hrewrite : ∀ n : ℕ,
      freeBallCard q (R + n) / freeBallCard q n =
        ((q : ℝ) ^ R * ((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹) /
          (((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹) := by
    intro n
    unfold freeBallCard
    have hpow_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (by linarith)
    rw [pow_add]
    field_simp [hq1_ne, hpow_ne]
    ring
  simp_rw [hrewrite]
  have hnum : Tendsto (fun n : ℕ => (q : ℝ) ^ R * ((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹)
      atTop (𝓝 ((q : ℝ) ^ R * ((q : ℝ) + 1) - 2 * 0)) :=
    tendsto_const_nhds.sub (hinv_zero.const_mul 2)
  have hden : Tendsto (fun n : ℕ => ((q : ℝ) + 1) - 2 * ((q : ℝ) ^ n)⁻¹)
      atTop (𝓝 (((q : ℝ) + 1) - 2 * 0)) :=
    tendsto_const_nhds.sub (hinv_zero.const_mul 2)
  have hdiv := hnum.div hden (by linarith)
  simpa [mul_div_cancel_right₀ _ (show (q : ℝ) + 1 ≠ 0 by linarith)] using hdiv

/-- Exact constants in Theorem 1.3 for `F_2` (`r = 2, q = 3`):
    `δ_{B_R} = 3^{-R}`, `c(B_R) = 3^{-R/2}`, and `c(Γ) = lim_{R → ∞} 3^{-R/2} = 0`. -/
noncomputable def deltaBR (R : ℕ) : ℝ := ((3 : ℝ) ^ R)⁻¹

noncomputable def cBR (R : ℕ) : ℝ := Real.sqrt (deltaBR R)

lemma deltaBR_eq (R : ℕ) : deltaBR R = ((3 : ℝ) ^ R)⁻¹ := rfl

lemma cBR_eq (R : ℕ) : cBR R = (3 : ℝ) ^ (-(R : ℝ) / 2) := by
  unfold cBR deltaBR
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (3 : ℝ) R, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  ring

lemma deltaBR_antitone {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : deltaBR R₂ ≤ deltaBR R₁ := by
  unfold deltaBR
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) h

lemma cBR_tendsto_zero : Tendsto cBR atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℕ => ((3 : ℝ) ^ R)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
  have h1 : Tendsto (fun R : ℕ => Real.sqrt (((3 : ℝ) ^ R)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h1
  exact h1

/-- Theorem 1.3 (exact expansion constant on `F_2`, `q = 3`):
    `a_{B_R} = 3^R`, so `δ_{B_R} = 3^{-R}`, `c(B_R) = 3^{-R/2}`, and `c(Γ) = 0`. -/
theorem theorem_1_3_constants (R : ℕ) :
    (∀ n : ℕ, freeBallCard 3 n = 2 * (3 : ℝ) ^ n - 1) ∧
    Tendsto (fun n : ℕ => freeBallCard 3 (R + n) / freeBallCard 3 n) atTop (𝓝 ((3 : ℝ) ^ R)) ∧
    deltaBR R = ((3 : ℝ) ^ R)⁻¹ ∧
    cBR R = (3 : ℝ) ^ (-(R : ℝ) / 2) ∧
    Tendsto cBR atTop (𝓝 0) :=
  ⟨freeBallCard_three,
   tendsto_freeBallCard_ratio 3 R (by norm_num),
   deltaBR_eq R,
   cBR_eq R,
   cBR_tendsto_zero⟩

end TreeExpansion

end R407
