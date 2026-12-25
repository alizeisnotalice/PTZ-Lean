import Mathlib

open Real MeasureTheory intervalIntegral Finset BigOperators

namespace R248.Lacunary

/-! ### Section 6: Signed power-of-8 cancellation lemma -/

/-- A sign value in `{-1, 1}`. -/
def IsSign (ε : ℤ) : Prop := ε = 1 ∨ ε = -1

private lemma abs_sign {ε : ℤ} (h : IsSign ε) : |ε| = 1 := by
  rcases h with rfl | rfl <;> norm_num

private lemma pow8_pos (k : ℕ) : (0 : ℤ) < (8 : ℤ) ^ k := by positivity

private lemma pow8_inj {a b : ℕ} (h : (8 : ℤ) ^ a = (8 : ℤ) ^ b) : a = b := by
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 8) (by exact_mod_cast h)

/-- Helper: if `k` is strictly larger than all of `a, b, c`, then
`ε * 8^k + ε_a * 8^a + ε_b * 8^b + ε_c * 8^c ≠ 0`. -/
private lemma no_unique_max {k a b c : ℕ} {ε εa εb εc : ℤ}
    (hε : IsSign ε) (hεa : IsSign εa) (hεb : IsSign εb) (hεc : IsSign εc)
    (ha : a < k) (hb : b < k) (hc : c < k) :
    ε * (8 : ℤ) ^ k + εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b + εc * (8 : ℤ) ^ c ≠ 0 := by
  intro heq
  have hk1 : 1 ≤ k := by omega
  have h8a : (8 : ℤ) ^ a ≤ (8 : ℤ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8b : (8 : ℤ) ^ b ≤ (8 : ℤ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8c : (8 : ℤ) ^ c ≤ (8 : ℤ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8k : (8 : ℤ) ^ k = 8 * (8 : ℤ) ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpos : (0 : ℤ) < (8 : ℤ) ^ (k - 1) := pow8_pos (k - 1)
  have hsum : |εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b + εc * (8 : ℤ) ^ c| ≤ 3 * (8 : ℤ) ^ (k - 1) := by
    have ha' : |εa * (8 : ℤ) ^ a| ≤ (8 : ℤ) ^ (k - 1) := by
      rw [abs_mul, abs_sign hεa, one_mul, abs_of_pos (pow8_pos a)]; exact h8a
    have hb' : |εb * (8 : ℤ) ^ b| ≤ (8 : ℤ) ^ (k - 1) := by
      rw [abs_mul, abs_sign hεb, one_mul, abs_of_pos (pow8_pos b)]; exact h8b
    have hc' : |εc * (8 : ℤ) ^ c| ≤ (8 : ℤ) ^ (k - 1) := by
      rw [abs_mul, abs_sign hεc, one_mul, abs_of_pos (pow8_pos c)]; exact h8c
    calc |εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b + εc * (8 : ℤ) ^ c|
        ≤ |εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b| + |εc * (8 : ℤ) ^ c| := abs_add_le _ _
      _ ≤ (|εa * (8 : ℤ) ^ a| + |εb * (8 : ℤ) ^ b|) + |εc * (8 : ℤ) ^ c| := by
          gcongr; exact abs_add_le _ _
      _ ≤ 3 * (8 : ℤ) ^ (k - 1) := by linarith
  have hbig : |ε * (8 : ℤ) ^ k| = 8 * (8 : ℤ) ^ (k - 1) := by
    rw [abs_mul, abs_sign hε, one_mul, abs_of_pos (pow8_pos k), h8k]
  have hneg : ε * (8 : ℤ) ^ k = -(εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b + εc * (8 : ℤ) ^ c) := by
    linarith
  have habs_eq : |ε * (8 : ℤ) ^ k| = |εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b + εc * (8 : ℤ) ^ c| := by
    rw [hneg, abs_neg]
  linarith

/-- Helper: two terms with the same sign at `k` cannot be canceled by two strictly smaller terms. -/
private lemma no_double_same_sign_max {k a b : ℕ} {ε₁ ε₂ εa εb : ℤ}
    (hε₁ : IsSign ε₁) (hε₂ : IsSign ε₂) (hεa : IsSign εa) (hεb : IsSign εb)
    (hsame : ε₁ = ε₂) (ha : a < k) (hb : b < k) :
    ε₁ * (8 : ℤ) ^ k + ε₂ * (8 : ℤ) ^ k + εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b ≠ 0 := by
  intro heq
  subst hsame
  have hk1 : 1 ≤ k := by omega
  have h8a : (8 : ℤ) ^ a ≤ (8 : ℤ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8b : (8 : ℤ) ^ b ≤ (8 : ℤ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8k : (8 : ℤ) ^ k = 8 * (8 : ℤ) ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpos : (0 : ℤ) < (8 : ℤ) ^ (k - 1) := pow8_pos (k - 1)
  have hbig : |2 * ε₁ * (8 : ℤ) ^ k| = 16 * (8 : ℤ) ^ (k - 1) := by
    rw [abs_mul, abs_mul, abs_sign hε₁, abs_of_pos (pow8_pos k), h8k]
    norm_num
    ring
  have hsum : |εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b| ≤ 2 * (8 : ℤ) ^ (k - 1) := by
    have ha' : |εa * (8 : ℤ) ^ a| ≤ (8 : ℤ) ^ (k - 1) := by
      rw [abs_mul, abs_sign hεa, one_mul, abs_of_pos (pow8_pos a)]; exact h8a
    have hb' : |εb * (8 : ℤ) ^ b| ≤ (8 : ℤ) ^ (k - 1) := by
      rw [abs_mul, abs_sign hεb, one_mul, abs_of_pos (pow8_pos b)]; exact h8b
    calc |εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b|
        ≤ |εa * (8 : ℤ) ^ a| + |εb * (8 : ℤ) ^ b| := abs_add_le _ _
      _ ≤ 2 * (8 : ℤ) ^ (k - 1) := by linarith
  have hneg : 2 * ε₁ * (8 : ℤ) ^ k = -(εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b) := by linarith
  have habs_eq : |2 * ε₁ * (8 : ℤ) ^ k| = |εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b| := by
    rw [hneg, abs_neg]
  linarith

/-- Helper: three terms at `k` cannot be canceled by one strictly smaller term. -/
private lemma no_triple_max {k a : ℕ} {ε₁ ε₂ ε₃ εa : ℤ}
    (hε₁ : IsSign ε₁) (hε₂ : IsSign ε₂) (hε₃ : IsSign ε₃) (hεa : IsSign εa)
    (ha : a < k) :
    ε₁ * (8 : ℤ) ^ k + ε₂ * (8 : ℤ) ^ k + ε₃ * (8 : ℤ) ^ k + εa * (8 : ℤ) ^ a ≠ 0 := by
  intro heq
  have hk1 : 1 ≤ k := by omega
  have h8a : (8 : ℤ) ^ a ≤ (8 : ℤ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8k : (8 : ℤ) ^ k = 8 * (8 : ℤ) ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpos : (0 : ℤ) < (8 : ℤ) ^ (k - 1) := pow8_pos (k - 1)
  have hsum_abs : 1 ≤ |ε₁ + ε₂ + ε₃| := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;> norm_num
  have hbig : 8 * (8 : ℤ) ^ (k - 1) ≤ |(ε₁ + ε₂ + ε₃) * (8 : ℤ) ^ k| := by
    rw [abs_mul, abs_of_pos (pow8_pos k), h8k]
    nlinarith
  have hsmall : |εa * (8 : ℤ) ^ a| ≤ (8 : ℤ) ^ (k - 1) := by
    rw [abs_mul, abs_sign hεa, one_mul, abs_of_pos (pow8_pos a)]; exact h8a
  have hneg : (ε₁ + ε₂ + ε₃) * (8 : ℤ) ^ k = -(εa * (8 : ℤ) ^ a) := by linarith
  have habs_eq : |(ε₁ + ε₂ + ε₃) * (8 : ℤ) ^ k| = |εa * (8 : ℤ) ^ a| := by
    rw [hneg, abs_neg]
  linarith

/-- Helper: two signed powers of 8 summing to zero must have equal exponents and opposite signs. -/
private lemma two_terms_cancel {a b : ℕ} {εa εb : ℤ}
    (hεa : IsSign εa) (hεb : IsSign εb)
    (heq : εa * (8 : ℤ) ^ a + εb * (8 : ℤ) ^ b = 0) :
    a = b ∧ εa = -εb := by
  have habs : (8 : ℤ) ^ a = (8 : ℤ) ^ b := by
    have h1 : εa * (8 : ℤ) ^ a = -(εb * (8 : ℤ) ^ b) := by linarith
    have h2 : |εa * (8 : ℤ) ^ a| = |εb * (8 : ℤ) ^ b| := by rw [h1, abs_neg]
    rwa [abs_mul, abs_mul, abs_sign hεa, abs_sign hεb, one_mul, one_mul,
         abs_of_pos (pow8_pos a), abs_of_pos (pow8_pos b)] at h2
  have hab : a = b := pow8_inj habs
  refine ⟨hab, ?_⟩
  subst hab
  have hp : (8 : ℤ) ^ a ≠ 0 := ne_of_gt (pow8_pos a)
  have hsum : (εa + εb) * (8 : ℤ) ^ a = 0 := by linarith
  have := (mul_eq_zero.mp hsum).resolve_right hp
  linarith

/-- **Signed power-of-8 cancellation lemma** (Section 6):
If four signed powers of 8 sum to zero, they cancel in pairs. -/
theorem pow8_four_term_cancellation {k₁ k₂ k₃ k₄ : ℕ} {ε₁ ε₂ ε₃ ε₄ : ℤ}
    (hε₁ : IsSign ε₁) (hε₂ : IsSign ε₂) (hε₃ : IsSign ε₃) (hε₄ : IsSign ε₄)
    (hsum : ε₁ * (8 : ℤ) ^ k₁ + ε₂ * (8 : ℤ) ^ k₂ + ε₃ * (8 : ℤ) ^ k₃ + ε₄ * (8 : ℤ) ^ k₄ = 0) :
    (k₁ = k₂ ∧ ε₁ = -ε₂ ∧ k₃ = k₄ ∧ ε₃ = -ε₄) ∨
    (k₁ = k₃ ∧ ε₁ = -ε₃ ∧ k₂ = k₄ ∧ ε₂ = -ε₄) ∨
    (k₁ = k₄ ∧ ε₁ = -ε₄ ∧ k₂ = k₃ ∧ ε₂ = -ε₃) := by
  let M : ℕ := max (max k₁ k₂) (max k₃ k₄)
  have h1M : k₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2M : k₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3M : k₃ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4M : k₄ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Case split on whether each exponent equals M
  by_cases c1 : k₁ = M <;> by_cases c2 : k₂ = M <;> by_cases c3 : k₃ = M <;> by_cases c4 : k₄ = M
  · -- All four equal M
    have hk : k₁ = k₂ ∧ k₁ = k₃ ∧ k₁ = k₄ := ⟨by omega, by omega, by omega⟩
    rw [← hk.1, ← hk.2.1, ← hk.2.2] at hsum
    have hεsum : (ε₁ + ε₂ + ε₃ + ε₄) * (8 : ℤ) ^ k₁ = 0 := by linarith
    have hs : ε₁ + ε₂ + ε₃ + ε₄ = 0 := (mul_eq_zero.mp hεsum).resolve_right (ne_of_gt (pow8_pos k₁))
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
      rcases hε₃ with rfl | rfl <;> rcases hε₄ with rfl | rfl <;> omega
  · -- k1 = k2 = k3 = M, k4 < M
    exfalso
    rw [c1, c2, c3] at hsum
    exact no_triple_max hε₁ hε₂ hε₃ hε₄ (by omega) hsum
  · -- k1 = k2 = k4 = M, k3 < M
    exfalso
    rw [c1, c2, c4] at hsum
    have h' : ε₁ * (8 : ℤ) ^ M + ε₂ * (8 : ℤ) ^ M + ε₄ * (8 : ℤ) ^ M + ε₃ * (8 : ℤ) ^ k₃ = 0 := by linarith
    exact no_triple_max hε₁ hε₂ hε₄ hε₃ (by omega) h'
  · -- k1 = k2 = M, k3, k4 < M
    left
    have h12 : k₁ = k₂ := by omega
    rw [c1, c2] at hsum
    by_cases hsign : ε₁ = ε₂
    · exfalso
      exact no_double_same_sign_max hε₁ hε₂ hε₃ hε₄ hsign (by omega) (by omega) hsum
    · have hopp : ε₁ = -ε₂ := by rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> omega
      have hrest : ε₃ * (8 : ℤ) ^ k₃ + ε₄ * (8 : ℤ) ^ k₄ = 0 := by rw [hopp] at hsum; linarith
      obtain ⟨h34, hε34⟩ := two_terms_cancel hε₃ hε₄ hrest
      exact ⟨h12, hopp, h34, hε34⟩
  · -- k1 = k3 = k4 = M, k2 < M
    exfalso
    rw [c1, c3, c4] at hsum
    have h' : ε₁ * (8 : ℤ) ^ M + ε₃ * (8 : ℤ) ^ M + ε₄ * (8 : ℤ) ^ M + ε₂ * (8 : ℤ) ^ k₂ = 0 := by linarith
    exact no_triple_max hε₁ hε₃ hε₄ hε₂ (by omega) h'
  · -- k1 = k3 = M, k2, k4 < M
    right; left
    have h13 : k₁ = k₃ := by omega
    rw [c1, c3] at hsum
    by_cases hsign : ε₁ = ε₃
    · exfalso
      have h' : ε₁ * (8 : ℤ) ^ M + ε₃ * (8 : ℤ) ^ M + ε₂ * (8 : ℤ) ^ k₂ + ε₄ * (8 : ℤ) ^ k₄ = 0 := by linarith
      exact no_double_same_sign_max hε₁ hε₃ hε₂ hε₄ hsign (by omega) (by omega) h'
    · have hopp : ε₁ = -ε₃ := by rcases hε₁ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;> omega
      have hrest : ε₂ * (8 : ℤ) ^ k₂ + ε₄ * (8 : ℤ) ^ k₄ = 0 := by rw [hopp] at hsum; linarith
      obtain ⟨h24, hε24⟩ := two_terms_cancel hε₂ hε₄ hrest
      exact ⟨h13, hopp, h24, hε24⟩
  · -- k1 = k4 = M, k2, k3 < M
    right; right
    have h14 : k₁ = k₄ := by omega
    rw [c1, c4] at hsum
    by_cases hsign : ε₁ = ε₄
    · exfalso
      have h' : ε₁ * (8 : ℤ) ^ M + ε₄ * (8 : ℤ) ^ M + ε₂ * (8 : ℤ) ^ k₂ + ε₃ * (8 : ℤ) ^ k₃ = 0 := by linarith
      exact no_double_same_sign_max hε₁ hε₄ hε₂ hε₃ hsign (by omega) (by omega) h'
    · have hopp : ε₁ = -ε₄ := by rcases hε₁ with rfl | rfl <;> rcases hε₄ with rfl | rfl <;> omega
      have hrest : ε₂ * (8 : ℤ) ^ k₂ + ε₃ * (8 : ℤ) ^ k₃ = 0 := by rw [hopp] at hsum; linarith
      obtain ⟨h23, hε23⟩ := two_terms_cancel hε₂ hε₃ hrest
      exact ⟨h14, hopp, h23, hε23⟩
  · -- k1 = M unique
    exfalso
    rw [c1] at hsum
    exact no_unique_max hε₁ hε₂ hε₃ hε₄ (by omega) (by omega) (by omega) hsum
  · -- k2 = k3 = k4 = M, k1 < M
    exfalso
    rw [c2, c3, c4] at hsum
    have h' : ε₂ * (8 : ℤ) ^ M + ε₃ * (8 : ℤ) ^ M + ε₄ * (8 : ℤ) ^ M + ε₁ * (8 : ℤ) ^ k₁ = 0 := by linarith
    exact no_triple_max hε₂ hε₃ hε₄ hε₁ (by omega) h'
  · -- k2 = k3 = M, k1, k4 < M
    right; right
    have h23 : k₂ = k₃ := by omega
    rw [c2, c3] at hsum
    by_cases hsign : ε₂ = ε₃
    · exfalso
      have h' : ε₂ * (8 : ℤ) ^ M + ε₃ * (8 : ℤ) ^ M + ε₁ * (8 : ℤ) ^ k₁ + ε₄ * (8 : ℤ) ^ k₄ = 0 := by linarith
      exact no_double_same_sign_max hε₂ hε₃ hε₁ hε₄ hsign (by omega) (by omega) h'
    · have hopp : ε₂ = -ε₃ := by rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;> omega
      have hrest : ε₁ * (8 : ℤ) ^ k₁ + ε₄ * (8 : ℤ) ^ k₄ = 0 := by rw [hopp] at hsum; linarith
      obtain ⟨h14, hε14⟩ := two_terms_cancel hε₁ hε₄ hrest
      exact ⟨h14, hε14, h23, hopp⟩
  · -- k2 = k4 = M, k1, k3 < M
    right; left
    have h24 : k₂ = k₄ := by omega
    rw [c2, c4] at hsum
    by_cases hsign : ε₂ = ε₄
    · exfalso
      have h' : ε₂ * (8 : ℤ) ^ M + ε₄ * (8 : ℤ) ^ M + ε₁ * (8 : ℤ) ^ k₁ + ε₃ * (8 : ℤ) ^ k₃ = 0 := by linarith
      exact no_double_same_sign_max hε₂ hε₄ hε₁ hε₃ hsign (by omega) (by omega) h'
    · have hopp : ε₂ = -ε₄ := by rcases hε₂ with rfl | rfl <;> rcases hε₄ with rfl | rfl <;> omega
      have hrest : ε₁ * (8 : ℤ) ^ k₁ + ε₃ * (8 : ℤ) ^ k₃ = 0 := by rw [hopp] at hsum; linarith
      obtain ⟨h13, hε13⟩ := two_terms_cancel hε₁ hε₃ hrest
      exact ⟨h13, hε13, h24, hopp⟩
  · -- k2 = M unique
    exfalso
    rw [c2] at hsum
    have h' : ε₂ * (8 : ℤ) ^ M + ε₁ * (8 : ℤ) ^ k₁ + ε₃ * (8 : ℤ) ^ k₃ + ε₄ * (8 : ℤ) ^ k₄ = 0 := by linarith
    exact no_unique_max hε₂ hε₁ hε₃ hε₄ (by omega) (by omega) (by omega) h'
  · -- k3 = k4 = M, k1, k2 < M
    left
    have h34 : k₃ = k₄ := by omega
    rw [c3, c4] at hsum
    by_cases hsign : ε₃ = ε₄
    · exfalso
      have h' : ε₃ * (8 : ℤ) ^ M + ε₄ * (8 : ℤ) ^ M + ε₁ * (8 : ℤ) ^ k₁ + ε₂ * (8 : ℤ) ^ k₂ = 0 := by linarith
      exact no_double_same_sign_max hε₃ hε₄ hε₁ hε₂ hsign (by omega) (by omega) h'
    · have hopp : ε₃ = -ε₄ := by rcases hε₃ with rfl | rfl <;> rcases hε₄ with rfl | rfl <;> omega
      have hrest : ε₁ * (8 : ℤ) ^ k₁ + ε₂ * (8 : ℤ) ^ k₂ = 0 := by rw [hopp] at hsum; linarith
      obtain ⟨h12, hε12⟩ := two_terms_cancel hε₁ hε₂ hrest
      exact ⟨h12, hε12, h34, hopp⟩
  · -- k3 = M unique
    exfalso
    rw [c3] at hsum
    have h' : ε₃ * (8 : ℤ) ^ M + ε₁ * (8 : ℤ) ^ k₁ + ε₂ * (8 : ℤ) ^ k₂ + ε₄ * (8 : ℤ) ^ k₄ = 0 := by linarith
    exact no_unique_max hε₃ hε₁ hε₂ hε₄ (by omega) (by omega) (by omega) h'
  · -- k4 = M unique
    exfalso
    rw [c4] at hsum
    have h' : ε₄ * (8 : ℤ) ^ M + ε₁ * (8 : ℤ) ^ k₁ + ε₂ * (8 : ℤ) ^ k₂ + ε₃ * (8 : ℤ) ^ k₃ = 0 := by linarith
    exact no_unique_max hε₄ hε₁ hε₂ hε₃ (by omega) (by omega) (by omega) h'
  · -- None equals M (contradicts M = max)
    exfalso
    rcases le_max_iff.mp (le_refl M) with h | h
    · rcases le_max_iff.mp h with h1 | h2
      · omega
      · omega
    · rcases le_max_iff.mp h with h3 | h4
      · omega
      · omega

/-! ### Normalized integral on `[-π, π]` and Paley–Zygmund / Hölder `L¹–L²–L⁴` inequality -/

/-- Normalized average `(1 / (2π)) ∫_{-π}^π f(z) dz`. -/
noncomputable def normAvg (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ z in (-π)..π, f z

lemma normAvg_nonneg {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ normAvg f := by
  unfold normAvg
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
  intro z _
  exact hf z

/-- Pointwise Young's inequality with exponents `3/2` and `3`:
for `x ≥ 0` and `t > 0`, `x² ≤ (2/3) * (x / t) + (1/3) * (t² * x⁴)`. -/
private lemma young_124 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ^ 2 ≤ (2 / 3 : ℝ) * (x / t) + (1 / 3 : ℝ) * (t ^ 2 * x ^ 4) := by
  have h1 : 0 ≤ x / t := div_nonneg hx (le_of_lt ht)
  have h2 : 0 ≤ t ^ 2 * x ^ 4 := by positivity
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    h1 h2 (by norm_num)
  have hlhs : (x / t) ^ (2 / 3 : ℝ) * (t ^ 2 * x ^ 4) ^ (1 / 3 : ℝ) = x ^ 2 := by
    by_cases hx0 : x = 0
    · subst hx0; norm_num
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [Real.div_rpow (le_of_lt hxp) (le_of_lt ht),
          Real.mul_rpow (by positivity) (by positivity)]
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (le_of_lt ht),
          ← Real.rpow_natCast x 4, ← Real.rpow_mul (le_of_lt hxp)]
      push_cast
      have hcalc : x ^ (2 / 3 : ℝ) / t ^ (2 / 3 : ℝ) *
          (t ^ ((2 : ℝ) * (1 / 3)) * x ^ ((4 : ℝ) * (1 / 3))) =
          (x ^ (2 / 3 : ℝ) * x ^ ((4 : ℝ) * (1 / 3))) *
            (t ^ ((2 : ℝ) * (1 / 3)) / t ^ (2 / 3 : ℝ)) := by ring
      rw [hcalc, ← Real.rpow_add hxp, ← Real.rpow_sub ht]
      norm_num
  rwa [hlhs] at hgm

/-- **Paley–Zygmund / Hölder `L¹–L²–L⁴` inequality** (cube form):
for any continuous `S : ℝ → ℝ`, `(normAvg (S²))³ ≤ (normAvg |S|)² * normAvg (S⁴)`. -/
theorem paley_zygmund_124_cube {S : ℝ → ℝ} (hS : Continuous S) :
    (normAvg (fun z => (S z) ^ 2)) ^ 3 ≤
      (normAvg (fun z => |S z|)) ^ 2 * normAvg (fun z => (S z) ^ 4) := by
  set I1 : ℝ := normAvg (fun z => |S z|)
  set I2 : ℝ := normAvg (fun z => (S z) ^ 2)
  set I4 : ℝ := normAvg (fun z => (S z) ^ 4)
  have hI1_nn : 0 ≤ I1 := normAvg_nonneg (fun z => abs_nonneg _)
  have hI2_nn : 0 ≤ I2 := normAvg_nonneg (fun z => sq_nonneg _)
  have hI4_nn : 0 ≤ I4 := normAvg_nonneg (fun z => by positivity)
  have hint1 : IntervalIntegrable (fun z => |S z|) volume (-π) π :=
    hS.abs.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun z => (S z) ^ 2) volume (-π) π :=
    (hS.pow 2).intervalIntegrable _ _
  have hint4 : IntervalIntegrable (fun z => (S z) ^ 4) volume (-π) π :=
    (hS.pow 4).intervalIntegrable _ _
  -- Helper: I2 ≤ (2/3) * (I1 / t) + (1/3) * (t² * I4) for all t > 0
  have hbound : ∀ t : ℝ, 0 < t → I2 ≤ (2 / 3 : ℝ) * (I1 / t) + (1 / 3 : ℝ) * (t ^ 2 * I4) := by
    intro t ht
    have hle : ∀ z ∈ Set.Icc (-π) π,
        (S z) ^ 2 ≤ (2 / 3 : ℝ) * (|S z| / t) + (1 / 3 : ℝ) * (t ^ 2 * (S z) ^ 4) := by
      intro z _
      have := young_124 (abs_nonneg (S z)) ht
      simpa [sq_abs, (show |S z| ^ 4 = (S z) ^ 4 by
        calc |S z| ^ 4 = (|S z| ^ 2) ^ 2 := by ring
          _ = ((S z) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (S z) ^ 4 := by ring)] using this
    have hint_rhs : IntervalIntegrable
        (fun z => (2 / 3 : ℝ) * (|S z| / t) + (1 / 3 : ℝ) * (t ^ 2 * (S z) ^ 4)) volume (-π) π :=
      ((hint1.div_const t).const_mul _).add ((hint4.const_mul _).const_mul _)
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint2 hint_rhs hle
    have h1 : normAvg (fun z => (S z) ^ 2) ≤
        (1 / (2 * π)) * ∫ z in (-π)..π,
          ((2 / 3 : ℝ) * (|S z| / t) + (1 / 3 : ℝ) * (t ^ 2 * (S z) ^ 4)) := by
      unfold normAvg
      gcongr
    rw [intervalIntegral.integral_add ((hint1.div_const t).const_mul _) ((hint4.const_mul _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    change I2 ≤ _ at h1
    have hsimp : (1 / (2 * π)) *
        ((2 / 3 : ℝ) * ((∫ z in (-π)..π, |S z|) / t) +
          (1 / 3 : ℝ) * (t ^ 2 * ∫ z in (-π)..π, (S z) ^ 4)) =
        (2 / 3 : ℝ) * (I1 / t) + (1 / 3 : ℝ) * (t ^ 2 * I4) := by
      simp only [I1, I4, normAvg]
      ring
    linarith
  by_cases hI1_0 : I1 = 0
  · -- If I1 = 0, then I2 ≤ (1/3) * t² * I4 for all t > 0, so I2 = 0
    have hI2_0 : I2 = 0 := by
      apply le_antisymm _ hI2_nn
      by_contra hpos
      push_neg at hpos
      by_cases hI4_0 : I4 = 0
      · have := hbound 1 one_pos
        rw [hI1_0, hI4_0] at this; linarith
      · have hI4_pos : 0 < I4 := lt_of_le_of_ne hI4_nn (Ne.symm hI4_0)
        set t : ℝ := Real.sqrt (I2 / I4)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hpos hI4_pos)
        have := hbound t ht_pos
        rw [hI1_0, zero_div, mul_zero, zero_add] at this
        have ht2 : t ^ 2 = I2 / I4 := Real.sq_sqrt (le_of_lt (div_pos hpos hI4_pos))
        rw [ht2, div_mul_cancel₀ _ (ne_of_gt hI4_pos)] at this
        linarith
    rw [hI2_0, hI1_0]; norm_num
  · have hI1_pos : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hI1_0)
    by_cases hI4_0 : I4 = 0
    · -- Impossible when I1 > 0: since I2 ≤ (2/3) * I1 / t for all t > 0, I2 = 0
      have hI2_0 : I2 = 0 := by
        apply le_antisymm _ hI2_nn
        by_contra hpos; push_neg at hpos
        have := hbound (I1 / I2) (div_pos hI1_pos hpos)
        rw [hI4_0, mul_zero, mul_zero, add_zero, div_div_cancel₀ (ne_of_gt hI1_pos)] at this
        linarith
      rw [hI2_0, hI4_0]; norm_num
    · have hI4_pos : 0 < I4 := lt_of_le_of_ne hI4_nn (Ne.symm hI4_0)
      set t : ℝ := (I1 / I4) ^ (1 / 3 : ℝ)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hI1_pos hI4_pos) _
      have hmain := hbound t ht_pos
      have ht3 : t ^ 3 = I1 / I4 := by
        rw [← Real.rpow_natCast t 3, ← Real.rpow_mul (le_of_lt (div_pos hI1_pos hI4_pos))]
        norm_num
      have hsimp : (2 / 3 : ℝ) * (I1 / t) + (1 / 3 : ℝ) * (t ^ 2 * I4) = I1 / t := by
        have : t ^ 2 * I4 = I1 / t := by
          field_simp [ne_of_gt ht_pos, ne_of_gt hI4_pos]
          have : t ^ 2 * t = t ^ 3 := by ring
          rw [mul_assoc, mul_comm I4 t, ← mul_assoc, this, ht3, div_mul_cancel₀ _ (ne_of_gt hI4_pos)]
        rw [this]; ring
      rw [hsimp] at hmain
      have hcubed : I2 ^ 3 ≤ (I1 / t) ^ 3 := by gcongr
      calc I2 ^ 3 ≤ (I1 / t) ^ 3 := hcubed
        _ = I1 ^ 3 / t ^ 3 := div_pow _ _ _
        _ = I1 ^ 3 / (I1 / I4) := by rw [ht3]
        _ = I1 ^ 2 * I4 := by field_simp [ne_of_gt hI1_pos, ne_of_gt hI4_pos]; ring

/-- Lower bound form of Paley–Zygmund / Hölder `L¹–L²–L⁴`:
`‖S‖_1 ≥ ‖S‖_2^3 / ‖S‖_4^2` (written with `normAvg`: `I1 ≥ √(I2^3 / I4)`). -/
theorem paley_zygmund_124_lower {S : ℝ → ℝ} (hS : Continuous S)
    (hI4 : 0 < normAvg (fun z => (S z) ^ 4)) :
    Real.sqrt ((normAvg (fun z => (S z) ^ 2)) ^ 3 / normAvg (fun z => (S z) ^ 4)) ≤
      normAvg (fun z => |S z|) := by
  have h1 : (normAvg (fun z => (S z) ^ 2)) ^ 3 / normAvg (fun z => (S z) ^ 4) ≤
      (normAvg (fun z => |S z|)) ^ 2 := by
    rw [div_le_iff₀ hI4]
    exact paley_zygmund_124_cube hS
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (normAvg_nonneg (fun _ => abs_nonneg _))] at h2

/-! ### Exact orthogonality and `L¹` lower bound for lacunary sine sums -/

/-- Exact normalized integral of `cos(n z)` on `[-π, π]` for `n : ℤ`. -/
lemma normAvg_cos_int (n : ℤ) :
    normAvg (fun z => Real.cos ((n : ℝ) * z)) = if n = 0 then 1 else 0 := by
  unfold normAvg
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, if_true]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hpi : (0 : ℝ) < π := Real.pi_pos
    field_simp [ne_of_gt hpi]
    ring
  · simp only [hn, if_false]
    have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ z ∈ Set.uIcc (-π) π,
        HasDerivAt (fun x => Real.sin ((n : ℝ) * x) / (n : ℝ)) (Real.cos ((n : ℝ) * z)) z := by
      intro z _
      have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) (n : ℝ) z := by
        simpa using (hasDerivAt_id z).const_mul (n : ℝ)
      have h2 := (Real.hasDerivAt_sin ((n : ℝ) * z)).comp z h1
      have h3 := h2.div_const (n : ℝ)
      convert h3 using 1
      field_simp [hn_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin_pi : Real.sin ((n : ℝ) * π) = 0 := Real.sin_int_mul_pi n
    have hsin_npi : Real.sin ((n : ℝ) * (-π)) = 0 := by
      rw [mul_neg, Real.sin_neg, hsin_pi, neg_zero]
    rw [hsin_pi, hsin_npi]
    ring

/-- Orthogonality of `sin(m z)` and `sin(n z)` on `[-π, π]` for `m, n ≥ 1`. -/
lemma normAvg_sin_mul_sin {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    normAvg (fun z => Real.sin ((m : ℝ) * z) * Real.sin ((n : ℝ) * z)) =
      if m = n then 1 / 2 else 0 := by
  have htrig : ∀ z : ℝ, Real.sin ((m : ℝ) * z) * Real.sin ((n : ℝ) * z) =
      (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * z) -
      (1 / 2 : ℝ) * Real.cos ((((m : ℤ) + (n : ℤ)) : ℝ) * z) := by
    intro z
    have hs : (((m : ℤ) - (n : ℤ)) : ℝ) * z = (m : ℝ) * z - (n : ℝ) * z := by push_cast; ring
    have ha : (((m : ℤ) + (n : ℤ)) : ℝ) * z = (m : ℝ) * z + (n : ℝ) * z := by push_cast; ring
    rw [hs, ha, Real.cos_sub, Real.cos_add]
    ring
  unfold normAvg
  simp_rw [htrig]
  rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h1 := normAvg_cos_int ((m : ℤ) - (n : ℤ))
  have h2 := normAvg_cos_int ((m : ℤ) + (n : ℤ))
  unfold normAvg at h1 h2
  have hcast1 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) = ((m : ℤ) : ℝ) - ((n : ℤ) : ℝ) := by push_cast; rfl
  have hcast2 : (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) = ((m : ℤ) : ℝ) + ((n : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast1] at h1
  rw [hcast2] at h2
  have hsum_ne : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
  simp only [hsum_ne, if_false] at h2
  have hdiff : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
  have h1' : (1 / (2 * π)) * ∫ z in (-π)..π, Real.cos ((((m : ℤ) : ℝ) - ((n : ℤ) : ℝ)) * z) =
      if m = n then 1 else 0 := by simpa [hdiff] using h1
  have h2' : (1 / (2 * π)) * ∫ z in (-π)..π, Real.cos ((((m : ℤ) : ℝ) + ((n : ℤ) : ℝ)) * z) = 0 :=
    h2
  calc (1 / (2 * π)) *
          ((1 / 2 : ℝ) * (∫ z in (-π)..π, Real.cos ((((m : ℤ) : ℝ) - ((n : ℤ) : ℝ)) * z)) -
           (1 / 2 : ℝ) * (∫ z in (-π)..π, Real.cos ((((m : ℤ) : ℝ) + ((n : ℤ) : ℝ)) * z)))
      = (1 / 2 : ℝ) * ((1 / (2 * π)) * ∫ z in (-π)..π, Real.cos ((((m : ℤ) : ℝ) - ((n : ℤ) : ℝ)) * z)) -
        (1 / 2 : ℝ) * ((1 / (2 * π)) * ∫ z in (-π)..π, Real.cos ((((m : ℤ) : ℝ) + ((n : ℤ) : ℝ)) * z)) := by
          ring
    _ = (1 / 2 : ℝ) * (if m = n then 1 else 0) - (1 / 2 : ℝ) * 0 := by rw [h1', h2']
    _ = if m = n then 1 / 2 else 0 := by split_ifs <;> ring

/-- Lacunary sine polynomial `S(z) = ∑_{k=0}^{K-1} a_k sin(8^(k+1) z)`. -/
noncomputable def lacunarySinSum (K : ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, a k * Real.sin (((8 : ℕ) ^ (k + 1) : ℝ) * z)

/-- Exact `L²` norm identity for lacunary sine sums:
`normAvg (S²) = (1/2) * ∑_{k ∈ range K} a_k²`. -/
theorem lacunary_L2_eq (K : ℕ) (a : ℕ → ℝ) :
    normAvg (fun z => (lacunarySinSum K a z) ^ 2) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, (a k) ^ 2 := by
  have hexpand : ∀ z : ℝ, (lacunarySinSum K a z) ^ 2 =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (a i * a j) * (Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
          Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z)) := by
    intro z
    unfold lacunarySinSum
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  unfold normAvg
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finset_sum]
  swap
  · intro i _
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hinner : ∀ i ∈ Finset.range K,
      ∫ z in (-π)..π, ∑ j ∈ Finset.range K,
        (a i * a j) * (Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
          Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z)) =
      ∑ j ∈ Finset.range K, (a i * a j) * ∫ z in (-π)..π,
        Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) * Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z) := by
    intro i _
    rw [intervalIntegral.integral_finset_sum (fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl; intro j _
    exact intervalIntegral.integral_const_mul _ _
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ i j : ℕ,
      1 / (2 * π) * (a i * a j * ∫ z in (-π)..π,
        Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) * Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z)) =
      if i = j then (1 / 2 : ℝ) * (a i) ^ 2 else 0 := by
    intro i j
    have h := normAvg_sin_mul_sin (m := 8 ^ (i + 1)) (n := 8 ^ (j + 1))
      (Nat.one_le_pow _ _ (by norm_num)) (Nat.one_le_pow _ _ (by norm_num))
    unfold normAvg at h
    have hcast : ∀ m : ℕ, (((8 ^ (m + 1) : ℕ) : ℝ)) = (8 : ℝ) ^ (m + 1) := by
      intro m; push_cast; rfl
    have heq : 1 / (2 * π) * (a i * a j * ∫ z in (-π)..π,
          Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) * Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z)) =
        a i * a j * (1 / (2 * π) * ∫ z in (-π)..π,
          Real.sin (((8 ^ (i + 1) : ℕ) : ℝ) * z) * Real.sin (((8 ^ (j + 1) : ℕ) : ℝ) * z)) := by
      rw [hcast i, hcast j]
      ring
    rw [heq, h]
    have hinj : (8 ^ (i + 1) = 8 ^ (j + 1)) ↔ i = j := by
      constructor
      · intro h'
        have := Nat.pow_right_injective (by norm_num : 2 ≤ 8) h'
        omega
      · intro h'; rw [h']
    by_cases hij : i = j
    · subst hij; simp [sq]; ring
    · simp [hij, hinj]
  simp_rw [hterm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi]

/-- `L²` lower bound when `c₀ ≤ a k`. -/
theorem lacunary_L2_ge {K : ℕ} {a : ℕ → ℝ} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (ha : ∀ k ∈ Finset.range K, c₀ ≤ a k) :
    (c₀ ^ 2 / 2) * (K : ℝ) ≤ normAvg (fun z => (lacunarySinSum K a z) ^ 2) := by
  rw [lacunary_L2_eq]
  have hsum : (K : ℝ) * c₀ ^ 2 ≤ ∑ k ∈ Finset.range K, (a k) ^ 2 := by
    calc (K : ℝ) * c₀ ^ 2 = ∑ _k ∈ Finset.range K, c₀ ^ 2 := by simp
      _ ≤ ∑ k ∈ Finset.range K, (a k) ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          have := ha k hk
          nlinarith
  linarith

/-- Product-to-sum expansion for four sines:
`sin x₁ sin x₂ sin x₃ sin x₄ = (1/16) ∑_{εᵢ ∈ {-1,1}} ε₁ε₂ε₃ε₄ cos(ε₁x₁ + ε₂x₂ + ε₃x₃ + ε₄x₄)`. -/
private lemma sin_four_mul_eq (x₁ x₂ x₃ x₄ : ℝ) :
    Real.sin x₁ * Real.sin x₂ * Real.sin x₃ * Real.sin x₄ =
      (1 / 8 : ℝ) *
        (Real.cos (x₁ - x₂ - x₃ + x₄) + Real.cos (x₁ - x₂ + x₃ - x₄) -
         Real.cos (x₁ - x₂ - x₃ - x₄) - Real.cos (x₁ - x₂ + x₃ + x₄) -
         Real.cos (x₁ + x₂ - x₃ + x₄) - Real.cos (x₁ + x₂ + x₃ - x₄) +
         Real.cos (x₁ + x₂ - x₃ - x₄) + Real.cos (x₁ + x₂ + x₃ + x₄)) := by
  have h12 : Real.sin x₁ * Real.sin x₂ =
      (1 / 2 : ℝ) * (Real.cos (x₁ - x₂) - Real.cos (x₁ + x₂)) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have h34 : Real.sin x₃ * Real.sin x₄ =
      (1 / 2 : ℝ) * (Real.cos (x₃ - x₄) - Real.cos (x₃ + x₄)) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hcc : ∀ u v : ℝ, Real.cos u * Real.cos v =
      (1 / 2 : ℝ) * (Real.cos (u - v) + Real.cos (u + v)) := by
    intro u v; rw [Real.cos_sub, Real.cos_add]; ring
  calc Real.sin x₁ * Real.sin x₂ * Real.sin x₃ * Real.sin x₄
      = (Real.sin x₁ * Real.sin x₂) * (Real.sin x₃ * Real.sin x₄) := by ring
    _ = (1 / 4 : ℝ) *
          (Real.cos (x₁ - x₂) * Real.cos (x₃ - x₄) -
           Real.cos (x₁ - x₂) * Real.cos (x₃ + x₄) -
           Real.cos (x₁ + x₂) * Real.cos (x₃ - x₄) +
           Real.cos (x₁ + x₂) * Real.cos (x₃ + x₄)) := by rw [h12, h34]; ring
    _ = _ := by
        rw [hcc (x₁ - x₂) (x₃ - x₄), hcc (x₁ - x₂) (x₃ + x₄),
            hcc (x₁ + x₂) (x₃ - x₄), hcc (x₁ + x₂) (x₃ + x₄)]
        ring_nf

/-- Normalized integral of a product of four lacunary sines is bounded above by the
pair-indicator sum: `≤ (3/4) * ((i=j ∧ k=l) + (i=k ∧ j=l) + (i=l ∧ j=k))`. -/
lemma normAvg_four_lacunary_sin_le (i j k l : ℕ) :
    normAvg (fun z =>
      Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
      Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z) *
      Real.sin (((8 : ℕ) ^ (k + 1) : ℝ) * z) *
      Real.sin (((8 : ℕ) ^ (l + 1) : ℝ) * z)) ≤
      (1 / 4 : ℝ) * ((if i = j ∧ k = l then (1 : ℝ) else 0) +
                     (if i = k ∧ j = l then (1 : ℝ) else 0) +
                     (if i = l ∧ j = k then (1 : ℝ) else 0)) := by
  let p : ℕ → ℤ := fun m => (8 : ℤ) ^ (m + 1)
  let f : ℝ → ℝ := fun z =>
    Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
    Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z) *
    Real.sin (((8 : ℕ) ^ (k + 1) : ℝ) * z) *
    Real.sin (((8 : ℕ) ^ (l + 1) : ℝ) * z)
  have hf_eq : ∀ z : ℝ, f z = (1 / 8 : ℝ) *
      (Real.cos (((p i + (-1) * p j + (-1) * p k + 1 * p l : ℤ) : ℝ) * z) +
       Real.cos (((p i + (-1) * p j + 1 * p k + (-1) * p l : ℤ) : ℝ) * z) -
       Real.cos (((p i + (-1) * p j + (-1) * p k + (-1) * p l : ℤ) : ℝ) * z) -
       Real.cos (((p i + (-1) * p j + 1 * p k + 1 * p l : ℤ) : ℝ) * z) -
       Real.cos (((p i + 1 * p j + (-1) * p k + 1 * p l : ℤ) : ℝ) * z) -
       Real.cos (((p i + 1 * p j + 1 * p k + (-1) * p l : ℤ) : ℝ) * z) +
       Real.cos (((p i + 1 * p j + (-1) * p k + (-1) * p l : ℤ) : ℝ) * z) +
       Real.cos (((p i + 1 * p j + 1 * p k + 1 * p l : ℤ) : ℝ) * z)) := by
    intro z
    simp only [f, sin_four_mul_eq, p]
    congr 1
    push_cast
    ring_nf
  let c : ℤ → ℤ → ℤ → ℝ := fun ε₂ ε₃ ε₄ =>
    normAvg (fun z => Real.cos (((p i + ε₂ * p j + ε₃ * p k + ε₄ * p l : ℤ) : ℝ) * z))
  have hc_nn : ∀ ε₂ ε₃ ε₄, 0 ≤ c ε₂ ε₃ ε₄ := by
    intro ε₂ ε₃ ε₄
    change 0 ≤ normAvg _
    rw [normAvg_cos_int]
    split_ifs <;> norm_num
  have hc_all_pos : c 1 1 1 = 0 := by
    change normAvg _ = 0
    rw [normAvg_cos_int]
    have hpos : 0 < p i + 1 * p j + 1 * p k + 1 * p l := by
      simp only [p]; positivity
    exact if_neg (ne_of_gt hpos)
  have hc_1 : c (-1) (-1) 1 ≤
      (if i = j ∧ k = l then (1 : ℝ) else 0) + (if i = k ∧ j = l then (1 : ℝ) else 0) := by
    change normAvg _ ≤ _
    rw [normAvg_cos_int]
    by_cases h0 : p i + (-1) * p j + (-1) * p k + 1 * p l = 0
    · rw [if_pos h0]
      have hsum : (1 : ℤ) * (8 : ℤ) ^ (i + 1) + (-1) * (8 : ℤ) ^ (j + 1) +
          (-1) * (8 : ℤ) ^ (k + 1) + (1) * (8 : ℤ) ^ (l + 1) = 0 := by simpa [p] using h0
      rcases pow8_four_term_cancellation (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hsum with
        ⟨h12, _, h34, _⟩ | ⟨h13, _, h24, _⟩ | ⟨_, hbad, _, _⟩
      · have : i = j ∧ k = l := ⟨by omega, by omega⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · have : i = k ∧ j = l := ⟨by omega, by omega⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · norm_num at hbad
    · rw [if_neg h0]; positivity
  have hc_2 : c (-1) 1 (-1) ≤
      (if i = j ∧ k = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0) := by
    change normAvg _ ≤ _
    rw [normAvg_cos_int]
    by_cases h0 : p i + (-1) * p j + 1 * p k + (-1) * p l = 0
    · rw [if_pos h0]
      have hsum : (1 : ℤ) * (8 : ℤ) ^ (i + 1) + (-1) * (8 : ℤ) ^ (j + 1) +
          (1) * (8 : ℤ) ^ (k + 1) + (-1) * (8 : ℤ) ^ (l + 1) = 0 := by simpa [p] using h0
      rcases pow8_four_term_cancellation (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hsum with
        ⟨h12, _, h34, _⟩ | ⟨_, hbad, _, _⟩ | ⟨h14, _, h23, _⟩
      · have : i = j ∧ k = l := ⟨by omega, by omega⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · norm_num at hbad
      · have : i = l ∧ j = k := ⟨by omega, by omega⟩
        rw [if_pos this]; split_ifs <;> norm_num
    · rw [if_neg h0]; positivity
  have hc_3 : c 1 (-1) (-1) ≤
      (if i = k ∧ j = l then (1 : ℝ) else 0) + (if i = l ∧ j = k then (1 : ℝ) else 0) := by
    change normAvg _ ≤ _
    rw [normAvg_cos_int]
    by_cases h0 : p i + 1 * p j + (-1) * p k + (-1) * p l = 0
    · rw [if_pos h0]
      have hsum : (1 : ℤ) * (8 : ℤ) ^ (i + 1) + (1) * (8 : ℤ) ^ (j + 1) +
          (-1) * (8 : ℤ) ^ (k + 1) + (-1) * (8 : ℤ) ^ (l + 1) = 0 := by simpa [p] using h0
      rcases pow8_four_term_cancellation (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hsum with
        ⟨_, hbad, _, _⟩ | ⟨h13, _, h24, _⟩ | ⟨h14, _, h23, _⟩
      · norm_num at hbad
      · have : i = k ∧ j = l := ⟨by omega, by omega⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · have : i = l ∧ j = k := ⟨by omega, by omega⟩
        rw [if_pos this]; split_ifs <;> norm_num
    · rw [if_neg h0]; positivity
  have havg_eq : normAvg f = (1 / 8 : ℝ) *
      (c (-1) (-1) 1 + c (-1) 1 (-1) - c (-1) (-1) (-1) - c (-1) 1 1 -
       c 1 (-1) 1 - c 1 1 (-1) + c 1 (-1) (-1) + c 1 1 1) := by
    have hci : ∀ ε₂ ε₃ ε₄ : ℤ,
        IntervalIntegrable (fun z => Real.cos (((p i + ε₂ * p j + ε₃ * p k + ε₄ * p l : ℤ) : ℝ) * z))
          volume (-π) π :=
      fun _ _ _ => (by fun_prop : Continuous _).intervalIntegrable _ _
    unfold normAvg
    simp_rw [hf_eq]
    rw [intervalIntegral.integral_const_mul]
    simp only [c, normAvg]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) (hci 1 1 1),
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) (hci 1 (-1) (-1)),
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) (hci 1 1 (-1)),
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) (hci 1 (-1) 1),
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) (hci (-1) 1 1),
        intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) (hci (-1) (-1) (-1)),
        intervalIntegral.integral_add (hci (-1) (-1) 1) (hci (-1) 1 (-1))]
    ring
  rw [havg_eq, hc_all_pos]
  linarith [hc_nn (-1) (-1) (-1), hc_nn (-1) 1 1, hc_nn 1 (-1) 1, hc_nn 1 1 (-1)]

/-- `L⁴` upper bound for lacunary sine sums:
if `0 ≤ a k ≤ C₀` on `range K`, then `normAvg (S⁴) ≤ (3/4) * C₀⁴ * K²`. -/
theorem lacunary_L4_le {K : ℕ} {a : ℕ → ℝ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha0 : ∀ k ∈ Finset.range K, 0 ≤ a k) (haC : ∀ k ∈ Finset.range K, a k ≤ C₀) :
    normAvg (fun z => (lacunarySinSum K a z) ^ 4) ≤ (3 / 4 : ℝ) * C₀ ^ 4 * (K : ℝ) ^ 2 := by
  have hexpand : ∀ z : ℝ, (lacunarySinSum K a z) ^ 4 =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        (a i * a j * a k * a l) *
          (Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
           Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z) *
           Real.sin (((8 : ℕ) ^ (k + 1) : ℝ) * z) *
           Real.sin (((8 : ℕ) ^ (l + 1) : ℝ) * z)) := by
    intro z
    have h4 : (lacunarySinSum K a z) ^ 4 =
        ((lacunarySinSum K a z) * (lacunarySinSum K a z)) *
        ((lacunarySinSum K a z) * (lacunarySinSum K a z)) := by ring
    rw [h4]
    unfold lacunarySinSum
    simp_rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  have havg_expand : normAvg (fun z => (lacunarySinSum K a z) ^ 4) =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
        (a i * a j * a k * a l) *
          normAvg (fun z =>
            Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
            Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z) *
            Real.sin (((8 : ℕ) ^ (k + 1) : ℝ) * z) *
            Real.sin (((8 : ℕ) ^ (l + 1) : ℝ) * z)) := by
    unfold normAvg
    simp_rw [hexpand]
    have hcont_term : ∀ i j k l : ℕ, Continuous (fun z : ℝ =>
        (a i * a j * a k * a l) *
          (Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
           Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z) *
           Real.sin (((8 : ℕ) ^ (k + 1) : ℝ) * z) *
           Real.sin (((8 : ℕ) ^ (l + 1) : ℝ) * z))) :=
      fun _ _ _ _ => by fun_prop
    rw [intervalIntegral.integral_finset_sum (fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral.integral_finset_sum (fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    rw [intervalIntegral.integral_finset_sum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
    rw [intervalIntegral.integral_finset_sum (fun l _ => (hcont_term i j k l).intervalIntegrable _ _)]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [havg_expand]
  calc ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          (a i * a j * a k * a l) *
            normAvg (fun z =>
              Real.sin (((8 : ℕ) ^ (i + 1) : ℝ) * z) *
              Real.sin (((8 : ℕ) ^ (j + 1) : ℝ) * z) *
              Real.sin (((8 : ℕ) ^ (k + 1) : ℝ) * z) *
              Real.sin (((8 : ℕ) ^ (l + 1) : ℝ) * z))
      ≤ ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
          C₀ ^ 4 * ((1 / 4 : ℝ) * ((if i = j ∧ k = l then (1 : ℝ) else 0) +
                                   (if i = k ∧ j = l then (1 : ℝ) else 0) +
                                   (if i = l ∧ j = k then (1 : ℝ) else 0))) := by
        apply Finset.sum_le_sum; intro i hi
        apply Finset.sum_le_sum; intro j hj
        apply Finset.sum_le_sum; intro k hk
        apply Finset.sum_le_sum; intro l hl
        have ha_nn : 0 ≤ a i * a j * a k * a l := by
          have := ha0 i hi; have := ha0 j hj; have := ha0 k hk; have := ha0 l hl
          positivity
        have ha_le : a i * a j * a k * a l ≤ C₀ ^ 4 := by
          have hi' := haC i hi; have hj' := haC j hj; have hk' := haC k hk; have hl' := haC l hl
          have hi0 := ha0 i hi; have hj0 := ha0 j hj; have hk0 := ha0 k hk; have hl0 := ha0 l hl
          calc a i * a j * a k * a l
              ≤ C₀ * C₀ * C₀ * C₀ := by gcongr
            _ = C₀ ^ 4 := by ring
        calc (a i * a j * a k * a l) * normAvg _
            ≤ (a i * a j * a k * a l) *
                ((1 / 4 : ℝ) * ((if i = j ∧ k = l then (1 : ℝ) else 0) +
                                (if i = k ∧ j = l then (1 : ℝ) else 0) +
                                (if i = l ∧ j = k then (1 : ℝ) else 0))) :=
              mul_le_mul_of_nonneg_left (normAvg_four_lacunary_sin_le i j k l) ha_nn
          _ ≤ C₀ ^ 4 *
                ((1 / 4 : ℝ) * ((if i = j ∧ k = l then (1 : ℝ) else 0) +
                                (if i = k ∧ j = l then (1 : ℝ) else 0) +
                                (if i = l ∧ j = k then (1 : ℝ) else 0))) :=
              mul_le_mul_of_nonneg_right ha_le (by positivity)
    _ = (3 / 4 : ℝ) * C₀ ^ 4 * (K : ℝ) ^ 2 := by
        simp_rw [← Finset.mul_sum]
        have hsum1 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
              (if i = j ∧ k = l then (1 : ℝ) else 0) = (K : ℝ) ^ 2 := by
          have hkl : ∀ k ∈ Finset.range K,
              ∑ l ∈ Finset.range K, (if k = l then (1 : ℝ) else 0) = 1 := by
            intro k hk; rw [Finset.sum_ite_eq _ _ _, if_pos hk]
          have hinner : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
              ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
                (if i = j ∧ k = l then (1 : ℝ) else 0) =
                if i = j then (K : ℝ) else 0 := by
            intro i _ j _
            by_cases hij : i = j
            · subst hij
              simp only [true_and, if_true]
              rw [Finset.sum_congr rfl hkl]; simp
            · simp [hij]
          calc ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
                    (if i = j ∧ k = l then (1 : ℝ) else 0)
              = ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  (if i = j then (K : ℝ) else 0) :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hinner i hi j hj
            _ = ∑ i ∈ Finset.range K, (K : ℝ) :=
                Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq _ _ _, if_pos hi]
            _ = (K : ℝ) ^ 2 := by simp [sq]
        have hsum2 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
              (if i = k ∧ j = l then (1 : ℝ) else 0) = (K : ℝ) ^ 2 := by
          have hinner : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
              ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
                (if i = k ∧ j = l then (1 : ℝ) else 0) = 1 := by
            intro i hi j hj
            have h1 : ∀ k ∈ Finset.range K,
                ∑ l ∈ Finset.range K, (if i = k ∧ j = l then (1 : ℝ) else 0) =
                  if i = k then (1 : ℝ) else 0 := by
              intro k _
              by_cases hik : i = k
              · subst hik; simp only [true_and, if_true]; rw [Finset.sum_ite_eq _ _ _, if_pos hj]
              · simp [hik]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq _ _ _, if_pos hi]
          calc ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
                    (if i = k ∧ j = l then (1 : ℝ) else 0)
              = ∑ _i ∈ Finset.range K, ∑ _j ∈ Finset.range K, (1 : ℝ) :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hinner i hi j hj
            _ = (K : ℝ) ^ 2 := by simp [sq]
        have hsum3 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
              (if i = l ∧ j = k then (1 : ℝ) else 0) = (K : ℝ) ^ 2 := by
          have hinner : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
              ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
                (if i = l ∧ j = k then (1 : ℝ) else 0) = 1 := by
            intro i hi j hj
            have h1 : ∀ k ∈ Finset.range K,
                ∑ l ∈ Finset.range K, (if i = l ∧ j = k then (1 : ℝ) else 0) =
                  if j = k then (1 : ℝ) else 0 := by
              intro k _
              by_cases hjk : j = k
              · subst hjk; simp only [and_true, if_true]; rw [Finset.sum_ite_eq _ _ _, if_pos hi]
              · simp [hjk]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq _ _ _, if_pos hj]
          calc ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
                  ∑ k ∈ Finset.range K, ∑ l ∈ Finset.range K,
                    (if i = l ∧ j = k then (1 : ℝ) else 0)
              = ∑ _i ∈ Finset.range K, ∑ _j ∈ Finset.range K, (1 : ℝ) :=
                Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hinner i hi j hj
            _ = (K : ℝ) ^ 2 := by simp [sq]
        simp_rw [Finset.sum_add_distrib]
        rw [hsum1, hsum2, hsum3]
        ring

/-- **Main lacunary sine `L¹` lower bound** (Section 6):
for `S(z) = ∑_{k=0}^{K-1} a_k sin(8^(k+1) z)` with `0 < c₀ ≤ a_k ≤ C₀`,
`normAvg |S| ≥ (c₀³ / (√6 * C₀²)) * √K`. -/
theorem lacunary_L1_lower {K : ℕ} {a : ℕ → ℝ} {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (ha_lo : ∀ k ∈ Finset.range K, c₀ ≤ a k)
    (ha_hi : ∀ k ∈ Finset.range K, a k ≤ C₀) :
    (c₀ ^ 3 / (Real.sqrt 6 * C₀ ^ 2)) * Real.sqrt K ≤
      normAvg (fun z => |lacunarySinSum K a z|) := by
  by_cases hK : K = 0
  · subst hK
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact normAvg_nonneg (fun _ => abs_nonneg _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  set S := lacunarySinSum K a
  have hS_cont : Continuous S := by
    unfold S lacunarySinSum
    fun_prop
  have hL2 : (c₀ ^ 2 / 2) * (K : ℝ) ≤ normAvg (fun z => (S z) ^ 2) :=
    lacunary_L2_ge (le_of_lt hc₀) ha_lo
  have hL4 : normAvg (fun z => (S z) ^ 4) ≤ (3 / 4 : ℝ) * C₀ ^ 4 * (K : ℝ) ^ 2 :=
    lacunary_L4_le (le_of_lt hC₀) (fun k hk => le_trans (le_of_lt hc₀) (ha_lo k hk)) ha_hi
  have hI4_nn : 0 ≤ normAvg (fun z => (S z) ^ 4) := normAvg_nonneg (fun _ => by positivity)
  have hI2_pos : 0 < normAvg (fun z => (S z) ^ 2) :=
    lt_of_lt_of_le (by positivity) hL2
  have hI4_pos : 0 < normAvg (fun z => (S z) ^ 4) := by
    by_contra h0
    have heq0 : normAvg (fun z => (S z) ^ 4) = 0 := le_antisymm (le_of_not_gt h0) hI4_nn
    have hcube := paley_zygmund_124_cube hS_cont
    rw [heq0, mul_zero] at hcube
    have : 0 < (normAvg (fun z => (S z) ^ 2)) ^ 3 := by positivity
    linarith
  have hfrac : ((c₀ ^ 2 / 2) * (K : ℝ)) ^ 3 / ((3 / 4 : ℝ) * C₀ ^ 4 * (K : ℝ) ^ 2) ≤
      (normAvg (fun z => (S z) ^ 2)) ^ 3 / normAvg (fun z => (S z) ^ 4) := by
    exact div_le_div₀ (by positivity) (by gcongr) hI4_pos hL4
  have hlhs_eq : ((c₀ ^ 2 / 2) * (K : ℝ)) ^ 3 / ((3 / 4 : ℝ) * C₀ ^ 4 * (K : ℝ) ^ 2) =
      ((c₀ ^ 3 / (Real.sqrt 6 * C₀ ^ 2)) * Real.sqrt K) ^ 2 := by
    simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), Real.sq_sqrt (le_of_lt hK_pos)]
    field_simp [ne_of_gt hC₀, ne_of_gt hK_pos]
    ring
  calc (c₀ ^ 3 / (Real.sqrt 6 * C₀ ^ 2)) * Real.sqrt K
      = Real.sqrt (((c₀ ^ 3 / (Real.sqrt 6 * C₀ ^ 2)) * Real.sqrt K) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt (((c₀ ^ 2 / 2) * (K : ℝ)) ^ 3 / ((3 / 4 : ℝ) * C₀ ^ 4 * (K : ℝ) ^ 2)) := by
        rw [hlhs_eq]
    _ ≤ Real.sqrt ((normAvg (fun z => (S z) ^ 2)) ^ 3 / normAvg (fun z => (S z) ^ 4)) :=
        Real.sqrt_le_sqrt hfrac
    _ ≤ normAvg (fun z => |S z|) := paley_zygmund_124_lower hS_cont hI4_pos

/-! ### Section 6: Transverse cube radius variance -/

/-- For `y ~ Unif[-1, 1]`, `E[y²] = 1/3`. -/
theorem unif_sq_mean : (1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, y ^ 2 = 1 / 3 := by
  rw [integral_pow]
  norm_num

/-- For `y ~ Unif[-1, 1]`, `E[y⁴] = 1/5`. -/
theorem unif_fourth_mean : (1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, y ^ 4 = 1 / 5 := by
  rw [integral_pow]
  norm_num

/-- For `y ~ Unif[-1, 1]`, `Var(y²) = 1/5 - 1/9 = 4/45`. -/
theorem unif_sq_var :
    ((1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, y ^ 4) - ((1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, y ^ 2) ^ 2 =
      4 / 45 := by
  rw [unif_fourth_mean, unif_sq_mean]
  norm_num

/-- Transverse cube radius mean: `E[s₀²] = (3/d) * (d - 1) * (1/3) = 1 - 1/d` for `d ≥ 1`. -/
theorem transverse_radius_mean {d : ℕ} (hd : 1 ≤ d) :
    (3 / (d : ℝ)) * ((d : ℝ) - 1) * (1 / 3 : ℝ) = 1 - 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  field_simp [ne_of_gt hd_pos]
  ring

/-- Transverse cube radius variance:
`Var(s₀²) = (9(d - 1) / d²) * (1/5 - 1/9) = 4(d - 1) / (5 d²)` for `d ≥ 1`. -/
theorem transverse_radius_var {d : ℕ} (hd : 1 ≤ d) :
    (9 * ((d : ℝ) - 1) / (d : ℝ) ^ 2) * ((1 / 5 : ℝ) - (1 / 9 : ℝ)) =
      4 * ((d : ℝ) - 1) / (5 * (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  field_simp [ne_of_gt hd_pos]
  ring

end R248.Lacunary
