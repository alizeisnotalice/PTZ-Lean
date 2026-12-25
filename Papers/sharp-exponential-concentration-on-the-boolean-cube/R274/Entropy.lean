import R274.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue

open scoped BigOperators
open Finset Real

namespace R274

/-! ### Basic properties of binary entropy -/

lemma binEntropy_of_nonpos {t : ℝ} (ht : t ≤ 0) : binEntropy t = 0 := by
  simp [binEntropy, ht]

lemma binEntropy_of_one_le {t : ℝ} (ht : 1 ≤ t) : binEntropy t = 0 := by
  simp [binEntropy, ht]

lemma binEntropy_zero : binEntropy 0 = 0 := binEntropy_of_nonpos le_rfl

lemma binEntropy_one : binEntropy 1 = 0 := binEntropy_of_one_le le_rfl

lemma binEntropy_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    binEntropy t = -t * Real.log t - (1 - t) * Real.log (1 - t) := by
  have h : ¬ (t ≤ 0 ∨ 1 ≤ t) := by push_neg; exact ⟨ht0, ht1⟩
  simp [binEntropy, h]

lemma binEntropy_symm (t : ℝ) : binEntropy (1 - t) = binEntropy t := by
  unfold binEntropy
  by_cases h0 : t ≤ 0
  · have h1 : 1 ≤ 1 - t := by linarith
    simp [h0, h1]
  · by_cases h1 : 1 ≤ t
    · have h0' : 1 - t ≤ 0 := by linarith
      simp [h0', h1]
    · push_neg at h0 h1
      have h' : ¬ (1 - t ≤ 0 ∨ 1 ≤ 1 - t) := by push_neg; constructor <;> linarith
      have h : ¬ (t ≤ 0 ∨ 1 ≤ t) := by push_neg; exact ⟨h0, h1⟩
      simp only [h, h', ↓reduceIte]
      ring_nf

lemma binEntropy_half : binEntropy (1 / 2) = Real.log 2 := by
  rw [binEntropy_of_mem_Ioo (by norm_num) (by norm_num)]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
  ring

lemma binEntropy_nonneg (t : ℝ) : 0 ≤ binEntropy t := by
  unfold binEntropy
  split_ifs with h
  · exact le_rfl
  · push_neg at h
    rcases h with ⟨ht0, ht1⟩
    have h1 : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1.le
    have h2 : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    nlinarith

lemma binEntropy_eq_negMulLog {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binEntropy t = Real.negMulLog t + Real.negMulLog (1 - t) := by
  by_cases h0 : t = 0
  · subst h0; simp [binEntropy_zero, Real.negMulLog]
  · by_cases h1 : t = 1
    · subst h1; simp [binEntropy_one, Real.negMulLog]
    · rw [binEntropy_of_mem_Ioo (lt_of_le_of_ne ht0 (Ne.symm h0)) (lt_of_le_of_ne ht1 h1)]
      simp only [Real.negMulLog]
      ring

lemma exp_mul_binEntropy_half (n : ℕ) :
    Real.exp ((n : ℝ) * binEntropy (1 / 2)) = (2 : ℝ) ^ n := by
  rw [binEntropy_half, ← Real.log_pow, Real.exp_log (by positivity)]

lemma exp_mul_binEntropy (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
    Real.exp ((n : ℝ) * binEntropy ((j : ℝ) / n)) =
      (((j : ℝ) / n) ^ j * (1 - (j : ℝ) / n) ^ (n - j))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hj0 : j = 0
  · subst hj0
    simp [binEntropy_zero]
  · by_cases hjn : j = n
    · rw [hjn]
      have hx1 : (n : ℝ) / n = 1 := div_self hn_pos.ne'
      simp [hx1, binEntropy_one]
    · have hj_pos : (0 : ℝ) < j := by positivity
      have hlt : j < n := Nat.lt_of_le_of_ne hj hjn
      set x : ℝ := (j : ℝ) / n
      have hx0 : 0 < x := div_pos hj_pos hn_pos
      have hx1 : x < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hlt)
      have h1x : 0 < 1 - x := by linarith
      have hnx : (n : ℝ) * x = j := by
        dsimp only [x]; field_simp [hn_pos.ne']
      have hn1x : (n : ℝ) * (1 - x) = (n - j : ℕ) := by
        rw [mul_sub, mul_one, hnx, Nat.cast_sub hj]
      rw [binEntropy_of_mem_Ioo hx0 hx1]
      have harg : (n : ℝ) * (-x * Real.log x - (1 - x) * Real.log (1 - x)) =
          Real.log ((x ^ j * (1 - x) ^ (n - j))⁻¹) := by
        rw [Real.log_inv, Real.log_mul (pow_pos hx0 j).ne' (pow_pos h1x (n - j)).ne',
          Real.log_pow, Real.log_pow]
        calc (n : ℝ) * (-x * Real.log x - (1 - x) * Real.log (1 - x))
            = -((n : ℝ) * x) * Real.log x - ((n : ℝ) * (1 - x)) * Real.log (1 - x) := by ring
          _ = -((j : ℝ) * Real.log x + ((n - j : ℕ) : ℝ) * Real.log (1 - x)) := by
              rw [hnx, hn1x]; ring
      rw [harg, Real.exp_log (inv_pos.mpr (mul_pos (pow_pos hx0 j) (pow_pos h1x (n - j))))]

/-! ### Binomial mode and partial-sum bounds -/

lemma binom_pmf_sum_one (n : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * x ^ i * (1 - x) ^ (n - i) = 1 := by
  calc ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * x ^ i * (1 - x) ^ (n - i)
      = ∑ i ∈ Finset.range (n + 1), x ^ i * (1 - x) ^ (n - i) * (Nat.choose n i : ℝ) :=
          Finset.sum_congr rfl fun i _ => by ring
    _ = (x + (1 - x)) ^ n := (add_pow x (1 - x) n).symm
    _ = 1 := by simp

lemma choose_step_le {n i : ℕ} (hi : i < n / 2) :
    Nat.choose n i ≤ Nat.choose n (i + 1) := by
  have h := Nat.choose_succ_right_eq n i
  have hle : i + 1 ≤ n - i := by omega
  have hmul : Nat.choose n i * (i + 1) ≤ Nat.choose n (i + 1) * (i + 1) := by
    calc Nat.choose n i * (i + 1)
        ≤ Nat.choose n i * (n - i) := Nat.mul_le_mul_left _ hle
      _ = Nat.choose n (i + 1) * (i + 1) := h.symm
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos i)

lemma choose_le_of_le_half {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n / 2) :
    Nat.choose n i ≤ Nat.choose n j := by
  induction j with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero hij
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.of_le_succ hij with h | rfl
    · exact le_trans (ih h (by omega)) (choose_step_le (by omega))
    · exact le_rfl

private lemma binom_pmf_step_eq (n k : ℕ) (x : ℝ) (hk : k < n) :
    ((k : ℝ) + 1) * (1 - x) * ((Nat.choose n (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n - (k + 1))) =
      ((n : ℝ) - k) * x * ((Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by
  have hch : (Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1) = (Nat.choose n k : ℝ) * ((n : ℝ) - k) := by
    have hnat := Nat.choose_succ_right_eq n k
    have hcast : ((Nat.choose n (k + 1) * (k + 1) : ℕ) : ℝ) = ((Nat.choose n k * (n - k) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hk.le] at hcast
    exact hcast
  have hpow : (1 - x) * (1 - x) ^ (n - (k + 1)) = (1 - x) ^ (n - k) := by
    have hsub : n - (k + 1) + 1 = n - k := by omega
    rw [← pow_succ', hsub]
  calc ((k : ℝ) + 1) * (1 - x) * ((Nat.choose n (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n - (k + 1)))
      = ((Nat.choose n (k + 1) : ℝ) * ((k : ℝ) + 1)) * (x * x ^ k) * ((1 - x) * (1 - x) ^ (n - (k + 1))) := by
          rw [pow_succ']; ring
    _ = ((Nat.choose n k : ℝ) * ((n : ℝ) - k)) * (x * x ^ k) * (1 - x) ^ (n - k) := by
          rw [hch, hpow]
    _ = ((n : ℝ) - k) * x * ((Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)) := by ring

lemma binom_pmf_le_mode {n j i : ℕ} (hn : 1 ≤ n) (hj : j ≤ n / 2) (hi : i ≤ n) :
    (Nat.choose n i : ℝ) * ((j : ℝ) / n) ^ i * (1 - (j : ℝ) / n) ^ (n - i) ≤
      (Nat.choose n j : ℝ) * ((j : ℝ) / n) ^ j * (1 - (j : ℝ) / n) ^ (n - j) := by
  set x : ℝ := (j : ℝ) / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hj_lt : j < n := by omega
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hj_lt)
  have h1x : 0 < 1 - x := by linarith
  let b : ℕ → ℝ := fun k => (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k => by
    dsimp only [b]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 k)) (pow_nonneg h1x.le _)
  have hup : ∀ k, k < j → b k ≤ b (k + 1) := by
    intro k hk
    have hk_lt : k < n := lt_trans hk hj_lt
    have heq : ((k : ℝ) + 1) * (1 - x) * b (k + 1) = ((n : ℝ) - k) * x * b k :=
      binom_pmf_step_eq n k x hk_lt
    have hcoeff : ((k : ℝ) + 1) * (1 - x) ≤ ((n : ℝ) - k) * x := by
      dsimp only [x]
      have hsub : (n : ℝ) * (((n : ℝ) - k) * ((j : ℝ) / n)) = ((n : ℝ) - k) * j := by
        field_simp [hn_pos.ne']
      have hsub2 : (n : ℝ) * (((k : ℝ) + 1) * (1 - (j : ℝ) / n)) = ((k : ℝ) + 1) * ((n : ℝ) - j) := by
        field_simp [hn_pos.ne']
      have hle : ((k : ℝ) + 1) * ((n : ℝ) - j) ≤ ((n : ℝ) - k) * j := by
        have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hk
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, show (j : ℝ) ≤ (n : ℝ) by exact_mod_cast hj_lt.le]
      nlinarith
    have hpos : 0 < ((k : ℝ) + 1) * (1 - x) := mul_pos (by positivity) h1x
    have hmul : ((k : ℝ) + 1) * (1 - x) * b k ≤ ((k : ℝ) + 1) * (1 - x) * b (k + 1) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoeff (hb_nonneg k)
    exact le_of_mul_le_mul_left hmul hpos
  have hdn : ∀ k, j ≤ k → k < n → b (k + 1) ≤ b k := by
    intro k hk hk_lt
    have heq : ((k : ℝ) + 1) * (1 - x) * b (k + 1) = ((n : ℝ) - k) * x * b k :=
      binom_pmf_step_eq n k x hk_lt
    have hcoeff : ((n : ℝ) - k) * x ≤ ((k : ℝ) + 1) * (1 - x) := by
      dsimp only [x]
      have hsub : (n : ℝ) * (((n : ℝ) - k) * ((j : ℝ) / n)) = ((n : ℝ) - k) * j := by
        field_simp [hn_pos.ne']
      have hsub2 : (n : ℝ) * (((k : ℝ) + 1) * (1 - (j : ℝ) / n)) = ((k : ℝ) + 1) * ((n : ℝ) - j) := by
        field_simp [hn_pos.ne']
      have hle : ((n : ℝ) - k) * j ≤ ((k : ℝ) + 1) * ((n : ℝ) - j) := by
        have hk1 : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity, show (j : ℝ) ≤ (n : ℝ) by exact_mod_cast hj_lt.le]
      nlinarith
    have hpos : 0 < ((k : ℝ) + 1) * (1 - x) := mul_pos (by positivity) h1x
    have hmul : ((k : ℝ) + 1) * (1 - x) * b (k + 1) ≤ ((k : ℝ) + 1) * (1 - x) * b k := by
      rw [heq]
      exact mul_le_mul_of_nonneg_right hcoeff (hb_nonneg k)
    exact le_of_mul_le_mul_left hmul hpos
  change b i ≤ b j
  by_cases hij : i ≤ j
  · have hstep : ∀ d, i + d ≤ j → b i ≤ b (i + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        calc b i ≤ b (i + d) := ih (by omega)
          _ ≤ b (i + d + 1) := hup (i + d) (by omega)
          _ = b (i + (d + 1)) := by ring_nf
    have := hstep (j - i) (by omega)
    rwa [Nat.add_sub_cancel' hij] at this
  · have hji : j ≤ i := by omega
    have hstep : ∀ d, j + d ≤ n → b (j + d) ≤ b j := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        calc b (j + (d + 1)) = b (j + d + 1) := by ring_nf
          _ ≤ b (j + d) := hdn (j + d) (by omega) (by omega)
          _ ≤ b j := ih (by omega)
    have := hstep (i - j) (by omega)
    rwa [Nat.add_sub_cancel' hji] at this

lemma exp_binEntropy_div_le_D {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n / 2) :
    Real.exp ((n : ℝ) * binEntropy ((j : ℝ) / n)) / ((n : ℝ) + 1) ≤ (D n j : ℝ) := by
  set x : ℝ := (j : ℝ) / n
  have hj_le : j ≤ n := by omega
  have hsum : 1 ≤ ((n : ℝ) + 1) * ((Nat.choose n j : ℝ) * x ^ j * (1 - x) ^ (n - j)) := by
    calc (1 : ℝ)
        = ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * x ^ i * (1 - x) ^ (n - i) :=
            (binom_pmf_sum_one n x).symm
      _ ≤ ∑ _i ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * x ^ j * (1 - x) ^ (n - j) := by
            apply Finset.sum_le_sum
            intro i hi
            exact binom_pmf_le_mode hn hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = ((n : ℝ) + 1) * ((Nat.choose n j : ℝ) * x ^ j * (1 - x) ^ (n - j)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hpow_pos : 0 < x ^ j * (1 - x) ^ (n - j) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hx1 : x < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))
    have h1x : 0 < 1 - x := by linarith
    by_cases hj0 : j = 0
    · subst hj0; simp [pow_pos h1x]
    · have hx0 : 0 < x := div_pos (by positivity) hn_pos
      exact mul_pos (pow_pos hx0 j) (pow_pos h1x (n - j))
  have hchoose_ge : Real.exp ((n : ℝ) * binEntropy x) / ((n : ℝ) + 1) ≤ (Nat.choose n j : ℝ) := by
    rw [exp_mul_binEntropy n j hn hj_le]
    have hpos : 0 < ((n : ℝ) + 1) * (x ^ j * (1 - x) ^ (n - j)) := mul_pos (by positivity) hpow_pos
    have h1 : (((n : ℝ) + 1) * (x ^ j * (1 - x) ^ (n - j)))⁻¹ ≤ (Nat.choose n j : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    have hrew : (x ^ j * (1 - x) ^ (n - j))⁻¹ / ((n : ℝ) + 1) =
        (((n : ℝ) + 1) * (x ^ j * (1 - x) ^ (n - j)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, mul_comm]
    change (x ^ j * (1 - x) ^ (n - j))⁻¹ / ((n : ℝ) + 1) ≤ (Nat.choose n j : ℝ)
    rwa [hrew]
  have hchoose_le_D : Nat.choose n j ≤ D n j := by
    unfold D
    exact Finset.single_le_sum (f := fun i => Nat.choose n i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))
  exact le_trans hchoose_ge (by exact_mod_cast hchoose_le_D)

lemma D_le_mul_exp_binEntropy {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n / 2) :
    (D n j : ℝ) ≤ ((j : ℝ) + 1) * Real.exp ((n : ℝ) * binEntropy ((j : ℝ) / n)) := by
  set x : ℝ := (j : ℝ) / n
  have hj_le : j ≤ n := by omega
  have hD_le : D n j ≤ (j + 1) * Nat.choose n j := by
    unfold D
    calc ∑ i ∈ Finset.range (j + 1), Nat.choose n i
        ≤ ∑ _i ∈ Finset.range (j + 1), Nat.choose n j := by
            apply Finset.sum_le_sum
            intro i hi
            exact choose_le_of_le_half (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj
      _ = (j + 1) * Nat.choose n j := by simp [Finset.sum_const]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr (by omega))
  have h1x : 0 < 1 - x := by linarith
  have hterm_le : (Nat.choose n j : ℝ) * x ^ j * (1 - x) ^ (n - j) ≤ 1 := by
    calc (Nat.choose n j : ℝ) * x ^ j * (1 - x) ^ (n - j)
        ≤ ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * x ^ i * (1 - x) ^ (n - i) := by
            exact Finset.single_le_sum
              (f := fun i => (Nat.choose n i : ℝ) * x ^ i * (1 - x) ^ (n - i))
              (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 i))
                (pow_nonneg h1x.le _))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))
      _ = 1 := binom_pmf_sum_one n x
  have hpow_pos : 0 < x ^ j * (1 - x) ^ (n - j) := by
    by_cases hj0 : j = 0
    · subst hj0; simp [pow_pos h1x]
    · have hx_pos : 0 < x := div_pos (by positivity) hn_pos
      exact mul_pos (pow_pos hx_pos j) (pow_pos h1x (n - j))
  have hchoose_le : (Nat.choose n j : ℝ) ≤ Real.exp ((n : ℝ) * binEntropy x) := by
    rw [exp_mul_binEntropy n j hn hj_le]
    have hmul : (Nat.choose n j : ℝ) * (x ^ j * (1 - x) ^ (n - j)) ≤ 1 := by linarith
    calc (Nat.choose n j : ℝ)
        = (Nat.choose n j : ℝ) * (x ^ j * (1 - x) ^ (n - j)) * (x ^ j * (1 - x) ^ (n - j))⁻¹ := by
            field_simp [hpow_pos.ne']
      _ ≤ 1 * (x ^ j * (1 - x) ^ (n - j))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpow_pos.le)
      _ = (x ^ j * (1 - x) ^ (n - j))⁻¹ := one_mul _
  calc (D n j : ℝ)
      ≤ ((j : ℝ) + 1) * (Nat.choose n j : ℝ) := by exact_mod_cast hD_le
    _ ≤ ((j : ℝ) + 1) * Real.exp ((n : ℝ) * binEntropy x) :=
        mul_le_mul_of_nonneg_left hchoose_le (by positivity)

/-! ### Midpoint case `j = (n + 1) / 2` -/

lemma D_le_two_pow (n j : ℕ) : D n j ≤ 2 ^ n := by
  unfold D
  have hsum : ∑ i ∈ Finset.range (n + 1), Nat.choose n i = 2 ^ n := Nat.sum_range_choose n
  rw [← hsum]
  by_cases hj : j ≤ n
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hj))
  · have hsplit : Finset.range (n + 1) ⊆ Finset.range (j + 1) :=
      Finset.range_mono (by omega)
    have hzero : ∀ i ∈ Finset.range (j + 1), i ∉ Finset.range (n + 1) → Nat.choose n i = 0 := by
      intro i _ hi
      apply Nat.choose_eq_zero_of_lt
      simp only [Finset.mem_range, not_lt] at hi
      omega
    rw [← Finset.sum_subset hsplit hzero]

lemma two_pow_sub_one_le_D_ceil_half (n : ℕ) :
    2 ^ (n - 1) ≤ D n ((n + 1) / 2) := by
  set m := (n + 1) / 2
  have htot : ∑ i ∈ Finset.range (n + 1), Nat.choose n i = 2 ^ n := Nat.sum_range_choose n
  have hle : 2 ^ n ≤ 2 * D n m := by
    rw [← htot]
    have hm_le : m ≤ n := by omega
    have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (Nat.succ_le_succ hm_le)
    rw [← Finset.sum_sdiff hsub]
    have hrev : ∑ i ∈ Finset.range (n + 1) \ Finset.range (m + 1), Nat.choose n i ≤ D n m := by
      unfold D
      let f : ℕ → ℕ := fun i => n - i
      have hmaps : ∀ i ∈ Finset.range (n + 1) \ Finset.range (m + 1), f i ∈ Finset.range (m + 1) := by
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
        simp only [Finset.mem_range, f]
        omega
      calc ∑ i ∈ Finset.range (n + 1) \ Finset.range (m + 1), Nat.choose n i
          = ∑ i ∈ Finset.range (n + 1) \ Finset.range (m + 1), Nat.choose n (f i) := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
              exact (Nat.choose_symm (by omega)).symm
        _ = ∑ k ∈ (Finset.range (n + 1) \ Finset.range (m + 1)).image f, Nat.choose n k := by
              symm
              apply Finset.sum_image
              intro a ha b hb hab
              simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at ha hb
              dsimp only [f] at hab
              omega
        _ ≤ ∑ k ∈ Finset.range (m + 1), Nat.choose n k := by
              apply Finset.sum_le_sum_of_subset
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
              exact hmaps i hi
    unfold D at hrev ⊢
    omega
  by_cases hn : n = 0
  · subst hn; simp [D, m]
  · have : 2 * 2 ^ (n - 1) = 2 ^ n := by
      have h : n - 1 + 1 = n := by omega
      rw [← pow_succ', h]
    omega

/-! ### Uniform continuity / rounding error of `binEntropy` -/

lemma binEntropy_le_mul_one_add_log_inv {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    binEntropy h ≤ h * (1 + Real.log (1 / h)) := by
  rw [binEntropy_of_mem_Ioo hh0 hh1]
  have h1h : 0 < 1 - h := by linarith
  have hlog_inv : -Real.log (1 - h) ≤ h / (1 - h) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1h)
    rw [Real.log_inv] at this
    calc -Real.log (1 - h)
        ≤ (1 - h)⁻¹ - 1 := this
      _ = h / (1 - h) := by field_simp [h1h.ne']
  have hterm2 : -(1 - h) * Real.log (1 - h) ≤ h := by
    calc -(1 - h) * Real.log (1 - h)
        = (1 - h) * (-Real.log (1 - h)) := by ring
      _ ≤ (1 - h) * (h / (1 - h)) := mul_le_mul_of_nonneg_left hlog_inv h1h.le
      _ = h := by field_simp [h1h.ne']
  have hterm1 : -h * Real.log h = h * Real.log (1 / h) := by
    rw [Real.log_div one_ne_zero hh0.ne', Real.log_one]; ring
  linarith

lemma hasDerivAt_binEntropy {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt binEntropy (Real.log ((1 - t) / t)) t := by
  have h1t : 0 < 1 - t := by linarith
  have heq : binEntropy =ᶠ[nhds t] (fun u => -u * Real.log u - (1 - u) * Real.log (1 - u)) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
    exact binEntropy_of_mem_Ioo hu.1 hu.2
  have h1 : HasDerivAt (fun u : ℝ => -u * Real.log u) (-(Real.log t + 1)) t := by
    have := (hasDerivAt_id t).neg.mul (Real.hasDerivAt_log ht0.ne')
    convert this using 1
    field_simp [ht0.ne']
    ring
  have h2 : HasDerivAt (fun u : ℝ => (1 - u) * Real.log (1 - u)) (-(Real.log (1 - t) + 1)) t := by
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - t)⁻¹) t := by
      simpa [mul_comm] using (Real.hasDerivAt_log h1t.ne').comp t hsub
    convert hsub.mul hlog using 1
    field_simp [h1t.ne']
    ring
  have hdiff : HasDerivAt (fun u => -u * Real.log u - (1 - u) * Real.log (1 - u))
      (Real.log ((1 - t) / t)) t := by
    convert h1.sub h2 using 1
    rw [Real.log_div h1t.ne' ht0.ne']
    ring
  exact hdiff.congr_of_eventuallyEq heq

lemma continuousOn_binEntropy : ContinuousOn binEntropy (Set.Icc 0 1) := by
  have hc : Continuous (fun t : ℝ => Real.negMulLog t + Real.negMulLog (1 - t)) :=
    Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  exact hc.continuousOn.congr (fun t ht => binEntropy_eq_negMulLog ht.1 ht.2)

lemma binEntropy_mono_on_Icc_half : MonotoneOn binEntropy (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope binEntropy
      (fun t => Real.log ((1 - t) / t)) hlt
      (continuousOn_binEntropy.mono (Set.Icc_subset_Icc ha.1 (by linarith [hb.2])))
      (fun t ht => hasDerivAt_binEntropy (lt_of_le_of_lt ha.1 ht.1) (by linarith [ht.2, hb.2]))
    have hc_pos : 0 < c := lt_of_le_of_lt ha.1 hc.1
    have hlog_nn : 0 ≤ Real.log ((1 - c) / c) := by
      apply Real.log_nonneg
      rw [one_le_div hc_pos]
      linarith [hc.2, hb.2]
    have hdiff_nn : 0 ≤ binEntropy b - binEntropy a := by
      have hba : 0 < b - a := by linarith
      rw [hslope, le_div_iff₀ hba] at hlog_nn
      linarith
    linarith

lemma binEntropy_sub_le_binEntropy_sub {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEntropy y - binEntropy x ≤ binEntropy (y - x) := by
  by_cases h0 : x = 0
  · subst h0; simp [binEntropy_zero]
  · by_cases heq : x = y
    · subst heq; simp [binEntropy_zero]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      have hxy_lt : x < y := lt_of_le_of_ne hxy heq
      let h : ℝ := y - x
      have hh_pos : 0 < h := sub_pos.mpr hxy_lt
      have hh_lt : h < 1 := by change y - x < 1; linarith
      let g : ℝ → ℝ := fun t => binEntropy (x + t) - binEntropy t
      let g' : ℝ → ℝ := fun t => Real.log ((1 - (x + t)) / (x + t)) - Real.log ((1 - t) / t)
      have hcont : ContinuousOn g (Set.Icc 0 h) := by
        apply ContinuousOn.sub
        · exact continuousOn_binEntropy.comp (continuous_const.add continuous_id).continuousOn
            (fun t ht => ⟨by linarith [ht.1], by have : t ≤ y - x := ht.2; linarith⟩)
        · exact continuousOn_binEntropy.mono (Set.Icc_subset_Icc_right hh_lt.le)
      have hdiff : ∀ t ∈ Set.Ioo 0 h, HasDerivAt g (g' t) t := by
        intro t ht
        have hxt_lt : x + t < 1 := by have : t < y - x := ht.2; linarith
        have h1 : HasDerivAt (fun u => binEntropy (x + u)) (Real.log ((1 - (x + t)) / (x + t))) t := by
          have ha : HasDerivAt (fun u : ℝ => x + u) 1 t := by
            simpa using (hasDerivAt_const t x).add (hasDerivAt_id t)
          simpa using (hasDerivAt_binEntropy (by linarith [ht.1]) hxt_lt).comp t ha
        have h2 : HasDerivAt binEntropy (Real.log ((1 - t) / t)) t :=
          hasDerivAt_binEntropy ht.1 (by linarith [ht.2])
        exact h1.sub h2
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hh_pos hcont hdiff
      have hxt_lt : x + c < 1 := by have : c < y - x := hc.2; linarith
      have hg'_np : g' c ≤ 0 := by
        dsimp only [g']
        have hlog_le : Real.log ((1 - (x + c)) / (x + c)) ≤ Real.log ((1 - c) / c) := by
          apply Real.log_le_log (div_pos (by linarith) (by linarith [hc.1]))
          rw [div_le_div_iff₀ (by linarith [hc.1]) hc.1]
          nlinarith
        linarith
      have hle : g h ≤ g 0 := by
        rw [hslope, sub_zero, div_le_iff₀ hh_pos] at hg'_np
        linarith
      dsimp only [g] at hle
      have hxh : x + h = y := by change x + (y - x) = y; ring
      rw [hxh, add_zero, binEntropy_zero, sub_zero] at hle
      linarith

lemma binEntropy_diff_le_of_le_inv_n {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hgap : y - x ≤ 1 / (n : ℝ)) :
    (n : ℝ) * (binEntropy y - binEntropy x) ≤ 1 + Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : binEntropy y - binEntropy x ≤ binEntropy (1 / 2) := by
      have hby : binEntropy y ≤ binEntropy (1 / 2) :=
        binEntropy_mono_on_Icc_half ⟨by linarith, hy⟩ ⟨by norm_num, le_rfl⟩ hy
      linarith [binEntropy_nonneg x]
    rw [binEntropy_half] at h1
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    simp only [Nat.cast_one, one_mul, Real.log_one, add_zero]
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hinv_le_half : 1 / (n : ℝ) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
    have hinv_lt_one : 1 / (n : ℝ) < 1 := by linarith
    calc (n : ℝ) * (binEntropy y - binEntropy x)
        ≤ (n : ℝ) * binEntropy (y - x) :=
            mul_le_mul_of_nonneg_left (binEntropy_sub_le_binEntropy_sub hx hxy hy) hn_pos.le
      _ ≤ (n : ℝ) * binEntropy (1 / (n : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hn_pos.le
            exact binEntropy_mono_on_Icc_half ⟨by linarith, by linarith⟩ ⟨hinv_pos.le, hinv_le_half⟩ hgap
      _ ≤ (n : ℝ) * ((1 / (n : ℝ)) * (1 + Real.log (1 / (1 / (n : ℝ))))) :=
            mul_le_mul_of_nonneg_left (binEntropy_le_mul_one_add_log_inv hinv_pos hinv_lt_one) hn_pos.le
      _ = 1 + Real.log (n : ℝ) := by
            rw [one_div_one_div]
            field_simp [hn_pos.ne']

/-! ### Main logarithmic bounds for `R274/Main.lean` -/

private lemma entropy_err_le_three_log {n : ℕ} (hn : 1 ≤ n) :
    1 + Real.log (n : ℝ) + Real.log ((n : ℝ) + 1) ≤ 3 * Real.log ((n : ℝ) + 2) := by
  have h1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
    have he : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have he3 : Real.exp 1 ≤ 3 := by
        have hstep : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
          have := Real.add_one_le_exp (-1 / 10 : ℝ)
          linarith
        have hpow : (9 / 10 : ℝ) ^ 10 ≤ Real.exp (-1) := by
          calc (9 / 10 : ℝ) ^ 10
              ≤ (Real.exp (-1 / 10)) ^ 10 := pow_le_pow_left₀ (by norm_num) hstep 10
            _ = Real.exp (10 * (-1 / 10)) := (Real.exp_nat_mul (-1 / 10) 10).symm
            _ = Real.exp (-1) := by norm_num
        have h13 : (1 / 3 : ℝ) ≤ Real.exp (-1) := le_trans (by norm_num) hpow
        have hmul : (1 / 3 : ℝ) * Real.exp 1 ≤ 1 := by
          calc (1 / 3 : ℝ) * Real.exp 1
              ≤ Real.exp (-1) * Real.exp 1 := mul_le_mul_of_nonneg_right h13 (Real.exp_pos 1).le
            _ = Real.exp (-1 + 1) := (Real.exp_add (-1) 1).symm
            _ = 1 := by simp
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) he
  have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

theorem log_D_floor_lower (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ n) :
    (n : ℝ) * binEntropy ((d : ℝ) / (2 * n)) - 3 * Real.log ((n : ℝ) + 2) ≤
      Real.log (D n (d / 2)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set j := d / 2
  have hj_le : j ≤ n / 2 := Nat.div_le_div_right hd
  set x : ℝ := (j : ℝ) / n
  set y : ℝ := (d : ℝ) / (2 * n)
  have hx0 : 0 ≤ x := by positivity
  have hxy : x ≤ y := by
    dsimp only [x, y]
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have h2j : 2 * j ≤ d := Nat.mul_div_le d 2
    have hcast : (2 : ℝ) * (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2j
    nlinarith
  have hy_half : y ≤ 1 / 2 := by
    dsimp only [y]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    linarith
  have hgap : y - x ≤ 1 / (n : ℝ) := by
    dsimp only [x, y]
    have h1 : (d : ℝ) - 2 * (j : ℝ) ≤ 1 := by
      have : d ≤ 2 * j + 1 := by omega
      have hcast : (d : ℝ) ≤ (2 : ℝ) * (j : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hdiff : (d : ℝ) / (2 * n) - (j : ℝ) / n = ((d : ℝ) - 2 * (j : ℝ)) / (2 * n) := by
      field_simp [hn_pos.ne']; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  have hround : (n : ℝ) * (binEntropy y - binEntropy x) ≤ 1 + Real.log (n : ℝ) :=
    binEntropy_diff_le_of_le_inv_n hn hx0 hxy hy_half hgap
  have hlow_exp : Real.exp ((n : ℝ) * binEntropy x) / ((n : ℝ) + 1) ≤ (D n j : ℝ) :=
    exp_binEntropy_div_le_D hn hj_le
  have hlow_log : (n : ℝ) * binEntropy x - Real.log ((n : ℝ) + 1) ≤ Real.log (D n j) := by
    have hlog := Real.log_le_log (div_pos (Real.exp_pos _) (by positivity)) hlow_exp
    rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
  have herr := entropy_err_le_three_log hn
  linarith

theorem log_D_ceil_upper (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ n) :
    Real.log (D n ((d + 1) / 2)) ≤
      (n : ℝ) * binEntropy ((d : ℝ) / (2 * n)) + 3 * Real.log ((n : ℝ) + 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set j := (d + 1) / 2
  set y : ℝ := (d : ℝ) / (2 * n)
  by_cases hj_le : j ≤ n / 2
  · set x : ℝ := (j : ℝ) / n
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x := by
      dsimp only [x, y]
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hd_le : d ≤ 2 * j := by omega
      have hcast : (d : ℝ) ≤ (2 : ℝ) * (j : ℝ) := by exact_mod_cast hd_le
      nlinarith
    have hx_half : x ≤ 1 / 2 := by
      dsimp only [x]
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have h2j : 2 * j ≤ n := by omega
      have hcast : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2j
      linarith
    have hgap : x - y ≤ 1 / (n : ℝ) := by
      dsimp only [x, y]
      have h1 : 2 * (j : ℝ) - (d : ℝ) ≤ 1 := by
        have : 2 * j ≤ d + 1 := Nat.mul_div_le (d + 1) 2
        have hcast : (2 : ℝ) * (j : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hdiff : (j : ℝ) / n - (d : ℝ) / (2 * n) = (2 * (j : ℝ) - (d : ℝ)) / (2 * n) := by
        field_simp [hn_pos.ne']; ring
      rw [hdiff, div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    have hround : (n : ℝ) * (binEntropy x - binEntropy y) ≤ 1 + Real.log (n : ℝ) :=
      binEntropy_diff_le_of_le_inv_n hn hy0 hyx hx_half hgap
    have hup_exp : (D n j : ℝ) ≤ ((j : ℝ) + 1) * Real.exp ((n : ℝ) * binEntropy x) :=
      D_le_mul_exp_binEntropy hn hj_le
    have hup_log : Real.log (D n j) ≤ Real.log ((j : ℝ) + 1) + (n : ℝ) * binEntropy x := by
      have hlog := Real.log_le_log (by exact_mod_cast D_pos n j) hup_exp
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hlog_j : Real.log ((j : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      have : j ≤ n := by omega
      exact_mod_cast Nat.succ_le_succ this
    have herr := entropy_err_le_three_log hn
    linarith
  · have hd_eq : d = n := by omega
    have hy_eq : (d : ℝ) / (2 * n) = 1 / 2 := by
      rw [hd_eq]; field_simp [hn_pos.ne']; ring
    have hD_le : (D n j : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast D_le_two_pow n j
    have hlog_le : Real.log (D n j) ≤ (n : ℝ) * binEntropy (1 / 2) := by
      rw [← exp_mul_binEntropy_half n] at hD_le
      have hlog := Real.log_le_log (by exact_mod_cast D_pos n j) hD_le
      rwa [Real.log_exp] at hlog
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    dsimp only [y]
    rw [hy_eq]
    linarith

end R274
