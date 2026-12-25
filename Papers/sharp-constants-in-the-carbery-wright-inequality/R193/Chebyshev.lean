import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

namespace R193

open Polynomial Filter Topology

/-- Shorthand for the `k`-th Chebyshev polynomial of the first kind over `ℝ`. -/
noncomputable abbrev chebT (k : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.T ℝ (k : ℤ)

lemma chebT_zero : chebT 0 = 1 := by
  simp [chebT, Polynomial.Chebyshev.T_zero]

lemma chebT_one : chebT 1 = X := by
  simp [chebT, Polynomial.Chebyshev.T_one]

lemma chebT_add_two (k : ℕ) :
    chebT (k + 2) = 2 * X * chebT (k + 1) - chebT k := by
  simp [chebT, Polynomial.Chebyshev.T_add_two]

lemma chebT_eval_one (k : ℕ) : (chebT k).eval 1 = 1 := by
  simp [chebT, Polynomial.Chebyshev.T_eval_one]

/-- For `a ≥ 1`, `1 ≤ T_k(a)` and `T_k(a) ≤ T_{k+1}(a)` for all `k : ℕ`. -/
lemma chebT_one_le_and_le_succ {a : ℝ} (ha : 1 ≤ a) :
    ∀ k : ℕ, 1 ≤ (chebT k).eval a ∧ (chebT k).eval a ≤ (chebT (k + 1)).eval a
  | 0 => by
    simp [chebT_zero, chebT_one]
    exact ha
  | k + 1 => by
    have ⟨h1, hle⟩ := chebT_one_le_and_le_succ ha k
    have hrec : (chebT (k + 2)).eval a =
        2 * a * (chebT (k + 1)).eval a - (chebT k).eval a := by
      rw [chebT_add_two]; simp
    have h1' : 1 ≤ (chebT (k + 1)).eval a := h1.trans hle
    refine ⟨h1', ?_⟩
    rw [hrec]
    nlinarith

lemma chebT_ge_one {k : ℕ} {a : ℝ} (ha : 1 ≤ a) : 1 ≤ (chebT k).eval a :=
  (chebT_one_le_and_le_succ ha k).1

lemma chebT_nonneg {k : ℕ} {a : ℝ} (ha : 1 ≤ a) : 0 ≤ (chebT k).eval a :=
  le_trans zero_le_one (chebT_ge_one ha)

/-- For `k ≥ 1` and `1 ≤ a < b`, both `T_k(a) < T_k(b)` and `T_k(b) - T_{k-1}(b) > T_k(a) - T_{k-1}(a)`. -/
lemma chebT_strictMono_aux {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∀ k : ℕ, (chebT (k + 1)).eval a < (chebT (k + 1)).eval b ∧
      (chebT (k + 1)).eval a - (chebT k).eval a <
      (chebT (k + 1)).eval b - (chebT k).eval b
  | 0 => by
    simp only [zero_add, chebT_zero, chebT_one, eval_one, eval_X]
    exact ⟨hab, by linarith⟩
  | k + 1 => by
    have ⟨hlt, hdiff⟩ := chebT_strictMono_aux ha hab k
    have hrec_a : (chebT (k + 2)).eval a =
        2 * a * (chebT (k + 1)).eval a - (chebT k).eval a := by
      rw [chebT_add_two]; simp
    have hrec_b : (chebT (k + 2)).eval b =
        2 * b * (chebT (k + 1)).eval b - (chebT k).eval b := by
      rw [chebT_add_two]; simp
    have hge1_a : 1 ≤ (chebT (k + 1)).eval a := chebT_ge_one ha
    have hdiff_id : ∀ x : ℝ,
        (chebT (k + 2)).eval x - (chebT (k + 1)).eval x =
        (2 * x - 2) * (chebT (k + 1)).eval x +
        ((chebT (k + 1)).eval x - (chebT k).eval x) := by
      intro x
      rw [chebT_add_two]; simp; ring
    have hd : (chebT (k + 2)).eval a - (chebT (k + 1)).eval a <
        (chebT (k + 2)).eval b - (chebT (k + 1)).eval b := by
      rw [hdiff_id a, hdiff_id b]
      have hterm : (2 * a - 2) * (chebT (k + 1)).eval a ≤
          (2 * b - 2) * (chebT (k + 1)).eval b := by
        nlinarith
      linarith
    exact ⟨by linarith, hd⟩

/-- `T_k` is strictly increasing on `[1, ∞)` for every `k ≥ 1`. -/
theorem chebT_strictMonoOn {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun a => (chebT k).eval a) (Set.Ici 1) := by
  intro a ha b hb hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (chebT_strictMono_aux ha hab m).1

/-- Upper bound `T_k(a) ≤ 2^(k-1) * a^k` for all `k ≥ 1` and `a ≥ 1`. -/
theorem chebT_le_pow {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 1 ≤ a) :
    (chebT k).eval a ≤ (2 : ℝ) ^ (k - 1) * a ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp [chebT_one]
  | succ m ih =>
    have hrec : (chebT (m + 2)).eval a =
        2 * a * (chebT (m + 1)).eval a - (chebT m).eval a := by
      rw [chebT_add_two]; simp
    have hnn : 0 ≤ (chebT m).eval a := chebT_nonneg ha
    have ha0 : 0 ≤ a := by linarith
    have ih' : (chebT (m + 1)).eval a ≤ (2 : ℝ) ^ m * a ^ (m + 1) := by
      simpa using ih
    rw [hrec]
    calc
      2 * a * (chebT (m + 1)).eval a - (chebT m).eval a
          ≤ 2 * a * (chebT (m + 1)).eval a := by linarith
      _ ≤ 2 * a * ((2 : ℝ) ^ m * a ^ (m + 1)) := by
            gcongr
      _ = (2 : ℝ) ^ (m + 1) * a ^ (m + 2) := by ring

/-- Exact degree and leading coefficient of `T_k` for `k ≥ 1`. -/
lemma chebT_natDegree_and_leadingCoeff :
    ∀ k : ℕ, 1 ≤ k → (chebT k).natDegree = k ∧ (chebT k).leadingCoeff = (2 : ℝ) ^ (k - 1)
  | 0, hk => absurd hk (by decide)
  | 1, _ => by
    simp [chebT_one]
  | 2, _ => by
    have h : chebT 2 = 2 * X ^ 2 - 1 := by
      rw [chebT_add_two 0, chebT_one, chebT_zero]; ring
    rw [h]
    constructor
    · compute_degree!
    · rw [Polynomial.leadingCoeff, show (2 * X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 by compute_degree!]
      norm_num [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_one]
  | k + 3, _ => by
    have ⟨hd1, hl1⟩ := chebT_natDegree_and_leadingCoeff (k + 2) (by omega)
    have ⟨hd0, _⟩ := chebT_natDegree_and_leadingCoeff (k + 1) (by omega)
    have hrec : chebT (k + 3) = 2 * X * chebT (k + 2) - chebT (k + 1) :=
      chebT_add_two (k + 1)
    have hne : (chebT (k + 2)) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hl1
      have : (0 : ℝ) < (2 : ℝ) ^ (k + 2 - 1) := by positivity
      linarith
    have hdeg_mul : (2 * X * chebT (k + 2)).natDegree = k + 3 := by
      have h2X_ne : (2 * X : Polynomial ℝ) ≠ 0 := by
        simp [Polynomial.X_ne_zero]
      rw [Polynomial.natDegree_mul h2X_ne hne,
          show (2 * X : Polynomial ℝ) = C 2 * X by rw [map_ofNat],
          Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
          Polynomial.natDegree_X, hd1]
      omega
    have hdeg_lt : (chebT (k + 1)).natDegree < (2 * X * chebT (k + 2)).natDegree := by
      omega
    rw [hrec]
    constructor
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, hdeg_mul]
    · rw [Polynomial.leadingCoeff_sub_of_degree_lt
            (Polynomial.degree_lt_degree hdeg_lt),
          Polynomial.leadingCoeff_mul,
          show (2 * X : Polynomial ℝ) = C 2 * X by rw [map_ofNat],
          Polynomial.leadingCoeff_mul,
          Polynomial.leadingCoeff_C (2 : ℝ),
          Polynomial.leadingCoeff_X,
          hl1]
      rw [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega]
      ring

lemma chebT_natDegree {k : ℕ} (hk : 1 ≤ k) : (chebT k).natDegree = k :=
  (chebT_natDegree_and_leadingCoeff k hk).1

lemma chebT_leadingCoeff {k : ℕ} (hk : 1 ≤ k) : (chebT k).leadingCoeff = (2 : ℝ) ^ (k - 1) :=
  (chebT_natDegree_and_leadingCoeff k hk).2

/-- Scaling limit used in Section 5 sharpness: `t^k * T_k(2w/t - 1) → 2^(2k-1) * w^k` as `t ↓ 0`. -/
theorem chebT_scaling_tendsto {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    Tendsto (fun t : ℝ => t ^ k * (chebT k).eval (2 * w / t - 1))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (2 * k - 1) * w ^ k)) := by
  have hdeg : (chebT k).natDegree = k := chebT_natDegree hk
  have hlead : (chebT k).leadingCoeff = (2 : ℝ) ^ (k - 1) := chebT_leadingCoeff hk
  have hrew : ∀ t : ℝ, t ≠ 0 →
      t ^ k * (chebT k).eval (2 * w / t - 1) =
      ∑ i ∈ Finset.range (k + 1),
        (chebT k).coeff i * (2 * w - t) ^ i * t ^ (k - i) := by
    intro t ht
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsplit : t ^ k = t ^ i * t ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hik]
    have hfrac : (2 * w / t - 1) ^ i * t ^ i = (2 * w - t) ^ i := by
      rw [← mul_pow]
      congr 1
      field_simp
    calc
      t ^ k * ((chebT k).coeff i * (2 * w / t - 1) ^ i)
          = (chebT k).coeff i * ((2 * w / t - 1) ^ i * t ^ i) * t ^ (k - i) := by
              rw [hsplit]; ring
      _ = (chebT k).coeff i * (2 * w - t) ^ i * t ^ (k - i) := by
              rw [hfrac]
  have hcont : Continuous (fun t : ℝ =>
      ∑ i ∈ Finset.range (k + 1),
        (chebT k).coeff i * (2 * w - t) ^ i * t ^ (k - i)) := by
    fun_prop
  have hlim_val :
      (∑ i ∈ Finset.range (k + 1),
        (chebT k).coeff i * (2 * w - 0) ^ i * (0 : ℝ) ^ (k - i)) =
      (2 : ℝ) ^ (2 * k - 1) * w ^ k := by
    rw [Finset.sum_range_succ]
    have hzero : ∑ i ∈ Finset.range k,
        (chebT k).coeff i * (2 * w - 0) ^ i * (0 : ℝ) ^ (k - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : k - i ≠ 0 := by
        have := Finset.mem_range.mp hi
        omega
      simp [hne]
    rw [hzero, zero_add]
    have hcoeff_k : (chebT k).coeff k = (2 : ℝ) ^ (k - 1) := by
      simpa [Polynomial.leadingCoeff, hdeg] using hlead
    rw [hcoeff_k, Nat.sub_self, pow_zero, mul_one, sub_zero, mul_pow]
    have hpow : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ k * w ^ k)
          = ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ k) * w ^ k := by ring
      _ = (2 : ℝ) ^ (2 * k - 1) * w ^ k := by rw [hpow]
  have htend : Tendsto (fun t : ℝ =>
      ∑ i ∈ Finset.range (k + 1),
        (chebT k).coeff i * (2 * w - t) ^ i * t ^ (k - i))
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ (2 * k - 1) * w ^ k)) := by
    rw [← hlim_val]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hrew t (ne_of_gt ht)).symm

/-- Elementary bound `2/3 < log 2`, proved from `e < 2.72` and `2^3 = 8 > e^2`. -/
lemma two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have he : Real.exp 1 < 2.75 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [abs_one, one_pow, Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial] at hb
    rw [abs_le] at hb
    norm_num at hb
    linarith [hb.2]
  have h2 : Real.exp 2 < 8 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hlog : (2 : ℝ) < Real.log 8 := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) h2
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

/-- For every integer `k ≥ 2`, `(2k - 1) * log 2 ≥ k`. -/
lemma two_k_sub_one_log_two_ge_k {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ≤ (2 * (k : ℝ) - 1) * Real.log 2 := by
  have hlog : (2 : ℝ) / 3 < Real.log 2 := two_thirds_lt_log_two
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Key exponential coefficient inequality from Section 3:
for `k ≥ 2` and `r > 0`, `2^((2k - 1) * r) ≥ 1 + k * r`. -/
theorem exp_coeff_bound {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) :
    1 + (k : ℝ) * r ≤ (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) := by
  have hpow : (2 : ℝ) ^ ((2 * (k : ℝ) - 1) * r) =
      Real.exp (((2 * (k : ℝ) - 1) * r) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hpow]
  have h1 : 1 + ((2 * (k : ℝ) - 1) * r) * Real.log 2 ≤
      Real.exp (((2 * (k : ℝ) - 1) * r) * Real.log 2) := by
    linarith [Real.add_one_le_exp (((2 * (k : ℝ) - 1) * r) * Real.log 2)]
  have h2 : (k : ℝ) * r ≤ ((2 * (k : ℝ) - 1) * r) * Real.log 2 := by
    have hklog := two_k_sub_one_log_two_ge_k hk
    nlinarith
  linarith

end R193
