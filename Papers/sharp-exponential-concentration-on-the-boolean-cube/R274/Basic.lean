import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace R274

/-- Hamming weight of a Boolean vector `x : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

lemma hammingWeight_le {n : ℕ} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (Finset.univ.filter (fun i => x i = true)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

/-- The all-zero Boolean vector. -/
def zeroVec (n : ℕ) : Fin n → Bool := fun _ => false

lemma hammingWeight_zeroVec (n : ℕ) : hammingWeight (zeroVec n) = 0 := by
  simp [hammingWeight, zeroVec]

/-- Real Walsh character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- Complex Walsh character `χ_S(x)`. -/
def walshCharC {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℂ :=
  (walshChar S x : ℂ)

lemma walshChar_zeroVec {n : ℕ} (S : Finset (Fin n)) : walshChar S (zeroVec n) = 1 := by
  simp [walshChar, zeroVec]

lemma walshCharC_zeroVec {n : ℕ} (S : Finset (Fin n)) : walshCharC S (zeroVec n) = 1 := by
  simp [walshCharC, walshChar_zeroVec]

lemma walshChar_abs {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    |walshChar S x| = 1 := by
  unfold walshChar
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> simp

lemma walshChar_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (walshChar S x) ^ 2 = 1 := by
  have h := walshChar_abs S x
  nlinarith [sq_abs (walshChar S x)]

lemma walshCharC_norm {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    ‖walshCharC S x‖ = 1 := by
  rw [walshCharC, Complex.norm_real, Real.norm_eq_abs, walshChar_abs]

lemma walshChar_empty {n : ℕ} (x : Fin n → Bool) : walshChar (∅ : Finset (Fin n)) x = 1 := by
  simp [walshChar]

lemma walshCharC_empty {n : ℕ} (x : Fin n → Bool) : walshCharC (∅ : Finset (Fin n)) x = 1 := by
  simp [walshCharC, walshChar_empty]

lemma symmDiff_eq_union_sdiff {n : ℕ} (S T : Finset (Fin n)) :
    symmDiff S T = (S \ T) ∪ (T \ S) := by
  ext i; simp [Finset.mem_symmDiff]

/-- Product of two Walsh characters is the Walsh character of the symmetric difference. -/
lemma walshChar_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x * walshChar T x = walshChar (symmDiff S T) x := by
  unfold walshChar
  have hS : S = (S \ T) ∪ (S ∩ T) := by ext i; simp [and_comm]; tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by ext i; simp [and_comm]; tauto
  have hSD : symmDiff S T = (S \ T) ∪ (T \ S) := symmDiff_eq_union_sdiff S T
  have hdisjT : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_inter.mp hi2).1
  have hpS : (∏ i ∈ S, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
      (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
  have hpT : (∏ i ∈ T, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) *
      (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) := by
    conv_lhs => rw [hT]
    exact Finset.prod_union hdisjT
  have hpSD : (∏ i ∈ symmDiff S T, if x i then (-1 : ℝ) else 1) =
      (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
      (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) := by
    rw [hSD]
    exact Finset.prod_union disjoint_sdiff_sdiff
  rw [hpS, hpT, hpSD]
  have hsq : (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) *
      (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    cases x i <;> norm_num
  calc (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) *
        ((∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1))
      = (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) *
        ((∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ S ∩ T, if x i then (-1 : ℝ) else 1)) := by ring
    _ = (∏ i ∈ S \ T, if x i then (-1 : ℝ) else 1) *
        (∏ i ∈ T \ S, if x i then (-1 : ℝ) else 1) * 1 := by rw [hsq]
    _ = _ := by ring

lemma walshCharC_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walshCharC S x * walshCharC T x = walshCharC (symmDiff S T) x := by
  simp only [walshCharC, ← Complex.ofReal_mul, walshChar_mul]

lemma card_symmDiff_le {n : ℕ} (S T : Finset (Fin n)) :
    (symmDiff S T).card ≤ S.card + T.card := by
  rw [symmDiff_eq_union_sdiff]
  calc ((S \ T) ∪ (T \ S)).card
      ≤ (S \ T).card + (T \ S).card := Finset.card_union_le _ _
    _ ≤ S.card + T.card := Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
        (Finset.card_le_card Finset.sdiff_subset)

/-- XOR translation on the Boolean cube. -/
def xorVec {n : ℕ} (a x : Fin n → Bool) : Fin n → Bool := fun i => xor (a i) (x i)

lemma walshChar_xor {n : ℕ} (S : Finset (Fin n)) (a x : Fin n → Bool) :
    walshChar S (xorVec a x) = walshChar S a * walshChar S x := by
  unfold walshChar xorVec
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> cases x i <;> norm_num

lemma walshCharC_xor {n : ℕ} (S : Finset (Fin n)) (a x : Fin n → Bool) :
    walshCharC S (xorVec a x) = walshCharC S a * walshCharC S x := by
  simp only [walshCharC, ← Complex.ofReal_mul, walshChar_xor]

/-- Sum of a nonempty Walsh character over the Boolean cube is zero. -/
lemma sum_walshChar_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ x : Fin n → Bool, walshChar S x = 0 := by
  obtain ⟨i₀, hi₀⟩ := hS
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x j => if j = i₀ then !(x j) else x j
      invFun := fun x j => if j = i₀ then !(x j) else x j
      left_inv := fun x => by ext j; by_cases h : j = i₀ <;> simp [h]
      right_inv := fun x => by ext j; by_cases h : j = i₀ <;> simp [h] }
  have hflip : ∀ x, walshChar S (flip x) = -walshChar S x := by
    intro x
    unfold walshChar
    rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀]
    have hrest : ∏ i ∈ S.erase i₀, (if flip x i then (-1 : ℝ) else 1) =
        ∏ i ∈ S.erase i₀, (if x i then (-1 : ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [flip, hne]
    rw [hrest]
    have h0 : (if flip x i₀ then (-1 : ℝ) else 1) = -(if x i₀ then (-1 : ℝ) else 1) := by
      simp only [flip, ↓reduceIte]
      cases h : x i₀ <;> simp [h]
    rw [h0]; ring
  have hsum : ∑ x : Fin n → Bool, walshChar S (flip x) = ∑ x : Fin n → Bool, walshChar S x :=
    Equiv.sum_comp flip (fun x => walshChar S x)
  have hneg : ∑ x : Fin n → Bool, walshChar S (flip x) = -∑ x : Fin n → Bool, walshChar S x := by
    simp_rw [hflip, Finset.sum_neg_distrib]
  linarith

/-- Orthogonality of Walsh characters. -/
lemma sum_walshChar_mul {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshChar S x * walshChar T x =
      if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [walshChar_mul]
  split_ifs with h
  · subst h
    simp only [symmDiff_self, Finset.bot_eq_empty, walshChar_empty, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · apply sum_walshChar_eq_zero
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact h (symmDiff_eq_bot.mp hemp)

lemma sum_walshCharC_mul {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshCharC S x * walshCharC T x =
      if S = T then (2 : ℂ) ^ n else 0 := by
  have h := sum_walshChar_mul S T
  have hc : (∑ x : Fin n → Bool, walshCharC S x * walshCharC T x) =
      ((∑ x : Fin n → Bool, walshChar S x * walshChar T x : ℝ) : ℂ) := by
    simp [walshCharC]
  rw [hc, h]
  split_ifs <;> simp

/-- Parseval's identity for real functions on the Boolean cube given by Walsh coefficients. -/
lemma parseval_real {n : ℕ} (c : Finset (Fin n) → ℝ) :
    ∑ x : Fin n → Bool, (∑ S : Finset (Fin n), c S * walshChar S x) ^ 2 =
      (2 : ℝ) ^ n * ∑ S : Finset (Fin n), (c S) ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      c S * c T * ∑ x : Fin n → Bool, walshChar S x * walshChar T x
  · apply Finset.sum_congr rfl; intro S _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro T _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    ring
  · simp_rw [sum_walshChar_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl; intro S _
    ring

/-- A function `f : (Fin n → Bool) → ℂ` has multilinear/Walsh degree at most `d`. -/
def HasDegreeLe (n d : ℕ) (f : (Fin n → Bool) → ℂ) : Prop :=
  ∃ c : Finset (Fin n) → ℂ,
    (∀ S : Finset (Fin n), d < S.card → c S = 0) ∧
    ∀ x : Fin n → Bool, f x = ∑ S : Finset (Fin n), c S * walshCharC S x

/-- Real-valued version of `HasDegreeLe`. -/
def HasRealDegreeLe (n d : ℕ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∃ c : Finset (Fin n) → ℝ,
    (∀ S : Finset (Fin n), d < S.card → c S = 0) ∧
    ∀ x : Fin n → Bool, f x = ∑ S : Finset (Fin n), c S * walshChar S x

lemma hasDegreeLe_const {n d : ℕ} (a : ℂ) : HasDegreeLe n d (fun _ => a) := by
  refine ⟨fun S => if S = ∅ then a else 0, ?_, ?_⟩
  · intro S hS
    have hne : S ≠ ∅ := by intro h; subst h; simp at hS
    simp [hne]
  · intro x
    simp [walshCharC_empty]

lemma hasRealDegreeLe_const {n d : ℕ} (a : ℝ) : HasRealDegreeLe n d (fun _ => a) := by
  refine ⟨fun S => if S = ∅ then a else 0, ?_, ?_⟩
  · intro S hS
    have hne : S ≠ ∅ := by intro h; subst h; simp at hS
    simp [hne]
  · intro x
    simp [walshChar_empty]

lemma hasRealDegreeLe_add {n d : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : HasRealDegreeLe n d f) (hg : HasRealDegreeLe n d g) :
    HasRealDegreeLe n d (fun x => f x + g x) := by
  rcases hf with ⟨cf, hcf, hf⟩
  rcases hg with ⟨cg, hcg, hg⟩
  refine ⟨fun S => cf S + cg S, ?_, ?_⟩
  · intro S hS; simp [hcf S hS, hcg S hS]
  · intro x; dsimp only; rw [hf, hg]; simp [add_mul, Finset.sum_add_distrib]

lemma hasRealDegreeLe_smul {n d : ℕ} (a : ℝ) {f : (Fin n → Bool) → ℝ}
    (hf : HasRealDegreeLe n d f) :
    HasRealDegreeLe n d (fun x => a * f x) := by
  rcases hf with ⟨cf, hcf, hf⟩
  refine ⟨fun S => a * cf S, ?_, ?_⟩
  · intro S hS; simp [hcf S hS]
  · intro x; dsimp only; rw [hf, Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring

lemma hasRealDegreeLe_mono {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : (Fin n → Bool) → ℝ}
    (hf : HasRealDegreeLe n d₁ f) : HasRealDegreeLe n d₂ f := by
  rcases hf with ⟨c, hc, hf⟩
  exact ⟨c, fun S hS => hc S (lt_of_le_of_lt hd hS), hf⟩

lemma hasRealDegreeLe_mul {n d₁ d₂ : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : HasRealDegreeLe n d₁ f) (hg : HasRealDegreeLe n d₂ g) :
    HasRealDegreeLe n (d₁ + d₂) (fun x => f x * g x) := by
  rcases hf with ⟨cf, hcf, hf⟩
  rcases hg with ⟨cg, hcg, hg⟩
  refine ⟨fun U => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      if symmDiff S T = U then cf S * cg T else 0, ?_, ?_⟩
  · intro U hU
    apply Finset.sum_eq_zero; intro S _
    apply Finset.sum_eq_zero; intro T _
    split_ifs with h
    · by_cases hS : d₁ < S.card
      · simp [hcf S hS]
      · by_cases hT : d₂ < T.card
        · simp [hcg T hT]
        · exfalso
          have hcard := card_symmDiff_le S T
          rw [h] at hcard
          omega
    · rfl
  · intro x
    dsimp only
    rw [hf, hg]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext S
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro T _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← walshChar_mul]
    ring

lemma hasDegreeLe_mul {n d₁ d₂ : ℕ} {f g : (Fin n → Bool) → ℂ}
    (hf : HasDegreeLe n d₁ f) (hg : HasDegreeLe n d₂ g) :
    HasDegreeLe n (d₁ + d₂) (fun x => f x * g x) := by
  rcases hf with ⟨cf, hcf, hf⟩
  rcases hg with ⟨cg, hcg, hg⟩
  refine ⟨fun U => ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      if symmDiff S T = U then cf S * cg T else 0, ?_, ?_⟩
  · intro U hU
    apply Finset.sum_eq_zero; intro S _
    apply Finset.sum_eq_zero; intro T _
    split_ifs with h
    · by_cases hS : d₁ < S.card
      · simp [hcf S hS]
      · by_cases hT : d₂ < T.card
        · simp [hcg T hT]
        · exfalso
          have hcard := card_symmDiff_le S T
          rw [h] at hcard
          omega
    · rfl
  · intro x
    dsimp only
    rw [hf, hg]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext S
      rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    apply Finset.sum_congr rfl; intro T _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← walshCharC_mul]
    ring

/-- The Hamming weight as a real function on the Boolean cube has Walsh degree at most 1. -/
lemma hasRealDegreeLe_hammingWeight (n : ℕ) :
    HasRealDegreeLe n 1 (fun x : Fin n → Bool => (hammingWeight x : ℝ)) := by
  have hcoord : ∀ i : Fin n, HasRealDegreeLe n 1 (fun x : Fin n → Bool => if x i then (1 : ℝ) else 0) := by
    intro i
    refine ⟨fun S => if S = ∅ then (1 / 2 : ℝ) else if S = {i} then (-1 / 2 : ℝ) else 0, ?_, ?_⟩
    · intro S hS
      have hne0 : S ≠ ∅ := by intro h; subst h; simp at hS
      have hne1 : S ≠ {i} := by intro h; subst h; simp at hS
      simp [hne0, hne1]
    · intro x
      have hne : ({i} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i
      rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ (∅ : Finset (Fin n)))]
      have hmem : ({i} : Finset (Fin n)) ∈ (Finset.univ \ {∅}) := by
        simp [hne]
      rw [Finset.sum_eq_add_sum_diff_singleton hmem]
      have hrest : ∑ S ∈ (Finset.univ \ {∅}) \ {{i}},
          (if S = ∅ then (1 / 2 : ℝ) else if S = {i} then -1 / 2 else 0) * walshChar S x = 0 := by
        apply Finset.sum_eq_zero; intro S hS
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hS
        simp [hS.1.2, hS.2]
      rw [hrest, add_zero]
      simp only [↓reduceIte, hne, walshChar_empty, walshChar, Finset.prod_singleton]
      cases x i <;> norm_num
  have hsum : ∀ s : Finset (Fin n),
      HasRealDegreeLe n 1 (fun x : Fin n → Bool => ∑ i ∈ s, if x i then (1 : ℝ) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasRealDegreeLe_const (n := n) (d := 1) 0
    | @insert a s ha ih =>
      have := hasRealDegreeLe_add (hcoord a) ih
      convert this using 1
      ext x
      rw [Finset.sum_insert ha]
  convert hsum Finset.univ using 1
  ext x
  simp [hammingWeight]

/-- Binomial partial sum `D_{n, j} = ∑_{i=0}^j C(n, i)`. -/
def D (n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), Nat.choose n i

lemma D_pos (n j : ℕ) : 0 < D n j := by
  unfold D
  have h0 : 0 ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
  have hle := Finset.single_le_sum (f := fun i => Nat.choose n i) (fun _ _ => Nat.zero_le _) h0
  simp at hle
  omega

/-- Number of subsets of `Fin n` of cardinality at most `m` equals `D n m`. -/
lemma card_powerset_le (n m : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ m)).card = D n m := by
  unfold D
  have hpart : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ m) =
      (Finset.range (m + 1)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h; exact ⟨S.card, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro i _
    simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- Standard binomial weight `w_k = C(n, k)`. -/
def w (n k : ℕ) : ℝ := (Nat.choose n k : ℝ)

/-- Extra-coordinate binomial weight `W_k = C(n + 1, k)`. -/
def W (n k : ℕ) : ℝ := (Nat.choose (n + 1) k : ℝ)

/-- Number of Boolean vectors of Hamming weight `k` is `C(n, k)`. -/
lemma card_hammingWeight_eq (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k)).card = Nat.choose n k := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun x => by ext i; cases h : x i <;> simp [h]
      right_inv := fun S => by ext i; simp }
  have hcard : (Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight] at hx
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, e]
      exact hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro S hS
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight]
      change (e (e.symm S)).card = k
      rw [e.apply_symm_apply]
      exact hS
  rw [hcard, Finset.card_powersetCard]
  simp

/-- Summing a Hamming-weight-only function over the Boolean cube equals a binomial sum. -/
lemma sum_cube_of_hammingWeight {n : ℕ} (g : ℕ → ℝ) :
    ∑ x : Fin n → Bool, g (hammingWeight x) =
      ∑ k ∈ Finset.range (n + 1), w n k * g k := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), hammingWeight x ∈ Finset.range (n + 1) := by
    intro x _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le x))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  have hconst : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k),
      g (hammingWeight x) =
      ∑ _x ∈ Finset.univ.filter (fun x : Fin n → Bool => hammingWeight x = k), g k := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul, w]

/-- Binary entropy in natural units `H(t) = -t log t - (1 - t) log (1 - t)`. -/
noncomputable def binEntropy (t : ℝ) : ℝ :=
  if t ≤ 0 ∨ 1 ≤ t then 0 else -t * Real.log t - (1 - t) * Real.log (1 - t)

end R274
