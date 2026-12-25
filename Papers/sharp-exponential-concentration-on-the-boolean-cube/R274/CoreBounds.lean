import R274.Basic
import R274.AlternatingSplit
import R274.RootBlocks
import R274.TerminalBlock
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
open Finset Polynomial

namespace R274

/-- Equation (9) of R274: for any strictly increasing root tuple `r : Fin d → ℕ` in `{1, ..., n}`,
    `∑_{k=0}^n w_k P₁(k)^2 ≤ (n + 2)^17 * ∑_{k=0}^n w_k |P(k)|`. -/
theorem weighted_sq_le_L1 {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n) :
    ∑ k ∈ Finset.range (n + 1), w n k * ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2 ≤
      ((n : ℝ) + 2) ^ 17 *
        ∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)| := by
  by_cases hn0 : n = 0
  · subst hn0
    have hd0 : d = 0 := by
      by_contra hd
      have h0 : (⟨0, Nat.pos_of_ne_zero hd⟩ : Fin d) = ⟨0, Nat.pos_of_ne_zero hd⟩ := rfl
      have := hr_mem ⟨0, Nat.pos_of_ne_zero hd⟩
      omega
    subst hd0
    have hodd : oddRoots r = ∅ := by
      ext x; simp [oddRoots]
    have hroot : rootSet r = ∅ := by
      ext x; simp [rootSet]
    simp [hodd, hroot, eval_polyOfRoots, w]
    norm_num
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let P1 := polyOfRoots (oddRoots r)
  let P := polyOfRoots (rootSet r)
  -- Step 1: replace w by W
  have hstep1 : ∑ k ∈ Finset.range (n + 1), w n k * (P1.eval (k : ℝ)) ^ 2 ≤
      ∑ k ∈ Finset.range (n + 1), W n k * (P1.eval (k : ℝ)) ^ 2 := by
    apply Finset.sum_le_sum; intro k _
    exact mul_le_mul_of_nonneg_right (w_le_W n k) (sq_nonneg _)
  -- Step 2: partition range (n + 1) into nonroots, oddRoots, evenRoots
  let sNon := (Finset.range (n + 1)).filter (fun k => k ∉ rootSet r)
  let sRoot := (Finset.range (n + 1)).filter (fun k => k ∈ rootSet r)
  let sOdd := (Finset.range (n + 1)).filter (fun k => k ∈ oddRoots r)
  let sEv := (Finset.range (n + 1)).filter (fun k => k ∈ evenRoots r)
  have hpart1 : ∑ k ∈ Finset.range (n + 1), W n k * (P1.eval (k : ℝ)) ^ 2 =
      (∑ k ∈ sRoot, W n k * (P1.eval (k : ℝ)) ^ 2) +
      (∑ k ∈ sNon, W n k * (P1.eval (k : ℝ)) ^ 2) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ∈ rootSet r) _).symm
  have hsRoot_eq : sRoot = sOdd ∪ sEv := by
    ext k
    simp only [sRoot, sOdd, sEv, Finset.mem_union, Finset.mem_filter]
    rw [← oddRoots_union_evenRoots r, Finset.mem_union]
    tauto
  have hdisj_OE : Disjoint sOdd sEv := by
    rw [Finset.disjoint_left]; intro k h1 h2
    exact Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr_mono)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum_odd : ∑ k ∈ sOdd, W n k * (P1.eval (k : ℝ)) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    have hk_odd : k ∈ oddRoots r := (Finset.mem_filter.mp hk).2
    have hP1k : P1.eval (k : ℝ) = 0 := by
      simp only [P1, eval_polyOfRoots]
      apply Finset.prod_eq_zero hk_odd
      rcases Finset.mem_image.mp (oddRoots_subset_rootSet r hk_odd) with ⟨i, _, rfl⟩
      have hpos : (0 : ℝ) < r i := by exact_mod_cast (hr_mem i).1
      rw [div_self (ne_of_gt hpos), sub_self]
    simp [hP1k]
  have hsum_non_nn : 0 ≤ ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by
    apply Finset.sum_nonneg; intro q hq
    have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    exact mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _)
  -- Step 3: bound each term in sEv by (n + 2)^10 * ∑_{q ∈ sNon} W_q P1(q)^2
  have hsum_ev : ∑ k ∈ sEv, W n k * (P1.eval (k : ℝ)) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by
    have hterm : ∀ k ∈ sEv, W n k * (P1.eval (k : ℝ)) ^ 2 ≤
        ((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by
      intro k hk
      have hk_ev : k ∈ evenRoots r := (Finset.mem_filter.mp hk).2
      obtain ⟨q, hq_le, hq_not, hbound⟩ := every_even_root_bounded_by_nonroot hr_mono hr_mem hk_ev
      have hq_mem : q ∈ sNon :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le), hq_not⟩
      have hsingle : W n q * (P1.eval (q : ℝ)) ^ 2 ≤ ∑ q' ∈ sNon, W n q' * (P1.eval (q' : ℝ)) ^ 2 := by
        apply Finset.single_le_sum _ hq_mem
        intro q' hq'
        have hq'_le : q' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq').1)
        exact mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _)
      exact le_trans hbound (mul_le_mul_of_nonneg_left hsingle (by positivity))
    have hcard_ev : sEv.card ≤ n := by
      have hsub : sEv ⊆ Finset.Icc 1 n := by
        intro k hk
        have hk_ev : k ∈ evenRoots r := (Finset.mem_filter.mp hk).2
        rcases Finset.mem_image.mp (evenRoots_subset_rootSet r hk_ev) with ⟨i, _, rfl⟩
        exact Finset.mem_Icc.mpr (hr_mem i)
      calc sEv.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
        _ = n := by simp
    calc ∑ k ∈ sEv, W n k * (P1.eval (k : ℝ)) ^ 2
        ≤ ∑ _k ∈ sEv, (((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (sEv.card : ℝ) * (((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ev)
          exact mul_nonneg (by positivity) hsum_non_nn
      _ = (n : ℝ) * ((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by ring
  -- Combine into (n + 2)^12 * ∑_{q ∈ sNon} W_q P1(q)^2
  have hstep2 : ∑ k ∈ Finset.range (n + 1), W n k * (P1.eval (k : ℝ)) ^ 2 ≤
      ((n : ℝ) + 2) ^ 12 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by
    rw [hpart1, hsRoot_eq, Finset.sum_union hdisj_OE, hsum_odd, zero_add]
    have hcoeff : 1 + (n : ℝ) * ((n : ℝ) + 2) ^ 10 ≤ ((n : ℝ) + 2) ^ 12 := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 10 := by
        have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        exact one_le_pow₀ this
      have h2 : (1 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      calc 1 + (n : ℝ) * ((n : ℝ) + 2) ^ 10
          ≤ ((n : ℝ) + 2) ^ 10 + (n : ℝ) * ((n : ℝ) + 2) ^ 10 := by linarith
        _ = (1 + (n : ℝ)) * ((n : ℝ) + 2) ^ 10 := by ring
        _ ≤ ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 10 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((n : ℝ) + 2) ^ 12 := by ring
    calc (∑ k ∈ sEv, W n k * (P1.eval (k : ℝ)) ^ 2) + ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2
        ≤ (n : ℝ) * ((n : ℝ) + 2) ^ 10 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 +
            ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by linarith
      _ = (1 + (n : ℝ) * ((n : ℝ) + 2) ^ 10) * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := by ring
      _ ≤ ((n : ℝ) + 2) ^ 12 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff hsum_non_nn
  -- Step 4: on sNon, W_q * P1(q)^2 ≤ (n + 2)^5 * w_q * |P(q)|
  have hstep3 : ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 ≤
      ((n : ℝ) + 2) ^ 5 * ∑ k ∈ Finset.range (n + 1), w n k * |P.eval (k : ℝ)| := by
    have hnon_le : ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 ≤
        ∑ q ∈ sNon, (((n : ℝ) + 2) ^ 5 * (w n q * |P.eval (q : ℝ)|)) := by
      apply Finset.sum_le_sum; intro q hq
      have hq_le : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
      have hq_not : q ∉ rootSet r := (Finset.mem_filter.mp hq).2
      have hW : W n q ≤ ((n : ℝ) + 1) * w n q := W_le_mul_w hq_le
      have hP : (P1.eval (q : ℝ)) ^ 2 ≤ (n : ℝ) ^ 4 * |P.eval (q : ℝ)| :=
        outside_root_sq_bound hn hr_mono hr_mem hq_le hq_not
      have hw_nn : 0 ≤ w n q := Nat.cast_nonneg _
      have hcoeff5 : ((n : ℝ) + 1) * (n : ℝ) ^ 4 ≤ ((n : ℝ) + 2) ^ 5 := by
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have h1 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
        have h2 : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 2) ^ 4 :=
          pow_le_pow_left₀ hn_nn (by linarith) 4
        calc ((n : ℝ) + 1) * (n : ℝ) ^ 4
            ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 4 :=
              mul_le_mul h1 h2 (pow_nonneg hn_nn 4) (by positivity)
          _ = ((n : ℝ) + 2) ^ 5 := by ring
      calc W n q * (P1.eval (q : ℝ)) ^ 2
          ≤ (((n : ℝ) + 1) * w n q) * ((n : ℝ) ^ 4 * |P.eval (q : ℝ)|) :=
            mul_le_mul hW hP (sq_nonneg _) (mul_nonneg (by positivity) hw_nn)
        _ = (((n : ℝ) + 1) * (n : ℝ) ^ 4) * (w n q * |P.eval (q : ℝ)|) := by ring
        _ ≤ ((n : ℝ) + 2) ^ 5 * (w n q * |P.eval (q : ℝ)|) :=
            mul_le_mul_of_nonneg_right hcoeff5 (mul_nonneg hw_nn (abs_nonneg _))
    refine le_trans hnon_le ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro k _ _
    exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  calc ∑ k ∈ Finset.range (n + 1), w n k * (P1.eval (k : ℝ)) ^ 2
      ≤ ∑ k ∈ Finset.range (n + 1), W n k * (P1.eval (k : ℝ)) ^ 2 := hstep1
    _ ≤ ((n : ℝ) + 2) ^ 12 * ∑ q ∈ sNon, W n q * (P1.eval (q : ℝ)) ^ 2 := hstep2
    _ ≤ ((n : ℝ) + 2) ^ 12 * (((n : ℝ) + 2) ^ 5 *
          ∑ k ∈ Finset.range (n + 1), w n k * |P.eval (k : ℝ)|) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = ((n : ℝ) + 2) ^ 17 *
          ∑ k ∈ Finset.range (n + 1), w n k * |P.eval (k : ℝ)| := by ring

/-- Lifting a univariate real polynomial `P` to the Boolean cube via `hammingWeight`
    yields a real Walsh polynomial of degree at most `P.natDegree`. -/
lemma hasRealDegreeLe_eval_hammingWeight (n : ℕ) (P : Polynomial ℝ) :
    HasRealDegreeLe n P.natDegree (fun x : Fin n → Bool => P.eval (hammingWeight x : ℝ)) := by
  have hpow : ∀ m : ℕ,
      HasRealDegreeLe n m (fun x : Fin n → Bool => ((hammingWeight x : ℝ)) ^ m) := by
    intro m
    induction m with
    | zero =>
      simpa using hasRealDegreeLe_const (n := n) (d := 0) 1
    | succ m ih =>
      have hmul := hasRealDegreeLe_mul ih (hasRealDegreeLe_hammingWeight n)
      have heq : (fun x : Fin n → Bool => ((hammingWeight x : ℝ)) ^ (m + 1)) =
          (fun x : Fin n → Bool => ((hammingWeight x : ℝ)) ^ m * (hammingWeight x : ℝ)) := by
        ext x; exact pow_succ _ m
      rwa [heq]
  have hsum : ∀ (s : Finset ℕ) (d : ℕ), (∀ m ∈ s, m ≤ d) →
      HasRealDegreeLe n d
        (fun x : Fin n → Bool => ∑ m ∈ s, P.coeff m * ((hammingWeight x : ℝ)) ^ m) := by
    intro s d hs
    induction s using Finset.induction_on with
    | empty =>
      simpa using hasRealDegreeLe_const (n := n) (d := d) 0
    | @insert m s hm ih =>
      have h1 : HasRealDegreeLe n d (fun x : Fin n → Bool => P.coeff m * ((hammingWeight x : ℝ)) ^ m) :=
        hasRealDegreeLe_mono (hs m (Finset.mem_insert_self m s))
          (hasRealDegreeLe_smul (P.coeff m) (hpow m))
      have h2 := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
      have hadd := hasRealDegreeLe_add h1 h2
      have heq : (fun x : Fin n → Bool => ∑ k ∈ insert m s, P.coeff k * ((hammingWeight x : ℝ)) ^ k) =
          (fun x : Fin n → Bool => P.coeff m * ((hammingWeight x : ℝ)) ^ m +
            ∑ k ∈ s, P.coeff k * ((hammingWeight x : ℝ)) ^ k) := by
        ext x; exact Finset.sum_insert hm
      rwa [heq]
  have hres := hsum (Finset.range (P.natDegree + 1)) P.natDegree (fun m hm => Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have heq : (fun x : Fin n → Bool => P.eval (hammingWeight x : ℝ)) =
      (fun x : Fin n → Bool => ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * ((hammingWeight x : ℝ)) ^ m) := by
    ext x; exact Polynomial.eval_eq_sum_range (hammingWeight x : ℝ)
  rwa [heq]

/-- Parseval + Cauchy–Schwarz bound for any real Walsh polynomial of degree at most `m`:
    `2^n * f(0)^2 ≤ D_{n, m} * ∑_x f(x)^2`. -/
theorem walsh_cauchy_schwarz {n m : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : HasRealDegreeLe n m f) :
    (2 : ℝ) ^ n * (f (zeroVec n)) ^ 2 ≤
      (D n m : ℝ) * ∑ x : Fin n → Bool, (f x) ^ 2 := by
  rcases hf with ⟨c, hc, hf_eq⟩
  let A := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ m)
  have hf0 : f (zeroVec n) = ∑ S ∈ A, c S := by
    rw [hf_eq (zeroVec n)]
    simp_rw [walshChar_zeroVec, mul_one]
    symm
    apply Finset.sum_subset (Finset.subset_univ A)
    intro S _ hS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
    exact hc S hS
  have hcs : (∑ S ∈ A, c S) ^ 2 ≤ (A.card : ℝ) * ∑ S ∈ A, (c S) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ S ∈ A, ∑ T ∈ A, (c S - c T) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ S ∈ A, ∑ T ∈ A, (c S - c T) ^ 2 =
        2 * ((A.card : ℝ) * ∑ S ∈ A, (c S) ^ 2 - (∑ S ∈ A, c S) ^ 2) := by
      have h1 : ∀ S ∈ A, ∑ T ∈ A, (c S - c T) ^ 2 =
          (A.card : ℝ) * (c S) ^ 2 - 2 * c S * (∑ T ∈ A, c T) + ∑ T ∈ A, (c T) ^ 2 := by
        intro S _
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    linarith
  have hcard : A.card = D n m := card_powerset_le n m
  have hsum_le : ∑ S ∈ A, (c S) ^ 2 ≤ ∑ S : Finset (Fin n), (c S) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun _ _ _ => sq_nonneg _)
  have hpars : ∑ x : Fin n → Bool, (f x) ^ 2 = (2 : ℝ) ^ n * ∑ S : Finset (Fin n), (c S) ^ 2 := by
    have : ∀ x, (f x) ^ 2 = (∑ S : Finset (Fin n), c S * walshChar S x) ^ 2 := by
      intro x; rw [hf_eq x]
    simp_rw [this]
    exact parseval_real c
  rw [hf0, hpars]
  calc (2 : ℝ) ^ n * (∑ S ∈ A, c S) ^ 2
      ≤ (2 : ℝ) ^ n * ((A.card : ℝ) * ∑ S ∈ A, (c S) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (D n m : ℝ) * ((2 : ℝ) ^ n * ∑ S ∈ A, (c S) ^ 2) := by rw [hcard]; ring
    _ ≤ (D n m : ℝ) * ((2 : ℝ) ^ n * ∑ S : Finset (Fin n), (c S) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          (Nat.cast_nonneg _)

/-- Core polynomial upper bound (combining Parseval/Cauchy–Schwarz on `P₁` with Eq. (9)):
    for any strictly increasing `r : Fin d → ℕ` in `{1, ..., n}`,
    `2^n ≤ (n + 2)^17 * D_{n, ⌈d/2⌉} * ∑_{k=0}^n w_k |P(k)|`. -/
theorem root_poly_L1_lower_bound {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n) :
    (2 : ℝ) ^ n ≤
      ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) *
        ∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)| := by
  let P1 := polyOfRoots (oddRoots r)
  have hdeg : P1.natDegree ≤ (d + 1) / 2 := by
    calc P1.natDegree ≤ (oddRoots r).card := natDegree_polyOfRoots_le _
      _ = (d + 1) / 2 := card_oddRoots hr_mono
  have hf_deg : HasRealDegreeLe n ((d + 1) / 2)
      (fun x : Fin n → Bool => P1.eval (hammingWeight x : ℝ)) :=
    hasRealDegreeLe_mono hdeg (hasRealDegreeLe_eval_hammingWeight n P1)
  have hcs := walsh_cauchy_schwarz hf_deg
  have hf0 : P1.eval (hammingWeight (zeroVec n) : ℝ) = 1 := by
    rw [hammingWeight_zeroVec, Nat.cast_zero, eval_polyOfRoots_zero]
  rw [hf0, one_pow, mul_one] at hcs
  have hsum_eq : ∑ x : Fin n → Bool, (P1.eval (hammingWeight x : ℝ)) ^ 2 =
      ∑ k ∈ Finset.range (n + 1), w n k * (P1.eval (k : ℝ)) ^ 2 :=
    sum_cube_of_hammingWeight (fun k => (P1.eval (k : ℝ)) ^ 2)
  rw [hsum_eq] at hcs
  have h9 := weighted_sq_le_L1 hr_mono hr_mem
  calc (2 : ℝ) ^ n
      ≤ (D n ((d + 1) / 2) : ℝ) * ∑ k ∈ Finset.range (n + 1), w n k * (P1.eval (k : ℝ)) ^ 2 := hcs
    _ ≤ (D n ((d + 1) / 2) : ℝ) * (((n : ℝ) + 2) ^ 17 *
          ∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)|) :=
        mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)
    _ = ((n : ℝ) + 2) ^ 17 * (D n ((d + 1) / 2) : ℝ) *
          ∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)| := by ring

/-- Lower bound witness (left inequality of Eq. (1)):
    the squared Walsh kernel `f(x) = (∑_{|S| ≤ ⌊d/2⌋} χ_S(x))^2` is a nonzero complex
    Walsh polynomial of degree at most `d` achieving `‖f(0)‖ / (2^{-n} ∑_x ‖f(x)‖) = D_{n, ⌊d/2⌋}`. -/
theorem lower_bound_witness (n d : ℕ) :
    ∃ f : (Fin n → Bool) → ℂ,
      HasDegreeLe n d f ∧
      f (zeroVec n) ≠ 0 ∧
      (∀ x, ‖f x‖ ≤ ‖f (zeroVec n)‖) ∧
      ‖f (zeroVec n)‖ = (D n (d / 2) : ℝ) * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, ‖f x‖) := by
  let m := d / 2
  let A := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ m)
  let Kr : (Fin n → Bool) → ℝ := fun x => ∑ S ∈ A, walshChar S x
  let Kc : (Fin n → Bool) → ℂ := fun x => (Kr x : ℂ)
  let f : (Fin n → Bool) → ℂ := fun x => Kc x * Kc x
  have hKc_deg : HasDegreeLe n m Kc := by
    refine ⟨fun S => if S.card ≤ m then 1 else 0, ?_, ?_⟩
    · intro S hS; simp [not_le.mpr hS]
    · intro x
      simp only [Kc, Kr, Complex.ofReal_sum, walshCharC, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
  have hf_deg : HasDegreeLe n d f := by
    have hmul := hasDegreeLe_mul hKc_deg hKc_deg
    rcases hmul with ⟨c, hc, hfeq⟩
    refine ⟨c, fun S hS => hc S (by omega), hfeq⟩
  have hKr0 : Kr (zeroVec n) = (D n m : ℝ) := by
    simp only [Kr, walshChar_zeroVec, Finset.sum_const, nsmul_eq_mul, mul_one, A, card_powerset_le]
  have hnorm_f : ∀ x, ‖f x‖ = (Kr x) ^ 2 := by
    intro x
    simp only [f, Kc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← sq, sq_abs]
  have hnorm_f0 : ‖f (zeroVec n)‖ = (D n m : ℝ) ^ 2 := by
    rw [hnorm_f, hKr0]
  have hf0_ne : f (zeroVec n) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    rw [hnorm_f0, norm_zero] at this
    have hDpos : (0 : ℝ) < D n m := by exact_mod_cast D_pos n m
    nlinarith
  have hmax : ∀ x, ‖f x‖ ≤ ‖f (zeroVec n)‖ := by
    intro x
    rw [hnorm_f, hnorm_f0]
    have hKr_le : |Kr x| ≤ (D n m : ℝ) := by
      calc |∑ S ∈ A, walshChar S x|
          ≤ ∑ S ∈ A, |walshChar S x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _S ∈ A, (1 : ℝ) := by
            apply Finset.sum_congr rfl; intro S _; exact walshChar_abs S x
        _ = (D n m : ℝ) := by simp [A, card_powerset_le]
    have hsq := mul_le_mul hKr_le hKr_le (abs_nonneg _) (Nat.cast_nonneg _)
    rw [← sq, sq_abs, ← sq] at hsq
    exact hsq
  have hsum_norm : ∑ x : Fin n → Bool, ‖f x‖ = (2 : ℝ) ^ n * (D n m : ℝ) := by
    simp_rw [hnorm_f]
    have hKr_eq : ∀ x, Kr x = ∑ S : Finset (Fin n), (if S.card ≤ m then (1 : ℝ) else 0) * walshChar S x := by
      intro x
      simp only [Kr, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
    simp_rw [hKr_eq]
    rw [parseval_real]
    congr 1
    have hsq_c : ∀ S : Finset (Fin n), (if S.card ≤ m then (1 : ℝ) else 0) ^ 2 =
        if S.card ≤ m then 1 else 0 := by
      intro S; split_ifs <;> norm_num
    simp_rw [hsq_c]
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => S.card ≤ m)]
    simp [A, card_powerset_le]
  refine ⟨f, hf_deg, hf0_ne, hmax, ?_⟩
  rw [hnorm_f0, hsum_norm]
  have h2pos : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp [h2pos]; dsimp only [m]; ring

end R274
