import R274.AlternatingSplit
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators
open Finset Polynomial

namespace R274

/-- Equation (4): `w_k ≤ W_k ≤ (n + 1) * w_k` for `k ≤ n`. -/
lemma w_le_W (n k : ℕ) : w n k ≤ W n k := by
  unfold w W
  exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)

lemma W_eq_ratio_mul_w {n k : ℕ} (_hk : k ≤ n) :
    W n k * ((n + 1 - k : ℕ) : ℝ) = (n + 1 : ℝ) * w n k := by
  unfold w W
  have h : Nat.choose (n + 1) k * (n + 1 - k) = (n + 1) * Nat.choose n k := by
    have h1 := Nat.choose_mul_succ_eq n k
    linarith
  exact_mod_cast h

lemma W_le_mul_w {n k : ℕ} (hk : k ≤ n) :
    W n k ≤ (n + 1 : ℝ) * w n k := by
  have h := W_eq_ratio_mul_w hk
  have h1 : (1 : ℝ) ≤ ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 - k by omega)
  have hW : 0 ≤ W n k := by unfold W; exact Nat.cast_nonneg _
  nlinarith

lemma W_pos {n k : ℕ} (hk : k ≤ n + 1) : 0 < W n k := by
  unfold W
  exact_mod_cast Nat.choose_pos hk

/-- Exact odd-distance product identity:
    `∏_{j=0}^m |1 - 4 / (2j + 1)^2| = (2m + 3) / (2m + 1)`. -/
lemma prod_odd_factor (m : ℕ) :
    ∏ j ∈ Finset.range (m + 1), |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| =
      (2 * m + 3 : ℝ) / (2 * m + 1 : ℝ) := by
  induction m with
  | zero =>
    simp
    norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hpos : (0 : ℝ) < (2 * (m + 1 : ℕ) + 1 : ℝ) := by positivity
    have h1 : (1 : ℝ) - 4 / ((2 * (m + 1 : ℕ) + 1 : ℝ) ^ 2) =
        ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 5)) / ((2 * (m : ℝ) + 3) ^ 2) := by
      push_cast
      field_simp
      ring
    have hnn : 0 ≤ ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 5)) / ((2 * (m : ℝ) + 3) ^ 2) := by
      positivity
    rw [h1, abs_of_nonneg hnn]
    push_cast
    field_simp
    ring

/-- Consecutive roots of `P₁` (`oddRoots r`) are separated by at least 2. -/
lemma oddRoots_sep {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r)
    {a b : ℕ} (ha : a ∈ oddRoots r) (hb : b ∈ oddRoots r) (hab : a < b) :
    a + 2 ≤ b := by
  rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hij : i < j := hr.lt_iff_lt.mp hab
  have hlt : i.val + 1 < j.val := by
    have : i.val < j.val := hij
    omega
  let mid : Fin d := ⟨i.val + 1, by omega⟩
  have h1 : r i < r mid := hr (by simp [mid, Fin.lt_def])
  have h2 : r mid < r j := hr (by simp [mid, Fin.lt_def]; omega)
  omega

/-- Single-side odd-distance lower bound:
    If `S ⊆ [1, M]` has `1 ∈ S` and pairwise separation `≥ 2`, then
    `∏ x ∈ S, |1 - 4 / x^2| ≥ (M + 2) / M`. -/
lemma prod_side_lower_bound {M : ℕ} (hM : 1 ≤ M) {S : Finset ℕ}
    (h1 : 1 ∈ S) (hle : ∀ x ∈ S, 1 ≤ x ∧ x ≤ M)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → x + 2 ≤ y) :
    ((M : ℝ) + 2) / (M : ℝ) ≤ ∏ x ∈ S, |1 - 4 / ((x : ℝ) ^ 2)| := by
  let p := S.card
  let e := S.orderIsoOfFin rfl
  have hp : 1 ≤ p := Finset.one_le_card.mpr ⟨1, h1⟩
  have hprod : ∏ x ∈ S, |1 - 4 / ((x : ℝ) ^ 2)| =
      ∏ j : Fin p, |1 - 4 / (((e j).val : ℝ) ^ 2)| := by
    rw [← Finset.prod_attach S (fun x => |1 - 4 / ((x : ℝ) ^ 2)|)]
    exact (Equiv.prod_comp e.toEquiv (fun x : S => |1 - 4 / ((x.val : ℝ) ^ 2)|)).symm
  -- First element is 1
  have he0 : (e ⟨0, hp⟩).val = 1 := by
    have hge := (hle (e ⟨0, hp⟩).val (e ⟨0, hp⟩).property).1
    have hle1 : (e ⟨0, hp⟩).val ≤ 1 := by
      let idx := e.symm ⟨1, h1⟩
      have h0 : (⟨0, hp⟩ : Fin p) ≤ idx := Nat.zero_le idx.val
      have := e.monotone h0
      simpa [idx] using this
    omega
  -- By induction: 2*j + 1 ≤ (e j).val
  have hge_odd : ∀ j : Fin p, 2 * j.val + 1 ≤ (e j).val := by
    intro ⟨j, hj⟩
    induction j with
    | zero => simp [he0]
    | succ j ih =>
      have hprev := ih (by omega)
      have hlt : (e ⟨j, by omega⟩).val < (e ⟨j + 1, hj⟩).val :=
        e.strictMono (by simp [Fin.lt_def])
      have hgap := hsep _ (e ⟨j, by omega⟩).property _ (e ⟨j + 1, hj⟩).property hlt
      simp only [Fin.val_mk] at hprev ⊢; omega
  -- Set m = (M - 1) / 2 so 2m + 1 ≤ M and p ≤ m + 1
  let m := (M - 1) / 2
  have hp_le : p ≤ m + 1 := by
    have hlast := hge_odd ⟨p - 1, Nat.sub_lt hp one_pos⟩
    have hlast_le := (hle _ (e ⟨p - 1, Nat.sub_lt hp one_pos⟩).property).2
    simp at hlast
    omega
  -- Compare each factor for j ∈ Fin p with 2j + 1
  have hstep1 : ∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| ≤
      ∏ j : Fin p, |1 - 4 / (((e j).val : ℝ) ^ 2)| := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|) p]
    apply Finset.prod_le_prod
    · intro j _; exact abs_nonneg _
    · intro j _
      by_cases hj0 : j.val = 0
      · have hjeq : j = ⟨0, hp⟩ := Fin.ext hj0
        subst hjeq
        simp [he0]
      · have hodd_ge3 : (3 : ℝ) ≤ (2 * j.val + 1 : ℝ) := by
          have : 3 ≤ 2 * j.val + 1 := by omega
          exact_mod_cast this
        have he_ge : (2 * j.val + 1 : ℝ) ≤ ((e j).val : ℝ) := by
          exact_mod_cast hge_odd j
        have hpos1 : (0 : ℝ) < 1 - 4 / ((2 * j.val + 1 : ℝ) ^ 2) := by
          have hsq : (9 : ℝ) ≤ (2 * j.val + 1 : ℝ) ^ 2 := by nlinarith
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        have hdiv_le : 4 / (((e j).val : ℝ) ^ 2) ≤ 4 / ((2 * j.val + 1 : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith
        have hpos2 : (0 : ℝ) < 1 - 4 / (((e j).val : ℝ) ^ 2) := by linarith
        rw [abs_of_pos hpos1, abs_of_pos hpos2]
        linarith
  -- Extend range p to range (m + 1) using factors ≤ 1 for j ≥ 1
  have hstep2 : ∏ j ∈ Finset.range (m + 1), |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| ≤
      ∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| := by
    have hsub : Finset.range p ⊆ Finset.range (m + 1) := Finset.range_mono hp_le
    rw [← Finset.prod_sdiff hsub]
    have hextra : ∏ j ∈ Finset.range (m + 1) \ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| ≤ 1 := by
      apply Finset.prod_le_one
      · intro j _; exact abs_nonneg _
      · intro j hj
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        have hj_ge1 : 1 ≤ j := by omega
        have hodd_ge3 : (3 : ℝ) ≤ (2 * j + 1 : ℝ) := by
          have : 3 ≤ 2 * j + 1 := by omega
          exact_mod_cast this
        have hpos1 : (0 : ℝ) < 1 - 4 / ((2 * j + 1 : ℝ) ^ 2) := by
          have hsq : (9 : ℝ) ≤ (2 * j + 1 : ℝ) ^ 2 := by nlinarith
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        rw [abs_of_pos hpos1]
        have : (0 : ℝ) ≤ 4 / ((2 * j + 1 : ℝ) ^ 2) := by positivity
        linarith
    have hnn : 0 ≤ ∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)| :=
      Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    calc (∏ j ∈ Finset.range (m + 1) \ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|) *
          (∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|)
        ≤ 1 * (∏ j ∈ Finset.range p, |1 - 4 / ((2 * j + 1 : ℝ) ^ 2)|) :=
          mul_le_mul_of_nonneg_right hextra hnn
      _ = _ := one_mul _
  -- Monotonicity of (L + 2) / L since 2m + 1 ≤ M
  have hstep3 : ((M : ℝ) + 2) / (M : ℝ) ≤ (2 * m + 3 : ℝ) / (2 * m + 1 : ℝ) := by
    have hL_le : (2 * m + 1 : ℝ) ≤ (M : ℝ) := by
      have : 2 * m + 1 ≤ M := by omega
      exact_mod_cast this
    have hL_pos : (0 : ℝ) < 2 * m + 1 := by positivity
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_div_iff₀ hM_pos hL_pos]
    nlinarith
  rw [hprod]
  exact le_trans hstep3 (le_trans (by rw [← prod_odd_factor m]; exact hstep2) hstep1)

/-- Equation (5): for an interior `P₂` root `k` (so `k - 1, k + 1 ∈ oddRoots r`,
    `k - 2, k, k + 2 ∉ oddRoots r`, `2 ≤ k`, `k + 2 ≤ n`),
    `|P₁(k - 2) * P₁(k + 2)| ≥ ((k + 1)/(k - 1)) * ((h + 1)/(h - 1)) * P₁(k)^2`
    where `h = n + 1 - k`. -/
theorem interior_P1_ratio_bound {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hkm1 : k - 1 ∈ oddRoots r) (hkp1 : k + 1 ∈ oddRoots r)
    (hk_not : k ∉ oddRoots r) :
    (((k : ℝ) + 1) / ((k : ℝ) - 1)) * (((n + 1 - k : ℕ) + 1 : ℝ) / ((n + 1 - k : ℕ) - 1 : ℝ)) *
      ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2 ≤
      |(polyOfRoots (oddRoots r)).eval ((k - 2 : ℕ) : ℝ) *
       (polyOfRoots (oddRoots r)).eval ((k + 2 : ℕ) : ℝ)| := by
  let P1 := polyOfRoots (oddRoots r)
  have hP1k_ne : P1.eval (k : ℝ) ≠ 0 := by
    rw [eval_polyOfRoots, Finset.prod_ne_zero_iff]
    intro a ha heq
    have ha_pos : (0 : ℝ) < a := by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact_mod_cast (hr_mem i).1
    have : (k : ℝ) / (a : ℝ) = 1 := by linarith
    have : (k : ℝ) = (a : ℝ) := (div_eq_one_iff_eq (ne_of_gt ha_pos)).mp this
    have : k = a := by exact_mod_cast this
    subst this
    exact hk_not ha
  have hP1k_sq_pos : 0 < (P1.eval (k : ℝ)) ^ 2 := sq_pos_of_ne_zero hP1k_ne
  rw [← le_div_iff₀ hP1k_sq_pos]
  -- Rewrite LHS ratio as product over a ∈ oddRoots r of |1 - 4 / (k - a)^2|
  have hratio : |P1.eval ((k - 2 : ℕ) : ℝ) * P1.eval ((k + 2 : ℕ) : ℝ)| / (P1.eval (k : ℝ)) ^ 2 =
      ∏ a ∈ oddRoots r, |1 - 4 / (((k : ℝ) - (a : ℝ)) ^ 2)| := by
    simp only [P1, eval_polyOfRoots, abs_mul, Finset.abs_prod, sq, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro a ha
    have ha_pos : (0 : ℝ) < a := by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact_mod_cast (hr_mem i).1
    have hka_ne : (k : ℝ) - (a : ℝ) ≠ 0 := by
      intro heq
      have : k = a := by exact_mod_cast (sub_eq_zero.mp heq)
      subst this; exact hk_not ha
    have hkm2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk2]; norm_num
    have hkp2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [hkm2, hkp2]
    have h1 : 1 - ((k : ℝ) - 2) / (a : ℝ) = ((a : ℝ) - ((k : ℝ) - 2)) / (a : ℝ) := by field_simp
    have h2 : 1 - ((k : ℝ) + 2) / (a : ℝ) = ((a : ℝ) - ((k : ℝ) + 2)) / (a : ℝ) := by field_simp
    have h3 : 1 - (k : ℝ) / (a : ℝ) = ((a : ℝ) - (k : ℝ)) / (a : ℝ) := by field_simp
    rw [h1, h2, h3, abs_div, abs_div, abs_of_pos ha_pos]
    have hden : (a : ℝ) - (k : ℝ) ≠ 0 := by intro heq; exact hka_ne (by linarith)
    have hsq : |((a : ℝ) - ((k : ℝ) - 2)) * ((a : ℝ) - ((k : ℝ) + 2))| /
        (((a : ℝ) - (k : ℝ)) * ((a : ℝ) - (k : ℝ))) =
        |1 - 4 / (((k : ℝ) - (a : ℝ)) * ((k : ℝ) - (a : ℝ)))| := by
      have hpos_den : 0 < ((a : ℝ) - (k : ℝ)) * ((a : ℝ) - (k : ℝ)) := mul_self_pos.mpr hden
      rw [← abs_of_pos hpos_den, ← abs_div]
      congr 1
      field_simp
      ring
    rw [← hsq, abs_mul]
    field_simp
  rw [hratio]
  -- Split oddRoots r into left (a < k) and right (k < a)
  let sL := (oddRoots r).filter (fun a => a < k)
  let sR := (oddRoots r).filter (fun a => k < a)
  have hpart : oddRoots r = sL ∪ sR := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, sL, sR]
    constructor
    · intro ha
      have hne : a ≠ k := fun h => hk_not (h ▸ ha)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨ha, hgt⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_filter, sL, sR] at ha1 ha2
    omega
  rw [hpart, Finset.prod_union hdisj]
  -- Map left side to distances SL = sL.image (k - ·) ⊆ [1, k - 1]
  let SL := sL.image (fun a => k - a)
  have hL_eq : ∏ a ∈ sL, |1 - 4 / (((k : ℝ) - (a : ℝ)) ^ 2)| =
      ∏ x ∈ SL, |1 - 4 / ((x : ℝ) ^ 2)| := by
    symm
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro a ha
      have hlt : a < k := (Finset.mem_filter.mp ha).2
      rw [Nat.cast_sub (le_of_lt hlt)]
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
  have hL_bound : (((k - 1 : ℕ) : ℝ) + 2) / ((k - 1 : ℕ) : ℝ) ≤
      ∏ x ∈ SL, |1 - 4 / ((x : ℝ) ^ 2)| := by
    apply prod_side_lower_bound (by omega)
    · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_filter.mpr ⟨hkm1, by omega⟩, by omega⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_lt⟩
      rcases Finset.mem_image.mp haR with ⟨i, _, rfl⟩
      have := (hr_mem i).1
      omega
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_lt⟩
      rcases Finset.mem_filter.mp hb with ⟨hbR, hb_lt⟩
      have hba : b < a := by omega
      have hgap := oddRoots_sep hr_mono hbR haR hba
      omega
  -- Map right side to distances SR = sR.image (· - k) ⊆ [1, n - k]
  let SR := sR.image (fun a => a - k)
  have hR_eq : ∏ a ∈ sR, |1 - 4 / (((k : ℝ) - (a : ℝ)) ^ 2)| =
      ∏ x ∈ SR, |1 - 4 / ((x : ℝ) ^ 2)| := by
    symm
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro a ha
      have hlt : k < a := (Finset.mem_filter.mp ha).2
      rw [Nat.cast_sub (le_of_lt hlt)]
      have : ((a : ℝ) - (k : ℝ)) ^ 2 = ((k : ℝ) - (a : ℝ)) ^ 2 := by ring
      rw [this]
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega
  have hR_bound : (((n - k : ℕ) : ℝ) + 2) / ((n - k : ℕ) : ℝ) ≤
      ∏ x ∈ SR, |1 - 4 / ((x : ℝ) ^ 2)| := by
    apply prod_side_lower_bound (by omega)
    · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_filter.mpr ⟨hkp1, by omega⟩, by omega⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_gt⟩
      rcases Finset.mem_image.mp haR with ⟨i, _, rfl⟩
      have := (hr_mem i).2
      omega
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_gt⟩
      rcases Finset.mem_filter.mp hb with ⟨hbR, hb_gt⟩
      have hab : a < b := by omega
      have hgap := oddRoots_sep hr_mono haR hbR hab
      omega
  rw [hL_eq, hR_eq]
  have hL_cast : (((k - 1 : ℕ) : ℝ) + 2) / ((k - 1 : ℕ) : ℝ) = ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hR_cast : (((n - k : ℕ) : ℝ) + 2) / ((n - k : ℕ) : ℝ) =
      (((n + 1 - k : ℕ) : ℝ) + 1) / (((n + 1 - k : ℕ) : ℝ) - 1) := by
    have h1 : n + 1 - k = (n - k) + 1 := by omega
    rw [h1]; push_cast; ring
  rw [hL_cast] at hL_bound
  rw [hR_cast] at hR_bound
  have hL_nn : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
    have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hR_nn : 0 ≤ (((n + 1 - k : ℕ) : ℝ) + 1) / (((n + 1 - k : ℕ) : ℝ) - 1) := by
    have hh1 : (1 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 - k by omega)
    exact div_nonneg (by linarith) (by linarith)
  exact mul_le_mul hL_bound hR_bound hR_nn (le_trans hL_nn hL_bound)

/-- Binomial weight ratio identity:
    `W_{k-2} * W_{k+2} / W_k^2 = k(k-1)h(h-1) / ((k+1)(k+2)(h+1)(h+2))`
    where `h = n + 1 - k`. -/
lemma W_ratio_identity {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) :
    W n (k - 2) * W n (k + 2) *
      (((k : ℝ) + 1) * ((k : ℝ) + 2) * (((n + 1 - k : ℕ) : ℝ) + 1) * (((n + 1 - k : ℕ) : ℝ) + 2)) =
    (W n k) ^ 2 *
      ((k : ℝ) * ((k : ℝ) - 1) * ((n + 1 - k : ℕ) : ℝ) * (((n + 1 - k : ℕ) : ℝ) - 1)) := by
  unfold W
  set m := n + 1
  set h := m - k
  have hkm : k + 2 ≤ m := by omega
  have hh2 : 2 ≤ h := by omega
  -- Use standard adjacent binomial identity: C(m, j) * (m - j) = C(m, j + 1) * (j + 1)
  have hadj : ∀ j, j < m → Nat.choose m j * (m - j) = Nat.choose m (j + 1) * (j + 1) := by
    intro j hj
    have h1 := Nat.choose_succ_right_eq m j
    -- Nat.choose_succ_right_eq : C(m, j + 1) * (j + 1) = C(m, j) * (m - j)
    linarith
  have h1 := hadj (k - 2) (by omega)
  have h2 := hadj (k - 1) (by omega)
  have h3 := hadj k (by omega)
  have h4 := hadj (k + 1) (by omega)
  have hm1 : k - 2 + 1 = k - 1 := by omega
  have hm2 : k - 1 + 1 = k := by omega
  have hm3 : m - (k - 2) = h + 2 := by omega
  have hm4 : m - (k - 1) = h + 1 := by omega
  have hm5 : m - k = h := rfl
  have hm6 : m - (k + 1) = h - 1 := by omega
  rw [hm1, hm3] at h1
  rw [hm2, hm4] at h2
  rw [hm5] at h3
  rw [hm6] at h4
  -- Cast all four Nat identities to ℝ
  have r1 : (Nat.choose m (k - 2) : ℝ) * ((h : ℝ) + 2) =
      (Nat.choose m (k - 1) : ℝ) * ((k : ℝ) - 1) := by
    have : (Nat.choose m (k - 2) * (h + 2) : ℕ) = Nat.choose m (k - 1) * (k - 1) := h1
    have hcast : ((Nat.choose m (k - 2) * (h + 2) : ℕ) : ℝ) =
        ((Nat.choose m (k - 1) * (k - 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hcast
    exact hcast
  have r2 : (Nat.choose m (k - 1) : ℝ) * ((h : ℝ) + 1) =
      (Nat.choose m k : ℝ) * (k : ℝ) := by
    exact_mod_cast h2
  have r3 : (Nat.choose m k : ℝ) * (h : ℝ) =
      (Nat.choose m (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast h3
  have r4 : (Nat.choose m (k + 1) : ℝ) * ((h : ℝ) - 1) =
      (Nat.choose m (k + 2) : ℝ) * ((k : ℝ) + 2) := by
    have hcast : ((Nat.choose m (k + 1) * (h - 1) : ℕ) : ℝ) =
        ((Nat.choose m (k + 2) * (k + 2) : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast [Nat.cast_sub (show 1 ≤ h by omega)] at hcast
    exact hcast
  have hC1 : (0 : ℝ) < (Nat.choose m (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hC2 : (0 : ℝ) < (Nat.choose m (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  -- Multiply r1 * r2 * r3 * r4 and cancel C(m, k-1) * C(m, k+1)
  have hprod_eq :
      ((Nat.choose m (k - 2) : ℝ) * ((h : ℝ) + 2)) *
      ((Nat.choose m (k - 1) : ℝ) * ((h : ℝ) + 1)) *
      ((Nat.choose m (k + 1) : ℝ) * ((k : ℝ) + 1)) *
      ((Nat.choose m (k + 2) : ℝ) * ((k : ℝ) + 2)) =
      ((Nat.choose m (k - 1) : ℝ) * ((k : ℝ) - 1)) *
      ((Nat.choose m k : ℝ) * (k : ℝ)) *
      ((Nat.choose m k : ℝ) * (h : ℝ)) *
      ((Nat.choose m (k + 1) : ℝ) * ((h : ℝ) - 1)) := by
    rw [r1, r2, ← r3, ← r4]
  have hcancel : (Nat.choose m (k - 1) : ℝ) * (Nat.choose m (k + 1) : ℝ) ≠ 0 :=
    mul_ne_zero (ne_of_gt hC1) (ne_of_gt hC2)
  apply mul_left_cancel₀ hcancel
  linarith [show (Nat.choose m (k - 1) : ℝ) * (Nat.choose m (k + 1) : ℝ) *
      ((Nat.choose m (k - 2) : ℝ) * (Nat.choose m (k + 2) : ℝ) *
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((h : ℝ) + 1) * ((h : ℝ) + 2))) =
      ((Nat.choose m (k - 2) : ℝ) * ((h : ℝ) + 2)) *
      ((Nat.choose m (k - 1) : ℝ) * ((h : ℝ) + 1)) *
      ((Nat.choose m (k + 1) : ℝ) * ((k : ℝ) + 1)) *
      ((Nat.choose m (k + 2) : ℝ) * ((k : ℝ) + 2)) by ring,
    show (Nat.choose m (k - 1) : ℝ) * (Nat.choose m (k + 1) : ℝ) *
      ((Nat.choose m k : ℝ) ^ 2 *
        ((k : ℝ) * ((k : ℝ) - 1) * (h : ℝ) * ((h : ℝ) - 1))) =
      ((Nat.choose m (k - 1) : ℝ) * ((k : ℝ) - 1)) *
      ((Nat.choose m k : ℝ) * (k : ℝ)) *
      ((Nat.choose m k : ℝ) * (h : ℝ)) *
      ((Nat.choose m (k + 1) : ℝ) * ((h : ℝ) - 1)) by ring]

set_option maxHeartbeats 400000 in
/-- Equation (6): strict log-convexity at every interior `P₂`-root `k`. -/
theorem interior_weighted_strict_log_convex {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hkm1 : k - 1 ∈ oddRoots r) (hkp1 : k + 1 ∈ oddRoots r)
    (hk_not : k ∉ oddRoots r) :
    (W n k * ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2) ^ 2 <
      (W n (k - 2) * ((polyOfRoots (oddRoots r)).eval ((k - 2 : ℕ) : ℝ)) ^ 2) *
      (W n (k + 2) * ((polyOfRoots (oddRoots r)).eval ((k + 2 : ℕ) : ℝ)) ^ 2) := by
  let P1 := polyOfRoots (oddRoots r)
  set h := n + 1 - k
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hh_gt1 : (1 : ℝ) < (h : ℝ) := by exact_mod_cast (show 1 < h by omega)
  have hP1k_ne : P1.eval (k : ℝ) ≠ 0 := by
    rw [eval_polyOfRoots, Finset.prod_ne_zero_iff]
    intro a ha heq
    have ha_pos : (0 : ℝ) < a := by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact_mod_cast (hr_mem i).1
    have : (k : ℝ) / (a : ℝ) = 1 := by linarith
    have : (k : ℝ) = (a : ℝ) := (div_eq_one_iff_eq (ne_of_gt ha_pos)).mp this
    have : k = a := by exact_mod_cast this
    subst this; exact hk_not ha
  have h5 := interior_P1_ratio_bound hr_mono hr_mem hk2 hkn hkm1 hkp1 hk_not
  -- Square (5)
  have h5_nn : 0 ≤ (((k : ℝ) + 1) / ((k : ℝ) - 1)) * (((h : ℝ) + 1) / ((h : ℝ) - 1)) *
      (P1.eval (k : ℝ)) ^ 2 := by
    have h1 : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ ((h : ℝ) + 1) / ((h : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
  have h5_sq : ((((k : ℝ) + 1) / ((k : ℝ) - 1)) * (((h : ℝ) + 1) / ((h : ℝ) - 1)) *
      (P1.eval (k : ℝ)) ^ 2) ^ 2 ≤
      (P1.eval ((k - 2 : ℕ) : ℝ)) ^ 2 * (P1.eval ((k + 2 : ℕ) : ℝ)) ^ 2 := by
    have hsq := mul_le_mul h5 h5 h5_nn (le_trans h5_nn h5)
    calc _ = ((((k : ℝ) + 1) / ((k : ℝ) - 1)) * (((h : ℝ) + 1) / ((h : ℝ) - 1)) *
          (P1.eval (k : ℝ)) ^ 2) *
          ((((k : ℝ) + 1) / ((k : ℝ) - 1)) * (((h : ℝ) + 1) / ((h : ℝ) - 1)) *
          (P1.eval (k : ℝ)) ^ 2) := by ring
      _ ≤ |P1.eval ((k - 2 : ℕ) : ℝ) * P1.eval ((k + 2 : ℕ) : ℝ)| *
          |P1.eval ((k - 2 : ℕ) : ℝ) * P1.eval ((k + 2 : ℕ) : ℝ)| := hsq
      _ = (P1.eval ((k - 2 : ℕ) : ℝ) * P1.eval ((k + 2 : ℕ) : ℝ)) ^ 2 := by rw [← sq, sq_abs]
      _ = (P1.eval ((k - 2 : ℕ) : ℝ)) ^ 2 * (P1.eval ((k + 2 : ℕ) : ℝ)) ^ 2 := by ring
  -- Combine with W_ratio_identity
  have hW_id := W_ratio_identity hk2 hkn
  have hW_lhs_pos : 0 < W n (k - 2) * W n (k + 2) :=
    mul_pos (W_pos (by omega)) (W_pos (by omega))
  have hW_k_pos : 0 < W n k := W_pos (by omega)
  have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((h : ℝ) + 1) * ((h : ℝ) + 2) := by
    positivity
  have hW_ratio : W n (k - 2) * W n (k + 2) =
      (W n k) ^ 2 * (((k : ℝ) * ((k : ℝ) - 1) * (h : ℝ) * ((h : ℝ) - 1)) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((h : ℝ) + 1) * ((h : ℝ) + 2))) := by
    rw [mul_div_assoc', eq_div_iff (ne_of_gt hden_pos)]
    exact hW_id
  -- Check strict inequality: k(k+1)/((k-1)(k+2)) * h(h+1)/((h-1)(h+2)) > 1
  have hfk : 1 < ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 1) * ((k : ℝ) + 2)) := by
    rw [one_lt_div (by nlinarith)]
    nlinarith
  have hfh : 1 < ((h : ℝ) * ((h : ℝ) + 1)) / (((h : ℝ) - 1) * ((h : ℝ) + 2)) := by
    rw [one_lt_div (by nlinarith)]
    nlinarith
  have hf_prod : 1 < (((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 1) * ((k : ℝ) + 2))) *
      (((h : ℝ) * ((h : ℝ) + 1)) / (((h : ℝ) - 1) * ((h : ℝ) + 2))) := by
    nlinarith
  have hcoef_eq_gen : ∀ (K H : ℝ), 1 < K → 1 < H →
      ((K * (K - 1) * H * (H - 1)) / ((K + 1) * (K + 2) * (H + 1) * (H + 2))) *
      (((K + 1) / (K - 1)) ^ 2 * ((H + 1) / (H - 1)) ^ 2) =
      ((K * (K + 1)) / ((K - 1) * (K + 2))) * ((H * (H + 1)) / ((H - 1) * (H + 2))) := by
    intro K H hK hH
    have h1 : K - 1 ≠ 0 := by linarith
    have h2 : H - 1 ≠ 0 := by linarith
    have h3 : K + 1 ≠ 0 := by linarith
    have h4 : H + 1 ≠ 0 := by linarith
    have h5 : K + 2 ≠ 0 := by linarith
    have h6 : H + 2 ≠ 0 := by linarith
    field_simp
    ring
  have hcoef_eq := hcoef_eq_gen (k : ℝ) (h : ℝ) hk_gt1 hh_gt1
  have hP1k4_pos : 0 < (W n k) ^ 2 * (P1.eval (k : ℝ)) ^ 4 := by
    have h4 : (P1.eval (k : ℝ)) ^ 4 = ((P1.eval (k : ℝ)) ^ 2) ^ 2 := by ring
    rw [h4]
    exact mul_pos (sq_pos_of_pos hW_k_pos) (sq_pos_of_pos (sq_pos_of_ne_zero hP1k_ne))
  have hfinal : ∀ (wk wm wp pk pm pp A B R : ℝ),
      0 < wk ^ 2 * pk ^ 4 → 0 < wm * wp → 1 < A →
      wm * wp = wk ^ 2 * R → R * B ^ 2 = A →
      (B * pk ^ 2) ^ 2 ≤ pm ^ 2 * pp ^ 2 →
      (wk * pk ^ 2) ^ 2 < (wm * pm ^ 2) * (wp * pp ^ 2) := by
    intro wk wm wp pk pm pp A B R hpos1 hpos2 hA hW hRB hsq
    calc (wk * pk ^ 2) ^ 2
        = wk ^ 2 * pk ^ 4 * 1 := by ring
      _ < wk ^ 2 * pk ^ 4 * A := mul_lt_mul_of_pos_left hA hpos1
      _ = wk ^ 2 * pk ^ 4 * (R * B ^ 2) := by rw [hRB]
      _ = (wk ^ 2 * R) * (B * pk ^ 2) ^ 2 := by ring
      _ = (wm * wp) * (B * pk ^ 2) ^ 2 := by rw [hW]
      _ ≤ (wm * wp) * (pm ^ 2 * pp ^ 2) := mul_le_mul_of_nonneg_left hsq (le_of_lt hpos2)
      _ = (wm * pm ^ 2) * (wp * pp ^ 2) := by ring
  refine hfinal (W n k) (W n (k - 2)) (W n (k + 2))
    (P1.eval (k : ℝ)) (P1.eval ((k - 2 : ℕ) : ℝ)) (P1.eval ((k + 2 : ℕ) : ℝ))
    ((((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) - 1) * ((k : ℝ) + 2))) *
      (((h : ℝ) * ((h : ℝ) + 1)) / (((h : ℝ) - 1) * ((h : ℝ) + 2))))
    ((((k : ℝ) + 1) / ((k : ℝ) - 1)) * (((h : ℝ) + 1) / ((h : ℝ) - 1)))
    (((k : ℝ) * ((k : ℝ) - 1) * (h : ℝ) * ((h : ℝ) - 1)) /
      (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((h : ℝ) + 1) * ((h : ℝ) + 2)))
    hP1k4_pos hW_lhs_pos hf_prod hW_ratio ?_ h5_sq
  rw [mul_pow]; exact hcoef_eq

/-- Consecutive elements in `rootSet r` have opposite parity (odd vs even roots). -/
lemma consecutive_root_parity {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r)
    {x : ℕ} (hx : x ∈ rootSet r) (hx1 : x + 1 ∈ rootSet r) :
    (x ∈ evenRoots r → x + 1 ∈ oddRoots r) ∧ (x ∈ oddRoots r → x + 1 ∈ evenRoots r) := by
  rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp hx1 with ⟨j, _, hj⟩
  have hij : i < j := hr.lt_iff_lt.mp (by omega)
  have hsucc : j.val = i.val + 1 := by
    by_contra hne
    have hgt : i.val + 1 < j.val := by omega
    let mid : Fin d := ⟨i.val + 1, by omega⟩
    have h1 : r i < r mid := hr (by simp [mid, Fin.lt_def])
    have h2 : r mid < r j := hr (by simp [mid, Fin.lt_def]; omega)
    omega
  constructor
  · intro hev
    rcases Finset.mem_image.mp hev with ⟨i', hi', hii'⟩
    have : i' = i := hr.injective (hii'.trans hi.symm)
    subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hj⟩
  · intro hodd
    rcases Finset.mem_image.mp hodd with ⟨i', hi', hii'⟩
    have : i' = i := hr.injective (hii'.trans hi.symm)
    subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hj⟩

/-- Root-block transport theorem: for every `P₂`-root `k₀ ∈ evenRoots r`,
    there exists a `P₂`-root `k ∈ evenRoots r` with `W k₀ P₁(k₀)^2 ≤ W k P₁(k)^2`
    such that either:
    (a) `k` is within distance `2` of some nonroot `q ≤ n`, `q ∉ rootSet r`; OR
    (b) `k ∈ {n - 1, n}` lies in a terminal consecutive run `[a, n] ⊆ rootSet r`
        with `1 ≤ a ≤ k` and `a - 1 ∉ rootSet r`. -/
theorem root_block_transport {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k₀ : ℕ} (hk₀ : k₀ ∈ evenRoots r) :
    ∃ k ∈ evenRoots r,
      W n k₀ * ((polyOfRoots (oddRoots r)).eval (k₀ : ℝ)) ^ 2 ≤
        W n k * ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2 ∧
      ((∃ q ≤ n, q ∉ rootSet r ∧ (k : ℤ) - (q : ℤ) ≤ 2 ∧ (q : ℤ) - (k : ℤ) ≤ 2) ∨
       (∃ a, 1 ≤ a ∧ a ≤ k ∧ (k = n ∨ k + 1 = n) ∧ a - 1 ∉ rootSet r ∧
         ∀ x, a ≤ x → x ≤ n → x ∈ rootSet r)) := by
  let P1 := polyOfRoots (oddRoots r)
  have hk₀_R : k₀ ∈ rootSet r := evenRoots_subset_rootSet r hk₀
  have hk₀_bounds : 1 ≤ k₀ ∧ k₀ ≤ n := by
    rcases Finset.mem_image.mp hk₀_R with ⟨i, _, rfl⟩
    exact hr_mem i
  -- Find left endpoint a of maximal consecutive run containing k₀
  let leftCands := (Finset.range (k₀ + 1)).filter (fun a => ∀ x, a ≤ x → x ≤ k₀ → x ∈ rootSet r)
  have hleft_ne : leftCands.Nonempty := ⟨k₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), fun x h1 h2 => by
      have : x = k₀ := by omega
      subst this; exact hk₀_R⟩⟩
  let a := leftCands.min' hleft_ne
  have ha_mem := Finset.mem_filter.mp (Finset.min'_mem leftCands hleft_ne)
  have ha_le : a ≤ k₀ := by have := Finset.mem_range.mp ha_mem.1; omega
  have ha_run : ∀ x, a ≤ x → x ≤ k₀ → x ∈ rootSet r := ha_mem.2
  have ha_ge1 : 1 ≤ a := by
    have h0_not : 0 ∉ rootSet r := by
      intro h0
      rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
      have := (hr_mem i).1; omega
    by_contra hlt
    have ha0 : a = 0 := by omega
    exact h0_not (ha_run 0 (by omega) (Nat.zero_le _))
  have ha_prev_not : a - 1 ∉ rootSet r := by
    intro hprev
    have hcand : a - 1 ∈ leftCands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro x hx1 hx2
      by_cases hx : x = a - 1
      · subst hx; exact hprev
      · exact ha_run x (by omega) hx2
    have hmin := Finset.min'_le leftCands (a - 1) hcand
    omega
  -- Find right endpoint b of maximal consecutive run containing k₀
  let rightCands := (Finset.range (n + 1)).filter (fun b => k₀ ≤ b ∧ ∀ x, k₀ ≤ x → x ≤ b → x ∈ rootSet r)
  have hright_ne : rightCands.Nonempty := ⟨k₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), le_refl _, fun x h1 h2 => by
      have : x = k₀ := by omega
      subst this; exact hk₀_R⟩⟩
  let b := rightCands.max' hright_ne
  have hb_mem := Finset.mem_filter.mp (Finset.max'_mem rightCands hright_ne)
  have hb_le_n : b ≤ n := by have := Finset.mem_range.mp hb_mem.1; omega
  have hk₀_le_b : k₀ ≤ b := hb_mem.2.1
  have hb_run : ∀ x, k₀ ≤ x → x ≤ b → x ∈ rootSet r := hb_mem.2.2
  have hab_run : ∀ x, a ≤ x → x ≤ b → x ∈ rootSet r := by
    intro x hx1 hx2
    by_cases hx : x ≤ k₀
    · exact ha_run x hx1 hx
    · exact hb_run x (by omega) hx2
  -- Pick maximizer k* of W n k * P1(k)^2 on S = evenRoots r ∩ [a, b]
  let S := (evenRoots r).filter (fun k => a ≤ k ∧ k ≤ b)
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, ha_le, hk₀_le_b⟩⟩
  obtain ⟨k, hkS, hk_max⟩ := Finset.exists_max_image S (fun k => W n k * (P1.eval (k : ℝ)) ^ 2) hS_ne
  have hk_ev : k ∈ evenRoots r := (Finset.mem_filter.mp hkS).1
  have ha_le_k : a ≤ k := (Finset.mem_filter.mp hkS).2.1
  have hk_le_b : k ≤ b := (Finset.mem_filter.mp hkS).2.2
  refine ⟨k, hk_ev, hk_max k₀ (Finset.mem_filter.mpr ⟨hk₀, ha_le, hk₀_le_b⟩), ?_⟩
  -- Show k cannot be interior (a + 2 ≤ k ∧ k + 2 ≤ b)
  have hnot_int : ¬(a + 2 ≤ k ∧ k + 2 ≤ b) := by
    rintro ⟨hL, hR⟩
    have hkm2_R : k - 2 ∈ rootSet r := hab_run (k - 2) (by omega) (by omega)
    have hkm1_R : k - 1 ∈ rootSet r := hab_run (k - 1) (by omega) (by omega)
    have hk_R : k ∈ rootSet r := hab_run k ha_le_k hk_le_b
    have hkp1_R : k + 1 ∈ rootSet r := hab_run (k + 1) (by omega) (by omega)
    have hkp2_R : k + 2 ∈ rootSet r := hab_run (k + 2) (by omega) (by omega)
    -- Parity: k ∈ evenRoots → k - 1, k + 1 ∈ oddRoots → k - 2, k + 2 ∈ evenRoots
    have hkp1_odd : k + 1 ∈ oddRoots r :=
      (consecutive_root_parity hr_mono hk_R hkp1_R).1 hk_ev
    have hkp2_ev : k + 2 ∈ evenRoots r :=
      (consecutive_root_parity hr_mono hkp1_R hkp2_R).2 hkp1_odd
    have hkm1_odd : k - 1 ∈ oddRoots r := by
      by_contra hnot
      have hkm1_ev : k - 1 ∈ evenRoots r := by
        rw [← oddRoots_union_evenRoots r] at hkm1_R
        exact (Finset.mem_union.mp hkm1_R).resolve_left hnot
      have hk_odd : k ∈ oddRoots r := by
        have := (consecutive_root_parity hr_mono hkm1_R (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hk_R)).1 hkm1_ev
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using this
      exact Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr_mono) hk_odd hk_ev
    have hkm2_ev : k - 2 ∈ evenRoots r := by
      by_contra hnot
      have hkm2_odd : k - 2 ∈ oddRoots r := by
        rw [← oddRoots_union_evenRoots r] at hkm2_R
        exact (Finset.mem_union.mp hkm2_R).resolve_right hnot
      have hkm1_ev : k - 1 ∈ evenRoots r := by
        have hstep : k - 2 + 1 = k - 1 := by omega
        have := (consecutive_root_parity hr_mono hkm2_R (hstep ▸ hkm1_R)).2 hkm2_odd
        rwa [hstep] at this
      exact Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr_mono) hkm1_odd hkm1_ev
    have hk_not_odd : k ∉ oddRoots r := fun h =>
      Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr_mono) h hk_ev
    have hstrict := interior_weighted_strict_log_convex hr_mono hr_mem (by omega) (by omega)
      hkm1_odd hkp1_odd hk_not_odd
    have hle_left := hk_max (k - 2) (Finset.mem_filter.mpr ⟨hkm2_ev, by omega, by omega⟩)
    have hle_right := hk_max (k + 2) (Finset.mem_filter.mpr ⟨hkp2_ev, by omega, by omega⟩)
    have hnn_left : 0 ≤ W n (k - 2) * (P1.eval ((k - 2 : ℕ) : ℝ)) ^ 2 :=
      mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _)
    have hnn_k : 0 ≤ W n k * (P1.eval (k : ℝ)) ^ 2 :=
      mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _)
    have hprod_le : (W n (k - 2) * (P1.eval ((k - 2 : ℕ) : ℝ)) ^ 2) *
        (W n (k + 2) * (P1.eval ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
        (W n k * (P1.eval (k : ℝ)) ^ 2) ^ 2 := by
      conv_rhs => rw [sq]
      exact mul_le_mul hle_left hle_right (mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _)) hnn_k
    linarith
  -- Case split on whether k is near left endpoint a or right endpoint b
  by_cases hL : k < a + 2
  · left
    exact ⟨a - 1, by omega, ha_prev_not, by omega, by omega⟩
  · have hR : b < k + 2 := by omega
    by_cases hbn : b < n
    · left
      have hb_next_not : b + 1 ∉ rootSet r := by
        intro hnext
        have hcand : b + 1 ∈ rightCands := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
          intro x hx1 hx2
          by_cases hx : x = b + 1
          · subst hx; exact hnext
          · exact hb_run x hx1 (by omega)
        have hmax := Finset.le_max' rightCands (b + 1) hcand
        omega
      exact ⟨b + 1, by omega, hb_next_not, by omega, by omega⟩
    · right
      have hbeq : b = n := by omega
      exact ⟨a, ha_ge1, ha_le_k, by omega, ha_prev_not, fun x hx1 hx2 => hab_run x hx1 (hbeq.symm ▸ hx2)⟩

end R274
