import R274.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.Polynomial.Degree.Lemmas

open scoped BigOperators
open Finset Polynomial

namespace R274

/-- The normalized univariate polynomial `∏_{a ∈ S} (1 - X / a)`. -/
noncomputable def polyOfRoots (S : Finset ℕ) : Polynomial ℝ :=
  ∏ a ∈ S, (1 - Polynomial.C ((a : ℝ)⁻¹) * Polynomial.X)

lemma eval_polyOfRoots (S : Finset ℕ) (x : ℝ) :
    (polyOfRoots S).eval x = ∏ a ∈ S, (1 - x / (a : ℝ)) := by
  unfold polyOfRoots
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro a _
  simp [div_eq_inv_mul]

lemma eval_polyOfRoots_zero (S : Finset ℕ) :
    (polyOfRoots S).eval 0 = 1 := by
  rw [eval_polyOfRoots]
  simp

lemma natDegree_polyOfRoots_le (S : Finset ℕ) :
    (polyOfRoots S).natDegree ≤ S.card := by
  unfold polyOfRoots
  calc (∏ a ∈ S, (1 - Polynomial.C ((a : ℝ)⁻¹) * Polynomial.X)).natDegree
      ≤ ∑ a ∈ S, (1 - Polynomial.C ((a : ℝ)⁻¹) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _a ∈ S, 1 := by
        apply Finset.sum_le_sum; intro a _
        calc (1 - Polynomial.C ((a : ℝ)⁻¹) * Polynomial.X).natDegree
            ≤ max (1 : Polynomial ℝ).natDegree (Polynomial.C ((a : ℝ)⁻¹) * Polynomial.X).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by
              apply max_le
              · simp
              · calc (Polynomial.C ((a : ℝ)⁻¹) * Polynomial.X).natDegree
                    ≤ (Polynomial.C ((a : ℝ)⁻¹)).natDegree + (Polynomial.X : Polynomial ℝ).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ ≤ 0 + 1 := by simp
                  _ = 1 := rfl
    _ = S.card := by simp

/-- Root set, 1-indexed odd roots (`i.val % 2 = 0`), and 1-indexed even roots (`i.val % 2 = 1`). -/
def rootSet {d : ℕ} (r : Fin d → ℕ) : Finset ℕ :=
  Finset.univ.image r

def oddRoots {d : ℕ} (r : Fin d → ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin d => i.val % 2 = 0)).image r

def evenRoots {d : ℕ} (r : Fin d → ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin d => i.val % 2 = 1)).image r

lemma oddRoots_subset_rootSet {d : ℕ} (r : Fin d → ℕ) :
    oddRoots r ⊆ rootSet r :=
  Finset.image_subset_image (Finset.filter_subset _ _)

lemma evenRoots_subset_rootSet {d : ℕ} (r : Fin d → ℕ) :
    evenRoots r ⊆ rootSet r :=
  Finset.image_subset_image (Finset.filter_subset _ _)

lemma disjoint_oddRoots_evenRoots {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r) :
    Disjoint (oddRoots r) (evenRoots r) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rcases Finset.mem_image.mp ha1 with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp ha2 with ⟨j, hj, hij⟩
  have heq : i = j := hr.injective hij.symm
  subst heq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  omega

lemma oddRoots_union_evenRoots {d : ℕ} (r : Fin d → ℕ) :
    oddRoots r ∪ evenRoots r = rootSet r := by
  ext a
  simp only [Finset.mem_union, oddRoots, evenRoots, rootSet, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    by_cases h : i.val % 2 = 0
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨i, by omega, rfl⟩

lemma polyOfRoots_split {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r) :
    polyOfRoots (rootSet r) = polyOfRoots (oddRoots r) * polyOfRoots (evenRoots r) := by
  unfold polyOfRoots
  rw [← Finset.prod_union (disjoint_oddRoots_evenRoots hr), oddRoots_union_evenRoots]

lemma card_oddRoots {d : ℕ} {r : Fin d → ℕ} (hr : StrictMono r) :
    (oddRoots r).card = (d + 1) / 2 := by
  unfold oddRoots
  rw [Finset.card_image_of_injective _ hr.injective]
  have hbij : (Finset.univ.filter (fun i : Fin d => i.val % 2 = 0)).card =
      (Finset.range ((d + 1) / 2)).card := by
    apply Finset.card_bij (fun i _ => i.val / 2)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      ext; omega
    · intro m hm
      rw [Finset.mem_range] at hm
      refine ⟨⟨2 * m, by omega⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

/-- Telescoping product bound for an increasing chain of positive intervals
    `0 < a_0 < b_0 < a_1 < b_1 < ...`. -/
lemma prod_ratio_telescoping {m : ℕ} {a b : Fin m → ℝ}
    (ha_pos : ∀ j, 0 < a j)
    (hab : ∀ j, a j ≤ b j)
    (hba : ∀ j₁ j₂ : Fin m, j₁ < j₂ → b j₁ ≤ a j₂)
    {M : ℝ} (hM : 1 ≤ M) (ha_ge : ∀ j, 1 ≤ a j) (hb_le : ∀ j, b j ≤ M) :
    ∏ j : Fin m, (b j / a j) ≤ M := by
  induction m with
  | zero => simpa using hM
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      rw [Fin.prod_univ_one]
      have h1 : 1 ≤ a 0 := ha_ge 0
      have h2 : b 0 ≤ M := hb_le 0
      rw [div_le_iff₀ (ha_pos 0)]
      nlinarith
    · -- Stronger statement by induction: product ≤ b (last) / a 0
      have hstrong : ∀ (k : ℕ) (hk : 0 < k) (a' b' : Fin k → ℝ),
          (∀ j, 0 < a' j) → (∀ j, a' j ≤ b' j) →
          (∀ j₁ j₂ : Fin k, j₁ < j₂ → b' j₁ ≤ a' j₂) →
          ∏ j : Fin k, (b' j / a' j) ≤ b' ⟨k - 1, Nat.sub_lt hk one_pos⟩ / a' ⟨0, hk⟩ := by
        intro k
        induction k with
        | zero => intro hk; omega
        | succ k ihk =>
          intro _ a' b' ha' hab' hba'
          cases k with
          | zero => simp
          | succ k' =>
            rw [Fin.prod_univ_castSucc]
            have hprev := ihk (Nat.succ_pos k') (fun j => a' j.castSucc) (fun j => b' j.castSucc)
              (fun j => ha' j.castSucc) (fun j => hab' j.castSucc)
              (fun j₁ j₂ h => hba' j₁.castSucc j₂.castSucc h)
            have hlast_pos : 0 < b' (Fin.last (k' + 1)) / a' (Fin.last (k' + 1)) :=
              div_pos (lt_of_lt_of_le (ha' _) (hab' _)) (ha' _)
            have hstep := mul_le_mul_of_nonneg_right hprev (le_of_lt hlast_pos)
            refine le_trans hstep ?_
            dsimp only
            simp only [Fin.castSucc_mk, Nat.add_sub_cancel]
            have hlink : b' ⟨k', by omega⟩ ≤ a' (Fin.last (k' + 1)) :=
              hba' ⟨k', by omega⟩ (Fin.last (k' + 1)) (by simp [Fin.lt_def])
            have ha0 : 0 < a' ⟨0, Nat.succ_pos _⟩ := ha' _
            have halast : 0 < a' (Fin.last (k' + 1)) := ha' _
            have hblast : 0 < b' (Fin.last (k' + 1)) := lt_of_lt_of_le halast (hab' _)
            have hrewrite : (b' ⟨k', by omega⟩ / a' ⟨0, Nat.succ_pos _⟩) *
                (b' (Fin.last (k' + 1)) / a' (Fin.last (k' + 1))) =
                (b' (Fin.last (k' + 1)) / a' ⟨0, Nat.succ_pos _⟩) *
                (b' ⟨k', by omega⟩ / a' (Fin.last (k' + 1))) := by ring
            rw [hrewrite]
            have hle1 : b' ⟨k', by omega⟩ / a' (Fin.last (k' + 1)) ≤ 1 :=
              (div_le_one halast).mpr hlink
            have hnn : 0 ≤ b' (Fin.last (k' + 1)) / a' ⟨0, Nat.succ_pos _⟩ :=
              div_nonneg (le_of_lt hblast) (le_of_lt ha0)
            calc (b' (Fin.last (k' + 1)) / a' ⟨0, Nat.succ_pos _⟩) *
                  (b' ⟨k', by omega⟩ / a' (Fin.last (k' + 1)))
                ≤ (b' (Fin.last (k' + 1)) / a' ⟨0, Nat.succ_pos _⟩) * 1 :=
                  mul_le_mul_of_nonneg_left hle1 hnn
              _ = b' ⟨k' + 1 + 1 - 1, _⟩ / a' ⟨0, _⟩ := by
                  simp only [mul_one, Fin.last]; rfl
      have hres := hstrong (m + 1) (Nat.succ_pos m) a b ha_pos hab hba
      refine le_trans hres ?_
      rw [div_le_iff₀ (ha_pos ⟨0, Nat.succ_pos m⟩)]
      have h1 : 1 ≤ a ⟨0, Nat.succ_pos m⟩ := ha_ge _
      have h2 : b ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) one_pos⟩ ≤ M := hb_le _
      nlinarith

/-- Telescoping product bound for a decreasing chain of positive intervals
    `b_0 > a_0 > b_1 > a_1 > ... > 0` (used for pairs strictly left of `k`). -/
lemma prod_ratio_telescoping_rev {m : ℕ} {a b : Fin m → ℝ}
    (ha_pos : ∀ j, 0 < a j)
    (hab : ∀ j, a j ≤ b j)
    (hba : ∀ j₁ j₂ : Fin m, j₁ < j₂ → b j₂ ≤ a j₁)
    {M : ℝ} (hM : 1 ≤ M) (ha_ge : ∀ j, 1 ≤ a j) (hb_le : ∀ j, b j ≤ M) :
    ∏ j : Fin m, (b j / a j) ≤ M := by
  let rev : Fin m ≃ Fin m := Fin.revPerm
  rw [← Equiv.prod_comp rev (fun j => b j / a j)]
  apply prod_ratio_telescoping (a := fun j => a (rev j)) (b := fun j => b (rev j))
  · intro j; exact ha_pos (rev j)
  · intro j; exact hab (rev j)
  · intro j₁ j₂ h
    apply hba (rev j₂) (rev j₁)
    exact Fin.rev_lt_rev.mpr h
  · exact hM
  · intro j; exact ha_ge (rev j)
  · intro j; exact hb_le (rev j)

/-- Helper: product of `f j` over a subset `s ⊆ Fin m` where `s` is an initial segment
    or arbitrary subset with telescoping property. -/
lemma prod_ratio_telescoping_finset {α : Type*} [LinearOrder α] (s : Finset α)
    (a b : α → ℝ)
    (ha_pos : ∀ j ∈ s, 0 < a j)
    (hab : ∀ j ∈ s, a j ≤ b j)
    (hba : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ < j₂ → b j₁ ≤ a j₂)
    {M : ℝ} (hM : 1 ≤ M) (ha_ge : ∀ j ∈ s, 1 ≤ a j) (hb_le : ∀ j ∈ s, b j ≤ M) :
    ∏ j ∈ s, (b j / a j) ≤ M := by
  let e := s.orderIsoOfFin rfl
  have hprod : ∏ j ∈ s, (b j / a j) = ∏ i : Fin s.card, (b (e i).val / a (e i).val) := by
    rw [← Finset.prod_attach s (fun j => b j / a j)]
    exact (Equiv.prod_comp e.toEquiv (fun x : s => b x.val / a x.val)).symm
  rw [hprod]
  apply prod_ratio_telescoping (a := fun i => a (e i).val) (b := fun i => b (e i).val)
  · intro i; exact ha_pos _ (e i).property
  · intro i; exact hab _ (e i).property
  · intro i₁ i₂ h; exact hba _ (e i₁).property _ (e i₂).property (e.strictMono h)
  · exact hM
  · intro i; exact ha_ge _ (e i).property
  · intro i; exact hb_le _ (e i).property

lemma prod_ratio_telescoping_rev_finset {α : Type*} [LinearOrder α] (s : Finset α)
    (a b : α → ℝ)
    (ha_pos : ∀ j ∈ s, 0 < a j)
    (hab : ∀ j ∈ s, a j ≤ b j)
    (hba : ∀ j₁ ∈ s, ∀ j₂ ∈ s, j₁ < j₂ → b j₂ ≤ a j₁)
    {M : ℝ} (hM : 1 ≤ M) (ha_ge : ∀ j ∈ s, 1 ≤ a j) (hb_le : ∀ j ∈ s, b j ≤ M) :
    ∏ j ∈ s, (b j / a j) ≤ M := by
  let e := s.orderIsoOfFin rfl
  have hprod : ∏ j ∈ s, (b j / a j) = ∏ i : Fin s.card, (b (e i).val / a (e i).val) := by
    rw [← Finset.prod_attach s (fun j => b j / a j)]
    exact (Equiv.prod_comp e.toEquiv (fun x : s => b x.val / a x.val)).symm
  rw [hprod]
  apply prod_ratio_telescoping_rev (a := fun i => a (e i).val) (b := fun i => b (e i).val)
  · intro i; exact ha_pos _ (e i).property
  · intro i; exact hab _ (e i).property
  · intro i₁ i₂ h; exact hba _ (e i₁).property _ (e i₂).property (e.strictMono h)
  · exact hM
  · intro i; exact ha_ge _ (e i).property
  · intro i; exact hb_le _ (e i).property

/-- Equation (3) of R274: for every grid point `k ∈ {0, ..., n}` outside `R`,
    `|P₁(k)| ≤ n^4 * |P₂(k)|`. -/
theorem outside_root_bound {n d : ℕ} (hn : 1 ≤ n) {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k : ℕ} (hk : k ≤ n) (hk_not : k ∉ rootSet r) :
    |(polyOfRoots (oddRoots r)).eval (k : ℝ)| ≤
      (n : ℝ) ^ 4 * |(polyOfRoots (evenRoots r)).eval (k : ℝ)| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [eval_polyOfRoots, eval_polyOfRoots]
  -- Rewrite products over oddRoots and evenRoots as products over Fin (d / 2) plus optional tail
  let m := d / 2
  let a : Fin m → ℕ := fun j => r ⟨2 * j.val, by omega⟩
  let b : Fin m → ℕ := fun j => r ⟨2 * j.val + 1, by omega⟩
  have ha_lt_b : ∀ j, a j < b j := fun j => hr_mono (by simp [Fin.lt_def])
  have hb_lt_a : ∀ j₁ j₂ : Fin m, j₁ < j₂ → b j₁ < a j₂ := fun j₁ j₂ h =>
    hr_mono (by simp [Fin.lt_def]; omega)
  have ha_mem : ∀ j, 1 ≤ a j ∧ a j ≤ n := fun j => hr_mem _
  have hb_mem : ∀ j, 1 ≤ b j ∧ b j ≤ n := fun j => hr_mem _
  have ha_ne_k : ∀ j, a j ≠ k := by
    intro j heq; apply hk_not
    exact Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, heq⟩
  have hb_ne_k : ∀ j, b j ≠ k := by
    intro j heq; apply hk_not
    exact Finset.mem_image.mpr ⟨⟨2 * j.val + 1, by omega⟩, Finset.mem_univ _, heq⟩
  -- Rewrite evenRoots product as ∏ j : Fin m, (1 - k / b j)
  have heven : ∏ x ∈ evenRoots r, (1 - (k : ℝ) / (x : ℝ)) =
      ∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ)) := by
    unfold evenRoots
    rw [Finset.prod_image (fun x _ y _ h => hr_mono.injective h)]
    symm
    apply Finset.prod_bij (fun j _ => (⟨2 * j.val + 1, by omega⟩ : Fin d))
    · intro j _; simp
    · intro j₁ _ j₂ _ h; ext; simp at h; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; simp; omega
    · intro j _; rfl
  -- Bound the paired ratio ∏ j : Fin m, |1 - k / a j| / |1 - k / b j| ≤ n^3
  have hpair_ratio : ∏ j : Fin m, (|1 - (k : ℝ) / (a j : ℝ)| / |1 - (k : ℝ) / (b j : ℝ)|) ≤
      (n : ℝ) ^ 3 := by
    have hfactor : ∀ j : Fin m,
        |1 - (k : ℝ) / (a j : ℝ)| / |1 - (k : ℝ) / (b j : ℝ)| =
        ((b j : ℝ) / (a j : ℝ)) * (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) := by
      intro j
      have ha_pos : (0 : ℝ) < a j := by exact_mod_cast (ha_mem j).1
      have hb_pos : (0 : ℝ) < b j := by exact_mod_cast (hb_mem j).1
      have h1 : 1 - (k : ℝ) / (a j : ℝ) = ((a j : ℝ) - (k : ℝ)) / (a j : ℝ) := by field_simp
      have h2 : 1 - (k : ℝ) / (b j : ℝ) = ((b j : ℝ) - (k : ℝ)) / (b j : ℝ) := by field_simp
      rw [h1, h2, abs_div, abs_div, abs_of_pos ha_pos, abs_of_pos hb_pos,
        abs_sub_comm (a j : ℝ) (k : ℝ), abs_sub_comm (b j : ℝ) (k : ℝ)]
      have hkb : |(k : ℝ) - (b j : ℝ)| ≠ 0 := by
        rw [abs_ne_zero, sub_ne_zero]
        exact_mod_cast (hb_ne_k j).symm
      field_simp; ring
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib]
    -- 1. Normalization product ∏ (b j / a j) ≤ n
    have hnorm : ∏ j : Fin m, ((b j : ℝ) / (a j : ℝ)) ≤ (n : ℝ) := by
      apply prod_ratio_telescoping (a := fun j => (a j : ℝ)) (b := fun j => (b j : ℝ))
      · intro j; exact_mod_cast (ha_mem j).1
      · intro j; exact_mod_cast le_of_lt (ha_lt_b j)
      · intro j₁ j₂ h; exact_mod_cast le_of_lt (hb_lt_a j₁ j₂ h)
      · exact hn_ge1
      · intro j; exact_mod_cast (ha_mem j).1
      · intro j; exact_mod_cast (hb_mem j).2
    -- 2. Distance ratio product ≤ n^2
    let sL := Finset.univ.filter (fun j : Fin m => b j < k)
    let sR := Finset.univ.filter (fun j : Fin m => k < a j)
    let sM := Finset.univ.filter (fun j : Fin m => a j < k ∧ k < b j)
    have hpart : (Finset.univ : Finset (Fin m)) = sL ∪ (sR ∪ sM) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, sL, sR, sM,
        true_iff]
      have h1 := ha_lt_b j
      have h2 := ha_ne_k j
      have h3 := hb_ne_k j
      omega
    have hd1 : Disjoint sL (sR ∪ sM) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sL, sR, sM] at hj1 hj2
      have := ha_lt_b j
      omega
    have hd2 : Disjoint sR sM := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sR, sM] at hj1 hj2
      omega
    have hdist : ∏ j : Fin m, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) ≤ (n : ℝ) ^ 2 := by
      rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2]
      -- Left pairs: ≤ n
      have hL : ∏ j ∈ sL, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) ≤ (n : ℝ) := by
        have hrew : ∏ j ∈ sL, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) =
            ∏ j ∈ sL, (((k : ℝ) - (a j : ℝ)) / ((k : ℝ) - (b j : ℝ))) := by
          apply Finset.prod_congr rfl; intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sL] at hj
          have h1 : (a j : ℝ) < (k : ℝ) := by exact_mod_cast lt_trans (ha_lt_b j) hj
          have h2 : (b j : ℝ) < (k : ℝ) := by exact_mod_cast hj
          rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2)]
        rw [hrew]
        apply prod_ratio_telescoping_rev_finset sL
          (fun j => (k : ℝ) - (b j : ℝ)) (fun j => (k : ℝ) - (a j : ℝ))
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sL] at hj
          exact sub_pos.mpr (by exact_mod_cast hj)
        · intro j _
          have : (a j : ℝ) ≤ (b j : ℝ) := by exact_mod_cast le_of_lt (ha_lt_b j)
          linarith
        · intro j₁ _ j₂ _ h
          have : (b j₁ : ℝ) ≤ (a j₂ : ℝ) := by exact_mod_cast le_of_lt (hb_lt_a j₁ j₂ h)
          linarith
        · exact hn_ge1
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sL] at hj
          have : (b j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
          linarith
        · intro j _
          have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
          have ha' : (0 : ℝ) ≤ a j := Nat.cast_nonneg _
          linarith
      -- Right pairs: ≤ 1
      have hR : ∏ j ∈ sR, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) ≤ 1 := by
        apply Finset.prod_le_one
        · intro j _; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sR] at hj
          have h1 : (k : ℝ) < (a j : ℝ) := by exact_mod_cast hj
          have h2 : (a j : ℝ) < (b j : ℝ) := by exact_mod_cast ha_lt_b j
          rw [abs_of_neg (sub_neg.mpr h1), abs_of_neg (sub_neg.mpr (lt_trans h1 h2))]
          rw [div_le_one (by linarith)]
          linarith
      -- Straddling pair: card ≤ 1, each factor ≤ n
      have hM : ∏ j ∈ sM, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) ≤ (n : ℝ) := by
        by_cases hne : sM.Nonempty
        · obtain ⟨j₀, hj₀⟩ := hne
          have hsub : sM = {j₀} := by
            ext j
            simp only [Finset.mem_singleton]
            constructor
            · intro hj
              by_contra hne_j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, sM] at hj hj₀
              rcases lt_or_gt_of_ne hne_j with hlt | hgt
              · have := hb_lt_a j j₀ hlt; omega
              · have := hb_lt_a j₀ j hgt; omega
            · rintro rfl; exact hj₀
          rw [hsub, Finset.prod_singleton]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sM] at hj₀
          have h1 : (a j₀ : ℝ) < (k : ℝ) := by exact_mod_cast hj₀.1
          have h2 : (k : ℝ) < (b j₀ : ℝ) := by exact_mod_cast hj₀.2
          rw [abs_of_pos (sub_pos.mpr h1), abs_of_neg (sub_neg.mpr h2)]
          have hden : (1 : ℝ) ≤ (b j₀ : ℝ) - (k : ℝ) := by
            have : k + 1 ≤ b j₀ := hj₀.2
            have : (k : ℝ) + 1 ≤ (b j₀ : ℝ) := by exact_mod_cast this
            linarith
          have hnum : (k : ℝ) - (a j₀ : ℝ) ≤ (n : ℝ) := by
            have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
            have ha' : (0 : ℝ) ≤ a j₀ := Nat.cast_nonneg _
            linarith
          rw [neg_sub, div_le_iff₀ (by linarith)]
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
          exact hn_ge1
      have hL_nn : 0 ≤ ∏ j ∈ sL, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) :=
        Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      have hR_nn : 0 ≤ ∏ j ∈ sR, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) :=
        Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      have hM_nn : 0 ≤ ∏ j ∈ sM, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) :=
        Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      have hRM : (∏ j ∈ sR, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|)) *
          (∏ j ∈ sM, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|)) ≤ 1 * (n : ℝ) :=
        mul_le_mul hR hM hM_nn zero_le_one
      have hLRM := mul_le_mul hL hRM (mul_nonneg hR_nn hM_nn) (le_of_lt hn_pos)
      linarith [show (n : ℝ) * (1 * (n : ℝ)) = (n : ℝ) ^ 2 by ring]
    have hnorm_nn : 0 ≤ ∏ j : Fin m, ((b j : ℝ) / (a j : ℝ)) :=
      Finset.prod_nonneg (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hdist_nn : 0 ≤ ∏ j : Fin m, (|(k : ℝ) - (a j : ℝ)| / |(k : ℝ) - (b j : ℝ)|) :=
      Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
    nlinarith
  -- Now relate oddRoots product to ∏ j : Fin m, (1 - k / a j) times optional unpaired factor
  have heven_ne : |∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ))| ≠ 0 := by
    rw [abs_ne_zero, Finset.prod_ne_zero_iff]
    intro j _
    have hb_pos : (0 : ℝ) < b j := by exact_mod_cast (hb_mem j).1
    intro heq
    have : (k : ℝ) / (b j : ℝ) = 1 := by linarith
    have : (k : ℝ) = (b j : ℝ) := (div_eq_one_iff_eq (ne_of_gt hb_pos)).mp this
    exact (hb_ne_k j) (by exact_mod_cast this.symm)
  have heven_pos : 0 < |∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ))| :=
    lt_of_le_of_ne (abs_nonneg _) heven_ne.symm
  have hpaired_mul : |∏ j : Fin m, (1 - (k : ℝ) / (a j : ℝ))| ≤
      (n : ℝ) ^ 3 * |∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ))| := by
    rw [← div_le_iff₀ heven_pos, Finset.abs_prod, Finset.abs_prod, ← Finset.prod_div_distrib]
    exact hpair_ratio
  rw [heven]
  by_cases hd_even : d % 2 = 0
  · have hodd : ∏ x ∈ oddRoots r, (1 - (k : ℝ) / (x : ℝ)) =
        ∏ j : Fin m, (1 - (k : ℝ) / (a j : ℝ)) := by
      unfold oddRoots
      rw [Finset.prod_image (fun x _ y _ h => hr_mono.injective h)]
      symm
      apply Finset.prod_bij (fun j _ => (⟨2 * j.val, by omega⟩ : Fin d))
      · intro j _; simp
      · intro j₁ _ j₂ _ h; ext; simp at h; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp; omega
      · intro j _; rfl
    rw [hodd]
    calc |∏ j : Fin m, (1 - (k : ℝ) / (a j : ℝ))|
        ≤ (n : ℝ) ^ 3 * |∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ))| := hpaired_mul
      _ ≤ (n : ℝ) ^ 4 * |∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ))| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hn_ge1 (pow_nonneg (le_of_lt hn_pos) 3)
          linarith [show (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) by ring]
  · -- Odd d: one extra last root r (d - 1)
    have hlast_lt : 2 * m < d := by omega
    let rlast := r ⟨2 * m, hlast_lt⟩
    have hodd : ∏ x ∈ oddRoots r, (1 - (k : ℝ) / (x : ℝ)) =
        (∏ j : Fin m, (1 - (k : ℝ) / (a j : ℝ))) * (1 - (k : ℝ) / (rlast : ℝ)) := by
      unfold oddRoots
      rw [Finset.prod_image (fun x _ y _ h => hr_mono.injective h)]
      let lastIdx : Fin d := ⟨2 * m, hlast_lt⟩
      have hmem_last : lastIdx ∈ Finset.univ.filter (fun i : Fin d => i.val % 2 = 0) := by
        simp [lastIdx]
      rw [← Finset.prod_erase_mul _ _ hmem_last]
      congr 1
      symm
      apply Finset.prod_bij (fun j _ => (⟨2 * j.val, by omega⟩ : Fin d))
      · intro j _
        rw [Finset.mem_erase]
        refine ⟨?_, by simp⟩
        intro h; simp [lastIdx, Fin.ext_iff] at h; omega
      · intro j₁ _ j₂ _ h; ext; simp at h; omega
      · intro i hi
        rw [Finset.mem_erase] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hne : i.val ≠ 2 * m := by intro h; apply hi.1; ext; exact h
        refine ⟨⟨i.val / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp; omega
      · intro j _; rfl
    rw [hodd, abs_mul]
    have hlast_bound : |1 - (k : ℝ) / (rlast : ℝ)| ≤ (n : ℝ) := by
      have hrl_mem := hr_mem ⟨2 * m, hlast_lt⟩
      have hrl_pos : (0 : ℝ) < rlast := by exact_mod_cast hrl_mem.1
      have hrl_ge1 : (1 : ℝ) ≤ rlast := by exact_mod_cast hrl_mem.1
      have hrl_le : (rlast : ℝ) ≤ n := by exact_mod_cast hrl_mem.2
      have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hk
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have heq : 1 - (k : ℝ) / (rlast : ℝ) = ((rlast : ℝ) - (k : ℝ)) / (rlast : ℝ) := by field_simp
      rw [heq, abs_div, abs_of_pos hrl_pos, div_le_iff₀ hrl_pos]
      have habs : |(rlast : ℝ) - (k : ℝ)| ≤ (n : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    calc |∏ j : Fin m, (1 - (k : ℝ) / (a j : ℝ))| * |1 - (k : ℝ) / (rlast : ℝ)|
        ≤ ((n : ℝ) ^ 3 * |∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ))|) * (n : ℝ) :=
          mul_le_mul hpaired_mul hlast_bound (abs_nonneg _)
            (mul_nonneg (pow_nonneg (le_of_lt hn_pos) 3) (abs_nonneg _))
      _ = (n : ℝ) ^ 4 * |∏ j : Fin m, (1 - (k : ℝ) / (b j : ℝ))| := by ring

/-- Consequence of (3): outside `R`, `P₁(k)^2 ≤ n^4 * |P(k)|`. -/
theorem outside_root_sq_bound {n d : ℕ} (hn : 1 ≤ n) {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k : ℕ} (hk : k ≤ n) (hk_not : k ∉ rootSet r) :
    ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2 ≤
      (n : ℝ) ^ 4 * |(polyOfRoots (rootSet r)).eval (k : ℝ)| := by
  have h := outside_root_bound hn hr_mono hr_mem hk hk_not
  rw [polyOfRoots_split hr_mono, Polynomial.eval_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left h (abs_nonneg ((polyOfRoots (oddRoots r)).eval (k : ℝ)))
  calc ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2
      = |(polyOfRoots (oddRoots r)).eval (k : ℝ)| * |(polyOfRoots (oddRoots r)).eval (k : ℝ)| := by
        rw [← sq, sq_abs]
    _ ≤ |(polyOfRoots (oddRoots r)).eval (k : ℝ)| *
        ((n : ℝ) ^ 4 * |(polyOfRoots (evenRoots r)).eval (k : ℝ)|) := h1
    _ = (n : ℝ) ^ 4 * (|(polyOfRoots (oddRoots r)).eval (k : ℝ)| *
        |(polyOfRoots (evenRoots r)).eval (k : ℝ)|) := by ring

end R274
