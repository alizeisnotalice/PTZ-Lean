import R274.Basic
import R274.AlternatingSplit
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic

open scoped BigOperators
open Finset Polynomial

namespace R274

/-! ## Section 1: Objective and coefficient parameterization -/

/-- Weighted `L¹` objective `∑_{k=0}^n C(n, k) |P(k)|`. -/
noncomputable def L1Obj (n : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), w n k * |P.eval (k : ℝ)|

lemma L1Obj_nonneg (n : ℕ) (P : Polynomial ℝ) : 0 ≤ L1Obj n P := by
  unfold L1Obj
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- Polynomial constructed from a coefficient vector `a : Fin (d + 1) → ℝ`. -/
noncomputable def polyOfCoeff {d : ℕ} (a : Fin (d + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (d + 1), Polynomial.C (a i) * Polynomial.X ^ i.val

lemma eval_polyOfCoeff {d : ℕ} (a : Fin (d + 1) → ℝ) (x : ℝ) :
    (polyOfCoeff a).eval x = ∑ i : Fin (d + 1), a i * x ^ i.val := by
  unfold polyOfCoeff
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma eval_polyOfCoeff_zero {d : ℕ} (a : Fin (d + 1) → ℝ) :
    (polyOfCoeff a).eval 0 = a 0 := by
  rw [eval_polyOfCoeff]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp
  · intro i _ hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [zero_pow hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma coeff_polyOfCoeff {d : ℕ} (a : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (polyOfCoeff a).coeff i.val = a i := by
  unfold polyOfCoeff
  rw [Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hj
    have hne : i.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma natDegree_polyOfCoeff_le {d : ℕ} (a : Fin (d + 1) → ℝ) :
    (polyOfCoeff a).natDegree ≤ d := by
  unfold polyOfCoeff
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, ?_⟩
  intro i _
  calc (Polynomial.C (a i) * Polynomial.X ^ i.val).natDegree
      ≤ (Polynomial.C (a i)).natDegree + (Polynomial.X ^ i.val : Polynomial ℝ).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + i.val := by
        apply Nat.add_le_add (by simp) (by simp)
    _ ≤ d := by omega

lemma eq_polyOfCoeff {d : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ d) :
    P = polyOfCoeff (d := d) (fun i => P.coeff i.val) := by
  ext m
  by_cases hm : m < d + 1
  · exact (coeff_polyOfCoeff (fun i => P.coeff i.val) ⟨m, hm⟩).symm
  · have hP0 : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ0 : (polyOfCoeff (d := d) (fun i : Fin (d + 1) => P.coeff i.val)).coeff m = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_polyOfCoeff_le _) (by omega))
    rw [hP0, hQ0]

/-- A real polynomial of degree at most `d` vanishing at `d + 1` distinct points is zero. -/
lemma eq_zero_of_eval_eq_zero_on_finset {d : ℕ} {P : Polynomial ℝ} (hdeg : P.natDegree ≤ d)
    {S : Finset ℝ} (hcard : d < S.card) (hzero : ∀ x ∈ S, P.eval x = 0) :
    P = 0 := by
  by_contra hne
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hzero x hx
  have hle : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hto : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hroots : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-! ## Section 2: Symmetrization of Walsh polynomials -/

/-- Falling factorial polynomial `∏_{i=0}^{j-1} (X - i)`. -/
noncomputable def descPoly (j : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))

lemma eval_descPoly_nat (j k : ℕ) :
    (descPoly j).eval (k : ℝ) = (Nat.descFactorial k j : ℝ) := by
  induction j with
  | zero => simp [descPoly]
  | succ j ih =>
    unfold descPoly at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Nat.descFactorial_succ, Nat.cast_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hjk : j ≤ k
    · rw [Nat.cast_sub hjk]; ring
    · have h0 : Nat.descFactorial k j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

lemma natDegree_descPoly_le (j : ℕ) : (descPoly j).natDegree ≤ j := by
  unfold descPoly
  calc (∏ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ))).natDegree
      ≤ ∑ i ∈ Finset.range j, (Polynomial.X - Polynomial.C (i : ℝ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ Finset.range j, 1 := by
        apply Finset.sum_le_sum; intro i _
        calc (Polynomial.X - Polynomial.C (i : ℝ)).natDegree
            ≤ max (Polynomial.X : Polynomial ℝ).natDegree (Polynomial.C (i : ℝ)).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by simp
    _ = j := by simp

/-- The univariate polynomial representing the permutation average of a degree-`r` Walsh character. -/
noncomputable def walshSymPoly (n r : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.C ((-2 : ℝ) ^ j * (Nat.choose r j : ℝ) / (Nat.descFactorial n j : ℝ)) * descPoly j

lemma natDegree_walshSymPoly_le (n r : ℕ) : (walshSymPoly n r).natDegree ≤ r := by
  unfold walshSymPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le r, ?_⟩
  intro j hj
  rw [Finset.mem_range] at hj
  calc (Polynomial.C _ * descPoly j).natDegree
      ≤ (Polynomial.C _).natDegree + (descPoly j).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + j := Nat.add_le_add (by simp) (natDegree_descPoly_le j)
    _ ≤ r := by omega

/-- Counting permutations `σ : Perm (Fin n)` that map `T` into `A`. -/
lemma card_perm_maps_into {n : ℕ} (T A : Finset (Fin n)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ T, σ i ∈ A)).card =
      Nat.descFactorial A.card T.card * Nat.factorial (n - T.card) := by
  -- Map each valid permutation to its restriction embedding T ↪ A
  let F := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ T, σ i ∈ A)
  let restrict : (σ : Equiv.Perm (Fin n)) → σ ∈ F → (↥T ↪ ↥A) := fun σ hσ =>
    { toFun := fun i => ⟨σ i.val, (Finset.mem_filter.mp hσ).2 i.val i.property⟩
      inj' := fun i₁ i₂ h => by
        apply Subtype.ext
        exact σ.injective (congrArg Subtype.val h) }
  have hfiber : ∀ e : ↥T ↪ ↥A,
      (F.filter (fun σ => ∃ hσ : σ ∈ F, restrict σ hσ = e)).card = Nat.factorial (n - T.card) := by
    intro e
    let B : Finset (Fin n) := Finset.univ.image (fun i : ↥T => (e i).val)
    have hBcard : B.card = T.card := by
      have hinj : Function.Injective (fun i : ↥T => (e i).val) :=
        Subtype.val_injective.comp e.injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    have hTc_card : Fintype.card ↥(Tᶜ) = n - T.card := by
      simp [Fintype.card_coe, Finset.card_compl]
    have hBc_card : Fintype.card ↥(Bᶜ) = n - T.card := by
      simp [Fintype.card_coe, Finset.card_compl, hBcard]
    let e0 : ↥(Tᶜ) ≃ ↥(Bᶜ) := Fintype.equivOfCardEq (by omega)
    -- Biject fiber with Equiv.Perm ↥(Tᶜ)
    have hcard_eq : (F.filter (fun σ => ∃ hσ : σ ∈ F, restrict σ hσ = e)).card =
        Fintype.card (Equiv.Perm ↥(Tᶜ)) := by
      let toPerm : (σ : Equiv.Perm (Fin n)) →
          σ ∈ F.filter (fun σ => ∃ hσ : σ ∈ F, restrict σ hσ = e) →
          Equiv.Perm ↥(Tᶜ) := fun σ hσ =>
        { toFun := fun x =>
            e0.symm ⟨σ x.val, by
              rw [Finset.mem_compl]
              intro hB
              rcases Finset.mem_image.mp hB with ⟨t, _, ht⟩
              rcases (Finset.mem_filter.mp hσ).2 with ⟨hF, heq⟩
              have hval : σ t.val = (e t).val := congrArg (fun f : ↥T ↪ ↥A => (f t).val) heq
              have hx_eq : x.val = t.val := σ.injective (ht.symm.trans hval.symm)
              have hx_not : x.val ∉ T := Finset.mem_compl.mp x.property
              exact hx_not (hx_eq ▸ t.property)⟩
          invFun := fun y =>
            ⟨σ.symm (e0 y).val, by
              rw [Finset.mem_compl]
              intro hT
              rcases (Finset.mem_filter.mp hσ).2 with ⟨hF, heq⟩
              have hval : σ (σ.symm (e0 y).val) = (e ⟨σ.symm (e0 y).val, hT⟩).val :=
                congrArg (fun f : ↥T ↪ ↥A => (f ⟨σ.symm (e0 y).val, hT⟩).val) heq
              rw [σ.apply_symm_apply] at hval
              have hmemB : (e0 y).val ∈ B :=
                Finset.mem_image.mpr ⟨⟨σ.symm (e0 y).val, hT⟩, Finset.mem_univ _, hval.symm⟩
              exact (Finset.mem_compl.mp (e0 y).property) hmemB⟩
          left_inv := fun x => by
            apply Subtype.ext; simp
          right_inv := fun y => by
            apply e0.injective; apply Subtype.ext; simp }
      refine Finset.card_bij (fun σ hσ => toPerm σ hσ) ?_ ?_ ?_
      · intro σ hσ; exact Finset.mem_univ _
      · intro σ₁ hσ₁ σ₂ hσ₂ h
        ext x
        apply congrArg Fin.val
        by_cases hx : x ∈ T
        · rcases (Finset.mem_filter.mp hσ₁).2 with ⟨_, heq₁⟩
          rcases (Finset.mem_filter.mp hσ₂).2 with ⟨_, heq₂⟩
          have h1 : σ₁ x = (e ⟨x, hx⟩).val := congrArg (fun f : ↥T ↪ ↥A => (f ⟨x, hx⟩).val) heq₁
          have h2 : σ₂ x = (e ⟨x, hx⟩).val := congrArg (fun f : ↥T ↪ ↥A => (f ⟨x, hx⟩).val) heq₂
          exact h1.trans h2.symm
        · have hx' : x ∈ Tᶜ := Finset.mem_compl.mpr hx
          have hres := congrArg (fun π : Equiv.Perm ↥(Tᶜ) => (e0 (π ⟨x, hx'⟩)).val) h
          simpa [toPerm] using hres
      · intro π _
        let σfun : Fin n → Fin n := fun x =>
          if hx : x ∈ T then (e ⟨x, hx⟩).val else (e0 (π ⟨x, Finset.mem_compl.mpr hx⟩)).val
        let σinv : Fin n → Fin n := fun y =>
          if hy : y ∈ B then
            (Finset.mem_image.mp hy).choose.val
          else
            (π.symm (e0.symm ⟨y, Finset.mem_compl.mpr hy⟩)).val
        have hleft : Function.LeftInverse σinv σfun := by
          intro x
          by_cases hx : x ∈ T
          · have hmemB : (e ⟨x, hx⟩).val ∈ B := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
            simp only [σfun, σinv, hx, ↓reduceDIte, hmemB]
            have hspec := (Finset.mem_image.mp hmemB).choose_spec.2
            exact congrArg Subtype.val (e.injective (Subtype.ext hspec))
          · have hnotB : (e0 (π ⟨x, Finset.mem_compl.mpr hx⟩)).val ∉ B :=
              Finset.mem_compl.mp (e0 (π ⟨x, Finset.mem_compl.mpr hx⟩)).property
            simp only [σfun, σinv, hx, ↓reduceDIte, hnotB]
            simp
        have hright : Function.RightInverse σinv σfun := by
          intro y
          by_cases hy : y ∈ B
          · simp only [σinv, hy, ↓reduceDIte]
            have hmemT : (Finset.mem_image.mp hy).choose.val ∈ T :=
              (Finset.mem_image.mp hy).choose.property
            simp only [σfun, hmemT, ↓reduceDIte]
            exact (Finset.mem_image.mp hy).choose_spec.2
          · simp only [σinv, hy, ↓reduceDIte]
            have hnotT : (π.symm (e0.symm ⟨y, Finset.mem_compl.mpr hy⟩)).val ∉ T :=
              Finset.mem_compl.mp (π.symm (e0.symm ⟨y, Finset.mem_compl.mpr hy⟩)).property
            simp only [σfun, hnotT, ↓reduceDIte]
            simp
        let σ : Equiv.Perm (Fin n) := ⟨σfun, σinv, hleft, hright⟩
        have hσ_on_T : ∀ (i : Fin n) (hi : i ∈ T), σ i = (e ⟨i, hi⟩).val := fun i hi => by
          change σfun i = (e ⟨i, hi⟩).val
          simp [σfun, hi]
        have hσF : σ ∈ F := by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          rw [hσ_on_T i hi]
          exact (e ⟨i, hi⟩).property
        have hres : restrict σ hσF = e := by
          ext i
          exact congrArg Fin.val (hσ_on_T i.val i.property)
        refine ⟨σ, Finset.mem_filter.mpr ⟨hσF, ⟨hσF, hres⟩⟩, ?_⟩
        ext x
        have hnotT : x.val ∉ T := Finset.mem_compl.mp x.property
        have hσ_off_T : σ x.val = (e0 (π x)).val := by
          change σfun x.val = (e0 (π x)).val
          simp [σfun, hnotT]
        have : (toPerm σ (Finset.mem_filter.mpr ⟨hσF, ⟨hσF, hres⟩⟩)) x = π x := by
          change e0.symm ⟨σ x.val, _⟩ = π x
          rw [show (⟨σ x.val, _⟩ : ↥(Bᶜ)) = e0 (π x) from Subtype.ext hσ_off_T]
          exact e0.symm_apply_apply (π x)
        exact congrArg (fun z : ↥(Tᶜ) => z.val.val) this
    rw [hcard_eq, Fintype.card_perm, hTc_card]
  have hpart' : F.card = ∑ e : ↥T ↪ ↥A, (F.filter (fun σ => ∃ hσ : σ ∈ F, restrict σ hσ = e)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hF; exact ⟨restrict σ hF, hF, ⟨hF, rfl⟩⟩
      · rintro ⟨_, hF, _⟩; exact hF
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro σ h₁ h₂
      rcases (Finset.mem_filter.mp h₁).2 with ⟨hF₁, he₁⟩
      rcases (Finset.mem_filter.mp h₂).2 with ⟨hF₂, he₂⟩
      exact hne (he₁.symm.trans he₂)
  rw [hpart']
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe]
  simp

/-- The permutation average of a single monomial `∏_{i ∈ T} x_{σ(i)}` in Hamming weight `k`. -/
lemma sum_perm_monomial {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    ∑ σ : Equiv.Perm (Fin n), (∏ i ∈ T, if x (σ i) then (1 : ℝ) else 0) =
      (Nat.factorial n : ℝ) *
        ((Nat.descFactorial (hammingWeight x) T.card : ℝ) / (Nat.descFactorial n T.card : ℝ)) := by
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => x i = true)
  have hind : ∀ σ : Equiv.Perm (Fin n),
      (∏ i ∈ T, if x (σ i) then (1 : ℝ) else 0) =
        if (∀ i ∈ T, σ i ∈ A) then (1 : ℝ) else 0 := by
    intro σ
    by_cases h : ∀ i ∈ T, σ i ∈ A
    · rw [if_pos h]
      apply Finset.prod_eq_one; intro i hi
      have := (Finset.mem_filter.mp (h i hi)).2
      simp [this]
    · rw [if_neg h]
      push_neg at h
      rcases h with ⟨i, hi, hnot⟩
      apply Finset.prod_eq_zero hi
      have hfalse : x (σ i) = false := by
        cases hx : x (σ i)
        · rfl
        · exact absurd (show σ i ∈ A from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) hnot
      simp [hfalse]
  simp_rw [hind, Finset.sum_boole]
  rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i ∈ T, σ i ∈ A)).card =
      Nat.descFactorial (hammingWeight x) T.card * Nat.factorial (n - T.card) from
      card_perm_maps_into T A]
  have hTle : T.card ≤ n := by
    calc T.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hfac : Nat.factorial n = Nat.descFactorial n T.card * Nat.factorial (n - T.card) :=
    (Nat.factorial_mul_descFactorial hTle).symm.trans (mul_comm _ _)
  have hdesc_pos : (Nat.descFactorial n T.card : ℝ) ≠ 0 := by
    have : 0 < Nat.descFactorial n T.card := by
      have h1 : 0 < Nat.factorial n := Nat.factorial_pos n
      rw [hfac] at h1
      exact Nat.pos_of_mul_pos_right h1
    exact_mod_cast (ne_of_gt this)
  rw [Nat.cast_mul, hfac, Nat.cast_mul]
  field_simp [hdesc_pos]
  ring

/-- Key algebra lemma: the average of `χ_S(x ∘ σ)` over `σ : Perm (Fin n)` equals
    `(walshSymPoly n S.card).eval (hammingWeight x : ℝ)`. -/
lemma avg_perm_walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (1 / (Nat.factorial n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), walshChar S (x ∘ σ) =
      (walshSymPoly n S.card).eval (hammingWeight x : ℝ) := by
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  have hexp : ∀ σ : Equiv.Perm (Fin n),
      walshChar S (x ∘ σ) =
        ∑ T ∈ S.powerset, (-2 : ℝ) ^ T.card * ∏ i ∈ T, (if x (σ i) then (1 : ℝ) else 0) := by
    intro σ
    unfold walshChar
    have hrew : ∀ i ∈ S, (if (x ∘ σ) i then (-1 : ℝ) else 1) =
        (-2 : ℝ) * (if x (σ i) then (1 : ℝ) else 0) + 1 := by
      intro i _
      simp only [Function.comp_apply]
      by_cases h : x (σ i) = true
      · simp [h]; norm_num
      · simp [h]
    rw [Finset.prod_congr rfl hrew, Finset.prod_add]
    apply Finset.sum_congr rfl; intro T _
    rw [Finset.prod_const_one, mul_one, ← Finset.prod_const (-2 : ℝ), ← Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_perm_monomial]
  rw [Finset.mul_sum]
  have hsimp : ∑ T ∈ S.powerset,
      (1 / (Nat.factorial n : ℝ)) *
        ((-2 : ℝ) ^ T.card * ((Nat.factorial n : ℝ) *
          ((Nat.descFactorial (hammingWeight x) T.card : ℝ) / (Nat.descFactorial n T.card : ℝ)))) =
      ∑ T ∈ S.powerset,
        (-2 : ℝ) ^ T.card *
          ((Nat.descFactorial (hammingWeight x) T.card : ℝ) / (Nat.descFactorial n T.card : ℝ)) := by
    apply Finset.sum_congr rfl; intro T _
    have h1 : (1 / (Nat.factorial n : ℝ)) *
        ((-2 : ℝ) ^ T.card * ((Nat.factorial n : ℝ) *
          ((Nat.descFactorial (hammingWeight x) T.card : ℝ) / (Nat.descFactorial n T.card : ℝ)))) =
        ((1 / (Nat.factorial n : ℝ)) * (Nat.factorial n : ℝ)) *
          ((-2 : ℝ) ^ T.card *
            ((Nat.descFactorial (hammingWeight x) T.card : ℝ) / (Nat.descFactorial n T.card : ℝ))) := by
      ring
    rw [h1, one_div_mul_cancel hfac_ne, one_mul]
  rw [hsimp]
  -- Group subsets T ⊆ S by cardinality j ∈ range (S.card + 1)
  have hmaps : ∀ T ∈ S.powerset, T.card ∈ Finset.range (S.card + 1) := by
    intro T hT
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold walshSymPoly
  rw [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hconst : ∑ T ∈ S.powerset.filter (fun T => T.card = j),
      (-2 : ℝ) ^ T.card *
        ((Nat.descFactorial (hammingWeight x) T.card : ℝ) / (Nat.descFactorial n T.card : ℝ)) =
      ∑ _T ∈ S.powerset.filter (fun T => T.card = j),
        (-2 : ℝ) ^ j *
          ((Nat.descFactorial (hammingWeight x) j : ℝ) / (Nat.descFactorial n j : ℝ)) := by
    apply Finset.sum_congr rfl; intro T hT
    rw [(Finset.mem_filter.mp hT).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.powerset.filter (fun T => T.card = j)).card = Nat.choose S.card j := by
    have : S.powerset.filter (fun T => T.card = j) = S.powersetCard j := by
      ext T; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [this, Finset.card_powersetCard]
  rw [hcard, Polynomial.eval_mul, Polynomial.eval_C, eval_descPoly_nat]
  ring

/-- Symmetrization of any real Boolean-cube function of degree at most `d`. -/
lemma symmetrize_real {n d : ℕ} {g : (Fin n → Bool) → ℝ}
    (hg : HasRealDegreeLe n d g) (hg0 : g (zeroVec n) = 1) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ d ∧
      P.eval 0 = 1 ∧
      L1Obj n P ≤ ∑ x : Fin n → Bool, |g x| := by
  rcases hg with ⟨c, hc, hg_eq⟩
  let P : Polynomial ℝ := ∑ S : Finset (Fin n), Polynomial.C (c S) * walshSymPoly n S.card
  have hdeg : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, ?_⟩
    intro S _
    by_cases hS : d < S.card
    · simp [hc S hS]
    · calc (Polynomial.C (c S) * walshSymPoly n S.card).natDegree
          ≤ (Polynomial.C (c S)).natDegree + (walshSymPoly n S.card).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + S.card := Nat.add_le_add (by simp) (natDegree_walshSymPoly_le n S.card)
        _ ≤ d := by omega
  have heval_eq : ∀ x : Fin n → Bool,
      P.eval (hammingWeight x : ℝ) =
        (1 / (Nat.factorial n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), g (x ∘ σ) := by
    intro x
    simp_rw [hg_eq]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    unfold P
    rw [Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [Polynomial.eval_mul, Polynomial.eval_C, ← avg_perm_walshChar]
    ring
  have hP0 : P.eval 0 = 1 := by
    have h := heval_eq (zeroVec n)
    rw [hammingWeight_zeroVec] at h
    have hcomp : ∀ σ : Equiv.Perm (Fin n), zeroVec n ∘ σ = zeroVec n := by
      intro σ; ext i; rfl
    simp only [Nat.cast_zero, hcomp, hg0, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [h]
    field_simp [hfac_ne]
  have hL1 : L1Obj n P ≤ ∑ x : Fin n → Bool, |g x| := by
    unfold L1Obj
    rw [← sum_cube_of_hammingWeight (fun k => |P.eval (k : ℝ)|)]
    have hfac_pos : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    calc ∑ x : Fin n → Bool, |P.eval (hammingWeight x : ℝ)|
        = ∑ x : Fin n → Bool, |(1 / (Nat.factorial n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), g (x ∘ σ)| := by
          apply Finset.sum_congr rfl; intro x _; rw [heval_eq x]
      _ ≤ ∑ x : Fin n → Bool, (1 / (Nat.factorial n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), |g (x ∘ σ)| := by
          apply Finset.sum_le_sum; intro x _
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hfac_pos)]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (one_div_pos.mpr hfac_pos))
          exact Finset.abs_sum_le_sum_abs _ _
      _ = (1 / (Nat.factorial n : ℝ)) * ∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → Bool, |g (x ∘ σ)| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 / (Nat.factorial n : ℝ)) * ∑ _σ : Equiv.Perm (Fin n), ∑ x : Fin n → Bool, |g x| := by
          congr 1
          apply Finset.sum_congr rfl; intro σ _
          let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun x => x ∘ σ
              invFun := fun x => x ∘ σ.symm
              left_inv := fun x => by ext i; simp
              right_inv := fun x => by ext i; simp }
          exact Equiv.sum_comp e (fun x => |g x|)
      _ = ∑ x : Fin n → Bool, |g x| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt hfac_pos
          field_simp [hfac_ne]
  exact ⟨P, hdeg, hP0, hL1⟩

/-- Shifting, normalizing, taking the real part, and symmetrizing any complex `f` with `HasDegreeLe n d f`
    at any vertex `x₀` with `f x₀ ≠ 0`. -/
lemma symmetrize_complex {n d : ℕ} {f : (Fin n → Bool) → ℂ}
    (hf : HasDegreeLe n d f) {x₀ : Fin n → Bool} (hx₀ : f x₀ ≠ 0) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ d ∧
      P.eval 0 = 1 ∧
      L1Obj n P ≤ (∑ x : Fin n → Bool, ‖f x‖) / ‖f x₀‖ := by
  let g : (Fin n → Bool) → ℝ := fun x => (f (xorVec x₀ x) / f x₀).re
  have hg_deg : HasRealDegreeLe n d g := by
    rcases hf with ⟨c, hc, hf_eq⟩
    refine ⟨fun S => (c S * walshCharC S x₀ / f x₀).re, ?_, ?_⟩
    · intro S hS; simp [hc S hS]
    · intro x
      dsimp only [g]
      rw [hf_eq (xorVec x₀ x), Finset.sum_div, Complex.re_sum]
      apply Finset.sum_congr rfl; intro S _
      rw [walshCharC_xor]
      have : c S * (walshCharC S x₀ * walshCharC S x) / f x₀ =
          (c S * walshCharC S x₀ / f x₀) * (walshChar S x : ℂ) := by
        simp only [walshCharC]; ring
      rw [this, Complex.re_mul_ofReal]
  have hg0 : g (zeroVec n) = 1 := by
    have hxz : xorVec x₀ (zeroVec n) = x₀ := by ext i; simp [xorVec, zeroVec]
    dsimp only [g]
    rw [hxz, div_self hx₀]
    simp
  obtain ⟨P, hdeg, hP0, hL1⟩ := symmetrize_real hg_deg hg0
  refine ⟨P, hdeg, hP0, le_trans hL1 ?_⟩
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := xorVec x₀
      invFun := xorVec x₀
      left_inv := fun x => by ext i; simp [xorVec]
      right_inv := fun x => by ext i; simp [xorVec] }
  calc ∑ x : Fin n → Bool, |g x|
      ≤ ∑ x : Fin n → Bool, ‖f (xorVec x₀ x) / f x₀‖ := by
        apply Finset.sum_le_sum; intro x _
        exact Complex.abs_re_le_norm _
    _ = ∑ x : Fin n → Bool, ‖f (xorVec x₀ x)‖ / ‖f x₀‖ := by
        apply Finset.sum_congr rfl; intro x _; rw [norm_div]
    _ = (∑ x : Fin n → Bool, ‖f (xorVec x₀ x)‖) / ‖f x₀‖ := (Finset.sum_div _ _ _).symm
    _ = (∑ x : Fin n → Bool, ‖f x‖) / ‖f x₀‖ := by
        congr 1; exact Equiv.sum_comp e (fun x => ‖f x‖)

/-! ## Section 3: Existence of an `L¹`-minimizer -/

/-- Existence of a minimizer of `L1Obj n` on `{P : Polynomial ℝ | P.natDegree ≤ d ∧ P.eval 0 = 1}`. -/
lemma exists_L1_minimizer {n d : ℕ} (hd : d ≤ n) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ d ∧
      P.eval 0 = 1 ∧
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ d → Q.eval 0 = 1 → L1Obj n P ≤ L1Obj n Q := by
  let Φ : (Fin (d + 1) → ℝ) → ℝ := fun a => L1Obj n (polyOfCoeff a)
  have hΦ_cont : Continuous Φ := by
    unfold Φ L1Obj
    apply continuous_finset_sum
    intro k _
    apply Continuous.mul continuous_const
    apply Continuous.abs
    simp_rw [eval_polyOfCoeff]
    apply continuous_finset_sum
    intro i _
    exact (continuous_apply i).mul continuous_const
  -- Evaluation at 0, 1, ..., d is an injective linear map on Fin (d + 1) → ℝ
  let E : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun a j => ∑ i : Fin (d + 1), a i * (j.val : ℝ) ^ i.val
      map_add' := fun a b => by
        ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hE_inj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hP0 : polyOfCoeff a = 0 := by
      let S : Finset ℝ := (Finset.univ : Finset (Fin (d + 1))).image (fun j : Fin (d + 1) => (j.val : ℝ))
      have hScard : S.card = d + 1 := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro j₁ j₂ h; ext; exact Nat.cast_injective h
      apply eq_zero_of_eval_eq_zero_on_finset (natDegree_polyOfCoeff_le a) (S := S) (by omega)
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [eval_polyOfCoeff]
      exact congrFun ha j
    ext i
    rw [← coeff_polyOfCoeff a i, hP0, Polynomial.coeff_zero, Pi.zero_apply]
  let e : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    LinearEquiv.ofInjectiveEndo E hE_inj
  -- Sublevel set K = {a | a 0 = 1 ∧ Φ a ≤ Φ a₀}
  let a₀ : Fin (d + 1) → ℝ := fun i => if i.val = 0 then 1 else 0
  let M : ℝ := Φ a₀
  let K : Set (Fin (d + 1) → ℝ) := {a | a 0 = 1 ∧ Φ a ≤ M}
  have ha₀_mem : a₀ ∈ K := by
    refine ⟨by simp [a₀], le_rfl⟩
  have hK_nonempty : K.Nonempty := ⟨a₀, ha₀_mem⟩
  have hK_closed : IsClosed K := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_apply 0) continuous_const
    · exact isClosed_le hΦ_cont continuous_const
  have hK_bdd : Bornology.IsBounded K := by
    have hE_bdd : ∀ a ∈ K, ‖E a‖ ≤ M := by
      intro a ha
      rw [pi_norm_le_iff_of_nonneg (le_trans (L1Obj_nonneg n _) ha.2)]
      intro j
      have hj_le : j.val ≤ n := by omega
      have hmem : j.val ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
      have hsingle : w n j.val * |(polyOfCoeff a).eval (j.val : ℝ)| ≤ Φ a := by
        unfold Φ L1Obj
        exact Finset.single_le_sum
          (f := fun k => w n k * |(polyOfCoeff a).eval (k : ℝ)|)
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hmem
      have hw_ge1 : (1 : ℝ) ≤ w n j.val := by
        unfold w
        exact_mod_cast (Nat.choose_pos hj_le)
      have hval : ‖E a j‖ = |(polyOfCoeff a).eval (j.val : ℝ)| := by
        rw [Real.norm_eq_abs, eval_polyOfCoeff]; rfl
      rw [hval]
      nlinarith [abs_nonneg ((polyOfCoeff a).eval (j.val : ℝ)), ha.2]
    let Linv : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
      LinearMap.toContinuousLinearMap e.symm.toLinearMap
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨‖Linv‖ * M, ?_⟩
    intro a ha
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsymm : a = Linv (E a) := by
      change a = e.symm (e a)
      exact (e.symm_apply_apply a).symm
    rw [hsymm]
    calc ‖Linv (E a)‖ ≤ ‖Linv‖ * ‖E a‖ := Linv.le_opNorm (E a)
      _ ≤ ‖Linv‖ * M := mul_le_mul_of_nonneg_left (hE_bdd a ha) (norm_nonneg Linv)
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨a_min, ha_min_mem, ha_min⟩ := hK_compact.exists_isMinOn hK_nonempty hΦ_cont.continuousOn
  refine ⟨polyOfCoeff a_min, natDegree_polyOfCoeff_le a_min, ?_, ?_⟩
  · rw [eval_polyOfCoeff_zero]; exact ha_min_mem.1
  · intro Q hQdeg hQ0
    let b : Fin (d + 1) → ℝ := fun i => Q.coeff i.val
    have hQ_eq : Q = polyOfCoeff b := eq_polyOfCoeff hQdeg
    have hb0 : b 0 = 1 := by
      rw [← eval_polyOfCoeff_zero b, ← hQ_eq, hQ0]
    by_cases hle : Φ b ≤ M
    · have hb_mem : b ∈ K := ⟨hb0, hle⟩
      rw [hQ_eq]
      exact ha_min hb_mem
    · rw [hQ_eq]
      exact le_trans ha_min_mem.2 (le_of_not_ge hle)

/-! ## Section 4: Root augmentation to `d` distinct integer roots in `{1, ..., n}` -/

/-- Set of integer roots of `P` in `{1, ..., n}`. -/
noncomputable def gridZeros (n : ℕ) (P : Polynomial ℝ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => P.eval (k : ℝ) = 0)

/-- One augmentation step: if a minimizer `P` has fewer than `d` roots in `{1, ..., n}`,
    there is another minimizer with strictly more roots in `{1, ..., n}`. -/
lemma augment_minimizer_step {n d : ℕ} (hd : d ≤ n) {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ d) (hP0 : P.eval 0 = 1)
    (hmin : ∀ Q : Polynomial ℝ, Q.natDegree ≤ d → Q.eval 0 = 1 → L1Obj n P ≤ L1Obj n Q)
    (hcard_lt : (gridZeros n P).card < d) :
    ∃ P' : Polynomial ℝ,
      P'.natDegree ≤ d ∧
      P'.eval 0 = 1 ∧
      (∀ Q : Polynomial ℝ, Q.natDegree ≤ d → Q.eval 0 = 1 → L1Obj n P' ≤ L1Obj n Q) ∧
      (gridZeros n P).card < (gridZeros n P').card := by
  let Z : Finset ℕ := gridZeros n P
  let U : Finset ℕ := Finset.Icc 1 n \ Z
  have hZ_lt : Z.card < d := hcard_lt
  have hZ_sub : Z ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hU_card : U.card = n - Z.card := by
    rw [Finset.card_sdiff hZ_sub, Nat.card_Icc]
    omega
  have hU_nonempty : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : U.card = 0 := by rw [hemp, Finset.card_empty]
    omega
  -- Perturbation polynomial Q = X * ∏_{r ∈ Z} (X - r)
  let Q : Polynomial ℝ := Polynomial.X * ∏ r ∈ Z, (Polynomial.X - Polynomial.C (r : ℝ))
  have hQ_deg : Q.natDegree ≤ d := by
    calc Q.natDegree
        ≤ (Polynomial.X : Polynomial ℝ).natDegree +
          (∏ r ∈ Z, (Polynomial.X - Polynomial.C (r : ℝ))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + ∑ r ∈ Z, (Polynomial.X - Polynomial.C (r : ℝ)).natDegree :=
          Nat.add_le_add (by simp) (Polynomial.natDegree_prod_le _ _)
      _ ≤ 1 + ∑ _r ∈ Z, 1 := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum; intro r _
          calc (Polynomial.X - Polynomial.C (r : ℝ)).natDegree
              ≤ max (Polynomial.X : Polynomial ℝ).natDegree (Polynomial.C (r : ℝ)).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by simp
      _ = 1 + Z.card := by simp
      _ ≤ d := by omega
  have hQ0 : Q.eval 0 = 0 := by simp [Q]
  have hQ_zero_Z : ∀ r ∈ Z, Q.eval (r : ℝ) = 0 := by
    intro r hr
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [Finset.prod_eq_zero hr (by simp)]
    ring
  have hQ_ne_U : ∀ k ∈ U, Q.eval (k : ℝ) ≠ 0 := by
    intro k hk
    have hkI : k ∈ Finset.Icc 1 n := (Finset.mem_sdiff.mp hk).1
    have hkZ : k ∉ Z := (Finset.mem_sdiff.mp hk).2
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
    apply mul_ne_zero
    · exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hkI).1; omega)
    · rw [Finset.prod_ne_zero_iff]
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact_mod_cast (show k ≠ r by intro heq; exact hkZ (heq ▸ hr))
  have hP_ne_U : ∀ k ∈ U, P.eval (k : ℝ) ≠ 0 := by
    intro k hk
    have hkI : k ∈ Finset.Icc 1 n := (Finset.mem_sdiff.mp hk).1
    have hkZ : k ∉ Z := (Finset.mem_sdiff.mp hk).2
    intro h0
    exact hkZ (Finset.mem_filter.mpr ⟨hkI, h0⟩)
  -- Sign function on U and directional derivative
  let s : ℕ → ℝ := fun k => if 0 < P.eval (k : ℝ) then 1 else -1
  have hs_abs : ∀ k ∈ U, s k * P.eval (k : ℝ) = |P.eval (k : ℝ)| := by
    intro k hk
    have hne := hP_ne_U k hk
    dsimp only [s]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · have hn : P.eval (k : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      rw [neg_one_mul, abs_of_neg hn]
  have hs_sq : ∀ k, (s k) ^ 2 = 1 := by
    intro k; dsimp only [s]; split_ifs <;> norm_num
  let slope : ℝ := ∑ k ∈ U, w n k * s k * Q.eval (k : ℝ)
  -- Formula for L1Obj (P + t • Q) when all signs on U are preserved (non-strictly)
  have hL1_formula : ∀ t : ℝ,
      (∀ k ∈ U, 0 ≤ s k * (P.eval (k : ℝ) + t * Q.eval (k : ℝ))) →
      L1Obj n (P + Polynomial.C t * Q) = L1Obj n P + t * slope := by
    intro t ht
    unfold L1Obj
    have hsplit : ∀ R : Polynomial ℝ,
        ∑ k ∈ Finset.range (n + 1), w n k * |R.eval (k : ℝ)| =
          w n 0 * |R.eval 0| +
          (∑ k ∈ Z, w n k * |R.eval (k : ℝ)|) +
          (∑ k ∈ U, w n k * |R.eval (k : ℝ)|) := by
      intro R
      have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      rw [← Finset.add_sum_erase _ _ h0]
      have herase : (Finset.range (n + 1)).erase 0 = Finset.Icc 1 n := by
        ext k; simp [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
      rw [herase, ← Finset.union_sdiff_of_subset hZ_sub, Finset.sum_union disjoint_sdiff_self_right]
      simp [add_assoc, U]
    rw [hsplit (P + Polynomial.C t * Q), hsplit P]
    have hterm0 : (P + Polynomial.C t * Q).eval 0 = P.eval 0 := by
      simp [hQ0]
    have htermZ : ∀ k ∈ Z, (P + Polynomial.C t * Q).eval (k : ℝ) = P.eval (k : ℝ) := by
      intro k hk; simp [hQ_zero_Z k hk]
    have htermU : ∑ k ∈ U, w n k * |(P + Polynomial.C t * Q).eval (k : ℝ)| =
        (∑ k ∈ U, w n k * |P.eval (k : ℝ)|) + t * slope := by
      unfold slope
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k hk
      have hnonneg : 0 ≤ s k * (P.eval (k : ℝ) + t * Q.eval (k : ℝ)) := ht k hk
      have habs : |(P + Polynomial.C t * Q).eval (k : ℝ)| =
          s k * (P.eval (k : ℝ) + t * Q.eval (k : ℝ)) := by
        have hev : (P + Polynomial.C t * Q).eval (k : ℝ) = P.eval (k : ℝ) + t * Q.eval (k : ℝ) := by
          simp
        rw [hev]
        have hsabs : |s k| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        calc |P.eval (k : ℝ) + t * Q.eval (k : ℝ)|
            = |s k| * |P.eval (k : ℝ) + t * Q.eval (k : ℝ)| := by rw [hsabs, one_mul]
          _ = |s k * (P.eval (k : ℝ) + t * Q.eval (k : ℝ))| := (abs_mul _ _).symm
          _ = s k * (P.eval (k : ℝ) + t * Q.eval (k : ℝ)) := abs_of_nonneg hnonneg
      rw [habs, ← hs_abs k hk]
      ring
    rw [hterm0, Finset.sum_congr rfl (fun k hk => by rw [htermZ k hk]), htermU]
    ring
  -- Small perturbation shows slope = 0
  let ε : ℝ := U.inf' hU_nonempty (fun k => |P.eval (k : ℝ)| / (2 * |Q.eval (k : ℝ)|))
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro k hk
    exact div_pos (abs_pos.mpr (hP_ne_U k hk)) (mul_pos two_pos (abs_pos.mpr (hQ_ne_U k hk)))
  have hε_valid : ∀ t : ℝ, |t| ≤ ε → ∀ k ∈ U, 0 ≤ s k * (P.eval (k : ℝ) + t * Q.eval (k : ℝ)) := by
    intro t ht k hk
    have hle : ε ≤ |P.eval (k : ℝ)| / (2 * |Q.eval (k : ℝ)|) := Finset.inf'_le _ hk
    have ht_le : |t| ≤ |P.eval (k : ℝ)| / (2 * |Q.eval (k : ℝ)|) := le_trans ht hle
    have hQpos : 0 < |Q.eval (k : ℝ)| := abs_pos.mpr (hQ_ne_U k hk)
    have hbound : |t * Q.eval (k : ℝ)| ≤ |P.eval (k : ℝ)| / 2 := by
      rw [abs_mul]
      have := (le_div_iff₀ (mul_pos two_pos hQpos)).mp ht_le
      linarith
    have hsabs : |s k| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hterm : -(|P.eval (k : ℝ)| / 2) ≤ s k * (t * Q.eval (k : ℝ)) := by
      have : |s k * (t * Q.eval (k : ℝ))| ≤ |P.eval (k : ℝ)| / 2 := by
        rw [abs_mul, hsabs, one_mul]; exact hbound
      linarith [(abs_le.mp this).1]
    rw [mul_add, hs_abs k hk]
    linarith [abs_nonneg (P.eval (k : ℝ))]
  have hpert_deg : ∀ t : ℝ, (P + Polynomial.C t * Q).natDegree ≤ d := by
    intro t
    calc (P + Polynomial.C t * Q).natDegree
        ≤ max P.natDegree (Polynomial.C t * Q).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ d := by
          apply max_le hdeg
          calc (Polynomial.C t * Q).natDegree
              ≤ (Polynomial.C t).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 0 + d := Nat.add_le_add (by simp) hQ_deg
            _ = d := Nat.zero_add d
  have hpert_zero : ∀ t : ℝ, (P + Polynomial.C t * Q).eval 0 = 1 := by
    intro t; simp [hP0, hQ0]
  have hslope_ge : 0 ≤ slope := by
    have h := hmin (P + Polynomial.C ε * Q) (hpert_deg ε) (hpert_zero ε)
    rw [hL1_formula ε (hε_valid ε (by rw [abs_of_pos hε_pos]))] at h
    nlinarith
  have hslope_le : slope ≤ 0 := by
    have h := hmin (P + Polynomial.C (-ε) * Q) (hpert_deg (-ε)) (hpert_zero (-ε))
    rw [hL1_formula (-ε) (hε_valid (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))] at h
    nlinarith
  have hslope_eq : slope = 0 := le_antisymm hslope_le hslope_ge
  -- Pick direction σ toward a collision at some k₀ ∈ U
  obtain ⟨k₀, hk₀⟩ := hU_nonempty
  let σ : ℝ := if 0 < -P.eval (k₀ : ℝ) / Q.eval (k₀ : ℝ) then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  let T : Finset ℕ := U.filter (fun k => 0 < -P.eval (k : ℝ) / (σ * Q.eval (k : ℝ)))
  have hT_nonempty : T.Nonempty := by
    refine ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, ?_⟩⟩
    have hne : -P.eval (k₀ : ℝ) / Q.eval (k₀ : ℝ) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (hP_ne_U k₀ hk₀)) (hQ_ne_U k₀ hk₀)
    dsimp only [σ]
    split_ifs with hp
    · simpa using hp
    · have hn : -P.eval (k₀ : ℝ) / Q.eval (k₀ : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
      have : -P.eval (k₀ : ℝ) / (-1 * Q.eval (k₀ : ℝ)) = -(-P.eval (k₀ : ℝ) / Q.eval (k₀ : ℝ)) := by
        ring
      rw [this]; linarith
  let tStar : ℝ := T.inf' hT_nonempty (fun k => -P.eval (k : ℝ) / (σ * Q.eval (k : ℝ)))
  obtain ⟨kStar, hkStar_T, hkStar_eq⟩ := Finset.exists_mem_eq_inf' hT_nonempty
    (fun k => -P.eval (k : ℝ) / (σ * Q.eval (k : ℝ)))
  have htStar_pos : 0 < tStar := by
    rw [Finset.lt_inf'_iff]
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  let t : ℝ := tStar * σ
  have hvalid : ∀ k ∈ U, 0 ≤ s k * (P.eval (k : ℝ) + t * Q.eval (k : ℝ)) := by
    intro k hk
    rw [mul_add, hs_abs k hk]
    have hrew : s k * (t * Q.eval (k : ℝ)) = tStar * (s k * (σ * Q.eval (k : ℝ))) := by
      dsimp only [t]; ring
    rw [hrew]
    by_cases hsign : 0 ≤ s k * (σ * Q.eval (k : ℝ))
    · linarith [mul_nonneg (le_of_lt htStar_pos) hsign, abs_nonneg (P.eval (k : ℝ))]
    · have hneg : s k * (σ * Q.eval (k : ℝ)) < 0 := not_le.mp hsign
      have hkT : k ∈ T := by
        refine Finset.mem_filter.mpr ⟨hk, ?_⟩
        have hPpos : 0 < |P.eval (k : ℝ)| := abs_pos.mpr (hP_ne_U k hk)
        have hrat : -P.eval (k : ℝ) / (σ * Q.eval (k : ℝ)) =
            (-|P.eval (k : ℝ)|) / (s k * (σ * Q.eval (k : ℝ))) := by
          rw [← hs_abs k hk, show -(s k * P.eval (k : ℝ)) = s k * (-P.eval (k : ℝ)) by ring]
          have hsk_ne : s k ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
          exact (mul_div_mul_left _ _ hsk_ne).symm
        rw [hrat]
        exact div_pos_of_neg_of_neg (by linarith) hneg
      have ht_le : tStar ≤ -P.eval (k : ℝ) / (σ * Q.eval (k : ℝ)) := Finset.inf'_le _ hkT
      have hrat : -P.eval (k : ℝ) / (σ * Q.eval (k : ℝ)) =
          (-|P.eval (k : ℝ)|) / (s k * (σ * Q.eval (k : ℝ))) := by
        rw [← hs_abs k hk, show -(s k * P.eval (k : ℝ)) = s k * (-P.eval (k : ℝ)) by ring]
        have hsk_ne : s k ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
        exact (mul_div_mul_left _ _ hsk_ne).symm
      rw [hrat] at ht_le
      have hmul := mul_le_mul_of_nonpos_right ht_le (le_of_lt hneg)
      rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
      linarith
  let P' : Polynomial ℝ := P + Polynomial.C t * Q
  have hL1_eq : L1Obj n P' = L1Obj n P := by
    rw [hL1_formula t hvalid, hslope_eq, mul_zero, add_zero]
  have hZ_sub_new : Z ⊆ gridZeros n P' := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨hZ_sub hr, ?_⟩
    have hev : P'.eval (r : ℝ) = P.eval (r : ℝ) + t * Q.eval (r : ℝ) := by
      dsimp only [P']
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hev, hQ_zero_Z r hr, mul_zero, add_zero]
    exact (Finset.mem_filter.mp hr).2
  have hkStar_U : kStar ∈ U := (Finset.mem_filter.mp hkStar_T).1
  have hkStar_new : kStar ∈ gridZeros n P' := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hkStar_U).1, ?_⟩
    have hev : P'.eval (kStar : ℝ) = P.eval (kStar : ℝ) + t * Q.eval (kStar : ℝ) := by
      dsimp only [P']
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hev]
    have hden : σ * Q.eval (kStar : ℝ) ≠ 0 := mul_ne_zero hσ_ne (hQ_ne_U kStar hkStar_U)
    have hmul : tStar * (σ * Q.eval (kStar : ℝ)) = -P.eval (kStar : ℝ) := by
      have : tStar = -P.eval (kStar : ℝ) / (σ * Q.eval (kStar : ℝ)) := hkStar_eq
      rw [this, div_mul_cancel₀ _ hden]
    dsimp only [t]
    linarith
  have hkStar_not_Z : kStar ∉ Z := (Finset.mem_sdiff.mp hkStar_U).2
  have hcard_lt_new : Z.card < (gridZeros n P').card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hZ_sub_new, fun h => hkStar_not_Z (h ▸ hkStar_new)⟩)
  refine ⟨P', hpert_deg t, hpert_zero t, ?_, hcard_lt_new⟩
  intro R hRdeg hR0
  rw [hL1_eq]
  exact hmin R hRdeg hR0

/-- Iterating `augment_minimizer_step` yields a minimizer with `d` distinct roots in `{1, ..., n}`. -/
lemma exists_minimizer_with_d_roots {n d : ℕ} (hd : d ≤ n) :
    ∃ r : Fin d → ℕ,
      StrictMono r ∧
      (∀ i, 1 ≤ r i ∧ r i ≤ n) ∧
      ∀ Q : Polynomial ℝ, Q.natDegree ≤ d → Q.eval 0 = 1 →
        L1Obj n (polyOfRoots (rootSet r)) ≤ L1Obj n Q := by
  have hiter : ∀ k : ℕ, ∀ P : Polynomial ℝ,
      P.natDegree ≤ d → P.eval 0 = 1 →
      (∀ Q : Polynomial ℝ, Q.natDegree ≤ d → Q.eval 0 = 1 → L1Obj n P ≤ L1Obj n Q) →
      d - (gridZeros n P).card ≤ k →
      ∃ P' : Polynomial ℝ,
        P'.natDegree ≤ d ∧ P'.eval 0 = 1 ∧
        (∀ Q : Polynomial ℝ, Q.natDegree ≤ d → Q.eval 0 = 1 → L1Obj n P' ≤ L1Obj n Q) ∧
        d ≤ (gridZeros n P').card := by
    intro k
    induction k with
    | zero =>
      intro P hdeg hP0 hmin hk
      exact ⟨P, hdeg, hP0, hmin, by omega⟩
    | succ k ih =>
      intro P hdeg hP0 hmin hk
      by_cases hlt : (gridZeros n P).card < d
      · obtain ⟨P₁, hdeg₁, hP₁0, hmin₁, hinc⟩ := augment_minimizer_step hd hdeg hP0 hmin hlt
        exact ih P₁ hdeg₁ hP₁0 hmin₁ (by omega)
      · exact ⟨P, hdeg, hP0, hmin, by omega⟩
  obtain ⟨P₀, hdeg₀, hP₀0, hmin₀⟩ := exists_L1_minimizer hd
  obtain ⟨P, hdeg, hP0, hmin, hcard_ge⟩ := hiter d P₀ hdeg₀ hP₀0 hmin₀ (Nat.sub_le d _)
  have hP_ne : P ≠ 0 := by intro h; rw [h, Polynomial.eval_zero] at hP0; norm_num at hP0
  have hcard_le : (gridZeros n P).card ≤ d := by
    have hsub : (gridZeros n P).image (fun k : ℕ => (k : ℝ)) ⊆
        P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hk).2
    calc (gridZeros n P).card
        = ((gridZeros n P).image (fun k : ℕ => (k : ℝ))).card := by
          rw [Finset.card_image_of_injective _ Nat.cast_injective]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ d := hdeg
  have hcard_eq : (gridZeros n P).card = d := le_antisymm hcard_le hcard_ge
  let iso := (gridZeros n P).orderIsoOfFin hcard_eq
  let r : Fin d → ℕ := fun i => (iso i).val
  have hr_mono : StrictMono r := fun i j h => iso.strictMono h
  have hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n := fun i =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp (iso i).property).1
  have hrootSet_eq : rootSet r = gridZeros n P := by
    ext k
    simp only [rootSet, Finset.mem_image, Finset.mem_univ, true_and, r]
    constructor
    · rintro ⟨i, rfl⟩; exact (iso i).property
    · intro hk; exact ⟨iso.symm ⟨k, hk⟩, by simp⟩
  have hP_eq : P = polyOfRoots (rootSet r) := by
    have hdiff_deg : (P - polyOfRoots (rootSet r)).natDegree ≤ d := by
      calc (P - polyOfRoots (rootSet r)).natDegree
          ≤ max P.natDegree (polyOfRoots (rootSet r)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ d := max_le hdeg (le_trans (natDegree_polyOfRoots_le _)
            (by rw [hrootSet_eq, hcard_eq]))
    let S : Finset ℝ := (insert 0 (rootSet r)).image (fun k : ℕ => (k : ℝ))
    have h0_not : (0 : ℕ) ∉ rootSet r := by
      rw [hrootSet_eq]
      intro h0
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h0).1).1
      omega
    have hScard : S.card = d + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_insert_of_notMem h0_not,
        hrootSet_eq, hcard_eq]
    have hzero : P - polyOfRoots (rootSet r) = 0 := by
      apply eq_zero_of_eval_eq_zero_on_finset hdiff_deg (S := S) (by omega)
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Polynomial.eval_sub]
      rcases Finset.mem_insert.mp hk with rfl | hkR
      · simp [hP0, eval_polyOfRoots_zero]
      · have hPk : P.eval (k : ℝ) = 0 := by
          rw [hrootSet_eq] at hkR
          exact (Finset.mem_filter.mp hkR).2
        have hRk : (polyOfRoots (rootSet r)).eval (k : ℝ) = 0 := by
          rw [eval_polyOfRoots]
          apply Finset.prod_eq_zero hkR
          have hkpos : (k : ℝ) ≠ 0 := by
            intro h0; exact h0_not ((Nat.cast_eq_zero.mp h0) ▸ hkR)
          simp [hkpos]
        rw [hPk, hRk, sub_self]
    exact sub_eq_zero.mp hzero
  refine ⟨r, hr_mono, hr_mem, ?_⟩
  rw [← hP_eq]
  exact hmin

/-! ## Section 5: Main theorem of Section 2 -/

/-- For `d ≤ n` and any complex Boolean-cube function `f` of degree at most `d`,
    there exist `d` distinct integer roots `1 ≤ r₁ < ... < r_d ≤ n` such that
    `‖f x₀‖ * ∑_{k=0}^n C(n, k) |P(k)| ≤ ∑_x ‖f x‖` for all `x₀`,
    where `P(k) = ∏_{i=1}^d (1 - k / r_i)`. -/
theorem exists_root_minimizer_le {n d : ℕ} (hd : d ≤ n)
    {f : (Fin n → Bool) → ℂ} (hf : HasDegreeLe n d f) :
    ∃ r : Fin d → ℕ,
      StrictMono r ∧
      (∀ i, 1 ≤ r i ∧ r i ≤ n) ∧
      ∀ x₀ : Fin n → Bool,
        ‖f x₀‖ * (∑ k ∈ Finset.range (n + 1), w n k * |(polyOfRoots (rootSet r)).eval (k : ℝ)|) ≤
          ∑ x : Fin n → Bool, ‖f x‖ := by
  obtain ⟨r, hr_mono, hr_mem, hmin⟩ := exists_minimizer_with_d_roots hd
  refine ⟨r, hr_mono, hr_mem, ?_⟩
  intro x₀
  change ‖f x₀‖ * L1Obj n (polyOfRoots (rootSet r)) ≤ ∑ x : Fin n → Bool, ‖f x‖
  by_cases hx₀ : f x₀ = 0
  · rw [hx₀, norm_zero, zero_mul]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  · obtain ⟨P, hPdeg, hP0, hPL1⟩ := symmetrize_complex hf hx₀
    have hle : L1Obj n (polyOfRoots (rootSet r)) ≤ (∑ x : Fin n → Bool, ‖f x‖) / ‖f x₀‖ :=
      le_trans (hmin P hPdeg hP0) hPL1
    have hpos : 0 < ‖f x₀‖ := norm_pos_iff.mpr hx₀
    have := (le_div_iff₀ hpos).mp hle
    linarith

end R274
