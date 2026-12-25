import Mathlib

/-!
# Additive Energy, Lemma 3.1 (Union Subadditivity), and Proposition 3.2 (Cross Bound)

Formalization of Section 3 (Lemma `union` and Proposition `cross`) of
Peng–Tang–Zheng, *Additive Energy on Varieties Without Real Lines*.
-/

namespace R163

open scoped BigOperators

section Energy

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Additive energy `E(A) = #{(a, b, c, d) ∈ A⁴ : a + b = c + d}`. -/
def addEnergy (A : Finset G) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card

/-- Difference representation count `d_{X,Y}(t) = #{(x, y) ∈ X × Y : x - y = t}`. -/
def diffCount (X Y : Finset G) (t : G) : ℕ :=
  ((X ×ˢ Y).filter (fun p => p.1 - p.2 = t)).card

/-- Finite support of differences `X - Y`. -/
def diffSupport (X Y : Finset G) : Finset G :=
  (X ×ˢ Y).image (fun p => p.1 - p.2)

lemma diffCount_eq_zero_of_not_mem_support {X Y : Finset G} {t : G}
    (ht : t ∉ diffSupport X Y) : diffCount X Y t = 0 := by
  rw [diffCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsub
  exact ht (Finset.mem_image.mpr ⟨p, hp, hsub⟩)

lemma diffCount_zero (X : Finset G) : diffCount X X 0 = X.card := by
  rw [diffCount]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p₁ hp₁ p₂ hp₂ h1
    have hsub₁ : p₁.1 - p₁.2 = 0 := (Finset.mem_filter.mp hp₁).2
    have hsub₂ : p₂.1 - p₂.2 = 0 := (Finset.mem_filter.mp hp₂).2
    ext
    · exact h1
    · dsimp only at h1
      rw [sub_eq_zero.mp hsub₁, sub_eq_zero.mp hsub₂] at h1
      exact h1
  · intro x hx
    exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩

lemma sum_diffCount (X Y : Finset G) {S : Finset G} (hS : diffSupport X Y ⊆ S) :
    ∑ t ∈ S, diffCount X Y t = X.card * Y.card := by
  have hcard : (X ×ˢ Y).card = ∑ t ∈ S, ((X ×ˢ Y).filter (fun p => p.1 - p.2 = t)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 - p.2) (t := S)]
    intro p hp
    exact hS (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  rw [← Finset.card_product, hcard]
  rfl

lemma sum_diffCount_mul_diffCount_eq_card_quad (X Y : Finset G) {S : Finset G}
    (hS : diffSupport X Y ⊆ S) :
    ∑ t ∈ S, diffCount X Y t * diffCount X Y t =
      (((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : (G × G) × (G × G) => q.1.1 - q.1.2) (t := S)]
  · refine Finset.sum_congr rfl ?_
    intro t _
    have hprod :
        ((((X ×ˢ Y) ×ˢ (X ×ˢ Y)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)).filter
            (fun q => q.1.1 - q.1.2 = t)) =
          ((X ×ˢ Y).filter (fun p => p.1 - p.2 = t)) ×ˢ
            ((X ×ˢ Y).filter (fun p => p.1 - p.2 = t)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, ht⟩; exact ⟨⟨h1, ht⟩, ⟨h2, heq.symm.trans ht⟩⟩
      · rintro ⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩; exact ⟨⟨⟨h1, h2⟩, ht1.trans ht2.symm⟩, ht1⟩
    rw [hprod, Finset.card_product, diffCount]
  · intro q hq
    exact hS (Finset.mem_image.mpr ⟨q.1, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1, rfl⟩)

/-- `E(X) = ∑_t d_X(t)²` over any finite set `S` containing `X - X`. -/
theorem addEnergy_eq_sum_diffCount_sq_of_subset (X : Finset G) {S : Finset G}
    (hS : diffSupport X X ⊆ S) :
    addEnergy X = ∑ t ∈ S, diffCount X X t ^ 2 := by
  have hsq : ∑ t ∈ S, diffCount X X t ^ 2 = ∑ t ∈ S, diffCount X X t * diffCount X X t := by
    refine Finset.sum_congr rfl ?_
    intro t _
    ring
  rw [hsq, sum_diffCount_mul_diffCount_eq_card_quad X X hS, addEnergy]
  refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    refine ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, ?_⟩
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hq.2)
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> tauto
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, ?_⟩
    have := sub_eq_sub_iff_add_eq_add.mp hq.2
    simpa [add_comm] using this

/-- `E(X) = ∑_{t ∈ X - X} d_X(t)²`. -/
theorem addEnergy_eq_sum_diffCount_sq (X : Finset G) :
    addEnergy X = ∑ t ∈ diffSupport X X, diffCount X X t ^ 2 :=
  addEnergy_eq_sum_diffCount_sq_of_subset X Finset.Subset.rfl

/-- `∑_t d_{X,Y}(t)² = ∑_u d_X(u) * d_Y(u)` for any `S` containing the supports. -/
theorem sum_diffCount_sq_eq_sum_mul_of_subset (X Y : Finset G) {S : Finset G}
    (hXY : diffSupport X Y ⊆ S) (hX : diffSupport X X ⊆ S) (_hY : diffSupport Y Y ⊆ S) :
    ∑ t ∈ S, diffCount X Y t ^ 2 = ∑ u ∈ S, diffCount X X u * diffCount Y Y u := by
  have h1 : ∑ t ∈ S, diffCount X Y t ^ 2 = ∑ t ∈ S, diffCount X Y t * diffCount X Y t := by
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, sum_diffCount_mul_diffCount_eq_card_quad X Y hXY]
  have hrhs : ∑ u ∈ S, diffCount X X u * diffCount Y Y u =
      (((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : (G × G) × (G × G) => q.1.1 - q.1.2) (t := S)]
    · refine Finset.sum_congr rfl ?_
      intro u _
      have hprod :
          ((((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter (fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)).filter
              (fun q => q.1.1 - q.1.2 = u)) =
            ((X ×ˢ X).filter (fun p => p.1 - p.2 = u)) ×ˢ
              ((Y ×ˢ Y).filter (fun p => p.1 - p.2 = u)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hu⟩; exact ⟨⟨h1, hu⟩, ⟨h2, heq.symm.trans hu⟩⟩
        · rintro ⟨⟨h1, hu1⟩, ⟨h2, hu2⟩⟩; exact ⟨⟨⟨h1, h2⟩, hu1.trans hu2.symm⟩, hu1⟩
      rw [hprod, Finset.card_product, diffCount, diffCount]
    · intro q hq
      exact hX (Finset.mem_image.mpr ⟨q.1, (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1, rfl⟩)
  rw [hrhs]
  refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    refine ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, ?_⟩
    exact (sub_eq_sub_iff_sub_eq_sub.mp hq.2)
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> tauto
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, sub_eq_sub_iff_sub_eq_sub.mp hq.2⟩

/-- Cross-correlation identity over minimal supports. -/
theorem sum_diffCount_sq_eq_sum_mul (X Y : Finset G) :
    ∑ t ∈ diffSupport X Y, diffCount X Y t ^ 2 =
      ∑ u ∈ diffSupport X X ∪ diffSupport Y Y, diffCount X X u * diffCount Y Y u := by
  let S := diffSupport X Y ∪ (diffSupport X X ∪ diffSupport Y Y)
  have hL : ∑ t ∈ diffSupport X Y, diffCount X Y t ^ 2 = ∑ t ∈ S, diffCount X Y t ^ 2 := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro t _ ht
    simp [diffCount_eq_zero_of_not_mem_support ht]
  have hR : ∑ u ∈ diffSupport X X ∪ diffSupport Y Y, diffCount X X u * diffCount Y Y u =
      ∑ u ∈ S, diffCount X X u * diffCount Y Y u := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro u _ hu
    simp only [Finset.mem_union, not_or] at hu
    simp [diffCount_eq_zero_of_not_mem_support hu.1, diffCount_eq_zero_of_not_mem_support hu.2]
  rw [hL, hR]
  exact sum_diffCount_sq_eq_sum_mul_of_subset X Y
    Finset.subset_union_left
    (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right)

/-- Cauchy–Schwarz bound on the mixed difference energy:
`∑_t d_{X,Y}(t)² ≤ E(X)^(1/2) * E(Y)^(1/2)`. -/
lemma sum_diffCount_sq_le (X Y : Finset G) {S : Finset G}
    (hXY : diffSupport X Y ⊆ S) (hX : diffSupport X X ⊆ S) (hY : diffSupport Y Y ⊆ S) :
    (∑ t ∈ S, (diffCount X Y t : ℝ) ^ 2) ≤
      (addEnergy X : ℝ) ^ (1 / 2 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 2 : ℝ) := by
  have hmul : (∑ t ∈ S, (diffCount X Y t : ℝ) ^ 2) =
      ∑ u ∈ S, (diffCount X X u : ℝ) * (diffCount Y Y u : ℝ) := by
    exact_mod_cast sum_diffCount_sq_eq_sum_mul_of_subset X Y hXY hX hY
  have hEX : (addEnergy X : ℝ) = ∑ u ∈ S, (diffCount X X u : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_diffCount_sq_of_subset X hX
  have hEY : (addEnergy Y : ℝ) = ∑ u ∈ S, (diffCount Y Y u : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_diffCount_sq_of_subset Y hY
  have hcs : (∑ u ∈ S, (diffCount X X u : ℝ) * (diffCount Y Y u : ℝ)) ^ 2 ≤
      (∑ u ∈ S, (diffCount X X u : ℝ) ^ 2) * (∑ u ∈ S, (diffCount Y Y u : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S _ _
  have hnn : 0 ≤ ∑ u ∈ S, (diffCount X X u : ℝ) * (diffCount Y Y u : ℝ) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hXnn : (0 : ℝ) ≤ addEnergy X := Nat.cast_nonneg _
  have hYnn : (0 : ℝ) ≤ addEnergy Y := Nat.cast_nonneg _
  rw [hmul, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hXnn]
  rw [hEX, hEY]
  exact Real.le_sqrt_of_sq_le hcs

/-- Elementary `ℓ²` triangle inequality on a finite set. -/
private lemma l2_add_le {α : Type*} (S : Finset α) (f g : α → ℝ) :
    Real.sqrt (∑ x ∈ S, (f x + g x) ^ 2) ≤
      Real.sqrt (∑ x ∈ S, f x ^ 2) + Real.sqrt (∑ x ∈ S, g x ^ 2) := by
  have hnn_f : 0 ≤ ∑ x ∈ S, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_g : 0 ≤ ∑ x ∈ S, g x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : ∑ x ∈ S, f x * g x ≤
      Real.sqrt (∑ x ∈ S, f x ^ 2) * Real.sqrt (∑ x ∈ S, g x ^ 2) := by
    rw [← Real.sqrt_mul hnn_f]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq S f g)
  have hexp : ∑ x ∈ S, (f x + g x) ^ 2 =
      ∑ x ∈ S, f x ^ 2 + 2 * ∑ x ∈ S, f x * g x + ∑ x ∈ S, g x ^ 2 := by
    calc ∑ x ∈ S, (f x + g x) ^ 2
        = ∑ x ∈ S, (f x ^ 2 + 2 * (f x * g x) + g x ^ 2) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x ∈ S, f x ^ 2 + 2 * ∑ x ∈ S, f x * g x + ∑ x ∈ S, g x ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexp]
  have hsq : (Real.sqrt (∑ x ∈ S, f x ^ 2) + Real.sqrt (∑ x ∈ S, g x ^ 2)) ^ 2 =
      ∑ x ∈ S, f x ^ 2 + 2 * (Real.sqrt (∑ x ∈ S, f x ^ 2) * Real.sqrt (∑ x ∈ S, g x ^ 2)) +
        ∑ x ∈ S, g x ^ 2 := by
    rw [add_sq, Real.sq_sqrt hnn_f, Real.sq_sqrt hnn_g]
    ring
  rw [hsq]
  linarith

/-- Pointwise subadditivity of difference counts under union. -/
lemma diffCount_union_le (X Y : Finset G) (t : G) :
    diffCount (X ∪ Y) (X ∪ Y) t ≤
      diffCount X X t + diffCount X Y t + diffCount Y X t + diffCount Y Y t := by
  have hsub : ((X ∪ Y) ×ˢ (X ∪ Y)).filter (fun p => p.1 - p.2 = t) ⊆
      (((X ×ˢ X).filter (fun p => p.1 - p.2 = t)) ∪
        ((X ×ˢ Y).filter (fun p => p.1 - p.2 = t))) ∪
      (((Y ×ˢ X).filter (fun p => p.1 - p.2 = t)) ∪
        ((Y ×ˢ Y).filter (fun p => p.1 - p.2 = t))) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
    rcases hp with ⟨⟨hx | hx, hy | hy⟩, ht⟩
    · left; left; exact ⟨⟨hx, hy⟩, ht⟩
    · left; right; exact ⟨⟨hx, hy⟩, ht⟩
    · right; left; exact ⟨⟨hx, hy⟩, ht⟩
    · right; right; exact ⟨⟨hx, hy⟩, ht⟩
  calc diffCount (X ∪ Y) (X ∪ Y) t
      ≤ ((((X ×ˢ X).filter (fun p => p.1 - p.2 = t)) ∪
          ((X ×ˢ Y).filter (fun p => p.1 - p.2 = t))) ∪
        (((Y ×ˢ X).filter (fun p => p.1 - p.2 = t)) ∪
          ((Y ×ˢ Y).filter (fun p => p.1 - p.2 = t)))).card := Finset.card_le_card hsub
    _ ≤ (((X ×ˢ X).filter (fun p => p.1 - p.2 = t)) ∪
          ((X ×ˢ Y).filter (fun p => p.1 - p.2 = t))).card +
        (((Y ×ˢ X).filter (fun p => p.1 - p.2 = t)) ∪
          ((Y ×ˢ Y).filter (fun p => p.1 - p.2 = t))).card := Finset.card_union_le _ _
    _ ≤ (diffCount X X t + diffCount X Y t) + (diffCount Y X t + diffCount Y Y t) := by
        exact Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ = diffCount X X t + diffCount X Y t + diffCount Y X t + diffCount Y Y t := by ring

/-- **Lemma 3.1 (`union`)**: `E(X ∪ Y)^(1/4) ≤ E(X)^(1/4) + E(Y)^(1/4)`. -/
theorem addEnergy_union_rpow_le (X Y : Finset G) :
    (addEnergy (X ∪ Y) : ℝ) ^ (1 / 4 : ℝ) ≤
      (addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := by
  let S := diffSupport (X ∪ Y) (X ∪ Y) ∪
    (diffSupport X X ∪ diffSupport Y Y ∪ diffSupport X Y ∪ diffSupport Y X)
  have hXY_sub : diffSupport X Y ⊆ S := by
    intro t ht; simp [S, ht]
  have hYX_sub : diffSupport Y X ⊆ S := by
    intro t ht; simp [S, ht]
  have hX_sub : diffSupport X X ⊆ S := by
    intro t ht; simp [S, ht]
  have hY_sub : diffSupport Y Y ⊆ S := by
    intro t ht; simp [S, ht]
  have hU_sub : diffSupport (X ∪ Y) (X ∪ Y) ⊆ S := Finset.subset_union_left
  have hEX : (addEnergy X : ℝ) = ∑ t ∈ S, (diffCount X X t : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_diffCount_sq_of_subset X hX_sub
  have hEY : (addEnergy Y : ℝ) = ∑ t ∈ S, (diffCount Y Y t : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_diffCount_sq_of_subset Y hY_sub
  have hEU : (addEnergy (X ∪ Y) : ℝ) = ∑ t ∈ S, (diffCount (X ∪ Y) (X ∪ Y) t : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_sum_diffCount_sq_of_subset (X ∪ Y) hU_sub
  -- Bound √E(X ∪ Y) using pointwise domination + ℓ² triangle inequality
  have hmono : ∑ t ∈ S, (diffCount (X ∪ Y) (X ∪ Y) t : ℝ) ^ 2 ≤
      ∑ t ∈ S, ((diffCount X X t : ℝ) + diffCount X Y t + diffCount Y X t + diffCount Y Y t) ^ 2 := by
    refine Finset.sum_le_sum fun t _ => ?_
    have hle : (diffCount (X ∪ Y) (X ∪ Y) t : ℝ) ≤
        (diffCount X X t : ℝ) + diffCount X Y t + diffCount Y X t + diffCount Y Y t := by
      exact_mod_cast diffCount_union_le X Y t
    nlinarith [Nat.cast_nonneg (α := ℝ) (diffCount (X ∪ Y) (X ∪ Y) t)]
  have htri : Real.sqrt (∑ t ∈ S, ((diffCount X X t : ℝ) + diffCount X Y t + diffCount Y X t + diffCount Y Y t) ^ 2) ≤
      Real.sqrt (∑ t ∈ S, (diffCount X X t : ℝ) ^ 2) +
      Real.sqrt (∑ t ∈ S, (diffCount X Y t : ℝ) ^ 2) +
      Real.sqrt (∑ t ∈ S, (diffCount Y X t : ℝ) ^ 2) +
      Real.sqrt (∑ t ∈ S, (diffCount Y Y t : ℝ) ^ 2) := by
    have t1 := l2_add_le S (fun t => (diffCount X X t : ℝ) + diffCount X Y t + diffCount Y X t)
      (fun t => (diffCount Y Y t : ℝ))
    have t2 := l2_add_le S (fun t => (diffCount X X t : ℝ) + diffCount X Y t)
      (fun t => (diffCount Y X t : ℝ))
    have t3 := l2_add_le S (fun t => (diffCount X X t : ℝ)) (fun t => (diffCount X Y t : ℝ))
    linarith
  have hcsXY : Real.sqrt (∑ t ∈ S, (diffCount X Y t : ℝ) ^ 2) ≤
      (addEnergy X : ℝ) ^ (1 / 4 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := sum_diffCount_sq_le X Y hXY_sub hX_sub hY_sub
    have hXnn : (0 : ℝ) ≤ addEnergy X := Nat.cast_nonneg _
    have hYnn : (0 : ℝ) ≤ addEnergy Y := Nat.cast_nonneg _
    calc Real.sqrt (∑ t ∈ S, (diffCount X Y t : ℝ) ^ 2)
        ≤ Real.sqrt ((addEnergy X : ℝ) ^ (1 / 2 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((addEnergy X : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt ((addEnergy Y : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.sqrt_mul (Real.rpow_nonneg hXnn _) _
      _ = (addEnergy X : ℝ) ^ (1 / 4 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hXnn, ← Real.rpow_mul hYnn]
          norm_num
  have hcsYX : Real.sqrt (∑ t ∈ S, (diffCount Y X t : ℝ) ^ 2) ≤
      (addEnergy X : ℝ) ^ (1 / 4 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := sum_diffCount_sq_le Y X hYX_sub hY_sub hX_sub
    have hXnn : (0 : ℝ) ≤ addEnergy X := Nat.cast_nonneg _
    have hYnn : (0 : ℝ) ≤ addEnergy Y := Nat.cast_nonneg _
    calc Real.sqrt (∑ t ∈ S, (diffCount Y X t : ℝ) ^ 2)
        ≤ Real.sqrt ((addEnergy Y : ℝ) ^ (1 / 2 : ℝ) * (addEnergy X : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((addEnergy Y : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt ((addEnergy X : ℝ) ^ (1 / 2 : ℝ)) :=
          Real.sqrt_mul (Real.rpow_nonneg hYnn _) _
      _ = (addEnergy X : ℝ) ^ (1 / 4 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hYnn, ← Real.rpow_mul hXnn]
          norm_num
          ring
  have hXnn : (0 : ℝ) ≤ addEnergy X := Nat.cast_nonneg _
  have hYnn : (0 : ℝ) ≤ addEnergy Y := Nat.cast_nonneg _
  have hUnn : (0 : ℝ) ≤ addEnergy (X ∪ Y) := Nat.cast_nonneg _
  have hsqrtX : Real.sqrt (addEnergy X : ℝ) = ((addEnergy X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hXnn]
    norm_num
  have hsqrtY : Real.sqrt (addEnergy Y : ℝ) = ((addEnergy Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hYnn]
    norm_num
  have hsqrtU_le : Real.sqrt (addEnergy (X ∪ Y) : ℝ) ≤
      ((addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
    calc Real.sqrt (addEnergy (X ∪ Y) : ℝ)
        ≤ Real.sqrt (∑ t ∈ S, ((diffCount X X t : ℝ) + diffCount X Y t + diffCount Y X t + diffCount Y Y t) ^ 2) := by
          rw [hEU]; exact Real.sqrt_le_sqrt hmono
      _ ≤ Real.sqrt (addEnergy X : ℝ) +
          Real.sqrt (∑ t ∈ S, (diffCount X Y t : ℝ) ^ 2) +
          Real.sqrt (∑ t ∈ S, (diffCount Y X t : ℝ) ^ 2) +
          Real.sqrt (addEnergy Y : ℝ) := by
          rw [hEX, hEY]; exact htri
      _ ≤ ((addEnergy X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 +
          (addEnergy X : ℝ) ^ (1 / 4 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) +
          (addEnergy X : ℝ) ^ (1 / 4 : ℝ) * (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) +
          ((addEnergy Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
          rw [hsqrtX, hsqrtY]; linarith
      _ = ((addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
  have hsum_nn : 0 ≤ (addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := by
    positivity
  have hsqrt_le : Real.sqrt (Real.sqrt (addEnergy (X ∪ Y) : ℝ)) ≤
      (addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := by
    calc Real.sqrt (Real.sqrt (addEnergy (X ∪ Y) : ℝ))
        ≤ Real.sqrt (((addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hsqrtU_le
      _ = (addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) :=
          Real.sqrt_sq hsum_nn
  calc (addEnergy (X ∪ Y) : ℝ) ^ (1 / 4 : ℝ)
      = Real.sqrt (Real.sqrt (addEnergy (X ∪ Y) : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hUnn]
        norm_num
    _ ≤ (addEnergy X : ℝ) ^ (1 / 4 : ℝ) + (addEnergy Y : ℝ) ^ (1 / 4 : ℝ) := hsqrt_le

/-- Corollary of Lemma 3.1: `E(X ∪ Y) ≤ 8 * (E(X) + E(Y))`. -/
theorem addEnergy_union_le (X Y : Finset G) :
    addEnergy (X ∪ Y) ≤ 8 * (addEnergy X + addEnergy Y) := by
  have h := addEnergy_union_rpow_le X Y
  have hXnn : (0 : ℝ) ≤ addEnergy X := Nat.cast_nonneg _
  have hYnn : (0 : ℝ) ≤ addEnergy Y := Nat.cast_nonneg _
  have hUnn : (0 : ℝ) ≤ addEnergy (X ∪ Y) := Nat.cast_nonneg _
  set a := (addEnergy X : ℝ) ^ (1 / 4 : ℝ)
  set b := (addEnergy Y : ℝ) ^ (1 / 4 : ℝ)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg hXnn _
  have hb_nn : 0 ≤ b := Real.rpow_nonneg hYnn _
  have hpow4 : (addEnergy (X ∪ Y) : ℝ) ≤ (a + b) ^ 4 := by
    have h1 : ((addEnergy (X ∪ Y) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ (a + b) ^ 4 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hUnn _) h 4
    have h2 : ((addEnergy (X ∪ Y) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (addEnergy (X ∪ Y) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hUnn]
      norm_num
    linarith
  have hab : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have h3 : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (a + b)]
  have ha4 : a ^ 4 = (addEnergy X : ℝ) := by
    change ((addEnergy X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (addEnergy X : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXnn]
    norm_num
  have hb4 : b ^ 4 = (addEnergy Y : ℝ) := by
    change ((addEnergy Y : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (addEnergy Y : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYnn]
    norm_num
  have hreal : (addEnergy (X ∪ Y) : ℝ) ≤ 8 * ((addEnergy X : ℝ) + (addEnergy Y : ℝ)) := by
    linarith
  exact_mod_cast hreal

lemma addEnergy_empty : addEnergy (∅ : Finset G) = 0 := by
  simp [addEnergy]

/-- Subadditivity of `E(·)^(1/4)` over an arbitrary finite union. -/
lemma addEnergy_biUnion_rpow_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Finset G) :
    (addEnergy (s.biUnion A) : ℝ) ^ (1 / 4 : ℝ) ≤
      ∑ j ∈ s, (addEnergy (A j) : ℝ) ^ (1 / 4 : ℝ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [addEnergy_empty]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (addEnergy_union_rpow_le (A a) (s.biUnion A)).trans (add_le_add_left ih _)

/-- Finite-union corollary of Lemma 3.1: `E(⋃_{j ∈ s} A_j) ≤ |s|³ * ∑_{j ∈ s} E(A_j)`. -/
theorem addEnergy_biUnion_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Finset G) :
    addEnergy (s.biUnion A) ≤ s.card ^ 3 * ∑ j ∈ s, addEnergy (A j) := by
  have h := addEnergy_biUnion_rpow_le s A
  have hnn : (0 : ℝ) ≤ addEnergy (s.biUnion A) := Nat.cast_nonneg _
  set f : ι → ℝ := fun j => (addEnergy (A j) : ℝ) ^ (1 / 4 : ℝ)
  have hf_nn : ∀ j, 0 ≤ f j := fun j => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpow4 : (addEnergy (s.biUnion A) : ℝ) ≤ (∑ j ∈ s, f j) ^ 4 := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) h 4
    have h2 : ((addEnergy (s.biUnion A) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (addEnergy (s.biUnion A) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    linarith
  have hcs1 : (∑ j ∈ s, f j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (f j) ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
    simpa using this
  have hcs2 : (∑ j ∈ s, (f j) ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (f j) ^ 4 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun j => (f j) ^ 2)
    have h4 : ∑ j ∈ s, ((f j) ^ 2) ^ 2 = ∑ j ∈ s, (f j) ^ 4 :=
      Finset.sum_congr rfl fun _ _ => by ring
    simpa [h4] using this
  have hsum4 : ∑ j ∈ s, (f j) ^ 4 = ∑ j ∈ s, (addEnergy (A j) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((addEnergy (A j) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (addEnergy (A j) : ℝ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hreal : (addEnergy (s.biUnion A) : ℝ) ≤ (s.card : ℝ) ^ 3 * ∑ j ∈ s, (addEnergy (A j) : ℝ) := by
    have hsq1 : (∑ j ∈ s, f j) ^ 4 ≤ ((s.card : ℝ) * ∑ j ∈ s, (f j) ^ 2) ^ 2 := by
      have h' : (∑ j ∈ s, f j) ^ 4 = ((∑ j ∈ s, f j) ^ 2) ^ 2 := by ring
      rw [h']
      exact pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have hsq2 : ((s.card : ℝ) * ∑ j ∈ s, (f j) ^ 2) ^ 2 ≤
        (s.card : ℝ) ^ 3 * ∑ j ∈ s, (f j) ^ 4 := by
      calc ((s.card : ℝ) * ∑ j ∈ s, (f j) ^ 2) ^ 2
          = (s.card : ℝ) ^ 2 * (∑ j ∈ s, (f j) ^ 2) ^ 2 := by ring
        _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ j ∈ s, (f j) ^ 4) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (s.card : ℝ) ^ 3 * ∑ j ∈ s, (f j) ^ 4 := by ring
    rw [hsum4] at hsq2
    linarith
  exact_mod_cast hreal

/-- Range version of the finite-union corollary: `E(⋃_{j < B} A_j) ≤ B³ * ∑_{j < B} E(A_j)`. -/
theorem addEnergy_biUnion_range_le (B : ℕ) (A : ℕ → Finset G) :
    addEnergy ((Finset.range B).biUnion A) ≤ B ^ 3 * ∑ j ∈ Finset.range B, addEnergy (A j) := by
  simpa [Finset.card_range] using addEnergy_biUnion_le (Finset.range B) A

/-- Trivial upper bound `E(A) ≤ |A|³`. -/
theorem addEnergy_le_card_cube (A : Finset G) : addEnergy A ≤ A.card ^ 3 := by
  rw [addEnergy]
  have hcard :
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤
        ((A ×ˢ A) ×ˢ A).card := by
    refine Finset.card_le_card_of_injOn (fun q => ((q.1.1, q.1.2), q.2.1)) ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hq.1.1.1, hq.1.1.2⟩, hq.1.2.1⟩
    · intro q₁ hq₁ q₂ hq₂ h
      simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      dsimp only at h
      simp only [Prod.mk.injEq] at h
      have h1 : q₁.1.1 = q₂.1.1 := h.1.1
      have h2 : q₁.1.2 = q₂.1.2 := h.1.2
      have h3 : q₁.2.1 = q₂.2.1 := h.2
      have h4 : q₁.2.2 = q₂.2.2 := by
        have e1 : q₁.2.1 + q₁.2.2 = q₁.1.1 + q₁.1.2 := hq₁.2.symm
        have e2 : q₂.2.1 + q₂.2.2 = q₂.1.1 + q₂.1.2 := hq₂.2.symm
        rw [h1, h2, h3] at e1
        exact add_left_cancel (e1.trans e2.symm)
      ext <;> assumption
  simpa [Finset.card_product, pow_succ, mul_assoc] using hcard

/-- Expansion of `d_Y(t)` across a pairwise-disjoint partition `Y = ⋃_{i ∈ I} A_i`. -/
lemma diffCount_biUnion_eq_sum {ι : Type*} [DecidableEq ι] (I : Finset ι) (A : ι → Finset G)
    (hdisj : (I : Set ι).PairwiseDisjoint A) (t : G) :
    diffCount (I.biUnion A) (I.biUnion A) t =
      ∑ p ∈ I ×ˢ I, diffCount (A p.1) (A p.2) t := by
  have hprod : ((I.biUnion A) ×ˢ (I.biUnion A)).filter (fun q => q.1 - q.2 = t) =
      (I ×ˢ I).biUnion (fun p => (A p.1 ×ˢ A p.2).filter (fun q => q.1 - q.2 = t)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨⟨i, hi, hqi⟩, ⟨j, hj, hqj⟩⟩, hsub⟩
      exact ⟨(i, j), ⟨hi, hj⟩, ⟨hqi, hqj⟩, hsub⟩
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, ⟨hqi, hqj⟩, hsub⟩
      exact ⟨⟨⟨i, hi, hqi⟩, ⟨j, hj, hqj⟩⟩, hsub⟩
  rw [diffCount, hprod, Finset.card_biUnion]
  · rfl
  · intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
    simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := by
      by_contra h
      exact (Finset.disjoint_left.mp (hdisj hp₁.1 hp₂.1 h)) hq₁.1.1 hq₂.1.1
    have h2 : p₁.2 = p₂.2 := by
      by_contra h
      exact (Finset.disjoint_left.mp (hdisj hp₁.2 hp₂.2 h)) hq₁.1.2 hq₂.1.2
    exact hne (Prod.ext h1 h2)

/-- **Proposition 3.2 (`cross`, Two Counts of Cell Pairs)**:
If `Y = ⋃_{i ∈ I} A_i` is a finite pairwise-disjoint partition such that for every `t ≠ 0`,
`#{(i, j) ∈ I × I : d_{A_i, A_j}(t) > 0} ≤ K`, then
`E(Y) ≤ (1 + K) * |Y|² + K² * ∑_{i ∈ I} E(A_i)`. -/
theorem addEnergy_partition_cross_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (A : ι → Finset G)
    (hdisj : (I : Set ι).PairwiseDisjoint A)
    (K : ℝ) (hK_nn : 0 ≤ K)
    (hcross : ∀ t : G, t ≠ 0 →
      (((I ×ˢ I).filter (fun p => 0 < diffCount (A p.1) (A p.2) t)).card : ℝ) ≤ K) :
    (addEnergy (I.biUnion A) : ℝ) ≤
      (1 + K) * ((I.biUnion A).card : ℝ) ^ 2 + K ^ 2 * ∑ i ∈ I, (addEnergy (A i) : ℝ) := by
  set Y := I.biUnion A
  let S : Finset G := insert 0 (diffSupport Y Y)
  have hY_sub : diffSupport Y Y ⊆ S := Finset.subset_insert 0 _
  have hA_sub : ∀ i ∈ I, diffSupport (A i) (A i) ⊆ S := by
    intro i hi t ht
    apply hY_sub
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    simp only [Finset.mem_product] at hp
    exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i, hi, hp.1⟩, Finset.mem_biUnion.mpr ⟨i, hi, hp.2⟩⟩, rfl⟩
  have hAA_sub : ∀ i ∈ I, ∀ j ∈ I, diffSupport (A i) (A j) ⊆ S := by
    intro i hi j hj t ht
    apply hY_sub
    rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    simp only [Finset.mem_product] at hp
    exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i, hi, hp.1⟩, Finset.mem_biUnion.mpr ⟨j, hj, hp.2⟩⟩, rfl⟩
  -- Step 1: Split E(Y) into t = 0 and t ≠ 0, apply Cauchy-Schwarz over I_t
  have hstep1 : (addEnergy Y : ℝ) ≤
      (Y.card : ℝ) ^ 2 + K * ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ S, (diffCount (A i) (A j) t : ℝ) ^ 2 := by
    have hEY : (addEnergy Y : ℝ) = ∑ t ∈ S, (diffCount Y Y t : ℝ) ^ 2 := by
      exact_mod_cast addEnergy_eq_sum_diffCount_sq_of_subset Y hY_sub
    rw [hEY]
    have hsplit : ∑ t ∈ S, (diffCount Y Y t : ℝ) ^ 2 =
        (Y.card : ℝ) ^ 2 + ∑ t ∈ S.erase 0, (diffCount Y Y t : ℝ) ^ 2 := by
      rw [← Finset.add_sum_erase S (fun t => (diffCount Y Y t : ℝ) ^ 2) (Finset.mem_insert_self 0 _)]
      congr 1
      simp [diffCount_zero]
    rw [hsplit]
    gcongr
    have hbound_nz : ∀ t ∈ S.erase 0, (diffCount Y Y t : ℝ) ^ 2 ≤
        K * ∑ p ∈ I ×ˢ I, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 := by
      intro t ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      let It := (I ×ˢ I).filter (fun p => 0 < diffCount (A p.1) (A p.2) t)
      have hsum_It : (diffCount Y Y t : ℝ) = ∑ p ∈ It, (diffCount (A p.1) (A p.2) t : ℝ) := by
        have h1 : diffCount Y Y t = ∑ p ∈ I ×ˢ I, diffCount (A p.1) (A p.2) t :=
          diffCount_biUnion_eq_sum I A hdisj t
        have h2 : ∑ p ∈ I ×ˢ I, diffCount (A p.1) (A p.2) t =
            ∑ p ∈ It, diffCount (A p.1) (A p.2) t := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro p hp hpIt
          have : ¬ (0 < diffCount (A p.1) (A p.2) t) := by
            intro hpos
            exact hpIt (Finset.mem_filter.mpr ⟨hp, hpos⟩)
          omega
        exact_mod_cast h1.trans h2
      rw [hsum_It]
      have hcs : (∑ p ∈ It, (diffCount (A p.1) (A p.2) t : ℝ)) ^ 2 ≤
          (It.card : ℝ) * ∑ p ∈ It, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq It (fun _ => (1 : ℝ))
          (fun p => (diffCount (A p.1) (A p.2) t : ℝ))
        simpa using this
      calc (∑ p ∈ It, (diffCount (A p.1) (A p.2) t : ℝ)) ^ 2
          ≤ (It.card : ℝ) * ∑ p ∈ It, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 := hcs
        _ ≤ K * ∑ p ∈ It, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (hcross t ht0) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ K * ∑ p ∈ I ×ˢ I, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
              hK_nn
    calc ∑ t ∈ S.erase 0, (diffCount Y Y t : ℝ) ^ 2
        ≤ ∑ t ∈ S.erase 0, K * ∑ p ∈ I ×ˢ I, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 :=
          Finset.sum_le_sum hbound_nz
      _ ≤ ∑ t ∈ S, K * ∑ p ∈ I ×ˢ I, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = K * ∑ t ∈ S, ∑ p ∈ I ×ˢ I, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = K * ∑ p ∈ I ×ˢ I, ∑ t ∈ S, (diffCount (A p.1) (A p.2) t : ℝ) ^ 2 := by
          rw [Finset.sum_comm]
      _ = K * ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ S, (diffCount (A i) (A j) t : ℝ) ^ 2 := by
          rw [Finset.sum_product]
  -- Step 2: Convert double sum over (i, j) to sum over u of (∑ i, d_{A_i}(u))²
  have hconv : ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ S, (diffCount (A i) (A j) t : ℝ) ^ 2 =
      ∑ u ∈ S, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2 := by
    have h1 : ∀ i ∈ I, ∀ j ∈ I,
        ∑ t ∈ S, (diffCount (A i) (A j) t : ℝ) ^ 2 =
          ∑ u ∈ S, (diffCount (A i) (A i) u : ℝ) * (diffCount (A j) (A j) u : ℝ) := by
      intro i hi j hj
      exact_mod_cast sum_diffCount_sq_eq_sum_mul_of_subset (A i) (A j)
        (hAA_sub i hi j hj) (hA_sub i hi) (hA_sub j hj)
    calc ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ S, (diffCount (A i) (A j) t : ℝ) ^ 2
        = ∑ i ∈ I, ∑ j ∈ I, ∑ u ∈ S, (diffCount (A i) (A i) u : ℝ) * (diffCount (A j) (A j) u : ℝ) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h1 i hi j hj
      _ = ∑ u ∈ S, ∑ i ∈ I, ∑ j ∈ I, (diffCount (A i) (A i) u : ℝ) * (diffCount (A j) (A j) u : ℝ) := by
          calc ∑ i ∈ I, ∑ j ∈ I, ∑ u ∈ S, (diffCount (A i) (A i) u : ℝ) * (diffCount (A j) (A j) u : ℝ)
              = ∑ i ∈ I, ∑ u ∈ S, ∑ j ∈ I, (diffCount (A i) (A i) u : ℝ) * (diffCount (A j) (A j) u : ℝ) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ u ∈ S, ∑ i ∈ I, ∑ j ∈ I, (diffCount (A i) (A i) u : ℝ) * (diffCount (A j) (A j) u : ℝ) :=
                Finset.sum_comm
      _ = ∑ u ∈ S, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  -- Step 3: Split u = 0 and u ≠ 0, apply Cauchy-Schwarz over J_u (using i ↦ (i, i) ∈ I_u)
  have hstep2 : ∑ u ∈ S, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2 ≤
      (Y.card : ℝ) ^ 2 + K * ∑ i ∈ I, (addEnergy (A i) : ℝ) := by
    have hsplit : ∑ u ∈ S, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2 =
        (Y.card : ℝ) ^ 2 + ∑ u ∈ S.erase 0, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2 := by
      rw [← Finset.add_sum_erase S (fun u => (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2)
        (Finset.mem_insert_self 0 _)]
      congr 1
      have hcard : ∑ i ∈ I, diffCount (A i) (A i) 0 = Y.card := by
        calc ∑ i ∈ I, diffCount (A i) (A i) 0
            = ∑ i ∈ I, (A i).card := Finset.sum_congr rfl fun i _ => diffCount_zero (A i)
          _ = Y.card := (Finset.card_biUnion hdisj).symm
      exact_mod_cast congrArg (fun n : ℕ => n ^ 2) hcard
    rw [hsplit]
    gcongr
    have hbound_u : ∀ u ∈ S.erase 0, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2 ≤
        K * ∑ i ∈ I, (diffCount (A i) (A i) u : ℝ) ^ 2 := by
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      let Ju := I.filter (fun i => 0 < diffCount (A i) (A i) u)
      let Iu := (I ×ˢ I).filter (fun p => 0 < diffCount (A p.1) (A p.2) u)
      have hJu_card : (Ju.card : ℝ) ≤ K := by
        have hinj : Ju.card ≤ Iu.card := by
          refine Finset.card_le_card_of_injOn (fun i => (i, i)) ?_ ?_
          · intro i hi
            simp only [Ju, Iu, Finset.mem_filter, Finset.mem_product] at hi ⊢
            exact ⟨⟨hi.1, hi.1⟩, hi.2⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
        exact (Nat.cast_le.mpr hinj).trans (hcross u hu0)
      have hsum_Ju : ∑ i ∈ I, (diffCount (A i) (A i) u : ℝ) =
          ∑ i ∈ Ju, (diffCount (A i) (A i) u : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi hiJu
        have : ¬ (0 < diffCount (A i) (A i) u) := fun hpos => hiJu (Finset.mem_filter.mpr ⟨hi, hpos⟩)
        have hzero : diffCount (A i) (A i) u = 0 := by omega
        simp [hzero]
      rw [hsum_Ju]
      have hcs : (∑ i ∈ Ju, (diffCount (A i) (A i) u : ℝ)) ^ 2 ≤
          (Ju.card : ℝ) * ∑ i ∈ Ju, (diffCount (A i) (A i) u : ℝ) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Ju (fun _ => (1 : ℝ))
          (fun i => (diffCount (A i) (A i) u : ℝ))
        simpa using this
      calc (∑ i ∈ Ju, (diffCount (A i) (A i) u : ℝ)) ^ 2
          ≤ (Ju.card : ℝ) * ∑ i ∈ Ju, (diffCount (A i) (A i) u : ℝ) ^ 2 := hcs
        _ ≤ K * ∑ i ∈ Ju, (diffCount (A i) (A i) u : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hJu_card (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ K * ∑ i ∈ I, (diffCount (A i) (A i) u : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
              hK_nn
    calc ∑ u ∈ S.erase 0, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2
        ≤ ∑ u ∈ S.erase 0, K * ∑ i ∈ I, (diffCount (A i) (A i) u : ℝ) ^ 2 :=
          Finset.sum_le_sum hbound_u
      _ ≤ ∑ u ∈ S, K * ∑ i ∈ I, (diffCount (A i) (A i) u : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => mul_nonneg hK_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = K * ∑ u ∈ S, ∑ i ∈ I, (diffCount (A i) (A i) u : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ = K * ∑ i ∈ I, ∑ u ∈ S, (diffCount (A i) (A i) u : ℝ) ^ 2 := by
          rw [Finset.sum_comm]
      _ = K * ∑ i ∈ I, (addEnergy (A i) : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          exact_mod_cast (addEnergy_eq_sum_diffCount_sq_of_subset (A i) (hA_sub i hi)).symm
  -- Combine Step 1, conversion, and Step 2
  calc (addEnergy Y : ℝ)
      ≤ (Y.card : ℝ) ^ 2 + K * ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ S, (diffCount (A i) (A j) t : ℝ) ^ 2 :=
        hstep1
    _ = (Y.card : ℝ) ^ 2 + K * ∑ u ∈ S, (∑ i ∈ I, (diffCount (A i) (A i) u : ℝ)) ^ 2 := by
        rw [hconv]
    _ ≤ (Y.card : ℝ) ^ 2 + K * ((Y.card : ℝ) ^ 2 + K * ∑ i ∈ I, (addEnergy (A i) : ℝ)) := by
        gcongr
    _ = (1 + K) * (Y.card : ℝ) ^ 2 + K ^ 2 * ∑ i ∈ I, (addEnergy (A i) : ℝ) := by
        ring

end Energy

end R163
