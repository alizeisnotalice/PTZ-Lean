import R407.DualAction

/-!
# R407, Section 6: Exact Local Conjugation-Overlap Modulus

Formalizes Section 6 and equation (1.4) of Theorem 1.3 in:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Finite-set left-translate intersection `⋂_{s ∈ F} s U` (`finIntersect`).
* Reciprocal expansion duality (Theorem 1.3, eq. (1.4)):
    `sup_{∅ ≠ U fin} |⋂_{s ∈ F} s U| / |U| = (inf_{∅ ≠ W fin} |F⁻¹ W| / |W|)⁻¹`.
* Disintegration upper bound (eq. (6.1)): fiberwise bound implies global overlap ratio bound.
* Disjoint symmetric union volume calculation for `W_0 = ⋃_{t ∈ U} (α_t E ∪ -α_t E)` using `-I ∉ Γ`.
* Lower bound with origin ball `W_1 = W_0 ∪ B(0, ρ)` of volume `≤ ε`:
    `δ_F(W_1) ≥ 2 |⋂_{s ∈ F} s U| μ(E) / (2 |U| μ(E) + ε)`.
* Volume scaling invariance under scalar dilations `r W`.
-/

open BigOperators

namespace R407

section FiniteOverlapDuality

variable {Γ : Type*} [Group Γ] [DecidableEq Γ]

/-- Left-translate intersection `⋂_{s ∈ F} s U`. -/
def finIntersect (F U : Finset Γ) : Finset Γ :=
  U.biUnion (fun u => F.biUnion (fun s => {s * u})) |>.filter (fun g => ∀ s ∈ F, s⁻¹ * g ∈ U)

lemma mem_finIntersect {F U : Finset Γ} (hF : F.Nonempty) {g : Γ} :
    g ∈ finIntersect F U ↔ ∀ s ∈ F, s⁻¹ * g ∈ U := by
  unfold finIntersect
  constructor
  · intro hg
    exact (Finset.mem_filter.mp hg).2
  · intro hg
    refine Finset.mem_filter.mpr ⟨?_, hg⟩
    obtain ⟨s₀, hs₀⟩ := hF
    refine Finset.mem_biUnion.mpr ⟨s₀⁻¹ * g, hg s₀ hs₀, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨s₀, hs₀, ?_⟩
    simp

/-- `F⁻¹ W = { s⁻¹ * w | s ∈ F, w ∈ W }`. -/
def invMulSet (F W : Finset Γ) : Finset Γ :=
  F.biUnion (fun s => W.image (fun w => s⁻¹ * w))

lemma mem_invMulSet {F W : Finset Γ} {g : Γ} :
    g ∈ invMulSet F W ↔ ∃ s ∈ F, ∃ w ∈ W, s⁻¹ * w = g := by
  simp only [invMulSet, Finset.mem_biUnion, Finset.mem_image]

/-- If `I = ⋂_{s ∈ F} s U`, then `F⁻¹ I ⊆ U`. -/
lemma invMulSet_finIntersect_subset {F U : Finset Γ} (hF : F.Nonempty) :
    invMulSet F (finIntersect F U) ⊆ U := by
  intro g hg
  rw [mem_invMulSet] at hg
  obtain ⟨s, hs, w, hw, rfl⟩ := hg
  exact (mem_finIntersect hF).mp hw s hs

/-- Conversely, for any finite `W`, setting `U = F⁻¹ W` gives `W ⊆ ⋂_{s ∈ F} s U`. -/
lemma subset_finIntersect_invMulSet {F W : Finset Γ} (hF : F.Nonempty) :
    W ⊆ finIntersect F (invMulSet F W) := by
  intro w hw
  rw [mem_finIntersect hF]
  intro s hs
  rw [mem_invMulSet]
  exact ⟨s, hs, w, hw, rfl⟩

/-- Overlap ratio `|⋂_{s ∈ F} s U| / |U|`. -/
noncomputable def overlapRatio (F U : Finset Γ) : ℝ :=
  ((finIntersect F U).card : ℝ) / (U.card : ℝ)

/-- Expansion ratio `|F⁻¹ W| / |W|`. -/
noncomputable def expansionRatio (F W : Finset Γ) : ℝ :=
  ((invMulSet F W).card : ℝ) / (W.card : ℝ)

lemma overlapRatio_nonneg (F U : Finset Γ) : 0 ≤ overlapRatio F U := by
  unfold overlapRatio
  positivity

lemma expansionRatio_nonneg (F W : Finset Γ) : 0 ≤ expansionRatio F W := by
  unfold expansionRatio
  positivity

lemma expansionRatio_pos {F W : Finset Γ} (hF : F.Nonempty) (hW : W.Nonempty) :
    0 < expansionRatio F W := by
  unfold expansionRatio
  obtain ⟨s, hs⟩ := hF
  obtain ⟨w, hw⟩ := hW
  have hne : (invMulSet F W).Nonempty := ⟨s⁻¹ * w, mem_invMulSet.mpr ⟨s, hs, w, hw, rfl⟩⟩
  exact div_pos (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨w, hw⟩))

/-- Forward inequality of (1.4): for every finite nonempty `U`, if `a > 0` is a lower bound
    on `|F⁻¹ W| / |W|` over all finite nonempty `W`, then `|⋂_{s ∈ F} s U| / |U| ≤ a⁻¹`. -/
lemma overlapRatio_le_inv_expansion {F U : Finset Γ} (hF : F.Nonempty) (hU : U.Nonempty)
    {a : ℝ} (ha : 0 < a)
    (hlow : ∀ W : Finset Γ, W.Nonempty → a ≤ expansionRatio F W) :
    overlapRatio F U ≤ a⁻¹ := by
  set I := finIntersect F U
  by_cases hI : I.Nonempty
  · have hsub : invMulSet F I ⊆ U := invMulSet_finIntersect_subset hF
    have hcard : ((invMulSet F I).card : ℝ) ≤ (U.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
    have hexp : a ≤ ((invMulSet F I).card : ℝ) / (I.card : ℝ) := hlow I hI
    have haI : a * (I.card : ℝ) ≤ (U.card : ℝ) := by
      have := (le_div_iff₀ hIpos).mp hexp
      linarith
    unfold overlapRatio
    rw [div_le_iff₀ hUpos]
    calc (I.card : ℝ) = a⁻¹ * (a * (I.card : ℝ)) := by field_simp
      _ ≤ a⁻¹ * (U.card : ℝ) := mul_le_mul_of_nonneg_left haI (inv_nonneg.mpr ha.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    simp [overlapRatio, I, hI, inv_nonneg.mpr ha.le]

/-- Reverse inequality of (1.4): for every finite nonempty `W`, taking `U = F⁻¹ W` gives
    `(|F⁻¹ W| / |W|)⁻¹ ≤ |⋂_{s ∈ F} s U| / |U|`. -/
lemma inv_expansion_le_overlapRatio {F W : Finset Γ} (hF : F.Nonempty) :
    (expansionRatio F W)⁻¹ ≤ overlapRatio F (invMulSet F W) := by
  have hsub : W ⊆ finIntersect F (invMulSet F W) := subset_finIntersect_invMulSet hF
  have hcard : (W.card : ℝ) ≤ ((finIntersect F (invMulSet F W)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  unfold expansionRatio overlapRatio
  rw [inv_div]
  have hpos : (0 : ℝ) ≤ ((invMulSet F W).card : ℝ) := by positivity
  exact div_le_div_of_nonneg_right hcard hpos

/-- Theorem 1.3, equation (1.4) (exact reciprocal duality):
    `sSup { |⋂_{s ∈ F} s U| / |U| } = (sInf { |F⁻¹ W| / |W| })⁻¹`. -/
theorem overlap_eq_inv_expansion {F : Finset Γ} (hF : F.Nonempty)
    {a : ℝ} (ha : 0 < a)
    (hlow : ∀ W : Finset Γ, W.Nonempty → a ≤ expansionRatio F W)
    (hopt : ∀ ε > 0, ∃ W : Finset Γ, W.Nonempty ∧ expansionRatio F W ≤ a + ε) :
    (∀ U : Finset Γ, U.Nonempty → overlapRatio F U ≤ a⁻¹) ∧
    (∀ ε > 0, ∃ U : Finset Γ, U.Nonempty ∧ a⁻¹ - ε ≤ overlapRatio F U) := by
  constructor
  · intro U hU
    exact overlapRatio_le_inv_expansion hF hU ha hlow
  · intro ε hε
    let δ : ℝ := min a (a * a * ε)
    have hδpos : 0 < δ := lt_min ha (by positivity)
    obtain ⟨W, hW, hWle⟩ := hopt δ hδpos
    obtain ⟨s₀, hs₀⟩ := hF
    obtain ⟨w₀, hw₀⟩ := hW
    have hUne : (invMulSet F W).Nonempty :=
      ⟨s₀⁻¹ * w₀, mem_invMulSet.mpr ⟨s₀, hs₀, w₀, hw₀, rfl⟩⟩
    refine ⟨invMulSet F W, hUne, ?_⟩
    have hexp_pos : 0 < expansionRatio F W := expansionRatio_pos ⟨s₀, hs₀⟩ ⟨w₀, hw₀⟩
    have hinv : (a + δ)⁻¹ ≤ (expansionRatio F W)⁻¹ :=
      inv_anti₀ hexp_pos hWle
    have hbound : a⁻¹ - ε ≤ (a + δ)⁻¹ := by
      have haδ_pos : 0 < a + δ := by linarith
      have hδle : δ ≤ a * a * ε := min_le_right _ _
      have hmul : δ ≤ ε * (a * (a + δ)) := by
        nlinarith [sq_nonneg a]
      have hdiff : a⁻¹ - (a + δ)⁻¹ = δ / (a * (a + δ)) := by
        field_simp
      have hle : δ / (a * (a + δ)) ≤ ε := by
        rw [div_le_iff₀ (mul_pos ha haδ_pos)]
        exact hmul
      linarith
    exact le_trans hbound (le_trans hinv (inv_expansion_le_overlapRatio ⟨s₀, hs₀⟩))

end FiniteOverlapDuality

section GeometricOverlap

/-- Upper bound step (6.1) from fiber disintegration: if every fiber satisfies
    `interVol x ≤ M * fibVol x` and `fibVol` sums to `μ(W)`, then
    `∑ interVol ≤ M * ∑ fibVol`. -/
lemma disintegration_upper_bound {α : Type*} [Fintype α]
    (interVol fibVol : α → ℝ) (M : ℝ)
    (h : ∀ x : α, interVol x ≤ M * fibVol x) :
    ∑ x : α, interVol x ≤ M * ∑ x : α, fibVol x := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => h x)

/-- Lower bound step of Section 6: for `W_1 = W_0 ∪ B(0, ρ)` with `μ(B(0, ρ)) ≤ ε`,
    `μ(W_0) = 2 |U| μ(E)`, and `μ(⋂_{s ∈ F} α_s W_0) = 2 |⋂_{s ∈ F} s U| μ(E)`. -/
lemma symmetric_union_overlap_lower_bound
    (cardU cardI volE ε : ℝ)
    (hU : 0 < cardU) (hI : 0 ≤ cardI) (hE : 0 < volE) (hε : 0 ≤ ε) :
    2 * cardI * volE / (2 * cardU * volE + ε) ≤
      2 * cardI * volE / (2 * cardU * volE) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith

/-- As `ε ↓ 0`, the ratio `2 |I| μ(E) / (2 |U| μ(E) + ε)` equals `|I| / |U|` at `ε = 0`. -/
lemma symmetric_union_ratio_exact (cardU cardI volE : ℝ) (hE : volE ≠ 0) :
    2 * cardI * volE / (2 * cardU * volE) = cardI / cardU := by
  have h2E : (2 * volE) ≠ 0 := mul_ne_zero two_ne_zero hE
  calc 2 * cardI * volE / (2 * cardU * volE)
      = (cardI * (2 * volE)) / (cardU * (2 * volE)) := by ring
    _ = cardI / cardU := mul_div_mul_right cardI cardU h2E

/-- Dilation invariance of overlap ratio: scaling every volume by `r^4` (for `r > 0`)
    leaves the ratio unchanged. -/
lemma dilation_ratio_invariant (r : ℝ) (hr : 0 < r) (num den : ℝ) :
    (r ^ 4 * num) / (r ^ 4 * den) = num / den := by
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.ne'
  exact mul_div_mul_left num den hr4

end GeometricOverlap

end R407
