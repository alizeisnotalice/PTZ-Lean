import Mathlib

/-!
# R339 Section 3: Finite Branching Estimate

Formalizes the finite branching estimate of Peng–Tang–Zheng
(*Universal Projection Directions of Upper Box Dimension Zero*, Section 3):
- Geometry of separated children at an active level (`b = 2^B ≥ 32 √D`);
- Weight redistribution on the branching tree (`W / (L - 1)`);
- Lemma 3.1: `μ(Θ) ≤ C_M * 2^(-β_M * ℓ)`;
- Relative cardinality bound for spread-out direction families:
  `|G| / |F_U| ≤ (C_M / μ(U)) * 2^(-β_M * ℓ)`.
-/

namespace R339

noncomputable section

/-- Number of children at each active level: `L = 2^D`. -/
def branchingFactor (D : ℕ) : ℕ := 2 ^ D

/-- Base `b = 2^B`. -/
def digitBase (B : ℕ) : ℝ := (2 : ℝ) ^ B

/-- Counting parameter `K = M * (B + 1)`. -/
def countParamK (M B : ℕ) : ℕ := M * (B + 1)

/-- Exponent `c = -log₂(1 - 1/L)`. -/
def branchingExpC (D : ℕ) : ℝ :=
  -Real.logb 2 (1 - 1 / (branchingFactor D : ℝ))

/-- Spread parameter `β_M = min(b^{-M} / (32 √D), c / K, 1/2)`. -/
def betaM (D B M : ℕ) : ℝ :=
  min (min ((digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D))
           (branchingExpC D / (countParamK M B : ℝ)))
      (1 / 2)

/-- Constant `C_M = 2^{β_M * H}`. -/
def constCM (D B M H : ℕ) : ℝ :=
  (2 : ℝ) ^ (betaM D B M * (H : ℝ))

lemma branchingFactor_ge_two {D : ℕ} (hD : 1 ≤ D) : 2 ≤ branchingFactor D := by
  unfold branchingFactor
  have : 2 ^ 1 ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
  simpa using this

lemma branchingFactor_pos (D : ℕ) : (0 : ℝ) < (branchingFactor D : ℝ) := by
  unfold branchingFactor
  positivity

lemma one_sub_inv_branchingFactor_pos {D : ℕ} (hD : 1 ≤ D) :
    0 < 1 - 1 / (branchingFactor D : ℝ) := by
  have h2 : (2 : ℝ) ≤ (branchingFactor D : ℝ) := by exact_mod_cast branchingFactor_ge_two hD
  have hlt : 1 / (branchingFactor D : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

lemma one_sub_inv_branchingFactor_lt_one (D : ℕ) :
    1 - 1 / (branchingFactor D : ℝ) < 1 := by
  have hpos : (0 : ℝ) < 1 / (branchingFactor D : ℝ) :=
    div_pos one_pos (branchingFactor_pos D)
  linarith

lemma branchingExpC_pos {D : ℕ} (hD : 1 ≤ D) : 0 < branchingExpC D := by
  unfold branchingExpC
  have hpos := one_sub_inv_branchingFactor_pos hD
  have hlt := one_sub_inv_branchingFactor_lt_one D
  have hlog : Real.logb 2 (1 - 1 / (branchingFactor D : ℝ)) < 0 :=
    Real.logb_neg (by norm_num) hpos hlt
  linarith

lemma digitBase_pos (B : ℕ) : 0 < digitBase B := by
  unfold digitBase; positivity

lemma betaM_pos {D B M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) : 0 < betaM D B M := by
  unfold betaM
  apply lt_min
  · apply lt_min
    · apply div_pos
      · exact zpow_pos (digitBase_pos B) _
      · have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
        linarith
    · apply div_pos (branchingExpC_pos hD)
      unfold countParamK
      have hK : 0 < M * (B + 1) := Nat.mul_pos hM (Nat.succ_pos B)
      exact_mod_cast hK
  · norm_num

lemma betaM_le_geom (D B M : ℕ) :
    betaM D B M ≤ (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) :=
  le_trans (min_le_left _ _) (min_le_left _ _)

lemma betaM_le_exp (D B M : ℕ) :
    betaM D B M ≤ branchingExpC D / (countParamK M B : ℝ) :=
  le_trans (min_le_left _ _) (min_le_right _ _)

lemma betaM_le_half (D B M : ℕ) : betaM D B M ≤ 1 / 2 :=
  min_le_right _ _

lemma constCM_ge_one {D B M H : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) :
    1 ≤ constCM D B M H := by
  unfold constCM
  have hβ : 0 ≤ betaM D B M := le_of_lt (betaM_pos hD hM)
  have hexp : 0 ≤ betaM D B M * (H : ℝ) := mul_nonneg hβ (Nat.cast_nonneg H)
  exact Real.one_le_rpow (by norm_num) hexp

/-- Geometric separation of an extreme child cube from an affine hyperplane:
when `b ≥ 32 √D` and `D ≥ 1`, subtracting the child radius `√D s / (2b)`
from the half-side `(1 - 1/b) s / 2` leaves at least `s / 4`. -/
lemma child_hyperplane_separation {D : ℕ} {b s : ℝ}
    (hD : 1 ≤ D) (hb : 32 * Real.sqrt D ≤ b) (hs : 0 < s) :
    s / 4 ≤ (1 - 1 / b) * s / 2 - Real.sqrt D * s / (2 * b) := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt D := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hD
  have hbpos : 0 < b := by linarith
  have h1 : 1 + Real.sqrt D ≤ b / 2 := by linarith
  have hdiv : (1 + Real.sqrt D) / (2 * b) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hident : (1 - 1 / b) * s / 2 - Real.sqrt D * s / (2 * b) =
      (1 / 2 - (1 + Real.sqrt D) / (2 * b)) * s := by
    field_simp
    ring
  rw [hident]
  nlinarith

/-- Comparison between the child separation `s / 4` and the singular-scale
neighborhood width `β_M * r`: whenever `s > r * b^{-M} / (2 √D)`, we have
`s / 4 > β_M * r`. -/
lemma child_separation_gt_betaM_radius {D B M : ℕ} {r s : ℝ}
    (hD : 1 ≤ D) (hr : 0 < r)
    (hs : r * (digitBase B) ^ (-(M : ℤ)) / (2 * Real.sqrt D) < s) :
    betaM D B M * r < s / 4 := by
  have hβ := betaM_le_geom D B M
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hpow : 0 < (digitBase B) ^ (-(M : ℤ)) := zpow_pos (digitBase_pos B) _
  have h1 : betaM D B M * r ≤ (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r :=
    mul_le_mul_of_nonneg_right hβ (le_of_lt hr)
  have h2 : (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r <
      (r * (digitBase B) ^ (-(M : ℤ)) / (2 * Real.sqrt D)) / 4 := by
    have heq : (r * (digitBase B) ^ (-(M : ℤ)) / (2 * Real.sqrt D)) / 4 =
        4 * ((digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r) := by
      field_simp
      ring
    rw [heq]
    have hpos : 0 < (digitBase B) ^ (-(M : ℤ)) / (32 * Real.sqrt D) * r := by positivity
    linarith
  linarith

/-- Core weight redistribution identity: if a node has weight `W ≥ 0` and
splits into `k` surviving children (`k ≤ L`) with weight `W / L` when `k = L`
and `W / (L - 1)` when `k ≤ L - 1`, then the sum of surviving children's
weights is at most `W`. -/
lemma weight_redistribution_sum_le {L k : ℕ} {W : ℝ}
    (hL : 2 ≤ L) (hk : k ≤ L) (hW : 0 ≤ W) :
    (k : ℝ) * (if k = L then W / (L : ℝ) else W / ((L - 1 : ℕ) : ℝ)) ≤ W := by
  by_cases hEq : k = L
  · simp only [hEq, ↓reduceIte]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [mul_div_cancel₀ _ (ne_of_gt hLpos)]
  · simp only [hEq, ↓reduceIte]
    have hk' : k ≤ L - 1 := by omega
    have hLm1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
    have hkle : (k : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hk'
    calc
      (k : ℝ) * (W / ((L - 1 : ℕ) : ℝ))
          ≤ ((L - 1 : ℕ) : ℝ) * (W / ((L - 1 : ℕ) : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hkle
            exact div_nonneg hW (le_of_lt hLm1_pos)
      _ = W := mul_div_cancel₀ _ (ne_of_gt hLm1_pos)

/-- Each missing-child step multiplies the weight-to-mass ratio by
`L / (L - 1) = (1 - 1/L)⁻¹`. -/
lemma weight_ratio_step {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) / ((L - 1 : ℕ) : ℝ) = ((1 : ℝ) / (L : ℝ)) * (1 - 1 / (L : ℝ))⁻¹ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hLm1_ne : (L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  rw [hLm1]
  field_simp [ne_of_gt hLpos, hLm1_ne]

/-- Exact identity `(1 - 1/L)^m = 2^{-c * m}` where `c = -log₂(1 - 1/L)`. -/
lemma one_sub_inv_rpow_eq_two_rpow {D : ℕ} (hD : 1 ≤ D) (m : ℝ) :
    (1 - 1 / (branchingFactor D : ℝ)) ^ m = (2 : ℝ) ^ (-branchingExpC D * m) := by
  have hpos := one_sub_inv_branchingFactor_pos hD
  have h2 : (2 : ℝ) ^ (Real.logb 2 (1 - 1 / (branchingFactor D : ℝ))) =
      1 - 1 / (branchingFactor D : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  unfold branchingExpC
  rw [neg_neg, Real.rpow_mul (by norm_num), h2]

/-- Exponent comparison in Lemma 3.1:
`2^{-c * max(0, ℓ - H) / K} ≤ C_M * 2^{-β_M * ℓ}`. -/
lemma two_rpow_branching_le_constCM {D B M H : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) (ℓ : ℕ) :
    (2 : ℝ) ^ (-branchingExpC D * (max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ))) ≤
      constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
  unfold constCM
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hKpos : (0 : ℝ) < (countParamK M B : ℝ) := by
    unfold countParamK
    exact_mod_cast Nat.mul_pos hM (Nat.succ_pos B)
  have hβ : betaM D B M ≤ branchingExpC D / (countParamK M B : ℝ) := betaM_le_exp D B M
  have hβ_pos : 0 < betaM D B M := betaM_pos hD hM
  have hmax : (ℓ : ℝ) - (H : ℝ) ≤ max 0 ((ℓ : ℝ) - (H : ℝ)) := le_max_right _ _
  have h1 : betaM D B M * ((ℓ : ℝ) - (H : ℝ)) ≤
      (branchingExpC D / (countParamK M B : ℝ)) * max 0 ((ℓ : ℝ) - (H : ℝ)) := by
    calc
      betaM D B M * ((ℓ : ℝ) - (H : ℝ))
          ≤ betaM D B M * max 0 ((ℓ : ℝ) - (H : ℝ)) :=
            mul_le_mul_of_nonneg_left hmax (le_of_lt hβ_pos)
      _ ≤ (branchingExpC D / (countParamK M B : ℝ)) * max 0 ((ℓ : ℝ) - (H : ℝ)) :=
            mul_le_mul_of_nonneg_right hβ (le_max_left _ _)
  have h2 : (branchingExpC D / (countParamK M B : ℝ)) * max 0 ((ℓ : ℝ) - (H : ℝ)) =
      branchingExpC D * (max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ)) := by ring
  linarith

/-- **Lemma 3.1 (Finite branching mass bound)**:
If a finite collection `S` of retained depth-`N` cylinders has total weight
`∑ C ∈ S, W C ≤ 1`, and each `C ∈ S` has weight at least
`μ(C) * (1 - 1/L)^{-m}` with `m = max(0, ℓ - H) / K`, then
`∑ C ∈ S, μ C ≤ C_M * 2^{-β_M * ℓ}`. -/
theorem branching_mass_bound {ι : Type*} {D B M H ℓ : ℕ}
    (hD : 1 ≤ D) (hM : 1 ≤ M)
    (S : Finset ι) (μC WC : ι → ℝ)
    (hWsum : ∑ C ∈ S, WC C ≤ 1)
    (hWlb : ∀ C ∈ S,
      μC C * (1 - 1 / (branchingFactor D : ℝ)) ^
        (-(max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ))) ≤ WC C) :
    ∑ C ∈ S, μC C ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
  set m : ℝ := max 0 ((ℓ : ℝ) - (H : ℝ)) / (countParamK M B : ℝ)
  set q : ℝ := 1 - 1 / (branchingFactor D : ℝ)
  have hqpos : 0 < q := one_sub_inv_branchingFactor_pos hD
  have hqpow_pos : 0 < q ^ m := Real.rpow_pos_of_pos hqpos m
  have hsum_le : (∑ C ∈ S, μC C) * q ^ (-m) ≤ 1 := by
    calc
      (∑ C ∈ S, μC C) * q ^ (-m)
          = ∑ C ∈ S, μC C * q ^ (-m) := Finset.sum_mul _ _ _
      _ ≤ ∑ C ∈ S, WC C := Finset.sum_le_sum hWlb
      _ ≤ 1 := hWsum
  have hμ_le : ∑ C ∈ S, μC C ≤ q ^ m := by
    have hmul := mul_le_mul_of_nonneg_right hsum_le (le_of_lt hqpow_pos)
    rw [mul_assoc, ← Real.rpow_add hqpos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul
  calc
    ∑ C ∈ S, μC C ≤ q ^ m := hμ_le
    _ = (2 : ℝ) ^ (-branchingExpC D * m) := one_sub_inv_rpow_eq_two_rpow hD m
    _ ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) :=
      two_rpow_branching_le_constCM hD hM ℓ

/-- **Spread-out relative cardinality bound** (end of Section 3):
If `|F_U| / |F| ≥ μ(U) > 0` and `|G| / |F| = μ(Θ) ≤ C_M * 2^{-β_M * ℓ}`, then
`|G| / |F_U| ≤ (C_M / μ(U)) * 2^{-β_M * ℓ}`. -/
theorem spread_out_relative_card {D B M H ℓ : ℕ}
    {cardG cardFU cardF μU μΘ : ℝ}
    (hFpos : 0 < cardF) (hFUpos : 0 < cardFU) (hμUpos : 0 < μU)
    (hFU_lb : μU ≤ cardFU / cardF)
    (hG_eq : cardG / cardF = μΘ)
    (hΘ_ub : μΘ ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ))) :
    cardG / cardFU ≤ (constCM D B M H / μU) * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
  have h1 : cardG / cardFU = μΘ / (cardFU / cardF) := by
    rw [← hG_eq]
    field_simp [ne_of_gt hFpos, ne_of_gt hFUpos]
  rw [h1]
  have hRHS_nonneg : 0 ≤ constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by
    unfold constCM; positivity
  calc
    μΘ / (cardFU / cardF)
        ≤ (constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ))) / (cardFU / cardF) :=
          div_le_div_of_nonneg_right hΘ_ub (le_of_lt (div_pos hFUpos hFpos))
    _ ≤ (constCM D B M H * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ))) / μU :=
          div_le_div_of_nonneg_left hRHS_nonneg hμUpos hFU_lb
    _ = (constCM D B M H / μU) * (2 : ℝ) ^ (-betaM D B M * (ℓ : ℝ)) := by ring

end

end R339
