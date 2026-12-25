import R163.Energy

/-!
# Section 4: Closing the Inductions (Theorem 1.1)

Formalizes both parts of Theorem 1.1 of Peng–Tang–Zheng,
*Additive Energy on Varieties Without Real Lines*:

1. **Part 1 (`thm_1_1_eps`)**: For all `k ≥ 0` and `ε > 0`,
   `∃ C L, 0 < C ∧ 0 ≤ L ∧ ∀ B ≥ 1, ∀ V of dim ≤ k and deg ≤ B, ∀ A ⊆ V,`
   `E(A) ≤ C * B^L * |A|^(a_k + ε)`.
2. **Part 2 (`thm_1_1_log`)**: For all `k ≥ 3` and `B ≥ 1`,
   `∃ C L, 0 < C ∧ 0 ≤ L ∧ ∀ V of dim ≤ k and deg ≤ B, ∀ A ⊆ V,`
   `E(A) ≤ C * |A|^(3 - 2/k) * (log (2 + |A|))^L`.

The algebraic/polynomial partitioning inputs (Barone–Basu + Guth–Katz
cell-crossing & wall-dimension drop, plus base cases `k = 0, 1`) are packaged
cleanly as an explicit hypothesis structure `PartitioningInput` with zero global
assumptions.
-/

namespace R163.PolyWall

open R163

open scoped BigOperators

/-- The additive-energy exponent `a_k`: `a_0 = a_1 = 2`, `a_k = 3 - 2/k` for `k ≥ 2`. -/
noncomputable def exponent (k : ℕ) : ℝ :=
  if k ≤ 1 then 2 else 3 - 2 / (k : ℝ)

lemma exponent_zero : exponent 0 = 2 := by simp [exponent]

lemma exponent_one : exponent 1 = 2 := by simp [exponent]

lemma exponent_of_ge_two {k : ℕ} (hk : 2 ≤ k) : exponent k = 3 - 2 / (k : ℝ) := by
  have : ¬ k ≤ 1 := by omega
  simp [exponent, this]

lemma exponent_ge_two (k : ℕ) : 2 ≤ exponent k := by
  by_cases hk : k ≤ 1
  · simp [exponent, hk]
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have hdiv : 2 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hk2
    rw [exponent_of_ge_two (by omega)]
    linarith

lemma exponent_le_three (k : ℕ) : exponent k ≤ 3 := by
  by_cases hk : k ≤ 1
  · simp [exponent, hk]; norm_num
  · have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [exponent_of_ge_two (by omega)]
    have : 0 ≤ 2 / (k : ℝ) := by positivity
    linarith

lemma exponent_gt_two_of_ge_three {k : ℕ} (hk : 3 ≤ k) : 2 < exponent k := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [exponent_of_ge_two (by omega)]
  have : 2 / (k : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Key exponent identity: for `k ≥ 2`, `k * (a_k - 1) = 2 * (k - 1)`. -/
lemma exponent_mul_rel {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * (exponent k - 1) = 2 * ((k : ℝ) - 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [exponent_of_ge_two hk]
  field_simp [hk_ne]
  ring

/-- Cancellation identity used in the logarithmic-loss induction:
`2 * (k - 1) - k * (a_k - 1) = 0` for `k ≥ 2`. -/
lemma exponent_cancel_rel {k : ℕ} (hk : 2 ≤ k) :
    2 * ((k : ℝ) - 1) - (k : ℝ) * (exponent k - 1) = 0 := by
  linarith [exponent_mul_rel hk]

lemma exponent_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : exponent k₁ ≤ exponent k₂ := by
  by_cases h1 : k₁ ≤ 1
  · simpa [exponent, h1] using exponent_ge_two k₂
  · have h2 : ¬ k₂ ≤ 1 := by omega
    rw [exponent_of_ge_two (by omega), exponent_of_ge_two (by omega)]
    have hk1_pos : (0 : ℝ) < k₁ := by exact_mod_cast (by omega : 0 < k₁)
    have hle : (k₁ : ℝ) ≤ k₂ := by exact_mod_cast h
    have : 2 / (k₂ : ℝ) ≤ 2 / (k₁ : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hk1_pos hle
    linarith

lemma exponent_pred_lt_of_ge_three {k : ℕ} (hk : 3 ≤ k) : exponent (k - 1) < exponent k := by
  have hk1 : 2 ≤ k - 1 := by omega
  rw [exponent_of_ge_two hk1, exponent_of_ge_two (by omega)]
  have hpos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
  have : 2 / (k : ℝ) < 2 / ((k - 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) hpos hlt
  linarith

/-- Hypothesis structure packaging the algebraic geometry inputs of Sections 2–4
(Barone–Basu component bound, Guth–Katz polynomial partitioning, wall dimension drop,
component decomposition, and base cases `k = 0, 1`). -/
structure PartitioningInput (G : Type*) [AddCommGroup G] [DecidableEq G] where
  /-- Ambient complex/real dimension `n`. -/
  n : ℕ
  /-- Fixed polynomial exponent in the wall degree budget. -/
  wallPower : ℕ
  /-- Crossing constant `C_n > 0` depending only on `n`. -/
  C_n : ℝ
  hC_n_pos : 0 < C_n
  /-- Real locus of a complex affine variety of dimension `≤ k` and total degree `≤ B`
  containing no real affine line. -/
  IsVariety : ℕ → ℕ → Set G → Prop
  /-- Real locus of an irreducible complex affine variety of dimension `k` and degree `≤ B`
  containing no real affine line. -/
  IsIrredVariety : ℕ → ℕ → Set G → Prop
  /-- Dimension monotonicity for varieties. -/
  mono_dim : ∀ {k₁ k₂ B : ℕ} {V : Set G}, k₁ ≤ k₂ → IsVariety k₁ B V → IsVariety k₂ B V
  /-- Base case `k = 0`: finite variety of degree `≤ B` has at most `B` points. -/
  dim_zero_card_le : ∀ {B : ℕ} {V : Set G}, IsVariety 0 B V →
    ∀ (A : Finset G), (A : Set G) ⊆ V → A.card ≤ B
  /-- Base case k=1: a reducible union of at most B irreducible curves/points.
  Each irreducible curve has bound (1+B²)N²; the finite union
  argument adds at most B⁴. This is sufficient for the polynomial degree loss. -/
  dim_one_energy_le : ∀ {B : ℕ} {V : Set G}, IsVariety 1 B V →
    ∀ (A : Finset G), (A : Set G) ⊆ V →
      (addEnergy A : ℝ) ≤ 2 * (B : ℝ) ^ 6 * (A.card : ℝ) ^ 2
  /-- Decomposition of a variety of dimension `≤ k` and degree `≤ B` into at most `B`
  components, each either of dimension `≤ k - 1` or irreducible of dimension `k`. -/
  decompose_irred : ∀ {k B : ℕ} {V : Set G}, 2 ≤ k → 1 ≤ B → IsVariety k B V →
    ∀ (A : Finset G), (A : Set G) ⊆ V →
      ∃ (m : ℕ) (part : ℕ → Finset G),
        m ≤ B ∧
        A = (Finset.range m).biUnion part ∧
        (∀ j ∈ Finset.range m, part j ⊆ A) ∧
        (∀ j ∈ Finset.range m,
          (∃ W : Set G, IsVariety (k - 1) B W ∧ (part j : Set G) ⊆ W) ∨
          (∃ W : Set G, IsIrredVariety k B W ∧ (part j : Set G) ⊆ W))
  /-- Guth–Katz polynomial partitioning combined with Barone–Basu cell-crossing bound
  for an irreducible variety of dimension `k ≥ 2` and degree `≤ B`, at any degree `D ≥ 4 B`. -/
  partition : ∀ {k B D : ℕ} {V : Set G}, 2 ≤ k → 1 ≤ B → 4 * B ≤ D →
    IsIrredVariety k B V →
    ∀ (A : Finset G), (A : Set G) ⊆ V →
      ∃ (W : Finset G) (I : Finset ℕ) (cell : ℕ → Finset G) (V_W : Set G),
        A = W ∪ I.biUnion cell ∧
        W ⊆ A ∧
        (∀ i ∈ I, cell i ⊆ A) ∧
        (I : Set ℕ).PairwiseDisjoint cell ∧
        (∀ i ∈ I, ((cell i).card : ℝ) ≤ C_n * (B : ℝ) * (A.card : ℝ) / (D : ℝ) ^ k) ∧
        (∀ t : G, t ≠ 0 →
          (((I ×ˢ I).filter (fun p => 0 < diffCount (cell p.1) (cell p.2) t)).card : ℝ) ≤
            C_n * (B : ℝ) ^ n * (D : ℝ) ^ (k - 1)) ∧
        IsVariety (k - 1) (B * D ^ wallPower) V_W ∧
        (W : Set G) ⊆ V_W

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Helper: `∑ i ∈ I, N_i^β ≤ M^(β - 1) * ∑ i ∈ I, N_i` when `1 ≤ β` and `∀ i ∈ I, N_i ≤ M`. -/
private lemma sum_rpow_le_max_mul_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (M β : ℝ) (hβ : 1 ≤ β) (hf_nn : ∀ i ∈ I, 0 ≤ f i) (hM : ∀ i ∈ I, f i ≤ M) (_hM_nn : 0 ≤ M) :
    ∑ i ∈ I, f i ^ β ≤ M ^ (β - 1) * ∑ i ∈ I, f i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : f i ^ β = f i ^ (β - 1) * f i := by
    rw [← Real.rpow_add_one' (hf_nn i hi) (by linarith)]
    ring_nf
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (hf_nn i hi) (hM i hi) (by linarith))
    (hf_nn i hi)

/-- Helper: for any `0 < ξ < 1` and `ε > 0`, there exists `L : ℝ`, `0 ≤ L` with `ξ ^ L ≤ ε`. -/
private lemma exists_nonneg_rpow_le {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ξ ^ L ≤ ε := by
  have hlog_neg : Real.log ξ < 0 := Real.log_neg hξ0 hξ1
  let L := max 0 (Real.log ε / Real.log ξ)
  refine ⟨L, le_max_left _ _, ?_⟩
  rw [Real.rpow_def_of_pos hξ0]
  have hle : Real.log ξ * L ≤ Real.log ε := by
    have hge : Real.log ε / Real.log ξ ≤ L := le_max_right _ _
    have := mul_le_mul_of_nonpos_left hge (le_of_lt hlog_neg)
    rwa [mul_div_cancel₀ _ (ne_of_lt hlog_neg)] at this
  calc Real.exp (Real.log ξ * L) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hle
    _ = ε := Real.exp_log hε

set_option maxHeartbeats 800000 in
/-- **Theorem 1.1, Part 1 (Polynomial `ε`-loss bound)**:
For all `k ≥ 0` and `ε > 0`, there exist constants `C > 0` and `L ≥ 0` such that
for every `B ≥ 1`, every variety `V` of dimension `≤ k` and degree `≤ B` without real lines,
and every finite subset `A ⊆ V`,
`E(A) ≤ C * B^L * |A|^(a_k + ε)`. -/
theorem thm_1_1_eps (P : PartitioningInput G) :
    ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      ∃ (C L : ℝ), 0 < C ∧ 0 ≤ L ∧
        ∀ (B : ℕ), 1 ≤ B →
          ∀ (V : Set G), P.IsVariety k B V →
            ∀ (A : Finset G), (A : Set G) ⊆ V →
              (addEnergy A : ℝ) ≤ C * (B : ℝ) ^ L * (A.card : ℝ) ^ (exponent k + ε) := by
  intro k
  induction k with
  | zero =>
    intro ε hε
    refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro B _ V hV A hAV
    have hcard : A.card ≤ B := P.dim_zero_card_le hV A hAV
    have hE : addEnergy A ≤ A.card ^ 3 := addEnergy_le_card_cube A
    have hE_real : (addEnergy A : ℝ) ≤ (B : ℝ) * (A.card : ℝ) ^ 2 := by
      have hnat : addEnergy A ≤ B * A.card ^ 2 := by
        calc addEnergy A ≤ A.card ^ 3 := hE
          _ = A.card * A.card ^ 2 := by ring
          _ ≤ B * A.card ^ 2 := Nat.mul_le_mul_right _ hcard
      exact_mod_cast hnat
    have hNpow : (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (exponent 0 + ε) := by
      rw [exponent_zero]
      by_cases h0 : A.card = 0
      · simp [h0, Real.zero_rpow (by linarith : (2 : ℝ) + ε ≠ 0)]
      · have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.pos_of_ne_zero h0
        calc (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          _ ≤ (A.card : ℝ) ^ ((2 : ℝ) + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    simp only [one_mul, Real.rpow_one]
    exact hE_real.trans (mul_le_mul_of_nonneg_left hNpow (Nat.cast_nonneg _))
  | succ k ih =>
    cases k with
    | zero =>
      -- k = 1: allow B⁴ from reducible unions in addition to the curve bound.
      intro ε hε
      refine ⟨2, 6, by norm_num, by norm_num, ?_⟩
      intro B hB V hV A hAV
      have hE := P.dim_one_energy_le hV A hAV
      have hNpow : (A.card : ℝ) ^ 2 ≤ (A.card : ℝ) ^ (exponent 1 + ε) := by
        rw [exponent_one]
        by_cases h0 : A.card = 0
        · simp [h0, Real.zero_rpow (by linarith : (2 : ℝ) + ε ≠ 0)]
        · have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.pos_of_ne_zero h0
          calc (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
            _ ≤ (A.card : ℝ) ^ ((2 : ℝ) + ε) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      calc (addEnergy A : ℝ)
          ≤ 2 * (B : ℝ) ^ 6 * (A.card : ℝ) ^ 2 := hE
        _ ≤ (2 * (B : ℝ) ^ (6 : ℝ)) * (A.card : ℝ) ^ (exponent 1 + ε) := by
          rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left hNpow (by positivity)
    | succ k' =>
      -- k = k' + 2 ≥ 2
      set k := k' + 2 with hk_def
      have hk2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      intro ε hε
      obtain ⟨C', L', hC'_pos, hL'_nn, ih_bound⟩ := ih ε hε
      set β : ℝ := exponent k + ε with hβ_def
      have hβ_ge2 : 2 ≤ β := by rw [hβ_def]; linarith [exponent_ge_two k]
      have hβ_ge1 : 1 ≤ β := by linarith
      have hβ_pos : 0 < β := by linarith
      have hCn_pos : 0 < P.C_n := P.hC_n_pos
      -- Choose polynomial degree exponent p : ℕ and constant M : ℝ so that D = ⌈M * B^p⌉ works for all B ≥ 1
      obtain ⟨p, hp⟩ := exists_nat_gt ((2 * (P.n : ℝ) + (β - 1)) / ((k : ℝ) * ε))
      have hp1 : 1 ≤ max p 1 := le_max_right _ _
      set Pexp : ℕ := max p 1
      have hPexp_ge : (2 * (P.n : ℝ) + (β - 1)) ≤ (Pexp : ℝ) * (k : ℝ) * ε := by
        have h1 : (2 * (P.n : ℝ) + (β - 1)) / ((k : ℝ) * ε) ≤ (Pexp : ℝ) :=
          hp.le.trans (by exact_mod_cast le_max_left p 1)
        have hke_pos : 0 < (k : ℝ) * ε := by positivity
        have h2 := (div_le_iff₀ hke_pos).mp h1
        linarith
      -- Choose M ≥ 4 large enough that C_n / M^k < 1/2 and 8 * C_n^(β+1) / M^(k*ε) ≤ 1/2
      let M1 : ℝ := (2 * P.C_n + 1) ^ (1 / (k : ℝ))
      let M2 : ℝ := (16 * P.C_n ^ (β + 1)) ^ (1 / ((k : ℝ) * ε))
      let M : ℝ := max 4 (max M1 M2)
      have hM_ge4 : 4 ≤ M := le_max_left _ _
      have hM_pos : 0 < M := by linarith
      have hM_cell : P.C_n / M ^ k < 1 / 2 := by
        have hM1 : M1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
        have hpow : 2 * P.C_n + 1 ≤ M ^ k := by
          have h1 : M1 ^ (k : ℝ) ≤ M ^ (k : ℝ) :=
            Real.rpow_le_rpow (by positivity) hM1 (le_of_lt hk_pos)
          have h2 : M1 ^ (k : ℝ) = 2 * P.C_n + 1 := by
            change ((2 * P.C_n + 1) ^ (1 / (k : ℝ))) ^ (k : ℝ) = 2 * P.C_n + 1
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one]
          rw [h2, Real.rpow_natCast] at h1
          exact h1
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hM_coeff : 8 * P.C_n ^ (β + 1) / M ^ ((k : ℝ) * ε) ≤ 1 / 2 := by
        have hM2 : M2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        have hke_pos : 0 < (k : ℝ) * ε := by positivity
        have hpow : 16 * P.C_n ^ (β + 1) ≤ M ^ ((k : ℝ) * ε) := by
          have h1 : M2 ^ ((k : ℝ) * ε) ≤ M ^ ((k : ℝ) * ε) :=
            Real.rpow_le_rpow (by positivity) hM2 (le_of_lt hke_pos)
          have h2 : M2 ^ ((k : ℝ) * ε) = 16 * P.C_n ^ (β + 1) := by
            change ((16 * P.C_n ^ (β + 1)) ^ (1 / ((k : ℝ) * ε))) ^ ((k : ℝ) * ε) =
              16 * P.C_n ^ (β + 1)
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hke_pos), Real.rpow_one]
          rw [h2] at h1
          exact h1
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      -- Define induction constants H and L_H for irreducible components
      let L_H : ℝ := max ((P.n : ℝ) + (Pexp : ℝ) * ((k - 1 : ℕ) : ℝ)) (L' * (1 + (Pexp : ℝ) * (P.wallPower : ℝ)))
      have hL_H_nn : 0 ≤ L_H := le_trans (by positivity) (le_max_left _ _)
      let H_diag : ℝ := 8 * (1 + P.C_n * (M + 1) ^ (k - 1))
      let H_wall : ℝ := 8 * C' * (M + 1) ^ ((P.wallPower : ℝ) * L')
      let H : ℝ := 2 * (H_diag + H_wall)
      have hH_pos : 0 < H := by positivity
      -- Step A: Strong induction on N = |A| for irreducible varieties of dimension k and degree ≤ B
      have hirred : ∀ (B : ℕ), 1 ≤ B →
          ∀ (N : ℕ) (V : Set G), P.IsIrredVariety k B V →
            ∀ (A : Finset G), (A : Set G) ⊆ V → A.card = N →
              (addEnergy A : ℝ) ≤ H * (B : ℝ) ^ L_H * (N : ℝ) ^ β := by
        intro B hB
        have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
        have hB_pos : (0 : ℝ) < B := by linarith
        intro N
        induction N using Nat.strongRecOn with
        | ind N ihN =>
          intro V hV A hAV hcard
          by_cases hN0 : N = 0
          · subst hN0
            have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
            simp [hAempty, addEnergy_empty, Real.zero_rpow (ne_of_gt hβ_pos)]
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
          -- Choose D = ⌈M * B^Pexp⌉
          let D : ℕ := Nat.ceil (M * (B : ℝ) ^ Pexp)
          have hD_ge_real : M * (B : ℝ) ^ Pexp ≤ (D : ℝ) := Nat.le_ceil _
          have hD_le_real : (D : ℝ) ≤ (M + 1) * (B : ℝ) ^ Pexp := by
            have hlt : (D : ℝ) < M * (B : ℝ) ^ Pexp + 1 :=
              Nat.ceil_lt_add_one (by positivity)
            have hBpow : (1 : ℝ) ≤ (B : ℝ) ^ Pexp := one_le_pow₀ hB1
            linarith
          have hD_ge_4B : 4 * B ≤ D := by
            have hreal : (4 * B : ℝ) ≤ (D : ℝ) := by
              have hBpow : (B : ℝ) ≤ (B : ℝ) ^ Pexp := le_self_pow₀ hB1 (by omega)
              calc (4 * B : ℝ) = 4 * (B : ℝ) := by ring
                _ ≤ M * (B : ℝ) ^ Pexp := mul_le_mul hM_ge4 hBpow (le_of_lt hB_pos) (le_of_lt hM_pos)
                _ ≤ (D : ℝ) := hD_ge_real
            exact_mod_cast hreal
          have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
          -- Apply Guth-Katz + Barone-Basu partitioning
          obtain ⟨W, I, cell, V_W, hA_eq, hW_sub, hcell_sub, hdisj, hcell_card, hcross, hVW, hW_in⟩ :=
            P.partition hk2 hB hD_ge_4B hV A hAV
          let Y := I.biUnion cell
          have hY_card : Y.card ≤ N := by
            rw [← hcard]
            refine Finset.card_le_card ?_
            intro x hx
            rw [hA_eq]
            exact Finset.mem_union_right _ hx
          have hsum_cells : ∑ i ∈ I, ((cell i).card : ℝ) ≤ (N : ℝ) := by
            have hnat : ∑ i ∈ I, (cell i).card = Y.card := (Finset.card_biUnion hdisj).symm
            exact_mod_cast hnat.trans_le hY_card
          let C0 : ℝ := P.C_n * (B : ℝ)
          let K : ℝ := P.C_n * (B : ℝ) ^ P.n * (D : ℝ) ^ (k - 1)
          have hC0_pos : 0 < C0 := by positivity
          have hK_nn : 0 ≤ K := by positivity
          -- Cell size ratio < 1/2
          have hcell_ratio : C0 / (D : ℝ) ^ k < 1 / 2 := by
            have hDk : M ^ k * ((B : ℝ) ^ Pexp) ^ k ≤ (D : ℝ) ^ k := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (by positivity) hD_ge_real k
            have hBpk : (B : ℝ) ≤ ((B : ℝ) ^ Pexp) ^ k := by
              rw [← pow_mul]
              exact le_self_pow₀ hB1 (by nlinarith)
            calc C0 / (D : ℝ) ^ k
                ≤ (P.C_n * (B : ℝ)) / (M ^ k * ((B : ℝ) ^ Pexp) ^ k) :=
                  div_le_div_of_nonneg_left (le_of_lt hC0_pos) (by positivity) hDk
              _ ≤ (P.C_n * ((B : ℝ) ^ Pexp) ^ k) / (M ^ k * ((B : ℝ) ^ Pexp) ^ k) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hBpk (le_of_lt hCn_pos)) (by positivity)
              _ = P.C_n / M ^ k := by
                  have hne : ((B : ℝ) ^ Pexp) ^ k ≠ 0 := by positivity
                  field_simp [hne]
                  ring
              _ < 1 / 2 := hM_cell
          -- Every cell is strictly smaller than N
          have hcell_lt : ∀ i ∈ I, (cell i).card < N := by
            intro i hi
            have h1 : ((cell i).card : ℝ) ≤ (C0 / (D : ℝ) ^ k) * (N : ℝ) := by
              have hci := hcell_card i hi
              rw [hcard] at hci
              calc ((cell i).card : ℝ) ≤ P.C_n * (B : ℝ) * (N : ℝ) / (D : ℝ) ^ k := hci
                _ = (C0 / (D : ℝ) ^ k) * (N : ℝ) := by simp only [C0]; ring
            have h2 : ((cell i).card : ℝ) < (N : ℝ) :=
              calc ((cell i).card : ℝ)
                  ≤ (C0 / (D : ℝ) ^ k) * (N : ℝ) := h1
                _ < (1 / 2) * (N : ℝ) := mul_lt_mul_of_pos_right hcell_ratio hN_pos
                _ < (N : ℝ) := by linarith
            exact_mod_cast h2
          -- Lemma 3.1 + Proposition 3.2
          have hunion : (addEnergy A : ℝ) ≤ 8 * ((addEnergy Y : ℝ) + (addEnergy W : ℝ)) := by
            rw [hA_eq, Finset.union_comm]
            exact_mod_cast addEnergy_union_le Y W
          have hprop : (addEnergy Y : ℝ) ≤
              (1 + K) * (Y.card : ℝ) ^ 2 + K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) :=
            addEnergy_partition_cross_bound I cell hdisj K hK_nn hcross
          -- Bound the cellular sum using strong induction
          have hcell_sum : 8 * K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) ≤
              (1 / 2) * (H * (B : ℝ) ^ L_H * (N : ℝ) ^ β) := by
            have hih_sum : ∑ i ∈ I, (addEnergy (cell i) : ℝ) ≤
                H * (B : ℝ) ^ L_H * ∑ i ∈ I, ((cell i).card : ℝ) ^ β := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun i hi => ?_
              exact ihN (cell i).card (hcell_lt i hi) V hV (cell i)
                ((Finset.coe_subset.mpr (hcell_sub i hi)).trans hAV) rfl
            have hmax_sum : ∑ i ∈ I, ((cell i).card : ℝ) ^ β ≤
                (C0 * (N : ℝ) / (D : ℝ) ^ k) ^ (β - 1) * (N : ℝ) := by
              have h1 := sum_rpow_le_max_mul_sum I (fun i => ((cell i).card : ℝ))
                (C0 * (N : ℝ) / (D : ℝ) ^ k) β hβ_ge1
                (fun _ _ => Nat.cast_nonneg _)
                (fun i hi => by simpa [hcard, C0] using hcell_card i hi)
                (by positivity)
              exact h1.trans (mul_le_mul_of_nonneg_left hsum_cells (Real.rpow_nonneg (by positivity) _))
            -- Simplify the coefficient 8 * K^2 * (C0 / D^k)^(β - 1)
            have hcoeff : 8 * K ^ 2 * (C0 / (D : ℝ) ^ k) ^ (β - 1) ≤ 1 / 2 := by
              have hD_pow_eq : (D : ℝ) ^ (2 * (k - 1)) / ((D : ℝ) ^ k) ^ (β - 1) =
                  (D : ℝ) ^ (-(k : ℝ) * ε) := by
                have h1 : (D : ℝ) ^ (2 * (k - 1)) = (D : ℝ) ^ ((2 * ((k : ℝ) - 1))) := by
                  rw [← Real.rpow_natCast]
                  congr 1
                  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
                  push_cast
                  linarith
                have h2 : ((D : ℝ) ^ k) ^ (β - 1) = (D : ℝ) ^ ((k : ℝ) * (β - 1)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD_pos)]
                rw [h1, h2, ← Real.rpow_sub hD_pos]
                congr 1
                have hrel := exponent_mul_rel hk2
                change 2 * ((k : ℝ) - 1) - (k : ℝ) * (exponent k + ε - 1) = -(k : ℝ) * ε
                linarith
              have hK2 : K ^ 2 = P.C_n ^ 2 * (B : ℝ) ^ (2 * P.n) * (D : ℝ) ^ (2 * (k - 1)) := by
                simp only [K]
                ring
              have hC0_split : (C0 / (D : ℝ) ^ k) ^ (β - 1) =
                  C0 ^ (β - 1) / ((D : ℝ) ^ k) ^ (β - 1) :=
                Real.div_rpow (le_of_lt hC0_pos) (by positivity) _
              have hC0_pow : C0 ^ (β - 1) = P.C_n ^ (β - 1) * (B : ℝ) ^ (β - 1) :=
                Real.mul_rpow (le_of_lt hCn_pos) (le_of_lt hB_pos)
              have hCn_comb : P.C_n ^ 2 * P.C_n ^ (β - 1) = P.C_n ^ (β + 1) := by
                rw [← Real.rpow_natCast P.C_n 2, ← Real.rpow_add hCn_pos]
                congr 1; ring
              have hD_neg : (D : ℝ) ^ (-(k : ℝ) * ε) ≤
                  (M ^ ((k : ℝ) * ε) * (B : ℝ) ^ ((Pexp : ℝ) * (k : ℝ) * ε))⁻¹ := by
                have hpos_exp : 0 ≤ (k : ℝ) * ε := by positivity
                have hlow : M ^ ((k : ℝ) * ε) * (B : ℝ) ^ ((Pexp : ℝ) * (k : ℝ) * ε) ≤
                    (D : ℝ) ^ ((k : ℝ) * ε) := by
                  have h1 : (M * (B : ℝ) ^ Pexp) ^ ((k : ℝ) * ε) ≤ (D : ℝ) ^ ((k : ℝ) * ε) :=
                    Real.rpow_le_rpow (by positivity) hD_ge_real hpos_exp
                  rw [Real.mul_rpow (le_of_lt hM_pos) (by positivity),
                      ← Real.rpow_natCast (B : ℝ) Pexp,
                      ← Real.rpow_mul (le_of_lt hB_pos), ← mul_assoc] at h1
                  exact h1
                rw [show -(k : ℝ) * ε = -((k : ℝ) * ε) by ring, Real.rpow_neg (le_of_lt hD_pos)]
                exact inv_anti₀ (by positivity) hlow
              have hB_cancel : (B : ℝ) ^ (2 * P.n) * (B : ℝ) ^ (β - 1) *
                  ((B : ℝ) ^ ((Pexp : ℝ) * (k : ℝ) * ε))⁻¹ ≤ 1 := by
                have h1 : (B : ℝ) ^ (2 * P.n) * (B : ℝ) ^ (β - 1) =
                    (B : ℝ) ^ (2 * (P.n : ℝ) + (β - 1)) := by
                  rw [← Real.rpow_natCast (B : ℝ) (2 * P.n), ← Real.rpow_add hB_pos]
                  push_cast; rfl
                rw [h1, ← Real.rpow_neg (le_of_lt hB_pos), ← Real.rpow_add hB_pos]
                calc (B : ℝ) ^ (2 * (P.n : ℝ) + (β - 1) + -((Pexp : ℝ) * (k : ℝ) * ε))
                    ≤ (B : ℝ) ^ (0 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
                  _ = 1 := Real.rpow_zero _
              calc 8 * K ^ 2 * (C0 / (D : ℝ) ^ k) ^ (β - 1)
                  = 8 * (P.C_n ^ 2 * (B : ℝ) ^ (2 * P.n) * (D : ℝ) ^ (2 * (k - 1))) *
                      (P.C_n ^ (β - 1) * (B : ℝ) ^ (β - 1) / ((D : ℝ) ^ k) ^ (β - 1)) := by
                    rw [hK2, hC0_split, hC0_pow]
                _ = 8 * (P.C_n ^ 2 * P.C_n ^ (β - 1)) *
                      ((B : ℝ) ^ (2 * P.n) * (B : ℝ) ^ (β - 1)) *
                      ((D : ℝ) ^ (2 * (k - 1)) / ((D : ℝ) ^ k) ^ (β - 1)) := by ring
                _ = 8 * P.C_n ^ (β + 1) *
                      ((B : ℝ) ^ (2 * P.n) * (B : ℝ) ^ (β - 1)) *
                      (D : ℝ) ^ (-(k : ℝ) * ε) := by rw [hCn_comb, hD_pow_eq]
                _ ≤ 8 * P.C_n ^ (β + 1) *
                      ((B : ℝ) ^ (2 * P.n) * (B : ℝ) ^ (β - 1)) *
                      (M ^ ((k : ℝ) * ε) * (B : ℝ) ^ ((Pexp : ℝ) * (k : ℝ) * ε))⁻¹ :=
                    mul_le_mul_of_nonneg_left hD_neg (by positivity)
                _ = (8 * P.C_n ^ (β + 1) / M ^ ((k : ℝ) * ε)) *
                      ((B : ℝ) ^ (2 * P.n) * (B : ℝ) ^ (β - 1) *
                        ((B : ℝ) ^ ((Pexp : ℝ) * (k : ℝ) * ε))⁻¹) := by
                    rw [mul_inv]; ring
                _ ≤ (1 / 2) * 1 :=
                    mul_le_mul hM_coeff hB_cancel (by positivity) (by norm_num)
                _ = 1 / 2 := mul_one _
            have hN_split : (C0 * (N : ℝ) / (D : ℝ) ^ k) ^ (β - 1) * (N : ℝ) =
                (C0 / (D : ℝ) ^ k) ^ (β - 1) * (N : ℝ) ^ β := by
              rw [show C0 * (N : ℝ) / (D : ℝ) ^ k = (C0 / (D : ℝ) ^ k) * (N : ℝ) by ring,
                  Real.mul_rpow (by positivity) (le_of_lt hN_pos), mul_assoc,
                  ← Real.rpow_add_one (ne_of_gt hN_pos)]
              congr 2; ring
            calc 8 * K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ)
                ≤ 8 * K ^ 2 * (H * (B : ℝ) ^ L_H * ∑ i ∈ I, ((cell i).card : ℝ) ^ β) :=
                  mul_le_mul_of_nonneg_left hih_sum (by positivity)
              _ ≤ 8 * K ^ 2 * (H * (B : ℝ) ^ L_H *
                    ((C0 * (N : ℝ) / (D : ℝ) ^ k) ^ (β - 1) * (N : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hmax_sum (by positivity)) (by positivity)
              _ = (8 * K ^ 2 * (C0 / (D : ℝ) ^ k) ^ (β - 1)) * (H * (B : ℝ) ^ L_H * (N : ℝ) ^ β) := by
                  rw [hN_split]; ring
              _ ≤ (1 / 2) * (H * (B : ℝ) ^ L_H * (N : ℝ) ^ β) :=
                  mul_le_mul_of_nonneg_right hcoeff (by positivity)
          -- Bound the diagonal term
          have hdiag_bound : 8 * ((1 + K) * (Y.card : ℝ) ^ 2) ≤
              H_diag * (B : ℝ) ^ L_H * (N : ℝ) ^ β := by
            have hY2 : (Y.card : ℝ) ^ 2 ≤ (N : ℝ) ^ β := by
              calc (Y.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
                    exact_mod_cast Nat.pow_le_pow_left hY_card 2
                _ = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
                _ ≤ (N : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hN1 hβ_ge2
            have hK_le : 1 + K ≤ (1 + P.C_n * (M + 1) ^ (k - 1)) * (B : ℝ) ^ L_H := by
              have hDpow : (D : ℝ) ^ (k - 1) ≤ (M + 1) ^ (k - 1) * ((B : ℝ) ^ Pexp) ^ (k - 1) := by
                rw [← mul_pow]
                exact pow_le_pow_left₀ (le_of_lt hD_pos) hD_le_real (k - 1)
              have hBexp : (B : ℝ) ^ P.n * ((B : ℝ) ^ Pexp) ^ (k - 1) ≤ (B : ℝ) ^ L_H := by
                rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]
                apply Real.rpow_le_rpow_of_exponent_le hB1
                push_cast
                exact le_max_left _ _
              have h1BL : (1 : ℝ) ≤ (B : ℝ) ^ L_H := Real.one_le_rpow hB1 hL_H_nn
              calc 1 + K
                  ≤ 1 + P.C_n * (B : ℝ) ^ P.n * ((M + 1) ^ (k - 1) * ((B : ℝ) ^ Pexp) ^ (k - 1)) := by
                    simp only [K]; gcongr
                _ = 1 + P.C_n * (M + 1) ^ (k - 1) * ((B : ℝ) ^ P.n * ((B : ℝ) ^ Pexp) ^ (k - 1)) := by
                    ring
                _ ≤ (B : ℝ) ^ L_H + P.C_n * (M + 1) ^ (k - 1) * (B : ℝ) ^ L_H := by
                    gcongr
                _ = (1 + P.C_n * (M + 1) ^ (k - 1)) * (B : ℝ) ^ L_H := by ring
            calc 8 * ((1 + K) * (Y.card : ℝ) ^ 2)
                = 8 * (1 + K) * (Y.card : ℝ) ^ 2 := by ring
              _ ≤ 8 * ((1 + P.C_n * (M + 1) ^ (k - 1)) * (B : ℝ) ^ L_H) * (N : ℝ) ^ β :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hK_le (by norm_num)) hY2 (sq_nonneg _)
                    (by positivity)
              _ = H_diag * (B : ℝ) ^ L_H * (N : ℝ) ^ β := by simp only [H_diag]; ring
          -- Bound the wall term using induction on dimension
          have hwall_bound : 8 * (addEnergy W : ℝ) ≤ H_wall * (B : ℝ) ^ L_H * (N : ℝ) ^ β := by
            have hW_ind := ih_bound (B * D ^ P.wallPower) (Nat.mul_pos hB (pow_pos (by omega : 0<D) _)) V_W hVW W hW_in
            have hW_card : W.card ≤ N := by
              rw [← hcard]; exact Finset.card_le_card hW_sub
            have hW_pow : (W.card : ℝ) ^ (exponent (k - 1) + ε) ≤ (N : ℝ) ^ β := by
              calc (W.card : ℝ) ^ (exponent (k - 1) + ε)
                  ≤ (N : ℝ) ^ (exponent (k - 1) + ε) :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hW_card) (by linarith [exponent_ge_two (k - 1)])
                _ ≤ (N : ℝ) ^ β :=
                    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [exponent_mono (Nat.sub_le k 1)])
            have hBD_pow : ((B * D ^ P.wallPower : ℕ) : ℝ) ^ L' ≤
                (M + 1) ^ ((P.wallPower : ℝ) * L') * (B : ℝ) ^ L_H := by
              have hBD_le : ((B * D ^ P.wallPower : ℕ) : ℝ) ≤
                  (M + 1) ^ P.wallPower * (B : ℝ) ^ (1 + Pexp * P.wallPower) := by
                push_cast
                calc (B : ℝ) * (D : ℝ)^P.wallPower ≤
                    (B : ℝ) * (((M + 1) * (B : ℝ) ^ Pexp)^P.wallPower) := by
                      gcongr
                  _ = (M + 1) ^ P.wallPower * (B : ℝ) ^ (1 + Pexp * P.wallPower) := by
                    rw [mul_pow,←pow_mul,pow_add,pow_one];ring
              calc ((B * D ^ P.wallPower : ℕ) : ℝ) ^ L'
                  ≤ ((M + 1)^P.wallPower * (B : ℝ) ^ (1 + Pexp * P.wallPower)) ^ L' :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) hBD_le hL'_nn
                _ = (M + 1)^((P.wallPower : ℝ)*L') * (B : ℝ) ^ (L' * (1 + (Pexp : ℝ)*P.wallPower)) := by
                    rw [Real.mul_rpow (by positivity) (by positivity),
                      ←Real.rpow_natCast (M+1) P.wallPower,←Real.rpow_mul (by positivity),
                      ←Real.rpow_natCast (B : ℝ) (1+Pexp*P.wallPower),←Real.rpow_mul hB_pos.le]
                    push_cast;ring_nf
                _ ≤ (M + 1) ^ ((P.wallPower : ℝ)*L') * (B : ℝ) ^ L_H :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_right _ _)) (by positivity)
            calc 8 * (addEnergy W : ℝ)
                ≤ 8 * (C' * ((B * D ^ P.wallPower : ℕ) : ℝ) ^ L' * (W.card : ℝ) ^ (exponent (k - 1) + ε)) :=
                  mul_le_mul_of_nonneg_left hW_ind (by norm_num)
              _ ≤ 8 * (C' * ((M + 1) ^ ((P.wallPower : ℝ) * L') * (B : ℝ) ^ L_H) * (N : ℝ) ^ β) := by
                  gcongr
              _ = H_wall * (B : ℝ) ^ L_H * (N : ℝ) ^ β := by simp only [H_wall]; ring
          -- Combine all three bounds
          calc (addEnergy A : ℝ)
              ≤ 8 * ((addEnergy Y : ℝ) + (addEnergy W : ℝ)) := hunion
            _ ≤ 8 * ((1 + K) * (Y.card : ℝ) ^ 2 + K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) +
                  (addEnergy W : ℝ)) := by gcongr
            _ = 8 * ((1 + K) * (Y.card : ℝ) ^ 2) + 8 * (addEnergy W : ℝ) +
                  8 * K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) := by ring
            _ ≤ H_diag * (B : ℝ) ^ L_H * (N : ℝ) ^ β +
                  H_wall * (B : ℝ) ^ L_H * (N : ℝ) ^ β +
                  (1 / 2) * (H * (B : ℝ) ^ L_H * (N : ℝ) ^ β) := by linarith
            _ = H * (B : ℝ) ^ L_H * (N : ℝ) ^ β := by simp only [H]; ring
      -- Step B: Decompose a general variety V of dim ≤ k and deg ≤ B into ≤ B components
      refine ⟨max H C', max L_H L' + 4, lt_of_lt_of_le hH_pos (le_max_left _ _),
              by linarith [le_trans hL_H_nn (le_max_left L_H L')], ?_⟩
      intro B hB V hV A hAV
      have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
      obtain ⟨m, part, hm_le, hA_eq, hpart_sub, hpart_var⟩ := P.decompose_irred hk2 hB hV A hAV
      have hbi : (addEnergy A : ℝ) ≤ (m : ℝ) ^ 3 * ∑ j ∈ Finset.range m, (addEnergy (part j) : ℝ) := by
        rw [hA_eq]
        exact_mod_cast addEnergy_biUnion_range_le m part
      have hcomp : ∀ j ∈ Finset.range m,
          (addEnergy (part j) : ℝ) ≤ max H C' * (B : ℝ) ^ (max L_H L') * (A.card : ℝ) ^ β := by
        intro j hj
        have hcard_le : (part j).card ≤ A.card := Finset.card_le_card (hpart_sub j hj)
        rcases hpart_var j hj with ⟨W, hW, hsub⟩ | ⟨W, hW, hsub⟩
        · have h1 := ih_bound B hB W hW (part j) hsub
          have hpow : ((part j).card : ℝ) ^ (exponent (k - 1) + ε) ≤ (A.card : ℝ) ^ β := by
            calc ((part j).card : ℝ) ^ (exponent (k - 1) + ε)
                ≤ (A.card : ℝ) ^ (exponent (k - 1) + ε) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le)
                    (by linarith [exponent_ge_two (k - 1)])
              _ ≤ (A.card : ℝ) ^ β := by
                  by_cases h0 : A.card = 0
                  · simp [h0, Real.zero_rpow (by linarith [exponent_ge_two (k - 1)] : exponent (k - 1) + ε ≠ 0),
                          Real.zero_rpow (ne_of_gt hβ_pos)]
                  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero h0)
                      (by linarith [exponent_mono (Nat.sub_le k 1)])
          calc (addEnergy (part j) : ℝ)
              ≤ C' * (B : ℝ) ^ L' * ((part j).card : ℝ) ^ (exponent (k - 1) + ε) := h1
            _ ≤ max H C' * (B : ℝ) ^ (max L_H L') * (A.card : ℝ) ^ β :=
                mul_le_mul
                  (mul_le_mul (le_max_right _ _)
                    (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_right _ _))
                    (by positivity) (by positivity))
                  hpow (by positivity) (by positivity)
        · have h1 := hirred B hB (part j).card W hW (part j) hsub rfl
          have hpow : ((part j).card : ℝ) ^ β ≤ (A.card : ℝ) ^ β :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le) (le_of_lt hβ_pos)
          calc (addEnergy (part j) : ℝ)
              ≤ H * (B : ℝ) ^ L_H * ((part j).card : ℝ) ^ β := h1
            _ ≤ max H C' * (B : ℝ) ^ (max L_H L') * (A.card : ℝ) ^ β :=
                mul_le_mul
                  (mul_le_mul (le_max_left _ _)
                    (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_left _ _))
                    (by positivity) (by positivity))
                  hpow (by positivity) (by positivity)
      calc (addEnergy A : ℝ)
          ≤ (m : ℝ) ^ 3 * ∑ j ∈ Finset.range m, (addEnergy (part j) : ℝ) := hbi
        _ ≤ (m : ℝ) ^ 3 * ∑ _j ∈ Finset.range m,
              (max H C' * (B : ℝ) ^ (max L_H L') * (A.card : ℝ) ^ β) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcomp) (by positivity)
        _ = (m : ℝ) ^ 4 * (max H C' * (B : ℝ) ^ (max L_H L') * (A.card : ℝ) ^ β) := by
            simp [Finset.sum_const, Finset.card_range]; ring
        _ ≤ (B : ℝ) ^ 4 * (max H C' * (B : ℝ) ^ (max L_H L') * (A.card : ℝ) ^ β) := by
            gcongr
        _ = max H C' * ((B : ℝ) ^ (max L_H L') * (B : ℝ) ^ (4 : ℝ)) * (A.card : ℝ) ^ β := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = max H C' * (B : ℝ) ^ (max L_H L' + 4) * (A.card : ℝ) ^ β := by
            rw [← Real.rpow_add (by linarith : (0 : ℝ) < B)]

set_option maxHeartbeats 800000 in
/-- **Theorem 1.1, Part 2 (Logarithmic-loss bound for `k ≥ 3`)**:
For all `k ≥ 3` and `B ≥ 1`, there exist constants `C > 0` and `L ≥ 0` such that
for every variety `V` of dimension `≤ k` and degree `≤ B` without real lines,
and every finite subset `A ⊆ V`,
`E(A) ≤ C * |A|^(3 - 2/k) * (log (2 + |A|))^L`. -/
theorem thm_1_1_log (P : PartitioningInput G) :
    ∀ (k : ℕ), 3 ≤ k →
      ∀ (B : ℕ), 1 ≤ B →
        ∃ (C L : ℝ), 0 < C ∧ 0 ≤ L ∧
          ∀ (V : Set G), P.IsVariety k B V →
            ∀ (A : Finset G), (A : Set G) ⊆ V →
              (addEnergy A : ℝ) ≤ C * (A.card : ℝ) ^ (exponent k) * (Real.log (2 + A.card)) ^ L := by
  intro k hk3 B hB
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < B := by linarith
  have hCn_pos : 0 < P.C_n := P.hC_n_pos
  set a : ℝ := exponent k
  have ha_gt2 : 2 < a := exponent_gt_two_of_ge_three hk3
  have ha_ge1 : 1 ≤ a := by linarith
  have ha_le3 : a ≤ 3 := exponent_le_three k
  set g : ℝ := a - exponent (k - 1) with hg_def
  have hg_pos : 0 < g := sub_pos.mpr (exponent_pred_lt_of_ge_three hk3)
  -- Step 1: Apply Part 1 at dimension k - 1 with ε = g / 4
  obtain ⟨C_W, U, hCW_pos, hU_nn, hW_eps⟩ := thm_1_1_eps P (k - 1) (g / 4) (by linarith [hg_pos])
  -- Step 2: Choose δ > 0 with δ * T ≤ g / 4, δ * (k - 1) ≤ a - 2, and k * δ < 1 / 2
  let T : ℝ := (P.wallPower : ℝ)*U
  have hT_nn : 0≤T := by positivity
  let δ : ℝ := min (g / (4 * (T + 1))) (min ((a - 2) / ((k : ℝ))) (1 / (4 * (k : ℝ))))
  have hδ_pos : 0 < δ := by
    refine lt_min (by positivity) (lt_min ?_ (by positivity))
    exact div_pos (by linarith [ha_gt2]) hk_pos
  have hδU : δ * T ≤ g / 4 := by
    have h1 : δ ≤ g / (4 * (T + 1)) := min_le_left _ _
    have h2 : δ * T ≤ δ * (T + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
    have h3 : δ * (T + 1) ≤ g / 4 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ T + 1)
      have hne : T + 1 ≠ 0 := by linarith
      calc δ * (T + 1) ≤ g / (4 * (T + 1)) * (T + 1) := this
        _ = g / 4 := by field_simp [hne]; ring
    linarith
  have hδk1 : δ * ((k - 1 : ℕ) : ℝ) ≤ a - 2 := by
    have h1 : δ ≤ (a - 2) / (k : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    calc δ * ((k - 1 : ℕ) : ℝ) ≤ δ * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk1_le (le_of_lt hδ_pos)
      _ ≤ (a - 2) / (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt hk_pos)
      _ = a - 2 := div_mul_cancel₀ _ (ne_of_gt hk_pos)
  have hkδ_lt : (k : ℝ) * δ < 1 / 2 := by
    have h1 : δ ≤ 1 / (4 * (k : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    calc (k : ℝ) * δ ≤ (k : ℝ) * (1 / (4 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hk_pos)
      _ = 1 / 4 := by field_simp [ne_of_gt hk_pos]; ring
      _ < 1 / 2 := by norm_num
  -- Step 3: Set ξ = 1 - k * δ / 2 ∈ (0, 1) and choose L ≥ 0 BEFORE H!
  set C0 : ℝ := P.C_n * (B : ℝ)
  have hC0_pos : 0 < C0 := by positivity
  set ξ : ℝ := 1 - (k : ℝ) * δ / 2 with hξ_def
  have hξ_pos : 0 < ξ := by rw [hξ_def]; linarith
  have hξ_lt1 : ξ < 1 := by rw [hξ_def]; linarith [mul_pos hk_pos hδ_pos]
  let coeff0 : ℝ := 8 * P.C_n ^ 2 * (B : ℝ) ^ (2 * P.n) * C0 ^ (a - 1)
  have hcoeff0_pos : 0 < coeff0 := by positivity
  obtain ⟨L, hL_nn, hL_small⟩ :=
    exists_nonneg_rpow_le hξ_pos hξ_lt1 (by positivity : 0 < 1 / (2 * coeff0))
  have hL_coeff : coeff0 * ξ ^ L ≤ 1 / 2 := by
    calc coeff0 * ξ ^ L ≤ coeff0 * (1 / (2 * coeff0)) :=
          mul_le_mul_of_nonneg_left hL_small (le_of_lt hcoeff0_pos)
      _ = 1 / 2 := by field_simp [ne_of_gt hcoeff0_pos]; ring
  -- Helper: log(2 + N) ≥ 1 for all N ≥ 1 (since exp(1) < 3 ≤ 2 + N)
  have hlog_ge_one : ∀ N : ℕ, 1 ≤ N → 1 ≤ Real.log (2 + (N : ℝ)) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  -- Step 4: Choose threshold N_0 ≥ 2 large enough for D ≥ 4B, D ≤ 2N^δ, and log contraction
  let t1 : ℝ := (4 * (B : ℝ)) ^ (1 / δ)
  let t2 : ℝ := (2 + C0) ^ (2 / ((k : ℝ) * δ))
  let N0 : ℕ := max 2 (Nat.ceil (max t1 t2))
  have hN0_ge2 : 2 ≤ N0 := le_max_left _ _
  have hN0_δ : ∀ N : ℕ, N0 ≤ N → 4 * (B : ℝ) ≤ (N : ℝ) ^ δ := by
    intro N hN
    have ht1_le : t1 ≤ (N : ℝ) :=
      (le_max_left t1 t2).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hN))
    have h1 := Real.rpow_le_rpow (by positivity) ht1_le (le_of_lt hδ_pos)
    have h2 : t1 ^ δ = 4 * (B : ℝ) := by
      change ((4 * (B : ℝ)) ^ (1 / δ)) ^ δ = 4 * (B : ℝ)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hδ_pos), Real.rpow_one]
    rwa [h2] at h1
  have hN0_log : ∀ N : ℕ, N0 ≤ N → 2 + C0 ≤ (N : ℝ) ^ ((k : ℝ) * δ / 2) := by
    intro N hN
    have ht2_le : t2 ≤ (N : ℝ) :=
      (le_max_right t1 t2).trans ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hN))
    have h1 := Real.rpow_le_rpow (by positivity) ht2_le (by positivity : 0 ≤ (k : ℝ) * δ / 2)
    have h2 : t2 ^ ((k : ℝ) * δ / 2) = 2 + C0 := by
      change ((2 + C0) ^ (2 / ((k : ℝ) * δ))) ^ ((k : ℝ) * δ / 2) = 2 + C0
      rw [← Real.rpow_mul (by positivity)]
      have hne : (k : ℝ) * δ ≠ 0 := by positivity
      have : (2 / ((k : ℝ) * δ)) * ((k : ℝ) * δ / 2) = 1 := by field_simp [hne]
      rw [this, Real.rpow_one]
    rwa [h2] at h1
  -- Step 5: Choose induction constant H large enough for small range + diagonal + wall
  let H_diag : ℝ := 8 * (1 + P.C_n * (B : ℝ) ^ P.n * (2 : ℝ) ^ (k - 1))
  let H_wall : ℝ := 8 * C_W * (B : ℝ) ^ U * (2 : ℝ) ^ T
  let H_small : ℝ := (N0 : ℝ) ^ 3
  let H : ℝ := max H_small (2 * (H_diag + H_wall))
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity : 0 < H_small) (le_max_left _ _)
  -- Step 6: Strong induction on N for irreducible varieties of dimension k and degree ≤ B
  have hirred : ∀ (N : ℕ) (V : Set G), P.IsIrredVariety k B V →
      ∀ (A : Finset G), (A : Set G) ⊆ V → A.card = N →
        (addEnergy A : ℝ) ≤ H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L := by
    intro N
    induction N using Nat.strongRecOn with
    | ind N ihN =>
      intro V hV A hAV hcard
      by_cases hN0 : N = 0
      · subst hN0
        have hAempty : A = ∅ := Finset.card_eq_zero.mp hcard
        simp [hAempty, addEnergy_empty, Real.zero_rpow (by linarith : a ≠ 0)]
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have hlog1 : 1 ≤ Real.log (2 + (N : ℝ)) := hlog_ge_one N (Nat.pos_of_ne_zero hN0)
      have hlogL_ge1 : 1 ≤ (Real.log (2 + (N : ℝ))) ^ L := Real.one_le_rpow hlog1 hL_nn
      -- Small range: N < N0
      by_cases hsmall : N < N0
      · have hE : (addEnergy A : ℝ) ≤ (N : ℝ) ^ 3 := by
          rw [← hcard]; exact_mod_cast addEnergy_le_card_cube A
        have hN_le : (N : ℝ) ^ 3 ≤ H_small * (N : ℝ) ^ a := by
          have h1 : (N : ℝ) ^ 3 ≤ (N0 : ℝ) ^ 3 := by
            exact_mod_cast Nat.pow_le_pow_left (le_of_lt hsmall) 3
          have h2 : (1 : ℝ) ≤ (N : ℝ) ^ a := Real.one_le_rpow hN1 (by linarith)
          simp only [H_small]; nlinarith
        calc (addEnergy A : ℝ)
            ≤ H_small * (N : ℝ) ^ a := hE.trans hN_le
          _ ≤ H * (N : ℝ) ^ a * 1 :=
              by simpa using mul_le_mul_of_nonneg_right (le_max_left H_small _) (by positivity)
          _ ≤ H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L :=
              mul_le_mul_of_nonneg_left hlogL_ge1 (by positivity)
      -- Large range: N ≥ N0
      have hN_ge : N0 ≤ N := Nat.le_of_not_lt hsmall
      have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN0_ge2.trans hN_ge
      have hNδ_ge : 4 * (B : ℝ) ≤ (N : ℝ) ^ δ := hN0_δ N hN_ge
      -- Choose D = ⌈N^δ⌉
      let D : ℕ := Nat.ceil ((N : ℝ) ^ δ)
      have hD_ge_Nδ : (N : ℝ) ^ δ ≤ (D : ℝ) := Nat.le_ceil _
      have hD_le_2Nδ : (D : ℝ) ≤ 2 * (N : ℝ) ^ δ := by
        have hlt : (D : ℝ) < (N : ℝ) ^ δ + 1 := Nat.ceil_lt_add_one (by positivity)
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := by linarith
        linarith
      have hD_ge_4B : 4 * B ≤ D := by
        exact_mod_cast hNδ_ge.trans hD_ge_Nδ
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      -- Apply partitioning
      obtain ⟨W, I, cell, V_W, hA_eq, hW_sub, hcell_sub, hdisj, hcell_card, hcross, hVW, hW_in⟩ :=
        P.partition hk2 hB hD_ge_4B hV A hAV
      let Y := I.biUnion cell
      have hY_card : Y.card ≤ N := by
        rw [← hcard]
        refine Finset.card_le_card ?_
        intro x hx; rw [hA_eq]; exact Finset.mem_union_right _ hx
      have hsum_cells : ∑ i ∈ I, ((cell i).card : ℝ) ≤ (N : ℝ) := by
        have hnat : ∑ i ∈ I, (cell i).card = Y.card := (Finset.card_biUnion hdisj).symm
        exact_mod_cast hnat.trans_le hY_card
      let K : ℝ := P.C_n * (B : ℝ) ^ P.n * (D : ℝ) ^ (k - 1)
      have hK_nn : 0 ≤ K := by positivity
      -- Key cell inequality: 2 + N_i ≤ (2 + N)^ξ, which gives both log contraction and N_i < N!
      have h2Ni_le : ∀ i ∈ I, 2 + ((cell i).card : ℝ) ≤ (2 + (N : ℝ)) ^ ξ := by
        intro i hi
        have hNi : ((cell i).card : ℝ) ≤ C0 * (N : ℝ) ^ (1 - (k : ℝ) * δ) := by
          have h1 : ((cell i).card : ℝ) ≤ C0 * (N : ℝ) / (D : ℝ) ^ k := by
            simpa [hcard, C0] using hcell_card i hi
          have hDk : (N : ℝ) ^ ((k : ℝ) * δ) ≤ (D : ℝ) ^ k := by
            rw [← Real.rpow_natCast (D : ℝ) k,
                show (k : ℝ) * δ = δ * (k : ℝ) by ring,
                Real.rpow_mul (le_of_lt hN_pos)]
            exact Real.rpow_le_rpow (by positivity) hD_ge_Nδ (le_of_lt hk_pos)
          calc ((cell i).card : ℝ)
              ≤ C0 * (N : ℝ) / (N : ℝ) ^ ((k : ℝ) * δ) :=
                h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hDk)
            _ = C0 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((k : ℝ) * δ)) := by rw [Real.rpow_one]; ring
            _ = C0 * (N : ℝ) ^ (1 - (k : ℝ) * δ) := by rw [← Real.rpow_sub hN_pos]
        have hN_1kd_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - (k : ℝ) * δ) :=
          Real.one_le_rpow hN1 (by linarith)
        have h2C0 : 2 + C0 ≤ (N : ℝ) ^ ((k : ℝ) * δ / 2) := hN0_log N hN_ge
        calc 2 + ((cell i).card : ℝ)
            ≤ 2 * (N : ℝ) ^ (1 - (k : ℝ) * δ) + C0 * (N : ℝ) ^ (1 - (k : ℝ) * δ) := by linarith
          _ = (2 + C0) * (N : ℝ) ^ (1 - (k : ℝ) * δ) := by ring
          _ ≤ (N : ℝ) ^ ((k : ℝ) * δ / 2) * (N : ℝ) ^ (1 - (k : ℝ) * δ) :=
              mul_le_mul_of_nonneg_right h2C0 (by positivity)
          _ = (N : ℝ) ^ ξ := by
              rw [← Real.rpow_add hN_pos]; congr 1; simp only [ξ]; ring
          _ ≤ (2 + (N : ℝ)) ^ ξ :=
              Real.rpow_le_rpow (le_of_lt hN_pos) (by linarith) (le_of_lt hξ_pos)
      have hcell_lt : ∀ i ∈ I, (cell i).card < N := by
        intro i hi
        have hNi : ((cell i).card : ℝ) ≤ C0 * (N : ℝ) ^ (1 - (k : ℝ) * δ) := by
          have h1 : ((cell i).card : ℝ) ≤ C0 * (N : ℝ) / (D : ℝ) ^ k := by
            simpa [hcard, C0] using hcell_card i hi
          have hDk : (N : ℝ) ^ ((k : ℝ) * δ) ≤ (D : ℝ) ^ k := by
            rw [← Real.rpow_natCast (D : ℝ) k,
                show (k : ℝ) * δ = δ * (k : ℝ) by ring,
                Real.rpow_mul (le_of_lt hN_pos)]
            exact Real.rpow_le_rpow (by positivity) hD_ge_Nδ (le_of_lt hk_pos)
          calc ((cell i).card : ℝ)
              ≤ C0 * (N : ℝ) / (N : ℝ) ^ ((k : ℝ) * δ) :=
                h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hDk)
            _ = C0 * ((N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((k : ℝ) * δ)) := by rw [Real.rpow_one]; ring
            _ = C0 * (N : ℝ) ^ (1 - (k : ℝ) * δ) := by rw [← Real.rpow_sub hN_pos]
        have h2C0 : C0 < (N : ℝ) ^ ((k : ℝ) * δ / 2) := by linarith [hN0_log N hN_ge]
        have hlt_real : ((cell i).card : ℝ) < (N : ℝ) := by
          calc ((cell i).card : ℝ)
              ≤ C0 * (N : ℝ) ^ (1 - (k : ℝ) * δ) := hNi
            _ < (N : ℝ) ^ ((k : ℝ) * δ / 2) * (N : ℝ) ^ (1 - (k : ℝ) * δ) :=
                mul_lt_mul_of_pos_right h2C0 (by positivity)
            _ = (N : ℝ) ^ ξ := by rw [← Real.rpow_add hN_pos]; congr 1; simp only [ξ]; ring
            _ < (N : ℝ) ^ (1 : ℝ) :=
                Real.rpow_lt_rpow_of_exponent_lt (by linarith) hξ_lt1
            _ = (N : ℝ) := Real.rpow_one _
        exact_mod_cast hlt_real
      have hlog_contract : ∀ i ∈ I,
          Real.log (2 + ((cell i).card : ℝ)) ≤ ξ * Real.log (2 + (N : ℝ)) := by
        intro i hi
        calc Real.log (2 + ((cell i).card : ℝ))
            ≤ Real.log ((2 + (N : ℝ)) ^ ξ) :=
              Real.log_le_log (by positivity) (h2Ni_le i hi)
          _ = ξ * Real.log (2 + (N : ℝ)) := Real.log_rpow (by positivity) ξ
      -- Lemma 3.1 + Proposition 3.2
      have hunion : (addEnergy A : ℝ) ≤ 8 * ((addEnergy Y : ℝ) + (addEnergy W : ℝ)) := by
        rw [hA_eq, Finset.union_comm]; exact_mod_cast addEnergy_union_le Y W
      have hprop : (addEnergy Y : ℝ) ≤
          (1 + K) * (Y.card : ℝ) ^ 2 + K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) :=
        addEnergy_partition_cross_bound I cell hdisj K hK_nn hcross
      -- Cellular term with EXACT cancellation 2(k - 1) - k(a - 1) = 0
      have hcell_sum : 8 * K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) ≤
          (1 / 2) * (H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L) := by
        have hih_sum : ∑ i ∈ I, (addEnergy (cell i) : ℝ) ≤
            H * (ξ * Real.log (2 + (N : ℝ))) ^ L * ∑ i ∈ I, ((cell i).card : ℝ) ^ a := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 := ihN (cell i).card (hcell_lt i hi) V hV (cell i)
            ((Finset.coe_subset.mpr (hcell_sub i hi)).trans hAV) rfl
          have hlog_pow : (Real.log (2 + ((cell i).card : ℝ))) ^ L ≤
              (ξ * Real.log (2 + (N : ℝ))) ^ L :=
            Real.rpow_le_rpow
              (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (cell i).card]))
              (hlog_contract i hi) hL_nn
          calc (addEnergy (cell i) : ℝ)
              ≤ H * ((cell i).card : ℝ) ^ a * (Real.log (2 + ((cell i).card : ℝ))) ^ L := h1
            _ ≤ H * ((cell i).card : ℝ) ^ a * (ξ * Real.log (2 + (N : ℝ))) ^ L :=
                mul_le_mul_of_nonneg_left hlog_pow (by positivity)
            _ = H * (ξ * Real.log (2 + (N : ℝ))) ^ L * ((cell i).card : ℝ) ^ a := by ring
        have hmax_sum : ∑ i ∈ I, ((cell i).card : ℝ) ^ a ≤
            (C0 / (D : ℝ) ^ k) ^ (a - 1) * (N : ℝ) ^ a := by
          have h1 := sum_rpow_le_max_mul_sum I (fun i => ((cell i).card : ℝ))
            (C0 * (N : ℝ) / (D : ℝ) ^ k) a ha_ge1
            (fun _ _ => Nat.cast_nonneg _)
            (fun i hi => by simpa [hcard, C0] using hcell_card i hi)
            (by positivity)
          have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_cells (Real.rpow_nonneg (by positivity) _))
          have hsplit : (C0 * (N : ℝ) / (D : ℝ) ^ k) ^ (a - 1) * (N : ℝ) =
              (C0 / (D : ℝ) ^ k) ^ (a - 1) * (N : ℝ) ^ a := by
            rw [show C0 * (N : ℝ) / (D : ℝ) ^ k = (C0 / (D : ℝ) ^ k) * (N : ℝ) by ring,
                Real.mul_rpow (by positivity) (le_of_lt hN_pos), mul_assoc,
                ← Real.rpow_add_one (ne_of_gt hN_pos)]
            congr 2; ring
          rwa [hsplit] at h2
        have hD_cancel : 8 * K ^ 2 * (C0 / (D : ℝ) ^ k) ^ (a - 1) = coeff0 := by
          have hD_pow_eq : (D : ℝ) ^ (2 * (k - 1)) / ((D : ℝ) ^ k) ^ (a - 1) = 1 := by
            have h1 : (D : ℝ) ^ (2 * (k - 1)) = (D : ℝ) ^ (2 * ((k : ℝ) - 1)) := by
              rw [← Real.rpow_natCast]
              congr 1
              have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
              push_cast; linarith
            have h2 : ((D : ℝ) ^ k) ^ (a - 1) = (D : ℝ) ^ ((k : ℝ) * (a - 1)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hD_pos)]
            rw [h1, h2, ← Real.rpow_sub hD_pos, exponent_cancel_rel hk2, Real.rpow_zero]
          have hK2 : K ^ 2 = P.C_n ^ 2 * (B : ℝ) ^ (2 * P.n) * (D : ℝ) ^ (2 * (k - 1)) := by
            simp only [K]; ring
          calc 8 * K ^ 2 * (C0 / (D : ℝ) ^ k) ^ (a - 1)
              = 8 * (P.C_n ^ 2 * (B : ℝ) ^ (2 * P.n) * (D : ℝ) ^ (2 * (k - 1))) *
                  (C0 ^ (a - 1) / ((D : ℝ) ^ k) ^ (a - 1)) := by
                rw [hK2, Real.div_rpow (le_of_lt hC0_pos) (by positivity)]
            _ = coeff0 * ((D : ℝ) ^ (2 * (k - 1)) / ((D : ℝ) ^ k) ^ (a - 1)) := by
                simp only [coeff0]; ring
            _ = coeff0 := by rw [hD_pow_eq, mul_one]
        calc 8 * K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ)
            ≤ 8 * K ^ 2 * (H * (ξ * Real.log (2 + (N : ℝ))) ^ L *
                ((C0 / (D : ℝ) ^ k) ^ (a - 1) * (N : ℝ) ^ a)) :=
              mul_le_mul_of_nonneg_left
                (hih_sum.trans (mul_le_mul_of_nonneg_left hmax_sum (by positivity))) (by positivity)
          _ = (8 * K ^ 2 * (C0 / (D : ℝ) ^ k) ^ (a - 1)) * ξ ^ L *
                (H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L) := by
              rw [Real.mul_rpow (le_of_lt hξ_pos) (by linarith)]; ring
          _ = (coeff0 * ξ ^ L) * (H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L) := by
              rw [hD_cancel]
          _ ≤ (1 / 2) * (H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L) :=
              mul_le_mul_of_nonneg_right hL_coeff (by positivity)
      -- Diagonal term: 8 (1 + K) N² ≤ H_diag * N^a ≤ H_diag * N^a * (log(2+N))^L
      have hdiag_bound : 8 * ((1 + K) * (Y.card : ℝ) ^ 2) ≤
          H_diag * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L := by
        have hY2 : (Y.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hY_card 2
        have hDpow : (D : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ (δ * ((k - 1 : ℕ) : ℝ)) := by
          calc (D : ℝ) ^ (k - 1) ≤ (2 * (N : ℝ) ^ δ) ^ (k - 1) :=
                pow_le_pow_left₀ (le_of_lt hD_pos) hD_le_2Nδ (k - 1)
            _ = (2 : ℝ) ^ (k - 1) * ((N : ℝ) ^ δ) ^ (k - 1) := by rw [mul_pow]
            _ = (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ (δ * ((k - 1 : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast ((N : ℝ) ^ δ) (k - 1), ← Real.rpow_mul (le_of_lt hN_pos)]
        have hN_diag : (N : ℝ) ^ (δ * ((k - 1 : ℕ) : ℝ)) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ a := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
        have hN2_le_Na : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ a := by
          rw [← Real.rpow_natCast (N : ℝ) 2]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (le_of_lt ha_gt2)
        have h1 : 8 * ((1 + K) * (Y.card : ℝ) ^ 2) ≤ H_diag * (N : ℝ) ^ a := by
          calc 8 * ((1 + K) * (Y.card : ℝ) ^ 2)
              ≤ 8 * ((1 + P.C_n * (B : ℝ) ^ P.n *
                  ((2 : ℝ) ^ (k - 1) * (N : ℝ) ^ (δ * ((k - 1 : ℕ) : ℝ)))) * (N : ℝ) ^ 2) := by
                simp only [K]; gcongr
            _ = 8 * (N : ℝ) ^ 2 +
                  8 * P.C_n * (B : ℝ) ^ P.n * (2 : ℝ) ^ (k - 1) *
                    ((N : ℝ) ^ (δ * ((k - 1 : ℕ) : ℝ)) * (N : ℝ) ^ 2) := by ring
            _ ≤ 8 * (N : ℝ) ^ a +
                  8 * P.C_n * (B : ℝ) ^ P.n * (2 : ℝ) ^ (k - 1) * (N : ℝ) ^ a := by gcongr
            _ = H_diag * (N : ℝ) ^ a := by simp only [H_diag]; ring
        calc 8 * ((1 + K) * (Y.card : ℝ) ^ 2)
            ≤ H_diag * (N : ℝ) ^ a * 1 := by simpa using h1
          _ ≤ H_diag * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L :=
              mul_le_mul_of_nonneg_left hlogL_ge1 (by positivity)
      -- Wall term: 8 E(W) ≤ H_wall * N^(a - g/2) ≤ H_wall * N^a * (log(2+N))^L
      have hwall_bound : 8 * (addEnergy W : ℝ) ≤
          H_wall * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L := by
        have hW_ind := hW_eps (B * D ^ P.wallPower) (Nat.mul_pos hB (pow_pos (by omega : 0<D) _)) V_W hVW W hW_in
        have hW_card : W.card ≤ N := by rw [← hcard]; exact Finset.card_le_card hW_sub
        have hexp_eq : exponent (k - 1) + g / 4 = a - 3 * g / 4 := by simp only [g]; ring
        have hW_pow : (W.card : ℝ) ^ (exponent (k - 1) + g / 4) ≤ (N : ℝ) ^ (a - 3 * g / 4) := by
          rw [hexp_eq]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hW_card)
            (by linarith [exponent_ge_two (k - 1)])
        have hD_U : (D : ℝ) ^ T ≤ (2 : ℝ) ^ T * (N : ℝ) ^ (δ * T) := by
          calc (D : ℝ) ^ T ≤ (2 * (N : ℝ) ^ δ) ^ T :=
                Real.rpow_le_rpow (le_of_lt hD_pos) hD_le_2Nδ hT_nn
            _ = (2 : ℝ) ^ T * ((N : ℝ) ^ δ) ^ T := Real.mul_rpow (by norm_num) (by positivity)
            _ = (2 : ℝ) ^ T * (N : ℝ) ^ (δ * T) := by rw [← Real.rpow_mul (le_of_lt hN_pos)]
        have hN_wall : (N : ℝ) ^ (δ * T) * (N : ℝ) ^ (a - 3 * g / 4) ≤ (N : ℝ) ^ a := by
          rw [← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have h1 : 8 * (addEnergy W : ℝ) ≤ H_wall * (N : ℝ) ^ a := by
          calc 8 * (addEnergy W : ℝ)
              ≤ 8 * (C_W * ((B * D ^ P.wallPower : ℕ) : ℝ) ^ U * (W.card : ℝ) ^ (exponent (k - 1) + g / 4)) :=
                mul_le_mul_of_nonneg_left hW_ind (by norm_num)
            _ = 8 * C_W * (B : ℝ) ^ U * (D : ℝ) ^ T *
                  (W.card : ℝ) ^ (exponent (k - 1) + g / 4) := by
                push_cast
                rw [Real.mul_rpow hB_pos.le (by positivity),←Real.rpow_natCast (D : ℝ) P.wallPower,←Real.rpow_mul hD_pos.le]
                dsimp [T];ring
            _ ≤ 8 * C_W * (B : ℝ) ^ U * ((2 : ℝ) ^ T * (N : ℝ) ^ (δ * T)) *
                  (N : ℝ) ^ (a - 3 * g / 4) := by gcongr
            _ = H_wall * ((N : ℝ) ^ (δ * T) * (N : ℝ) ^ (a - 3 * g / 4)) := by
                simp only [H_wall]; ring
            _ ≤ H_wall * (N : ℝ) ^ a := mul_le_mul_of_nonneg_left hN_wall (by positivity)
        calc 8 * (addEnergy W : ℝ)
            ≤ H_wall * (N : ℝ) ^ a * 1 := by simpa using h1
          _ ≤ H_wall * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L :=
              mul_le_mul_of_nonneg_left hlogL_ge1 (by positivity)
      -- Combine all three terms
      have hH_ge : 2 * (H_diag + H_wall) ≤ H := le_max_right _ _
      calc (addEnergy A : ℝ)
          ≤ 8 * ((addEnergy Y : ℝ) + (addEnergy W : ℝ)) := hunion
        _ ≤ 8 * ((1 + K) * (Y.card : ℝ) ^ 2 + K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) +
              (addEnergy W : ℝ)) := by gcongr
        _ = 8 * ((1 + K) * (Y.card : ℝ) ^ 2) + 8 * (addEnergy W : ℝ) +
              8 * K ^ 2 * ∑ i ∈ I, (addEnergy (cell i) : ℝ) := by ring
        _ ≤ (H_diag + H_wall) * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L +
              (1 / 2) * (H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L) := by linarith
        _ ≤ (1 / 2) * (H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L) +
              (1 / 2) * (H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L) := by
            have hhalf : H_diag + H_wall ≤ (1 / 2) * H := by linarith
            have hmul := mul_le_mul_of_nonneg_right hhalf
              (show 0 ≤ (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L by positivity)
            linarith
        _ = H * (N : ℝ) ^ a * (Real.log (2 + (N : ℝ))) ^ L := by ring
  -- Step 7: Decompose a general variety V of dim ≤ k and deg ≤ B into ≤ B components
  let C_low : ℝ := C_W * (B : ℝ) ^ U
  let C_tot : ℝ := (B : ℝ) ^ 4 * max H C_low
  refine ⟨C_tot, L, by positivity, hL_nn, ?_⟩
  intro V hV A hAV
  by_cases hA0 : A.card = 0
  · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
    simp [hAe, addEnergy_empty, Real.zero_rpow (by linarith : a ≠ 0)]
  have hlogL_ge1 : 1 ≤ (Real.log (2 + (A.card : ℝ))) ^ L :=
    Real.one_le_rpow (hlog_ge_one A.card (Nat.pos_of_ne_zero hA0)) hL_nn
  obtain ⟨m, part, hm_le, hA_eq, hpart_sub, hpart_var⟩ := P.decompose_irred hk2 hB hV A hAV
  have hbi : (addEnergy A : ℝ) ≤ (m : ℝ) ^ 3 * ∑ j ∈ Finset.range m, (addEnergy (part j) : ℝ) := by
    rw [hA_eq]; exact_mod_cast addEnergy_biUnion_range_le m part
  have hcomp : ∀ j ∈ Finset.range m,
      (addEnergy (part j) : ℝ) ≤
        max H C_low * (A.card : ℝ) ^ a * (Real.log (2 + (A.card : ℝ))) ^ L := by
    intro j hj
    have hcard_le : (part j).card ≤ A.card := Finset.card_le_card (hpart_sub j hj)
    rcases hpart_var j hj with ⟨W, hW, hsub⟩ | ⟨W, hW, hsub⟩
    · have h1 := hW_eps B hB W hW (part j) hsub
      have hpow : ((part j).card : ℝ) ^ (exponent (k - 1) + g / 4) ≤ (A.card : ℝ) ^ a := by
        calc ((part j).card : ℝ) ^ (exponent (k - 1) + g / 4)
            ≤ (A.card : ℝ) ^ (exponent (k - 1) + g / 4) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le)
                (by linarith [exponent_ge_two (k - 1)])
          _ ≤ (A.card : ℝ) ^ a :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hA0)
                (by simp only [g]; linarith)
      calc (addEnergy (part j) : ℝ)
          ≤ C_low * ((part j).card : ℝ) ^ (exponent (k - 1) + g / 4) := h1
        _ ≤ max H C_low * (A.card : ℝ) ^ a * 1 := by
            simp only [mul_one]
            exact mul_le_mul (le_max_right _ _) hpow (by positivity) (by positivity)
        _ ≤ max H C_low * (A.card : ℝ) ^ a * (Real.log (2 + (A.card : ℝ))) ^ L :=
            mul_le_mul_of_nonneg_left hlogL_ge1 (by positivity)
    · have h1 := hirred (part j).card W hW (part j) hsub rfl
      have hlog_mono : (Real.log (2 + ((part j).card : ℝ))) ^ L ≤
          (Real.log (2 + (A.card : ℝ))) ^ L :=
        Real.rpow_le_rpow
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (part j).card]))
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hcard_le 2))
          hL_nn
      have hpow : ((part j).card : ℝ) ^ a ≤ (A.card : ℝ) ^ a :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard_le) (by linarith)
      calc (addEnergy (part j) : ℝ)
          ≤ H * ((part j).card : ℝ) ^ a * (Real.log (2 + ((part j).card : ℝ))) ^ L := h1
        _ ≤ max H C_low * (A.card : ℝ) ^ a * (Real.log (2 + (A.card : ℝ))) ^ L := by
            exact mul_le_mul
              (mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity))
              hlog_mono
              (Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (part j).card])) _)
              (by positivity)
  calc (addEnergy A : ℝ)
      ≤ (m : ℝ) ^ 3 * ∑ j ∈ Finset.range m, (addEnergy (part j) : ℝ) := hbi
    _ ≤ (m : ℝ) ^ 3 * ∑ _j ∈ Finset.range m,
          (max H C_low * (A.card : ℝ) ^ a * (Real.log (2 + (A.card : ℝ))) ^ L) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcomp) (by positivity)
    _ = (m : ℝ) ^ 4 * (max H C_low * (A.card : ℝ) ^ a * (Real.log (2 + (A.card : ℝ))) ^ L) := by
        simp [Finset.sum_const, Finset.card_range]; ring
    _ ≤ (B : ℝ) ^ 4 * (max H C_low * (A.card : ℝ) ^ a * (Real.log (2 + (A.card : ℝ))) ^ L) := by
        gcongr
    _ = C_tot * (A.card : ℝ) ^ a * (Real.log (2 + (A.card : ℝ))) ^ L := by
        simp only [C_tot]; ring

end R163.PolyWall
