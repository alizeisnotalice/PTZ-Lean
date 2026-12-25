import Mathlib
import R369.Basic

/-!
# R369: Section 3 — Gaussian Upper Bounds

Formalizes Section 3 of Peng–Tang–Zheng:
- Gamma-quotient formulas for `E‖G_d‖`:
  - `expectedNormReal d = √2 * Γ((d + 1)/2) / Γ(d/2)`
  - `expectedNormComplex d = Γ(d + 1/2) / Γ(d)`
- Exact `d = 1` evaluations: `expectedNormReal 1 = √(2/π) = cReal`,
  `expectedNormComplex 1 = √π / 2 = cComplex`.
- Mean modulus of the first coordinate of a uniform unit vector:
  `μReal d = cReal / expectedNormReal d`, `μComplex d = cComplex / expectedNormComplex d`.
- Universal comparison `K_{p,q} ≤ K_F` whenever `E‖G_d‖ ≤ √d`.
- Exact permutation-averaging identity:
  `(1 / d!) * ∑_{π ∈ S_d} λ(π j) = (1 / d) * ∑_k λ(k) = 1 / d`.
- Pointwise concavity of `λ ↦ √(∑_j λ_j a_j)` for `a_j ≥ 0`.
- Permutation-invariant concave maximization on the simplex: `F(λ) ≤ F(1/d, …, 1/d)`.
- Gaussian upper bound: `c² * B ≤ C * E‖X‖ * E‖Y‖ ≤ C * c² / (√(pq) * μ_p * μ_q)`,
  hence `B ≤ K_{p,q} * C` and `B ≤ K_F * C`.
-/

noncomputable section

namespace R369

open scoped BigOperators

/-! ### Gamma Quotient Formulas for `E‖G_d‖` and `μ_d` -/

/-- Expected Euclidean norm of a standard real Gaussian vector `G_d` in `ℝ^d`:
`E‖G_d‖ = √2 * Γ((d + 1)/2) / Γ(d/2)`. -/
def expectedNormReal (d : ℕ) : ℝ :=
  Real.sqrt 2 * Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma ((d : ℝ) / 2)

/-- Expected Euclidean norm of a standard circular complex Gaussian vector `G_d` in `ℂ^d`:
`E‖G_d‖ = Γ(d + 1/2) / Γ(d)`. -/
def expectedNormComplex (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) + 1 / 2) / Real.Gamma (d : ℝ)

/-- Mean modulus of the first coordinate of a uniform unit vector in `ℝ^d`. -/
def muReal (d : ℕ) : ℝ := cReal / expectedNormReal d

/-- Mean modulus of the first coordinate of a uniform unit vector in `ℂ^d`. -/
def muComplex (d : ℕ) : ℝ := cComplex / expectedNormComplex d

lemma expectedNormReal_pos {d : ℕ} (hd : 0 < d) : 0 < expectedNormReal d := by
  unfold expectedNormReal
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

lemma expectedNormComplex_pos {d : ℕ} (hd : 0 < d) : 0 < expectedNormComplex d := by
  unfold expectedNormComplex
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : 0 < Real.Gamma ((d : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (d : ℝ) := Real.Gamma_pos_of_pos hd_pos
  positivity

lemma muReal_pos {d : ℕ} (hd : 0 < d) : 0 < muReal d :=
  div_pos cReal_pos (expectedNormReal_pos hd)

lemma muComplex_pos {d : ℕ} (hd : 0 < d) : 0 < muComplex d :=
  div_pos cComplex_pos (expectedNormComplex_pos hd)

/-- At `d = 1`, `expectedNormReal 1 = √(2 / π) = cReal`. -/
theorem expectedNormReal_one : expectedNormReal 1 = cReal := by
  unfold expectedNormReal cReal
  have hnum : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have hden : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [hnum, hden, Real.Gamma_one, Real.Gamma_one_half_eq, mul_one]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]

/-- At `d = 1`, `expectedNormComplex 1 = √π / 2 = cComplex`. -/
theorem expectedNormComplex_one : expectedNormComplex 1 = cComplex := by
  unfold expectedNormComplex cComplex
  have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1, Real.Gamma_one, div_one]
  rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring]
  rw [Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

/-- At `d = 1`, `μ_1 = 1` over both `ℝ` and `ℂ`. -/
theorem muReal_one : muReal 1 = 1 := by
  unfold muReal
  rw [expectedNormReal_one, div_self cReal_pos.ne']

theorem muComplex_one : muComplex 1 = 1 := by
  unfold muComplex
  rw [expectedNormComplex_one, div_self cComplex_pos.ne']

/-- At `p = q = 1`, `K_{1,1} = 1` over both `ℝ` and `ℂ`. -/
theorem Kpq_one_one_real : Kpq 1 1 (muReal 1) (muReal 1) = 1 := by
  unfold Kpq
  rw [muReal_one]
  norm_num

theorem Kpq_one_one_complex : Kpq 1 1 (muComplex 1) (muComplex 1) = 1 := by
  unfold Kpq
  rw [muComplex_one]
  norm_num

/-- Identity connecting `K_{p,q}` with `E‖G_p‖`, `E‖G_q‖`, and `c`:
`K_{p,q} = (1 / c²) * (E‖G_p‖ / √p) * (E‖G_q‖ / √q)`. -/
theorem Kpq_eq_norm_ratio {p q : ℕ} {c Ep Eq : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hEp : 0 < Ep) (hEq : 0 < Eq) :
    Kpq p q (c / Ep) (c / Eq) =
      (Ep / Real.sqrt (p : ℝ)) * (Eq / Real.sqrt (q : ℝ)) / c ^ 2 := by
  unfold Kpq
  rw [Real.sqrt_mul (Nat.cast_nonneg p)]
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hsq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  field_simp [hsp.ne', hsq.ne', hc.ne', hEp.ne', hEq.ne']
  ring

/-- Universal upper bound on finite-dimensional constants:
if `E‖G_p‖ ≤ √p` and `E‖G_q‖ ≤ √q`, then `K_{p,q} ≤ 1 / c²`. -/
theorem Kpq_le_universal {p q : ℕ} {c Ep Eq : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hEp : 0 < Ep) (hEq : 0 < Eq)
    (hEp_le : Ep ≤ Real.sqrt (p : ℝ)) (hEq_le : Eq ≤ Real.sqrt (q : ℝ)) :
    Kpq p q (c / Ep) (c / Eq) ≤ 1 / c ^ 2 := by
  rw [Kpq_eq_norm_ratio hp hq hc hEp hEq]
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hsq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  have h1 : Ep / Real.sqrt (p : ℝ) ≤ 1 := (div_le_one hsp).mpr hEp_le
  have h2 : Eq / Real.sqrt (q : ℝ) ≤ 1 := (div_le_one hsq).mpr hEq_le
  have hprod : (Ep / Real.sqrt (p : ℝ)) * (Eq / Real.sqrt (q : ℝ)) ≤ 1 :=
    mul_le_one₀ h1 (div_nonneg hEq.le hsq.le) h2
  exact div_le_div_of_nonneg_right hprod (sq_nonneg c)

/-- Corollary over `ℝ`: if `E‖G_p‖ ≤ √p` and `E‖G_q‖ ≤ √q`, then `K_{p,q} ≤ KReal = π/2`. -/
theorem Kpq_le_KReal {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hEp_le : expectedNormReal p ≤ Real.sqrt (p : ℝ))
    (hEq_le : expectedNormReal q ≤ Real.sqrt (q : ℝ)) :
    Kpq p q (muReal p) (muReal q) ≤ KReal := by
  rw [KReal_eq_inv_cReal_sq]
  exact Kpq_le_universal hp hq cReal_pos (expectedNormReal_pos hp) (expectedNormReal_pos hq)
    hEp_le hEq_le

/-- Corollary over `ℂ`: if `E‖G_p‖ ≤ √p` and `E‖G_q‖ ≤ √q`, then `K_{p,q} ≤ KComplex = 4/π`. -/
theorem Kpq_le_KComplex {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hEp_le : expectedNormComplex p ≤ Real.sqrt (p : ℝ))
    (hEq_le : expectedNormComplex q ≤ Real.sqrt (q : ℝ)) :
    Kpq p q (muComplex p) (muComplex q) ≤ KComplex := by
  rw [KComplex_eq_inv_cComplex_sq]
  exact Kpq_le_universal hp hq cComplex_pos (expectedNormComplex_pos hp)
    (expectedNormComplex_pos hq) hEp_le hEq_le

/-! ### Concavity of `λ ↦ √(∑ λ_j a_j)` and Permutation Averaging -/

/-- Concavity of the square root function on `[0, ∞)`:
for `θ ∈ [0, 1]` and `x, y ≥ 0`, `θ √x + (1 - θ) √y ≤ √(θ x + (1 - θ) y)`. -/
lemma sqrt_concave {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * Real.sqrt x + (1 - θ) * Real.sqrt y ≤ Real.sqrt (θ * x + (1 - θ) * y) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hlhs : 0 ≤ θ * Real.sqrt x + (1 - θ) * Real.sqrt y := by positivity
  have hrhs : 0 ≤ θ * x + (1 - θ) * y := by positivity
  refine Real.le_sqrt_of_sq_le ?_
  have hdiff : θ * x + (1 - θ) * y - (θ * Real.sqrt x + (1 - θ) * Real.sqrt y) ^ 2 =
      θ * (1 - θ) * (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hsy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg hθ0 h1θ) (sq_nonneg (Real.sqrt x - Real.sqrt y))]

/-- Pointwise Jensen inequality for a finite uniform average of square roots:
`(1 / n) ∑_i √(x_i) ≤ √((1 / n) ∑_i x_i)`. -/
lemma avg_sqrt_le_sqrt_avg {α : Type*} [Fintype α] [Nonempty α]
    (x : α → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : α, Real.sqrt (x i)) / (Fintype.card α : ℝ) ≤
      Real.sqrt ((∑ i : α, x i) / (Fintype.card α : ℝ)) := by
  have hcard : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun i => Real.sqrt (x i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  have hsq : ∑ i : α, Real.sqrt (x i) ^ 2 = ∑ i : α, x i :=
    Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hx i))
  rw [hsq] at hcs
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
  nlinarith

/-- Exact permutation-averaging identity from Section 3:
for any `λ : Fin d → ℝ` and any index `j : Fin d`,
`∑_{π ∈ S_d} λ (π j) = (d - 1)! * ∑_k λ k`. -/
lemma sum_perm_apply {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (j : Fin d) :
    ∑ π : Equiv.Perm (Fin d), lam (π j) =
      ((Nat.factorial (d - 1) : ℕ) : ℝ) * ∑ k : Fin d, lam k := by
  -- Group permutations by the image k = π j
  have hfib : ∀ k : Fin d,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k)).card =
        Nat.factorial (d - 1) := by
    intro k
    have hcard_all : (Finset.univ : Finset (Equiv.Perm (Fin d))).card = Nat.factorial d := by
      simp [Fintype.card_perm]
    have hbij : ∀ k₁ k₂ : Fin d,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k₁)).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k₂)).card := by
      intro k₁ k₂
      refine Finset.card_bij (fun π _ => Equiv.swap k₁ k₂ * π) ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        simp [Equiv.Perm.mul_apply, hπ]
      · intro π₁ _ π₂ _ h
        exact mul_left_cancel h
      · intro π hπ
        refine ⟨Equiv.swap k₁ k₂ * π, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          simp [Equiv.Perm.mul_apply, hπ]
        · simp [← mul_assoc]
    have hsum : ∑ k' : Fin d,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k')).card =
        Nat.factorial d := by
      rw [← Finset.card_biUnion]
      · have hunion : (Finset.univ : Finset (Fin d)).biUnion
            (fun k' => Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k')) =
            Finset.univ := by
          ext π
          simp
        rw [hunion, hcard_all]
      · intro k₁ _ k₂ _ hne
        simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
        intro π h1 h2
        exact hne (h1.symm.trans h2)
    have hconst : ∑ k' : Fin d,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k')).card =
        d * (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k)).card := by
      calc
        ∑ k' : Fin d, (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k')).card
            = ∑ _k' : Fin d, (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k)).card :=
              Finset.sum_congr rfl (fun k' _ => hbij k' k)
        _ = d * (Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k)).card := by
              simp [Finset.sum_const, smul_eq_mul]
    rw [hconst] at hsum
    have hfact : Nat.factorial d = d * Nat.factorial (d - 1) := by
      cases d with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hfact] at hsum
    exact Nat.eq_of_mul_eq_mul_left hd hsum
  calc
    ∑ π : Equiv.Perm (Fin d), lam (π j)
        = ∑ k : Fin d, ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k),
            lam (π j) := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext π; simp
          · intro k₁ _ k₂ _ hne
            simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
            intro π h1 h2; exact hne (h1.symm.trans h2)
    _ = ∑ k : Fin d, ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin d) => π j = k),
            lam k := by
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun π hπ => ?_))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
          rw [hπ]
    _ = ∑ k : Fin d, ((Nat.factorial (d - 1) : ℕ) : ℝ) * lam k := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_const, hfib k, nsmul_eq_mul]
    _ = ((Nat.factorial (d - 1) : ℕ) : ℝ) * ∑ k : Fin d, lam k := by
          rw [Finset.mul_sum]

/-- Averaging the permuted eigenvalue vectors of a density matrix (`∑_j λ_j = 1`) gives
the uniform vector `(1/d, …, 1/d)`. -/
theorem avg_perm_eigenvalues {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ)
    (hsum : ∑ k : Fin d, lam k = 1) (j : Fin d) :
    (∑ π : Equiv.Perm (Fin d), lam (π j)) / (Nat.factorial d : ℝ) = 1 / (d : ℝ) := by
  rw [sum_perm_apply hd lam j, hsum, mul_one]
  have hfact : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    cases d with
    | zero => omega
    | succ m =>
      have : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
      exact_mod_cast this
  have hpos1 : (0 : ℝ) < Nat.factorial (d - 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos2 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [hfact]
  field_simp [hpos1.ne', hpos2.ne']
  ring

/-- Pointwise permutation-averaging Jensen inequality for `λ ↦ √(∑_j λ_j a_j)`:
`(1 / d!) ∑_{π ∈ S_d} √(∑_j λ(π j) a_j) ≤ √((∑_j a_j) / d) = (1 / √d) * √(∑_j a_j)`. -/
theorem density_matrix_sqrt_avg_le {d : ℕ} (hd : 0 < d)
    (lam a : Fin d → ℝ)
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : Fin d, lam j = 1)
    (ha_nn : ∀ j, 0 ≤ a j) :
    (∑ π : Equiv.Perm (Fin d), Real.sqrt (∑ j : Fin d, lam (π j) * a j)) /
        (Fintype.card (Equiv.Perm (Fin d)) : ℝ) ≤
      Real.sqrt (∑ j : Fin d, a j) / Real.sqrt (d : ℝ) := by
  have hjensen := avg_sqrt_le_sqrt_avg
    (fun π : Equiv.Perm (Fin d) => ∑ j : Fin d, lam (π j) * a j)
    (fun π => Finset.sum_nonneg (fun j _ => mul_nonneg (hlam_nn (π j)) (ha_nn j)))
  have hcard : (Fintype.card (Equiv.Perm (Fin d)) : ℝ) = (Nat.factorial d : ℝ) := by
    simp [Fintype.card_perm]
  have havg : (∑ π : Equiv.Perm (Fin d), ∑ j : Fin d, lam (π j) * a j) /
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ) = (∑ j : Fin d, a j) / (d : ℝ) := by
    rw [hcard, Finset.sum_comm, Finset.sum_div]
    calc
      ∑ j : Fin d, (∑ π : Equiv.Perm (Fin d), lam (π j) * a j) / (Nat.factorial d : ℝ)
          = ∑ j : Fin d, ((∑ π : Equiv.Perm (Fin d), lam (π j)) / (Nat.factorial d : ℝ)) * a j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_mul, mul_div_right_comm]
      _ = ∑ j : Fin d, (1 / (d : ℝ)) * a j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [avg_perm_eigenvalues hd lam hlam_sum j]
      _ = (∑ j : Fin d, a j) / (d : ℝ) := by
            rw [← Finset.mul_sum]; ring
  calc
    (∑ π : Equiv.Perm (Fin d), Real.sqrt (∑ j : Fin d, lam (π j) * a j)) /
        (Fintype.card (Equiv.Perm (Fin d)) : ℝ)
        ≤ Real.sqrt ((∑ π : Equiv.Perm (Fin d), ∑ j : Fin d, lam (π j) * a j) /
            (Fintype.card (Equiv.Perm (Fin d)) : ℝ)) := hjensen
    _ = Real.sqrt ((∑ j : Fin d, a j) / (d : ℝ)) := by rw [havg]
    _ = Real.sqrt (∑ j : Fin d, a j) / Real.sqrt (d : ℝ) :=
          Real.sqrt_div (Finset.sum_nonneg (fun j _ => ha_nn j)) _

/-! ### Gaussian Upper Bound Theorem (Section 3, Eq. (3.4)) -/

/-- Hypothesis bundle encoding the Gaussian representation of `B` and the density-matrix
norm bound `E‖D^{1/2} G_d‖ ≤ E‖G_d‖ / √d` from Section 3. -/
structure GaussianBoundModel (p q : ℕ) where
  c : ℝ
  Ep : ℝ
  Eq : ℝ
  EX : ℝ
  EY : ℝ
  B : ℝ
  C : ℝ
  hp : 0 < p
  hq : 0 < q
  hc : 0 < c
  hEp : 0 < Ep
  hEq : 0 < Eq
  hC : 0 ≤ C
  hEX_nn : 0 ≤ EX
  hEY_nn : 0 ≤ EY
  /-- Independence + homogeneity: `c² B = E ∑ r_n |⟨X, ψ_n⟩| |⟨Y, φ_n⟩| ≤ C * E‖X‖ * E‖Y‖`. -/
  gaussian_factor : c ^ 2 * B ≤ C * EX * EY
  /-- Density matrix norm bound: `E‖X‖ ≤ E‖G_p‖ / √p`. -/
  EX_le : EX ≤ Ep / Real.sqrt (p : ℝ)
  /-- Density matrix norm bound: `E‖Y‖ ≤ E‖G_q‖ / √q`. -/
  EY_le : EY ≤ Eq / Real.sqrt (q : ℝ)

/-- **Section 3 Gaussian Upper Bound**: `B ≤ K_{p,q} * C` with `K_{p,q} = 1 / (√(pq) * μ_p * μ_q)`. -/
theorem gaussian_upper_bound {p q : ℕ} (M : GaussianBoundModel p q) :
    M.B ≤ Kpq p q (M.c / M.Ep) (M.c / M.Eq) * M.C := by
  have hprod : M.EX * M.EY ≤ (M.Ep / Real.sqrt (p : ℝ)) * (M.Eq / Real.sqrt (q : ℝ)) :=
    mul_le_mul M.EX_le M.EY_le M.hEY_nn (div_nonneg M.hEp.le (Real.sqrt_nonneg _))
  have hmain : M.c ^ 2 * M.B ≤
      M.C * ((M.Ep / Real.sqrt (p : ℝ)) * (M.Eq / Real.sqrt (q : ℝ))) := by
    calc
      M.c ^ 2 * M.B ≤ M.C * (M.EX * M.EY) := by linarith [M.gaussian_factor]
      _ ≤ M.C * ((M.Ep / Real.sqrt (p : ℝ)) * (M.Eq / Real.sqrt (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod M.hC
  have hc2 : 0 < M.c ^ 2 := sq_pos_of_pos M.hc
  have hdiv : M.B ≤
      ((M.Ep / Real.sqrt (p : ℝ)) * (M.Eq / Real.sqrt (q : ℝ)) / M.c ^ 2) * M.C := by
    rw [show ((M.Ep / Real.sqrt (p : ℝ)) * (M.Eq / Real.sqrt (q : ℝ)) / M.c ^ 2) * M.C =
      (M.C * ((M.Ep / Real.sqrt (p : ℝ)) * (M.Eq / Real.sqrt (q : ℝ)))) / M.c ^ 2 by ring]
    exact (le_div_iff₀ hc2).mpr (by linarith)
  rwa [← Kpq_eq_norm_ratio M.hp M.hq M.hc M.hEp M.hEq] at hdiv

/-- Universal Gaussian upper bound: if additionally `E‖G_p‖ ≤ √p` and `E‖G_q‖ ≤ √q`,
then `B ≤ (1 / c²) * C`. -/
theorem gaussian_upper_bound_universal {p q : ℕ} (M : GaussianBoundModel p q)
    (hEp_le : M.Ep ≤ Real.sqrt (p : ℝ)) (hEq_le : M.Eq ≤ Real.sqrt (q : ℝ)) :
    M.B ≤ (1 / M.c ^ 2) * M.C := by
  have h1 := gaussian_upper_bound M
  have h2 := Kpq_le_universal M.hp M.hq M.hc M.hEp M.hEq hEp_le hEq_le
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 M.hC)

end R369
