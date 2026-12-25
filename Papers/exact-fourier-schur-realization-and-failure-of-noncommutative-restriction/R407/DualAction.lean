import Mathlib

/-!
# R407, Section 2: Semidirect Product, Dual Action, and Fundamental Domain

Formalizes the algebraic and geometric setup of Section 2 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Semidirect product `G = M_d(ℝ) ⋊ Γ` multiplication and group structure (`SemiDir`).
* Column-wise action `α γ v = γ * v` preserves volume: `det(α_γ) = (det γ)^d = 1` for `γ ∈ SL_d(ℝ)`.
* Trace pairing `⟨v, ξ⟩ = tr(vᵀ * ξ)` and dual action `β γ ξ = (γ⁻¹)ᵀ * ξ`.
* Duality identity `⟨α γ v, ξ⟩ = ⟨v, β γ⁻¹ ξ⟩`.
* Freeness and properness of `α` and `β` on `GL_d(ℝ)`.
* Proper potential `w(x) = ‖x‖_F² + ‖x⁻¹‖_F²` (positivity, inversion symmetry, norm bounds).
* Fundamental domain bijection `D × Γ ≃ X` and discrete disintegration identity (Lemma 2.1).
-/

open Matrix BigOperators

namespace R407

section SemiDirect

variable {d : ℕ}

/-- The semidirect product `M_d(ℝ) ⋊ Γ` for a subgroup `Γ ≤ SL_d(ℝ)`. -/
@[ext]
structure SemiDir (Γ : Type*) [Group Γ] (d : ℕ) where
  vec : Matrix (Fin d) (Fin d) ℝ
  grp : Γ

/-- Action of `SL_d(ℝ)` on `M_d(ℝ)` by left multiplication: `α_γ(v) = γ * v`. -/
def alphaAct (γ : SpecialLinearGroup (Fin d) ℝ)
    (v : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (γ : Matrix (Fin d) (Fin d) ℝ) * v

/-- Dual action of `SL_d(ℝ)` on `M_d(ℝ)` by inverse-transpose left multiplication:
    `β_γ(ξ) = γ⁻ᵀ * ξ`. -/
def betaAct (γ : SpecialLinearGroup (Fin d) ℝ)
    (ξ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((γ⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ * ξ

lemma alphaAct_one (v : Matrix (Fin d) (Fin d) ℝ) : alphaAct 1 v = v := by
  simp [alphaAct]

lemma alphaAct_mul (γ η : SpecialLinearGroup (Fin d) ℝ) (v : Matrix (Fin d) (Fin d) ℝ) :
    alphaAct (γ * η) v = alphaAct γ (alphaAct η v) := by
  simp [alphaAct, Matrix.mul_assoc]

lemma betaAct_one (ξ : Matrix (Fin d) (Fin d) ℝ) : betaAct 1 ξ = ξ := by
  simp [betaAct]

lemma betaAct_mul (γ η : SpecialLinearGroup (Fin d) ℝ) (ξ : Matrix (Fin d) (Fin d) ℝ) :
    betaAct (γ * η) ξ = betaAct γ (betaAct η ξ) := by
  simp only [betaAct, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Left action of `α` on `M_d(ℝ)` commutes with scalar dilation. -/
lemma alphaAct_smul (γ : SpecialLinearGroup (Fin d) ℝ) (r : ℝ)
    (v : Matrix (Fin d) (Fin d) ℝ) :
    alphaAct γ (r • v) = r • alphaAct γ v := by
  simp [alphaAct, Matrix.mul_smul]

/-- `β_γ` is a linear automorphism of `M_d(ℝ)` preserving the origin. -/
lemma betaAct_zero (γ : SpecialLinearGroup (Fin d) ℝ) : betaAct γ 0 = 0 := by
  simp [betaAct]

/-- `det(α_γ) = (det γ)^d = 1` for column-wise left multiplication by `γ ∈ SL_d(ℝ)`. -/
lemma det_alphaAct_eq_one (γ : SpecialLinearGroup (Fin d) ℝ) :
    ((γ : Matrix (Fin d) (Fin d) ℝ).det) ^ d = 1 := by
  simp [γ.prop]

/-- Inner product `⟨v, ξ⟩ = tr(vᵀ * ξ)` on `M_d(ℝ)`. -/
def matPairing (v ξ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.trace (vᵀ * ξ)

lemma matPairing_comm (v ξ : Matrix (Fin d) (Fin d) ℝ) :
    matPairing v ξ = matPairing ξ v := by
  unfold matPairing
  rw [← Matrix.trace_transpose (vᵀ * ξ), Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact duality between `α` and `β`: `⟨α_γ v, ξ⟩ = ⟨v, β_{γ⁻¹} ξ⟩`. -/
lemma matPairing_alphaAct_betaAct (γ : SpecialLinearGroup (Fin d) ℝ)
    (v ξ : Matrix (Fin d) (Fin d) ℝ) :
    matPairing (alphaAct γ v) ξ = matPairing v (betaAct γ⁻¹ ξ) := by
  simp [matPairing, alphaAct, betaAct, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Equivalent form: `⟨α_{γ⁻¹} v, ξ⟩ = ⟨v, β_γ ξ⟩`. -/
lemma matPairing_alphaAct_inv (γ : SpecialLinearGroup (Fin d) ℝ)
    (v ξ : Matrix (Fin d) (Fin d) ℝ) :
    matPairing (alphaAct γ⁻¹ v) ξ = matPairing v (betaAct γ ξ) := by
  simpa using matPairing_alphaAct_betaAct γ⁻¹ v ξ

/-- Explicit multiplication `(v, γ)(w, η) = (v + γ w, γ η)` on `M_d(ℝ) ⋊ Γ`. -/
def semiDirMul {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g h : SemiDir Γ d) : SemiDir Γ d :=
  ⟨g.vec + alphaAct (ι g.grp) h.vec, g.grp * h.grp⟩

/-- Identity element `(0, 1)` of `M_d(ℝ) ⋊ Γ`. -/
def semiDirOne {Γ : Type*} [Group Γ] : SemiDir Γ d :=
  ⟨0, 1⟩

/-- Inverse `(v, γ)⁻¹ = (-γ⁻¹ v, γ⁻¹)` of `M_d(ℝ) ⋊ Γ`. -/
def semiDirInv {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) : SemiDir Γ d :=
  ⟨-(alphaAct (ι g.grp⁻¹) g.vec), g.grp⁻¹⟩

lemma semiDirMul_assoc {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g h k : SemiDir Γ d) :
    semiDirMul ι (semiDirMul ι g h) k = semiDirMul ι g (semiDirMul ι h k) := by
  ext <;> simp [semiDirMul, alphaAct, Matrix.mul_add, Matrix.mul_assoc, add_assoc, _root_.mul_assoc]

lemma semiDirOne_mul {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι semiDirOne g = g := by
  ext <;> simp [semiDirMul, semiDirOne, alphaAct]

lemma semiDirMul_one {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι g semiDirOne = g := by
  ext <;> simp [semiDirMul, semiDirOne, alphaAct]

lemma semiDirInv_mul {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι (semiDirInv ι g) g = semiDirOne := by
  ext
  · simp [semiDirMul, semiDirInv, semiDirOne, alphaAct]
  · simp [semiDirMul, semiDirInv, semiDirOne]

lemma semiDirMul_inv {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι g (semiDirInv ι g) = semiDirOne := by
  ext
  · simp [semiDirMul, semiDirInv, semiDirOne, alphaAct, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, (ι g.grp).prop]
  · simp [semiDirMul, semiDirInv, semiDirOne]

/-- Conjugation by `(0, s)` acts on `(v, 1)` as `(α_s v, 1)`. -/
lemma semiDir_conj_vec {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (s : Γ) (v : Matrix (Fin d) (Fin d) ℝ) :
    semiDirMul ι (semiDirMul ι ⟨0, s⟩ ⟨v, 1⟩) (semiDirInv ι ⟨0, s⟩) =
      ⟨alphaAct (ι s) v, 1⟩ := by
  ext <;> simp [semiDirMul, semiDirInv, alphaAct]

end SemiDirect

section FreeAndProper

variable {d : ℕ}

/-- `α` acts freely on `GL_d(ℝ)`: if `γ * x = x` for invertible `x`, then `γ = 1`. -/
lemma alphaAct_free_on_GL (γ : SpecialLinearGroup (Fin d) ℝ)
    (x : GL (Fin d) ℝ)
    (h : alphaAct γ (x : Matrix (Fin d) (Fin d) ℝ) = (x : Matrix (Fin d) (Fin d) ℝ)) :
    γ = 1 := by
  apply Subtype.ext
  have hx := congr_arg (fun M => M * ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) h
  simp only [alphaAct, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hx
  exact hx

/-- `β` acts freely on `GL_d(ℝ)`: if `γ⁻ᵀ * x = x` for invertible `x`, then `γ = 1`. -/
lemma betaAct_free_on_GL (γ : SpecialLinearGroup (Fin d) ℝ)
    (x : GL (Fin d) ℝ)
    (h : betaAct γ (x : Matrix (Fin d) (Fin d) ℝ) = (x : Matrix (Fin d) (Fin d) ℝ)) :
    γ = 1 := by
  have hx := congr_arg (fun M => M * ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) h
  simp only [betaAct, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hx
  have ht := congr_arg Matrix.transpose hx
  simp only [Matrix.transpose_transpose, Matrix.transpose_one] at ht
  have hinv : γ⁻¹ = 1 := Subtype.ext ht
  exact inv_eq_one.mp hinv

/-- Properness criterion for `β`: if `β_γ(k) = l` in `GL_d(ℝ)`, then `γ⁻ᵀ = l * k⁻¹`. -/
lemma betaAct_proper_criterion (γ : SpecialLinearGroup (Fin d) ℝ)
    (k l : GL (Fin d) ℝ)
    (h : betaAct γ (k : Matrix (Fin d) (Fin d) ℝ) = (l : Matrix (Fin d) (Fin d) ℝ)) :
    ((γ⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      (l : Matrix (Fin d) (Fin d) ℝ) * ((k⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
  have hk := congr_arg (fun M => M * ((k⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) h
  simp only [betaAct, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hk
  exact hk

/-- Squared Frobenius norm `‖x‖_F² = ∑_{i,j} x_{ij}² = tr(xᵀ * x)`. -/
def frobNormSq (x : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (x i j) ^ 2

lemma frobNormSq_nonneg (x : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNormSq x := by
  unfold frobNormSq
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact sq_nonneg _

lemma frobNormSq_eq_trace (x : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq x = Matrix.trace (xᵀ * x) := by
  unfold frobNormSq Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Proper potential function `w(x) = ‖x‖_F² + ‖x⁻¹‖_F²` on `GL_d(ℝ)` from Lemma 2.1. -/
def properPotential (x : GL (Fin d) ℝ) : ℝ :=
  frobNormSq (x : Matrix (Fin d) (Fin d) ℝ) +
    frobNormSq ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)

lemma properPotential_nonneg (x : GL (Fin d) ℝ) : 0 ≤ properPotential x :=
  add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)

lemma properPotential_inv (x : GL (Fin d) ℝ) : properPotential x⁻¹ = properPotential x := by
  simp [properPotential, add_comm]

/-- Every entry of `x` and `x⁻¹` is bounded in square by `w(x)`. -/
lemma entry_sq_le_properPotential (x : GL (Fin d) ℝ) (i j : Fin d) :
    ((x : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 ≤ properPotential x := by
  unfold properPotential frobNormSq
  have h1 : ((x : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 ≤
      ∑ b : Fin d, ((x : Matrix (Fin d) (Fin d) ℝ) i b) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ b : Fin d, ((x : Matrix (Fin d) (Fin d) ℝ) i b) ^ 2 ≤
      ∑ a : Fin d, ∑ b : Fin d, ((x : Matrix (Fin d) (Fin d) ℝ) a b) ^ 2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _)) (Finset.mem_univ i)
  have h3 := frobNormSq_nonneg ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
  unfold frobNormSq at h3
  linarith

end FreeAndProper

section FundamentalDomain

/-- Abstract Borel fundamental domain data for a free group action `β : Γ → X → X`,
    capturing Lemma 2.1 of R407. -/
structure FundamentalDomain (Γ X : Type*) [Group Γ] (act : Γ → X → X) where
  D : Set X
  /-- Every point in `X` has a unique representation `act t x` with `x ∈ D, t ∈ Γ`. -/
  existsUnique_rep : ∀ ξ : X, ∃! p : D × Γ, act p.2 p.1.1 = ξ

/-- The orbit map `D × Γ → X, (x, t) ↦ act t x` is a bijection (Lemma 2.1). -/
noncomputable def FundamentalDomain.orbitEquiv {Γ X : Type*} [Group Γ] {act : Γ → X → X}
    (fd : FundamentalDomain Γ X act) : fd.D × Γ ≃ X :=
  Equiv.ofBijective (fun p => act p.2 p.1.1)
    ⟨fun p q hpq => by
        obtain ⟨r, _, huniq⟩ := fd.existsUnique_rep (act p.2 p.1.1)
        exact (huniq p rfl).trans (huniq q hpq.symm).symm,
     fun ξ => by
        obtain ⟨p, hp, _⟩ := fd.existsUnique_rep ξ
        exact ⟨p, hp⟩⟩

/-- Discrete disintegration identity (analog of eq. (2.1)):
    `∑_ξ h(ξ) = ∑_{x ∈ D} ∑_{t ∈ Γ} h(act t x)`. -/
lemma FundamentalDomain.sum_disintegrate {Γ X : Type*} [Group Γ] {act : Γ → X → X}
    (fd : FundamentalDomain Γ X act) [Fintype fd.D] [Fintype Γ] [Fintype X]
    {α : Type*} [AddCommMonoid α] (h : X → α) :
    ∑ ξ : X, h ξ = ∑ x : fd.D, ∑ t : Γ, h (act t x.1) := by
  have h1 : ∑ ξ : X, h ξ = ∑ p : fd.D × Γ, h (act p.2 p.1.1) :=
    (Equiv.sum_comp fd.orbitEquiv h).symm
  rw [h1, Fintype.sum_prod_type]

/-- `tsum` disintegration identity (eq. (2.1) for countable discrete `Γ` and `D`). -/
lemma FundamentalDomain.tsum_disintegrate {Γ X : Type*} [Group Γ] {act : Γ → X → X}
    (fd : FundamentalDomain Γ X act) (h : X → ENNReal) :
    (∑' ξ : X, h ξ) = ∑' p : fd.D × Γ, h (act p.2 p.1.1) :=
  (fd.orbitEquiv.tsum_eq h).symm

end FundamentalDomain

end R407
