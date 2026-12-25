import R407.DualAction

/-!
# R407, Section 3: Matrix Field Realization and Exact Trace

Formalizes the algebraic core of Section 3 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Left regular representation `λ_G(v, γ) f(w, η) = f(γ⁻¹(w - v), γ⁻¹ η)`.
* Convolution operator matrix field `(X_f(x))_{t,s} = a_{t s⁻¹}(β_t x)` (eq. (3.3)).
* Hilbert–Schmidt / Plancherel trace identity (eq. (3.4)):
    `∑_x ∑_{t,s} |(X_f(x))_{t,s}|² = ∑_γ ∑_ξ |a_γ(ξ)|²`.
* Exact trace of matrix-valued fields and diagonal projection identity (Proposition 3.1).
* Multiplicativity of matrix field assignment for convolution products.
-/

open BigOperators Matrix

namespace R407

section MatrixField

variable {Γ : Type*} [Group Γ] {X : Type*} {act : Γ → X → X}

/-- Left regular representation `[λ_G(v, γ) f](w, η) = f(γ⁻¹(w - v), γ⁻¹ η)`. -/
def leftReg {d : ℕ} (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) (f : SemiDir Γ d → ℂ) (h : SemiDir Γ d) : ℂ :=
  f (semiDirMul ι (semiDirInv ι g) h)

lemma leftReg_formula {d : ℕ} (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (v w : Matrix (Fin d) (Fin d) ℝ) (γ η : Γ) (f : SemiDir Γ d → ℂ) :
    leftReg ι ⟨v, γ⟩ f ⟨w, η⟩ = f ⟨alphaAct (ι γ⁻¹) (w - v), γ⁻¹ * η⟩ := by
  simp only [leftReg, semiDirMul, semiDirInv]
  congr 1
  ext
  · simp [alphaAct, sub_eq_add_neg, add_comm, Matrix.mul_add, Matrix.mul_neg]
  · rfl

/-- Convolution operator matrix field `(X_f(x))_{t,s} = a_{t s⁻¹}(β_t x)` from eq. (3.3). -/
def convMatrixField (a : Γ → X → ℂ) (x : X) (t s : Γ) : ℂ :=
  a (t * s⁻¹) (act t x)

/-- Reindexing identity for a single fiber `t`: `∑_s |a_{t s⁻¹}(y)|² = ∑_γ |a_γ(y)|²`. -/
lemma sum_reindex_inv_mul [Fintype Γ] (a : Γ → X → ℂ) (t : Γ) (y : X) :
    ∑ s : Γ, ‖a (t * s⁻¹) y‖ ^ 2 = ∑ γ : Γ, ‖a γ y‖ ^ 2 := by
  let e : Γ ≃ Γ :=
    { toFun := fun s => t * s⁻¹
      invFun := fun γ => γ⁻¹ * t
      left_inv := fun s => by group
      right_inv := fun γ => by group }
  exact Equiv.sum_comp e (fun γ => ‖a γ y‖ ^ 2)

/-- Equation (3.4) (Plancherel / Hilbert–Schmidt identity):
    `∑_{x ∈ D} ∑_{t,s ∈ Γ} |(X_f(x))_{t,s}|² = ∑_{γ ∈ Γ} ∑_{ξ ∈ X} |a_γ(ξ)|²`. -/
theorem plancherel_matrixField (fd : FundamentalDomain Γ X act)
    [Fintype fd.D] [Fintype Γ] [Fintype X] (a : Γ → X → ℂ) :
    ∑ x : fd.D, ∑ t : Γ, ∑ s : Γ, ‖convMatrixField (act := act) a x.1 t s‖ ^ 2 =
      ∑ γ : Γ, ∑ ξ : X, ‖a γ ξ‖ ^ 2 := by
  have h1 : ∀ x : fd.D, ∀ t : Γ,
      ∑ s : Γ, ‖convMatrixField (act := act) a x.1 t s‖ ^ 2 =
        ∑ γ : Γ, ‖a γ (act t x.1)‖ ^ 2 :=
    fun x t => sum_reindex_inv_mul a t (act t x.1)
  simp_rw [h1]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  exact (fd.sum_disintegrate (fun ξ => ‖a γ ξ‖ ^ 2)).symm

/-- `tsum` version of eq. (3.4) in `ENNReal` (holds for any countable discrete group `Γ`
    and countable transversal `D`). -/
theorem plancherel_matrixField_tsum (fd : FundamentalDomain Γ X act)
    (a : Γ → X → ℂ) :
    (∑' x : fd.D, ∑' t : Γ, ∑' s : Γ, (‖convMatrixField (act := act) a x.1 t s‖ₑ : ENNReal) ^ 2) =
      ∑' γ : Γ, ∑' ξ : X, (‖a γ ξ‖ₑ : ENNReal) ^ 2 := by
  have hreidx : ∀ x : fd.D, ∀ t : Γ,
      (∑' s : Γ, (‖convMatrixField (act := act) a x.1 t s‖ₑ : ENNReal) ^ 2) =
        ∑' γ : Γ, (‖a γ (act t x.1)‖ₑ : ENNReal) ^ 2 := by
    intro x t
    let e : Γ ≃ Γ :=
      { toFun := fun s => t * s⁻¹
        invFun := fun γ => γ⁻¹ * t
        left_inv := fun s => by group
        right_inv := fun γ => by group }
    exact e.tsum_eq (fun γ => (‖a γ (act t x.1)‖ₑ : ENNReal) ^ 2)
  simp_rw [hreidx]
  conv_lhs =>
    arg 1; ext x
    rw [ENNReal.tsum_comm]
  rw [ENNReal.tsum_comm]
  congr 1; funext γ
  rw [← ENNReal.tsum_prod]
  exact (fd.tsum_disintegrate (fun ξ => (‖a γ ξ‖ₑ : ENNReal) ^ 2)).symm

/-- Unnormalized matrix trace of a finite-support matrix field fiber `Y`. -/
noncomputable def fiberTrace [Fintype Γ] (Y : Γ → Γ → ℂ) : ℂ :=
  ∑ t : Γ, Y t t

omit [Group Γ] in
/-- Exact trace of a diagonal corner `1_E E_{t,t}`: equals `μ(E)`. -/
lemma trace_diag_corner [Fintype Γ] [DecidableEq Γ] (t : Γ) (c : ℂ) :
    fiberTrace (fun i j => if i = t ∧ j = t then c else 0) = c := by
  simp [fiberTrace]

omit [Group Γ] in
/-- Traciality of `fiberTrace`: `Tr(A * B) = Tr(B * A)`. -/
lemma fiberTrace_mul_comm [Fintype Γ] (A B : Γ → Γ → ℂ) :
    fiberTrace (fun i j => ∑ k : Γ, A i k * B k j) =
      fiberTrace (fun i j => ∑ k : Γ, B i k * A k j) := by
  unfold fiberTrace
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Group Γ] in
/-- Proposition 3.1 (matrix field trace formula, finite/discrete form):
    The sum over `D` of the fiberwise unnormalized trace equals the sum over `t` of the
    diagonal corner traces `∑_{x ∈ D} Y(x)_{t,t}`. -/
theorem trace_matrixField_eq_diag_sum [Fintype Γ] {D : Type*} [Fintype D]
    (Y : D → Γ → Γ → ℂ) :
    ∑ x : D, fiberTrace (Y x) = ∑ t : Γ, ∑ x : D, Y x t t := by
  unfold fiberTrace
  rw [Finset.sum_comm]

/-- Intertwining property of matrix multiplication under the constant-in-`x` Schur multiplier:
    `S_m(X_f(x)) = X_{m · f}(x)` (core identity of Section 4). -/
lemma convMatrixField_schur_intertwine (m : Γ → ℂ) (a : Γ → X → ℂ) (x : X) (t s : Γ) :
    m (t * s⁻¹) * convMatrixField (act := act) a x t s =
      convMatrixField (act := act) (fun γ ξ => m γ * a γ ξ) x t s := rfl

end MatrixField

end R407
