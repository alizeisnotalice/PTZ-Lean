module
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Block

/-! Row elimination in the contact Jacobian from Theorem 1. -/

@[expose] public section

namespace Caloric

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R]

/-- The block determinant identity underlying the contact Jacobian.
The lower row of the derivative is the gradient row times the upper
block row, plus a pure temporal derivative. -/
theorem contact_block_jacobian (A : Matrix ι ι R)
    (b : Matrix ι (Fin 1) R) (p : Matrix (Fin 1) ι R) (c : R) :
    (fromBlocks A b (p * A) (p * b + Matrix.diagonal (fun _ => c))).det =
      c * A.det := by
  have h :
      fromBlocks A b (p * A) (p * b + Matrix.diagonal (fun _ => c)) =
        fromBlocks (1 : Matrix ι ι R) 0 p (1 : Matrix (Fin 1) (Fin 1) R) *
          fromBlocks A b 0 (Matrix.diagonal (fun _ => c)) := by
    rw [fromBlocks_multiply]
    simp
  rw [h, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁]
  simp [mul_comm]

/-- The contact-map identity with the paper's spatial Hessian and time slope.
The mixed derivative cancels without requiring the spatial block to be invertible. -/
theorem contact_jacobian (a u : ℝ) (H : Matrix ι ι ℝ)
    (q : Matrix ι (Fin 1) ℝ) (p : Matrix (Fin 1) ι ℝ) :
    let A := (1 : Matrix ι ι ℝ) - a⁻¹ • H
    let b := (-a⁻¹) • q
    let P := a⁻¹ • p
    (fromBlocks A b (P * A) (P * b + Matrix.diagonal (fun _ => 1 + u / a))).det =
      (1 + u / a) * A.det :=
  contact_block_jacobian _ _ _ _

end Caloric

#print axioms Caloric.contact_block_jacobian
#print axioms Caloric.contact_jacobian
