import R163.ActualGenericFiber
import R163.ActualRealLineParam
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.MvPolynomial

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000

def realLinePoly {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (P:MvPolynomial (Fin (n+1)) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (Fin.cons (Polynomial.C (c 0)*Polynomial.X)
      (fun i=>Polynomial.C (z i)+Polynomial.C (c i.succ)*Polynomial.X)) P

theorem realLinePoly_eval {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (P:MvPolynomial (Fin (n+1)) ℝ) (t:ℝ):
    (realLinePoly c z P).eval t=MvPolynomial.eval (realLineParam c z t) P := by
  let f := MvPolynomial.eval₂Hom Polynomial.C (Fin.cons (Polynomial.C (c 0)*Polynomial.X)
      (fun i=>Polynomial.C (z i)+Polynomial.C (c i.succ)*Polynomial.X))
  have H:(Polynomial.evalRingHom t).comp f=MvPolynomial.eval (realLineParam c z t):=by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f]
    · intro i
      cases i using Fin.cases <;> simp [realLineParam,f]
  exact congrArg (fun g:MvPolynomial (Fin (n+1)) ℝ →+*ℝ=>g P) H

theorem realLinePoly_map {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (P:MvPolynomial (Fin (n+1)) ℝ):
    (realLinePoly c z P).map Complex.ofRealHom=
      (linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).map (MvPolynomial.eval (realEmbed z)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold realLinePoly
    rw [MvPolynomial.eval₂_C,Polynomial.map_C,MvPolynomial.map_C,MvPolynomial.algHom_C,
      Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Polynomial.map_C,MvPolynomial.eval_C]
  | add P Q hP hQ =>
    unfold realLinePoly at hP hQ ⊢
    rw [MvPolynomial.eval₂_add,Polynomial.map_add,hP,hQ,map_add,map_add,Polynomial.map_add]
  | mul_X P i hP =>
    unfold realLinePoly at hP ⊢
    rw [MvPolynomial.eval₂_mul,Polynomial.map_mul,hP,map_mul,map_mul,Polynomial.map_mul,MvPolynomial.eval₂_X,MvPolynomial.map_X]
    congr 1
    cases i using Fin.cases
    · simp only [Fin.cons_zero,linearElimHom_X_zero,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        MvPolynomial.eval_C,Complex.ofRealHom_eq_coe]
    · simp only [Fin.cons_succ,linearElimHom_X_succ,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_X,MvPolynomial.eval_X,MvPolynomial.eval_C,realEmbed,Complex.ofRealHom_eq_coe]

end
end R163.Actual
