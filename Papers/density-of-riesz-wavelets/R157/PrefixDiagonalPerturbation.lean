import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
import R157.PIDDiagonalFactor
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Rotate
namespace R157
open Set Function Matrix Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {m n r:ℕ}

/-- One honest cyclic perturbation of a singular square diagonal.
At the last row (which is structurally zero) the actual homogeneous
equation forces x_0=0. The forward adjacent equations then force all
coordinates zero. This works for any other diagonal values, including
multiple zeros, and for a 1×1 matrix. -/
def centerCycle (m:ℕ):Matrix (Fin m) (Fin m) ℂ:=
  fun i j=>if j=finRotate m i then 1 else 0

lemma centerCycle_apply_mulVec (m:ℕ)(x:Fin m→ℂ)(i:Fin m):
    (centerCycle m*ᵥx) i=x (finRotate m i):=by
  unfold centerCycle
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (finRotate m i)]
  · simp
  · intro j hj h;rw [if_neg h,zero_mul]
  · simp

theorem actual_square_cyclic_perturbation {m:ℕ}(r:ℕ)(h:r<m)
    (a:Fin r→ℂ)(ε:ℂ)(hε:ε≠0):
    (prefixDiagonal h.le h.le a+ε•centerCycle m).det≠0:=by
  classical
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:m≠0)
  let D:=prefixDiagonal h.le h.le a
  let d:=fun i:Fin (k+1)=>D i i
  have hEq:D=Matrix.diagonal d:=by
    ext i j
    by_cases hi:i=j
    · subst j;simp [d]
    · have hV:i.val≠j.val:=fun he=>hi (Fin.ext he)
      simp [D,prefixDiagonal,d,hi,hV]
  have hLast:d (Fin.last k)=0:=by
    unfold d D prefixDiagonal
    simp [Fin.val_last,show ¬k<r by omega]
  let A:=D+ε•centerCycle (k+1)
  have hKer:∀x:Fin (k+1)→ℂ,A*ᵥx=0→x=0:=by
    intro x hx
    have hRow:∀i:Fin (k+1),d i*x i+ε*x (finRotate (k+1) i)=0:=by
      intro i
      have H:=congrFun hx i
      change ((D+ε•centerCycle (k+1))*ᵥx) i=0 at H
      rw [hEq,Matrix.add_mulVec,Matrix.smul_mulVec] at H
      simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal,
        centerCycle_apply_mulVec] using H
    have h0:x 0=0:=by
      have H:=hRow (Fin.last k)
      rw [hLast,zero_mul,zero_add,finRotate_last] at H
      exact (mul_eq_zero.mp H).resolve_left hε
    have hAll:∀i:Fin (k+1),x i=0:=by
      intro i
      induction i using Fin.induction with
      | zero=>exact h0
      | succ i ih =>
        have H:=hRow i.castSucc
        have hRotate:finRotate (k+1) i.castSucc=i.succ:=by
          apply Fin.ext
          exact coe_finRotate_of_ne_last (by
            intro hh;have H := congrArg Fin.val hh; simp only [Fin.val_castSucc,Fin.val_last] at H; omega)
        rw [ih,mul_zero,zero_add,hRotate] at H
        exact (mul_eq_zero.mp H).resolve_left hε
    exact funext hAll
  have hInj:Injective A.mulVec:=by
    intro x y hxy
    have h:=hKer (x-y) (by rw [Matrix.mulVec_sub,hxy,sub_self])
    exact sub_eq_zero.mp h
  have hU:IsUnit A:=Matrix.mulVec_injective_iff_isUnit.mp hInj
  exact ((Matrix.isUnit_iff_isUnit_det (A:=A)).mp hU).ne_zero

/-- Shift one diagonal to the right. The m×m minor in columns
1,…,m (zero-based) is lower triangular with constant diagonal ε. -/
def rightShiftMatrix (m n:ℕ):Matrix (Fin m) (Fin n) ℂ:=
  fun i j=>if j.val=i.val+1 then 1 else 0

theorem actual_rectangular_shift_perturbation (hm:r≤m)(hn:r≤n)(hmn:m<n)
    (a:Fin r→ℂ)(ε:ℂ)(hε:ε≠0):
    (prefixDiagonal hm hn a+ε•rightShiftMatrix m n).rank=m:=by
  classical
  let A:=prefixDiagonal hm hn a+ε•rightShiftMatrix m n
  let e:Fin m→Fin n:=fun j=>⟨j.val+1,by omega⟩
  let B:Matrix (Fin m) (Fin m) ℂ:=A.submatrix id e
  have hTri:B.IsLowerTriangular:=by
    intro i j hij
    change B i j=0
    change prefixDiagonal hm hn a i (e j)+ε*rightShiftMatrix m n i (e j)=0
    have h1:i.val≠(e j).val:=by change i.val≠j.val+1;change i.val<j.val at hij;omega
    have h2:(e j).val≠i.val+1:=by change j.val+1≠i.val+1;change i.val<j.val at hij;omega
    simp [prefixDiagonal,rightShiftMatrix,h1,h2]
  have hDiag:∀i:Fin m,B i i=ε:=by
    intro i
    change prefixDiagonal hm hn a i (e i)+ε*rightShiftMatrix m n i (e i)=ε
    have h1:i.val≠(e i).val:=by change i.val≠i.val+1;omega
    simp [prefixDiagonal,rightShiftMatrix,h1,e]
  have hDet:B.det≠0:=by
    rw [Matrix.det_of_isLowerTriangular B hTri]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi=>by rw [hDiag];exact hε)
  change A.rank=m
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height A
  · have H:=Matrix.rank_submatrix_le A id e
    have hB:B.rank=m:=by simpa using Matrix.rank_of_det_ne_zero hDet
    change B.rank ≤ A.rank at H
    rwa [hB] at H
end
end R157
