import R157.DiskAnalyticMatrixFactor
import R157.PrefixDiagonalCompletion
namespace R157
open Set Function Metric Matrix Finset
noncomputable section
set_option maxHeartbeats 1900000
variable {m n:ℕ}

lemma matrix_right_inverse_isUnit_det {k:ℕ}{U V:Matrix (Fin k) (Fin k) ℂ}
    (h:U*V=1):IsUnit U.det:=by
  have H:=congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at H
  exact isUnit_iff_exists_inv.mpr ⟨V.det,H⟩

lemma disk_family_joint_nonzero {r:ℕ}(a:Fin r→ℂ→ℂ)
    (ha:∀j,AnalyticOnNhd ℂ (a j) ClosedHardyDisk)
    (hN:∀j,∃z∈ClosedHardyDisk,a j z≠0):
    ∃z∈ClosedHardyDisk,∀j,a j z≠0:=by
  classical
  let b:=fun j=>diskLift (a j) (ha j)
  have hb:∀j,b j≠0:=by
    intro j h
    obtain ⟨z,hz,hz0⟩:=hN j
    exact hz0 ((diskLift_eq_zero_iff _ _).1 h hz)
  have hProd:(∏j:Fin r,b j)≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>hb j)
  have hP:∃z:ClosedHardyDisk,diskEval z (∏j:Fin r,b j)≠0:=by
    by_contra! H
    apply hProd
    exact diskAnalytic_ext (fun z=>H z)
  obtain ⟨z,hz⟩:=hP
  refine ⟨z,z.property,?_⟩
  rw [map_prod] at hz
  exact fun j h=>hz (Finset.prod_eq_zero (Finset.mem_univ j) h)

lemma prefixDiagonal_square_full {k:ℕ}(a:Fin k→ℂ):
    prefixDiagonal (le_refl k) (le_refl k) a=Matrix.diagonal a:=by
  ext i j
  by_cases h:i=j
  · subst j;simp [prefixDiagonal,i.isLt]
  · have hV:i.val≠j.val:=fun h'=>h (Fin.ext h')
    simp [prefixDiagonal,h,hV,i.isLt]

/-- For a square analytic matrix with identically zero determinant,
one fixed analytic direction makes all sufficiently small nonzero
(and indeed all nonzero) scalar perturbations invertible on the
actual closed disk. This is a genuine simultaneous zero-determinant
receiver, not a pointwise generic perturbation. -/
theorem actual_analytic_singular_direction
    (P:ℂ→Matrix (Fin m) (Fin m) ℂ)(hP:EntryAnalytic ClosedHardyDisk P)
    (hDet:∀z∈ClosedHardyDisk,(P z).det=0):
    ∃T:ℂ→Matrix (Fin m) (Fin m) ℂ,EntryAnalytic ClosedHardyDisk T∧
      ∀ε:ℂ,ε≠0→∀z∈ClosedHardyDisk,(P z+ε•T z).det≠0:=by
  obtain ⟨r,hm,hn,a,ha,hNon,U,U',V,V',hU,hU',hV,hV',hInv,hRel⟩:=
    actual_disk_analytic_diagonal_factor P hP
  have hR:r<m:=by
    by_contra! H
    have hEq:r=m:=le_antisymm hm H
    subst r
    obtain ⟨z,hz,hAll⟩:=disk_family_joint_nonzero a ha hNon
    have hU0: (U z).det≠0:=(matrix_right_inverse_isUnit_det (hInv z hz).1).ne_zero
    have hV0: (V z).det≠0:=(matrix_right_inverse_isUnit_det (hInv z hz).2.2.1).ne_zero
    have hD0:(prefixDiagonal hm hn (fun j=>a j z)).det≠0:=by
      rw [prefixDiagonal_square_full,Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun j _=>hAll j)
    have H:=hDet z hz
    rw [hRel z hz,Matrix.det_mul,Matrix.det_mul] at H
    exact (mul_ne_zero (mul_ne_zero hU0 hD0) hV0) H
  let T:=fun z=>U z*centerCycle m*V z
  have hT:EntryAnalytic ClosedHardyDisk T:=
    entryAnalytic_mul (entryAnalytic_mul hU (entryAnalytic_const _ _)) hV
  refine ⟨T,hT,?_⟩
  intro ε hε z hz
  have hE:P z+ε•T z=U z*(prefixDiagonal hm hn (fun j=>a j z)+ε•centerCycle m)*V z:=by
    rw [hRel z hz,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [hE,Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero (matrix_right_inverse_isUnit_det (hInv z hz).1).ne_zero
    (actual_square_cyclic_perturbation r hR _ ε hε)) (matrix_right_inverse_isUnit_det (hInv z hz).2.2.1).ne_zero

/-- One fixed analytic direction makes an arbitrary analytic m×n
matrix (n>m) full row rank on the entire closed disk. -/
theorem actual_analytic_rectangular_direction (hmn:m<n)
    (P:ℂ→Matrix (Fin m) (Fin n) ℂ)(hP:EntryAnalytic ClosedHardyDisk P):
    ∃T:ℂ→Matrix (Fin m) (Fin n) ℂ,EntryAnalytic ClosedHardyDisk T∧
      ∀ε:ℂ,ε≠0→∀z∈ClosedHardyDisk,(P z+ε•T z).rank=m:=by
  obtain ⟨r,hm,hn,a,ha,hNon,U,U',V,V',hU,hU',hV,hV',hInv,hRel⟩:=
    actual_disk_analytic_diagonal_factor P hP
  let T:=fun z=>U z*rightShiftMatrix m n*V z
  refine ⟨T,entryAnalytic_mul (entryAnalytic_mul hU (entryAnalytic_const _ _)) hV,?_⟩
  intro ε hε z hz
  have hE:P z+ε•T z=U z*(prefixDiagonal hm hn (fun j=>a j z)+ε•rightShiftMatrix m n)*V z:=by
    rw [hRel z hz,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [hE,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (matrix_right_inverse_isUnit_det (hInv z hz).2.2.1),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (matrix_right_inverse_isUnit_det (hInv z hz).1)]
  exact actual_rectangular_shift_perturbation hm hn hmn _ ε hε

/-- Ordinary completion of the analytic matrix itself, for every q
at least the true maximum row defect. The appended q columns are a
single analytic direction scaled by any nonzero ε. The row rank is
proved directly at each point using the full-spark diagonal receiver;
the original columns remain fixed. -/
theorem actual_analytic_completion_direction {q:ℕ}
    (P:ℂ→Matrix (Fin m) (Fin n) ℂ)(hP:EntryAnalytic ClosedHardyDisk P)
    (hQ:∀z∈ClosedHardyDisk,m-(P z).rank≤q):
    ∃T:ℂ→Matrix (Fin m) (Fin q) ℂ,EntryAnalytic ClosedHardyDisk T∧
      ∀ε:ℂ,ε≠0→∀z∈ClosedHardyDisk,(Matrix.fromCols (P z) (ε•T z)).rank=m:=by
  obtain ⟨r,hm,hn,a,ha,hNon,U,U',V,V',hU,hU',hV,hV',hInv,hRel⟩:=
    actual_disk_analytic_diagonal_factor P hP
  let T:=fun z=>U z*completionVandermonde m q
  refine ⟨T,entryAnalytic_mul hU (entryAnalytic_const _ _),?_⟩
  intro ε hε z hz
  let D:=prefixDiagonal hm hn (fun j=>a j z)
  let C:=ε•completionVandermonde m q
  have hP':P z=U z*D*V z:=hRel z hz
  have hQ':m-D.rank≤q:=by
    have h:=hQ z hz
    rwa [hP',Matrix.rank_mul_eq_left_of_isUnit_det _ _ (matrix_right_inverse_isUnit_det (hInv z hz).2.2.1),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (matrix_right_inverse_isUnit_det (hInv z hz).1)] at h
  have hD: (Matrix.fromCols D C).rank=m:=
    actual_prefix_vandermonde_completion hm hn _ ε hε hQ'
  let B:=Matrix.fromCols D C
  let A:=Matrix.fromCols (P z) (ε•T z)
  have hA:A=U z*Matrix.fromCols (D*V z) C:=by
    ext i j
    rcases j with k|k
    · change P z i k=_
      rw [hP',Matrix.mul_assoc]
      rfl
    · change (ε•(U z*completionVandermonde m q)) i k=_
      rw [←Matrix.mul_smul]
      rfl
  have hKer:∀x:Fin m→ℂ,x ᵥ* A=0→x=0:=by
    intro x hx
    let y:=x ᵥ* (U z)
    have hy:y ᵥ* Matrix.fromCols (D*V z) C=0:=by
      rw [hA,←Matrix.vecMul_vecMul] at hx
      exact hx
    have hyD:y ᵥ* (D*V z)=0:=by
      funext j
      have H:=congrFun hy (Sum.inl j)
      simpa [Matrix.vecMul_fromCols] using H
    have hyC:y ᵥ* C=0:=by
      funext j
      have H:=congrFun hy (Sum.inr j)
      simpa [Matrix.vecMul_fromCols] using H
    have hyD':y ᵥ* D=0:=by
      have H:=congrArg (fun v=>(v ᵥ* (V' z))) hyD
      rw [Matrix.vecMul_vecMul,Matrix.mul_assoc,(hInv z hz).2.2.1,Matrix.mul_one,Matrix.zero_vecMul] at H
      exact H
    have hyB:y ᵥ* B=0:=by
      change y ᵥ* Matrix.fromCols D C = 0
      rw [Matrix.vecMul_fromCols,hyD',hyC]
      funext j; cases j <;> rfl
    have hInj:Injective B.transpose.mulVec:=by
      have hRank:B.transpose.rank=m:=by rw [Matrix.rank_transpose];exact hD
      have hKer0:Module.finrank ℂ B.transpose.mulVecLin.ker=0:=by
        have H:=B.transpose.mulVecLin.finrank_range_add_finrank_ker
        change B.transpose.rank+_=_ at H
        rw [hRank,Module.finrank_eq_card_basis (Pi.basisFun ℂ (Fin m)),Fintype.card_fin] at H
        omega
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hKer0)
    have hy0:y=0:=hInj (by rw [Matrix.mulVec_transpose,hyB,Matrix.mulVec_zero])
    have H:=congrArg (fun v=>v ᵥ* (U' z)) hy0
    change (x ᵥ* (U z)) ᵥ* (U' z)=_ at H
    rw [Matrix.vecMul_vecMul,(hInv z hz).1,Matrix.vecMul_one,Matrix.zero_vecMul] at H
    exact H
  have hInj:Injective A.transpose.mulVec:=by
    intro x y hxy
    have H:A.transpose*ᵥ(x-y)=0:=by rw [Matrix.mulVec_sub,hxy,sub_self]
    rw [Matrix.mulVec_transpose] at H
    exact sub_eq_zero.mp (hKer (x-y) H)
  change A.rank=m
  rw [←Matrix.rank_transpose,Matrix.rank,LinearMap.finrank_range_of_inj hInj]
  simp
end
end R157
