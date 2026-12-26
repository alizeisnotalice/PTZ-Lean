import R157.PIDDiagonalBases
namespace R157
open Set Function Matrix Module
noncomputable section
set_option maxHeartbeats 1700000
variable {R:Type*}[CommRing R][IsDomain R][IsPrincipalIdealRing R]
variable {m n:ℕ}

def prefixDiagonal {r:ℕ}(hm:r≤m)(hn:r≤n)(a:Fin r→R):Matrix (Fin m) (Fin n) R:=
  fun i j=>if hi:i.val<r then if i.val=j.val then a ⟨i.val,hi⟩ else 0 else 0

lemma prefixDiagonal_column {r:ℕ}(hm:r≤m)(hn:r≤n)(a:Fin r→R)(j:Fin r):
    (fun i=>prefixDiagonal hm hn a i (Fin.castLE hn j))=
      a j • Pi.single (Fin.castLE hm j) 1 := by
  funext i
  by_cases h:i=Fin.castLE hm j
  · subst i
    simp [prefixDiagonal,j.isLt]
  · have he:i.val≠j.val:=by intro h';apply h;ext;exact h'
    simp [prefixDiagonal,h,he]
lemma prefixDiagonal_column_zero {r:ℕ}(hm:r≤m)(hn:r≤n)(a:Fin r→R)
    (j:Fin n)(hj:r≤j.val):∀i,prefixDiagonal hm hn a i j=0:=by
  intro i
  unfold prefixDiagonal
  split <;> rename_i hi
  · have h:i.val≠j.val:=by omega
    simp [h]
  · rfl

/-- Exact matrix factorization over a proved PID, obtained from
actual domain/image bases. The factors are accompanied by their
two-sided inverse matrices. This is simultaneous Smith
diagonalization without invoking any external Smith theorem. -/
theorem actual_PID_diagonal_factor (P:Matrix (Fin m) (Fin n) R):
    ∃r:ℕ,∃hm:r≤m,∃hn:r≤n,∃a:Fin r→R,
      (∀j,a j≠0) ∧
      ∃U U':Matrix (Fin m) (Fin m) R,∃V V':Matrix (Fin n) (Fin n) R,
      U*U'=1 ∧ U'*U=1 ∧ V*V'=1 ∧ V'*V=1 ∧
      P=U*prefixDiagonal hm hn a*V:=by
  classical
  let f:=Matrix.toLin' P
  obtain ⟨r,hm,hn,bM,bN,a,ha,hD,hZ⟩:=actual_PID_diagonal_bases f
  let b₀:=Pi.basisFun R (Fin m)
  let b₁:=Pi.basisFun R (Fin n)
  let L:=b₀.equiv bM (Equiv.refl (Fin m))
  let K:=b₁.equiv bN (Equiv.refl (Fin n))
  let U:=LinearMap.toMatrix' L.toLinearMap
  let U':=LinearMap.toMatrix' L.symm.toLinearMap
  let V:=LinearMap.toMatrix' K.symm.toLinearMap
  let V':=LinearMap.toMatrix' K.toLinearMap
  have hL:L.toLinearMap.comp L.symm.toLinearMap=LinearMap.id:=by apply LinearMap.ext;intro x;exact L.apply_symm_apply x
  have hL':L.symm.toLinearMap.comp L.toLinearMap=LinearMap.id:=by apply LinearMap.ext;intro x;exact L.symm_apply_apply x
  have hK:K.toLinearMap.comp K.symm.toLinearMap=LinearMap.id:=by apply LinearMap.ext;intro x;exact K.apply_symm_apply x
  have hK':K.symm.toLinearMap.comp K.toLinearMap=LinearMap.id:=by apply LinearMap.ext;intro x;exact K.symm_apply_apply x
  have hU:U*U'=1:=by rw [←LinearMap.toMatrix'_comp,hL,LinearMap.toMatrix'_id]
  have hU':U'*U=1:=by rw [←LinearMap.toMatrix'_comp,hL',LinearMap.toMatrix'_id]
  have hV:V*V'=1:=by rw [←LinearMap.toMatrix'_comp,hK',LinearMap.toMatrix'_id]
  have hV':V'*V=1:=by rw [←LinearMap.toMatrix'_comp,hK,LinearMap.toMatrix'_id]
  let D:=prefixDiagonal hm hn a
  have hMap:f.comp K.toLinearMap=L.toLinearMap.comp (Matrix.toLin' D):=by
    apply b₁.ext
    intro j
    change f (K (b₁ j))=L (Matrix.toLin' D (b₁ j))
    have hJ:K (b₁ j)=bN j:=by simp [K,Basis.equiv_apply]
    rw [hJ]
    by_cases hj:j.val<r
    · let k:Fin r:=⟨j.val,hj⟩
      have hk:Fin.castLE hn k=j:=by ext;rfl
      have hS:Matrix.toLin' D (b₁ j)=a k•b₀ (Fin.castLE hm k):=by
        rw [←hk]
        rw [Matrix.toLin'_apply]
        simp only [b₁,b₀,Pi.basisFun_apply]
        rw [Matrix.mulVec_single_one]
        exact prefixDiagonal_column hm hn a k
      rw [←hk,hD,hk,hS,map_smul]
      congr 1
      simp [L,Basis.equiv_apply]
    · have hS:Matrix.toLin' D (b₁ j)=0:=by
        rw [Matrix.toLin'_apply]
        simp only [b₁,Pi.basisFun_apply]
        rw [Matrix.mulVec_single_one]
        funext i
        exact prefixDiagonal_column_zero hm hn a j (by omega) i
      rw [hZ j (by omega),hS,map_zero]
  have hMat:P*V'=U*D:=by
    have H:=congrArg LinearMap.toMatrix' hMap
    simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',f,U,V'] using H
  refine ⟨r,hm,hn,a,ha,U,U',V,V',hU,hU',hV,hV',?_⟩
  rw [←hMat,Matrix.mul_assoc,hV',Matrix.mul_one]
end
end R157
