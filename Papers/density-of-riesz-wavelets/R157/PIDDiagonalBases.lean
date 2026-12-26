import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace R157
open Set Function Matrix Module
noncomputable section
set_option maxHeartbeats 1800000
variable {R:Type*}[CommRing R][IsDomain R][IsPrincipalIdealRing R]
variable {m n:ℕ}

/-- Extend the actual Smith embedding into a finite coordinate
permutation so that the first r indices are the matched rows. -/
lemma extend_fin_embedding_to_prefix {r m:ℕ}(f:Fin r↪Fin m)(hr:r≤m):
    ∃σ:Fin m≃Fin m,∀j:Fin r,σ (Fin.castLE hr j)=f j:=by
  classical
  let e:=Equiv.ofInjective f f.injective
  let S:=Set.range f
  let k:=Fintype.card (Sᶜ : Set (Fin m))
  let E:Fin r ⊕ (Sᶜ : Set (Fin m))≃Fin m:=
    (Equiv.sumCongr e (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  have hcard:r+k=m:=by
    simpa [Fintype.card_sum,k] using Fintype.card_congr E
  let eC:Fin (m-r)≃(Sᶜ : Set (Fin m)):=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin];change m-r=k;omega)
  let C:Fin r ⊕ Fin (m-r)≃Fin m:=
    finSumFinEquiv.trans (finCongr (by omega : r+(m-r)=m))
  let F:Fin r ⊕ Fin (m-r)≃Fin m:=
    (Equiv.sumCongr e eC).trans (Equiv.Set.sumCompl S)
  refine ⟨C.symm.trans F,?_⟩
  intro j
  have h:C (Sum.inl j)=Fin.castLE hr j:=by ext;simp [C,finSumFinEquiv_apply_left]
  rw [←h]
  simp [F,e,S]

/-- Explicit splitting of a surjection onto a free image, followed
by the genuine kernel basis supplied by the PID. This avoids
assuming a simultaneous Smith decomposition of the matrix itself. -/
def linearRangeKernelSplit (f:(Fin n→R)→ₗ[R](Fin m→R))
    (g:f.range→ₗ[R](Fin n→R))
    (hg:f.rangeRestrict.comp g=LinearMap.id):
    (Fin n→R)≃ₗ[R] f.range × f.ker where
  toFun x:=(f.rangeRestrict x,
    ⟨x-g (f.rangeRestrict x),by
      change f (x-g (f.rangeRestrict x))=0
      rw [map_sub]
      have H:=DFunLike.congr_fun hg (f.rangeRestrict x)
      exact sub_eq_zero.mpr (congrArg Subtype.val H).symm⟩)
  invFun y:=g y.1+y.2
  left_inv:=by intro x;change g (f.rangeRestrict x)+(x-g (f.rangeRestrict x))=x;abel
  right_inv:=by
    intro y
    have hY:f.rangeRestrict (g y.1+y.2)=y.1:=by
      rw [map_add,show f.rangeRestrict (g y.1)=y.1 from DFunLike.congr_fun hg y.1]
      have hz:f.rangeRestrict (y.2:Fin n→R)=0:=Subtype.ext y.2.property
      rw [hz,add_zero]
    apply Prod.ext
    · exact hY
    · apply Subtype.ext
      change g y.1+y.2-g (f.rangeRestrict (g y.1+y.2))=y.2
      rw [hY];abel
  map_add':=by
    intro x y
    apply Prod.ext
    · exact map_add _ _ _
    · apply Subtype.ext
      change x+y-g (f.rangeRestrict (x+y))=(x-g (f.rangeRestrict x))+(y-g (f.rangeRestrict y))
      simp only [map_add];abel
  map_smul':=by
    intro c x
    apply Prod.ext
    · exact map_smul _ _ _
    · apply Subtype.ext
      change c•x-g (f.rangeRestrict (c•x))=c•(x-g (f.rangeRestrict x))
      simp [smul_sub]

/-- Diagonal entries of the actual map in two explicitly constructed
bases, with each nonzero image entry placed in the same prefix index.
All outside columns and rows are zero, including the rank-zero case.
The coefficients are nonzero in the base domain (they may have zeros
after specializing a disk-analytic function at one point). -/
theorem actual_PID_diagonal_bases (f:(Fin n→R)→ₗ[R](Fin m→R)):
    ∃r:ℕ,∃hm:r≤m,∃hn:r≤n,
      ∃bM:Basis (Fin m) R (Fin m→R),∃bN:Basis (Fin n) R (Fin n→R),
      ∃a:Fin r→R,
      (∀j,a j≠0) ∧
      (∀j:Fin r,f (bN (Fin.castLE hn j))=a j•bM (Fin.castLE hm j)) ∧
      (∀j:Fin n,r≤j.val→f (bN j)=0):=by
  classical
  let b₀:=Pi.basisFun R (Fin m)
  let b₁:=Pi.basisFun R (Fin n)
  obtain ⟨r,snf⟩:=f.range.smithNormalForm b₀
  have hm:r≤m:=by simpa using Fintype.card_le_of_injective snf.f snf.f.injective
  letI:Module.Free R f.range:=Module.Free.of_basis snf.bN
  obtain ⟨g,hg⟩:=f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  let S:=linearRangeKernelSplit f g hg
  obtain ⟨s,bK⟩:=f.ker.basisOfPid b₁
  let bP:Basis (Fin r ⊕ Fin s) R (Fin n→R):=(snf.bN.prod bK).map S.symm
  have hcard:r+s=n:=by
    simpa [Fintype.card_sum] using Fintype.card_congr (bP.indexEquiv b₁)
  have hn:r≤n:=by omega
  let e:Fin r ⊕ Fin s≃Fin n:=finSumFinEquiv.trans (finCongr hcard)
  let bN:Basis (Fin n) R (Fin n→R):=bP.reindex e
  obtain ⟨σ,hσ⟩:=extend_fin_embedding_to_prefix snf.f hm
  let bM:=snf.bM.reindex σ.symm
  have hM:∀j:Fin r,bM (Fin.castLE hm j)=snf.bM (snf.f j):=by
    intro j
    simp only [bM,Basis.reindex_apply,Equiv.symm_symm,hσ]
  have hE:∀j:Fin r,e (Sum.inl j)=Fin.castLE hn j:=by
    intro j;ext;simp [e,finSumFinEquiv_apply_left]
  refine ⟨r,hm,hn,bM,bN,snf.a,?_ ,?_ ,?_⟩
  · intro j h
    have H:=snf.snf j
    rw [h,zero_smul] at H
    exact snf.bN.ne_zero j (Subtype.ext H)
  · intro j
    rw [←hE j,show bN (e (Sum.inl j))=S.symm (snf.bN.prod bK (Sum.inl j)) by
      simp [bN,bP]]
    have H:(S (S.symm (snf.bN.prod bK (Sum.inl j)))).1=snf.bN j:=by
      rw [S.apply_symm_apply,Basis.prod_apply_inl_fst]
    have HH:f (S.symm (snf.bN.prod bK (Sum.inl j)))=(snf.bN j:Fin m→R):=
      congrArg Subtype.val H
    rw [HH,hM,snf.snf]
  · intro j hj
    rcases hJ:e.symm j with l|l
    · have H:e (Sum.inl l)=j:=by rw [←hJ,e.apply_symm_apply]
      rw [hE] at H
      have hV:l.val=j.val:=congrArg Fin.val H
      omega
    · have H:e (Sum.inr l)=j:=by rw [←hJ,e.apply_symm_apply]
      rw [←H,show bN (e (Sum.inr l))=S.symm (snf.bN.prod bK (Sum.inr l)) by
        simp [bN,bP]]
      have HH:(S (S.symm (snf.bN.prod bK (Sum.inr l)))).1=0:=by
        rw [S.apply_symm_apply,Basis.prod_apply_inr_fst]
      exact congrArg Subtype.val HH
end
end R157
