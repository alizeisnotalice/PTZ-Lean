import R157.HardyChainTransfer
namespace R157
open Set Filter Finset Function
open scoped Topology ENNReal lp InnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d m n:ℕ}{A:Aut (d+1)}
variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
variable (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)
variable (hA:IntegerCompatible A M)(hexp:Expansive A)
variable (S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1))
variable (hS:HardyPhysicalSynthesis R P S)
variable (r:ChainRoot (integerFreq M))(i:ℤ)

lemma chainAdvance_hits_unilateral_only (u:IntegerChain M)(j k:ℕ)
    (h:((chainAdvance (integerFreq M))^[j]) u=unilateralChainEmbedding M r i k):
    u∈Set.range (unilateralChainEmbedding M r i):=by
  rcases u with ii|⟨rr,ii,kk⟩
  · have H:∀j:ℕ,((chainAdvance (integerFreq M))^[j]) (Sum.inl ii)=Sum.inl (ii+(j:ℤ)):=by
      intro j
      induction j with
      |zero=>simp
      |succ j ih=>rw [Function.iterate_succ_apply',ih];simp [chainAdvance,Nat.cast_succ,add_assoc]
    rw [H] at h
    rw [unilateralChainEmbedding_apply] at h
    cases h
  · rw [chainAdvance_unilateral M rr ii kk j,unilateralChainEmbedding_apply] at h
    have HH:=Sum.inr.inj h
    have hr:rr=r:=congrArg Prod.fst HH
    have hi:ii=i:=congrArg (fun z:ChainRoot (integerFreq M)×ℤ×ℕ=>z.2.1) HH
    subst rr;subst ii
    exact ⟨kk,rfl⟩

include hS

lemma physical_chain_unilateral_basis_coord (j k:ℕ)(β:Fin n):
    physical_to_chain_operator M R hA hexp S
      (lp.single 2 (unilateralChainEmbedding M r i j) (channelBasis n β))
      (unilateralChainEmbedding M r i k)=
        if j ≤ k then P.coeff (k-j) (channelBasis n β) else 0:=by
  classical
  let T:=physical_to_chain_operator M R hA hexp S
  let e:=unilateralChainEmbedding M r i
  have H:=actual_chain_column_expansion M R P hA hexp S hS (e j) β
  have hEval:=H.mapL (lp.evalCLM (p:=2) (𝕜:=ℂ) (E:=fun _:IntegerChain M=>VChannel m) (e k))
  change HasSum (fun v:ℕ×Fin m=>
      (P.coeff v.1 (channelBasis n β) v.2)•
      (lp.single 2 ((chainAdvance (integerFreq M))^[v.1] (e j)) (channelBasis m v.2):ℓ²(IntegerChain M,VChannel m)) (e k))
      (T (lp.single 2 (e j) (channelBasis n β)) (e k)) at hEval
  have hPoint:∀v:ℕ×Fin m,
      (lp.single 2 ((chainAdvance (integerFreq M))^[v.1] (e j)) (channelBasis m v.2):ℓ²(IntegerChain M,VChannel m)) (e k)=
      if k=j+v.1 then channelBasis m v.2 else 0:=by
    intro v
    rw [unilateralChainEmbedding_apply,unilateralChainEmbedding_apply,chainAdvance_unilateral]
    by_cases h:k=j+v.1
    · subst k;rw [lp.single_apply_self,if_pos rfl]
    · rw [lp.single_apply_ne _ _ _ (fun H=>h (congrArg (fun w:ChainRoot (integerFreq M)×ℤ×ℕ=>w.2.2) (Sum.inr.inj H))),if_neg h]
  simp_rw [hPoint] at hEval
  by_cases hj:j ≤ k
  · rw [if_pos hj]
    let s:Finset (ℕ×Fin m):=({k-j}:Finset ℕ).product Finset.univ
    have hD:∀v:ℕ×Fin m,v∉s→
        P.coeff v.1 (channelBasis n β) v.2 • (if k=j+v.1 then channelBasis m v.2 else 0)=0:=by
      rintro ⟨l,α⟩ hv
      have hNe:k ≠ j+l:=by
        intro he
        apply hv
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (show l=k-j by omega),Finset.mem_univ _⟩
      simp [hNe]
    have hExact:T (lp.single 2 (e j) (channelBasis n β)) (e k)=(∑v∈s,P.coeff v.1 (channelBasis n β) v.2 •
        (if k=j+v.1 then channelBasis m v.2 else 0)):=hEval.unique (hasSum_sum_of_ne_finset_zero hD)
    change T (lp.single 2 (e j) (channelBasis n β)) (e k)=_
    rw [hExact]
    have hR:=Finset.sum_product ({k-j}:Finset ℕ) (Finset.univ:Finset (Fin m))
      (fun v:ℕ×Fin m=>P.coeff v.1 (channelBasis n β) v.2 •
        (if k=j+v.1 then channelBasis m v.2 else 0))
    refine hR.trans ?_
    have hk:k=j+(k-j):=by omega
    simp only [Finset.sum_singleton,if_pos hk]
    exact (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr _
  · rw [if_neg hj]
    have hAll:∀v:ℕ×Fin m,
        P.coeff v.1 (channelBasis n β) v.2 • (if k=j+v.1 then channelBasis m v.2 else 0)=0:=by
      intro v
      simp [show k ≠ j+v.1 by omega]
    simp only [hAll] at hEval
    exact hEval.unique hasSum_zero

/-- Each actual unilateral restricted synthesis has precisely the
one-sided Toeplitz columns for every vector channel input. -/
theorem actual_unilateral_toeplitz_columns:
    ToeplitzColumns P.coeff (actual_unilateral_synthesis M R hA hexp S r i):=by
  intro k j v
  let T:=actual_unilateral_synthesis M R hA hexp S r i
  let e:=unilateralChainEmbedding M r i
  have hB:∀β:Fin n,T (lp.single 2 j (channelBasis n β)) k=
      if j ≤ k then P.coeff (k-j) (channelBasis n β) else 0:=by
    intro β
    change lpRestrict e (physical_to_chain_operator M R hA hexp S
      (lpInsert e (lp.single 2 j (channelBasis n β)))) k=_
    rw [lpRestrict_apply,lpInsert_single]
    exact physical_chain_unilateral_basis_coord M R P hA hexp S hS r i j k β
  have hV:∑β:Fin n,v β•channelBasis n β=v:=(EuclideanSpace.basisFun (Fin n) ℂ).sum_repr _
  have hSingle:(lp.single 2 j v:HardySeq (VChannel n))=∑β:Fin n,v β•lp.single 2 j (channelBasis n β):=by
    let L:=lp.lsingle (𝕜:=ℂ) (E:=fun _:ℕ=>VChannel n) 2 j
    calc
      _=L (∑β:Fin n,v β•channelBasis n β):=congrArg L hV.symm
      _=_:=by rw [map_sum];simp_rw [map_smul];rfl
  have hL:∀β:Fin n,(T (v β•lp.single 2 j (channelBasis n β))) k=
      v β•(if j ≤ k then P.coeff (k-j) (channelBasis n β) else 0):=by
    intro β
    rw [map_smul]
    change v β•(T (lp.single 2 j (channelBasis n β))) k=_
    rw [hB]
  change T (lp.single 2 j v) k=_
  rw [hSingle,map_sum,lp.coeFn_sum,Finset.sum_apply]
  simp only [hL]
  by_cases hj:j ≤ k
  · simp only [if_pos hj]
    have H:=congrArg (P.coeff (k-j)) hV
    rw [map_sum] at H
    simp_rw [map_smul] at H
    exact H
  · simp [hj]

lemma physical_chain_unilateral_outside_coord (u:IntegerChain M)(hu:u∉Set.range (unilateralChainEmbedding M r i))
    (k:ℕ)(β:Fin n):
    physical_to_chain_operator M R hA hexp S (lp.single 2 u (channelBasis n β))
      (unilateralChainEmbedding M r i k)=0:=by
  classical
  let e:=unilateralChainEmbedding M r i
  have H:=actual_chain_column_expansion M R P hA hexp S hS u β
  have hEval:=H.mapL (lp.evalCLM (p:=2) (𝕜:=ℂ) (E:=fun _:IntegerChain M=>VChannel m) (e k))
  have hAll:∀v:ℕ×Fin m,(lp.single 2 ((chainAdvance (integerFreq M))^[v.1] u)
      (channelBasis m v.2):ℓ²(IntegerChain M,VChannel m)) (e k)=0:=by
    intro v
    exact lp.single_apply_ne _ _ _ (fun h=>hu (chainAdvance_hits_unilateral_only M r i u v.1 k h.symm))
  change HasSum (fun v:ℕ×Fin m=>
      (P.coeff v.1 (channelBasis n β) v.2)•
      (lp.single 2 ((chainAdvance (integerFreq M))^[v.1] u) (channelBasis m v.2):ℓ²(IntegerChain M,VChannel m)) (e k))
      ((physical_to_chain_operator M R hA hexp S (lp.single 2 u (channelBasis n β))) (e k)) at hEval
  simp only [hAll,smul_zero] at hEval
  exact hEval.unique hasSum_zero

/-- The unilateral branch is a genuine reducing block, not merely a
compression; all other source chains have zero output on this target
chain. This is what transports the lower adjoint and Parseval bounds. -/
theorem actual_unilateral_reducing:
    (lpRestrict (E:=VChannel m) (unilateralChainEmbedding M r i)).comp
      (physical_to_chain_operator M R hA hexp S)=
    (actual_unilateral_synthesis M R hA hexp S r i).comp
      (lpRestrict (E:=VChannel n) (unilateralChainEmbedding M r i)):=by
  classical
  let e:=unilateralChainEmbedding M r i
  let T:=physical_to_chain_operator M R hA hexp S
  let U:=actual_unilateral_synthesis M R hA hexp S r i
  let B:ℓ²(IntegerChain M,VChannel n)→L[ℂ]HardySeq (VChannel m):=(lpRestrict e).comp T
  let C:ℓ²(IntegerChain M,VChannel n)→L[ℂ]HardySeq (VChannel m):=U.comp (lpRestrict e)
  have hSingle:∀u:IntegerChain M,∀v:VChannel n,B (lp.single 2 u v)=C (lp.single 2 u v):=by
    intro u v
    by_cases hu:u∈Set.range e
    · obtain ⟨j,rfl⟩:=hu
      have hI:lp.single 2 (e j) v=lpInsert e (lp.single 2 j v):=(lpInsert_single e j v).symm
      rw [hI]
      change lpRestrict e (T (lpInsert e (lp.single 2 j v)))=U (lpRestrict e (lpInsert e (lp.single 2 j v)))
      rw [lpRestrict_insert]
      rfl
    · have hR:lpRestrict e (lp.single 2 u v)=0:=by
        apply lp.ext;funext j
        rw [lpRestrict_apply,lp.single_apply_ne _ _ _ (fun eq=>hu ⟨j,eq⟩)]
        rfl
      change B (lp.single 2 u v)=U (lpRestrict e (lp.single 2 u v))
      rw [hR,map_zero]
      have hV:∑β:Fin n,v β•channelBasis n β=v:=(EuclideanSpace.basisFun (Fin n) ℂ).sum_repr _
      have hSingleExp:(lp.single 2 u v:ℓ²(IntegerChain M,VChannel n))=∑β:Fin n,v β•lp.single 2 u (channelBasis n β):=by
        let L:=lp.lsingle (𝕜:=ℂ) (E:=fun _:IntegerChain M=>VChannel n) 2 u
        calc
          _=L (∑β:Fin n,v β•channelBasis n β):=congrArg L hV.symm
          _=_:=by rw [map_sum];simp_rw [map_smul];rfl
      rw [hSingleExp,map_sum]
      apply Finset.sum_eq_zero
      intro β hβ
      rw [map_smul]
      have hZero:B (lp.single 2 u (channelBasis n β))=0:=by
        apply lp.ext;funext j
        change lpRestrict e (T (lp.single 2 u (channelBasis n β))) j=0
        rw [lpRestrict_apply]
        exact physical_chain_unilateral_outside_coord M R P hA hexp S hS r i u hu j β
      rw [hZero,smul_zero]
  apply ContinuousLinearMap.ext
  intro f
  have hB:HasSum (fun u=>B (lp.single 2 u (f u))) (B f):=(lp.hasSum_single (by simp:(2:ℝ≥0∞) ≠ ⊤) f).mapL B
  have hC:HasSum (fun u=>C (lp.single 2 u (f u))) (C f):=(lp.hasSum_single (by simp:(2:ℝ≥0∞) ≠ ⊤) f).mapL C
  exact hB.unique (hC.congr_fun (fun u=>hSingle u (f u)))

end
end R157
