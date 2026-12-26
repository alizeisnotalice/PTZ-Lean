import R157.HardyWholeChain
import R157.HardyAnalyticRightInverse
namespace R157
open Set Filter Finset Function
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {K:Type*}[Zero K]
local instance : DecidableEq K := Classical.decEq K
variable {d m n:ℕ}{A:Aut (d+1)}

def chainDelay (f:K→K):ChainCoordinates f→ChainCoordinates f→Option ℕ
  | Sum.inl j,Sum.inl k=>if j ≤ k then some (k-j).toNat else none
  | Sum.inr (r,i,j),Sum.inr (s,l,k)=>if r=s ∧ i=l ∧ j ≤ k then some (k-j) else none
  | _, _ =>none

lemma chainAdvance_bilateral (f:K→K)(i:ℤ)(j:ℕ):
    ((chainAdvance f)^[j]) (Sum.inl i)=Sum.inl (i+(j:ℤ)):=by
  induction j with
  |zero=>simp
  |succ j ih=>rw [Function.iterate_succ_apply',ih];simp [chainAdvance,Nat.cast_succ,add_assoc]
lemma chainAdvance_other_unilateral (f:K→K)(r:ChainRoot f)(i:ℤ)(k j:ℕ):
    ((chainAdvance f)^[j]) (Sum.inr (r,i,k))=Sum.inr (r,i,k+j):=by
  induction j with
  |zero=>simp
  |succ j ih=>rw [Function.iterate_succ_apply',ih];simp [chainAdvance,Nat.add_assoc]

/-- The actual chain advancement determines a unique nonnegative
delay, including the full translation-zero bilateral chain. -/
lemma chainDelay_iff (f:K→K)(u v:ChainCoordinates f)(j:ℕ):
    chainDelay f u v=some j ↔ ((chainAdvance f)^[j]) u=v:=by
  classical
  rcases u with i|⟨r,i,k⟩ <;> rcases v with l|⟨s,l,q⟩
  · rw [chainDelay,chainAdvance_bilateral,Sum.inl.injEq]
    split_ifs with h
    · simp only [Option.some.injEq]
      omega
    · simp only [reduceCtorEq,false_iff]
      omega
  · simp [chainDelay,chainAdvance_bilateral]
  · simp [chainDelay,chainAdvance_other_unilateral]
  · rw [chainDelay,chainAdvance_other_unilateral,Sum.inr.injEq]
    by_cases h:r=s ∧ i=l ∧ k ≤ q
    · obtain ⟨rfl,rfl,hk⟩:=h
      simp [hk,Prod.ext_iff]
      omega
    · rw [if_neg h]
      simp only [reduceCtorEq,false_iff]
      intro he
      apply h
      have hr:=congrArg Prod.fst he
      have hi:=congrArg (fun z:ChainRoot f×ℤ×ℕ=>z.2.1) he
      have hq:=congrArg (fun z:ChainRoot f×ℤ×ℕ=>z.2.2) he
      change k+j=q at hq
      exact ⟨hr,hi,by omega⟩

lemma chartToeplitzEntry_delay {E F:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E]
    [NormedAddCommGroup F][InnerProductSpace ℂ F] (f:K→K)(P:ℕ→E→L[ℂ]F)
    (u v:ChainCoordinates f)(x:E):chartToeplitzEntry f P u v x=
      (chainDelay f u v).elim 0 (fun j=>P j x):=by
  classical
  rcases u with i|⟨r,i,k⟩ <;> rcases v with l|⟨s,l,q⟩ <;>
    simp only [chartToeplitzEntry,chainDelay] <;> first | rfl | (split_ifs <;> rfl)

variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
variable (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)
variable (hA:IntegerCompatible A M)(hexp:Expansive A)
variable (C:ℝ)(hC:0 ≤ C)(hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)

def boundedHardyWholeChain:
    ℓ²(IntegerChain M,VChannel n)→L[ℂ]ℓ²(IntegerChain M,VChannel m):=
  actualWholeChainOperator (integerFreq M) (boundedHardyMultiplier P C hC hP)
    (actualBilateralLift P.coeff (boundedHardyMultiplier P C hC hP)
      (boundedHardyMultiplier_columns P C hC hP) hC
      (boundedHardyMultiplier_norm_characterization P C hC hP).1)
    hC (boundedHardyMultiplier_norm_characterization P C hC hP).1
    (actualBilateralLift_bound P.coeff (boundedHardyMultiplier P C hC hP)
      (boundedHardyMultiplier_columns P C hC hP) hC
      (boundedHardyMultiplier_norm_characterization P C hC hP).1)

lemma boundedHardyWholeChain_norm:‖boundedHardyWholeChain M P C hC hP‖ ≤ C:=
  actualWholeChainOperator_norm _ _ _ _ _ _

/-- Actual bounded synthesis in physical L² of the prescribed
zero-translate Hardy tuple, constructed via all the genuine chains. -/
def boundedHardyPhysicalSynthesis:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1):=
  R.basis.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((chainPack A M hA hexp m).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((boundedHardyWholeChain M P C hC hP).comp
        (chainPack A M hA hexp n).toLinearIsometry.toContinuousLinearMap))
lemma boundedHardyPhysicalSynthesis_norm:
    ‖boundedHardyPhysicalSynthesis M R P hA hexp C hC hP‖ ≤ C:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro a
  change ‖R.basis.repr.symm ((chainPack A M hA hexp m).symm
    (boundedHardyWholeChain M P C hC hP (chainPack A M hA hexp n a)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  refine ((boundedHardyWholeChain M P C hC hP).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (boundedHardyWholeChain_norm M P C hC hP) (norm_nonneg _)

lemma chainAffine_coordinate (u v:IntegerChain M)(β:Fin n):
    chainPack A M hA hexp m (R.basis.repr (actualSpatialAffine A
      (chainPhysical (integerFreq M) u).1 (chainPhysical (integerFreq M) u).2
      (physicalHardyGenerator R P β))) v=
      chartToeplitzEntry (integerFreq M) P.coeff u v (channelBasis n β):=by
  classical
  let k:=chainPhysical (integerFreq M) u
  let L:FreqL2 (d+1)→L[ℂ]ℓ²(IntegerChain M,VChannel m):=
    (chainPack A M hA hexp m).toLinearIsometry.toContinuousLinearMap.comp
      R.basis.repr.toLinearIsometry.toContinuousLinearMap
  let g:=actualSpatialAffine A k.1 k.2 (physicalHardyGenerator R P β)
  have hSum:HasSum (fun w:ℕ×Fin m=>P.coeff w.1 (channelBasis n β) w.2 •
      lp.single 2 ((chainAdvance (integerFreq M))^[w.1] u) (channelBasis m w.2)) (L g):=by
    refine ((physicalHardyGenerator_affine_expansion R P M hA k.1 k.2 β).mapL L).congr_fun ?_
    rintro ⟨j,α⟩
    symm
    change L (P.coeff j (channelBasis n β) α • R.basis ((k.1+(j:ℤ),(integerFreq M)^[j] k.2),α))=_
    rw [map_smul,show (k.1+(j:ℤ),(integerFreq M)^[j] k.2)=
      chainPhysical (integerFreq M) ((chainAdvance (integerFreq M))^[j] u) from
      (chainPhysical_iterate_advance M u j).symm]
    change P.coeff j (channelBasis n β) α•
      chainPack A M hA hexp m (R.basis.repr (R.basis
        (chainPhysical (integerFreq M) ((chainAdvance (integerFreq M))^[j] u),α)))=_
    rw [R.basis.repr_self,chainPack_basis_single M hA hexp]
  have hEval:=hSum.mapL (lp.evalCLM (p:=2) (𝕜:=ℂ) (E:=fun _:IntegerChain M=>VChannel m) v)
  change HasSum (fun w:ℕ×Fin m=> P.coeff w.1 (channelBasis n β) w.2 •
      (lp.single 2 ((chainAdvance (integerFreq M))^[w.1] u) (channelBasis m w.2):ℓ²(IntegerChain M,VChannel m)) v) (L g v) at hEval
  have hPoint:∀w:ℕ×Fin m,(lp.single 2 ((chainAdvance (integerFreq M))^[w.1] u) (channelBasis m w.2):ℓ²(IntegerChain M,VChannel m)) v=
    if v=(chainAdvance (integerFreq M))^[w.1] u then channelBasis m w.2 else 0:=by
    intro w
    split_ifs with he
    · subst v;rw [lp.single_apply_self]
    · exact lp.single_apply_ne _ _ _ he
  simp_rw [hPoint] at hEval
  change L g v=_
  rw [chartToeplitzEntry_delay]
  cases hDel:chainDelay (integerFreq M) u v with
  | none =>
    have hZ:∀j:ℕ, v ≠ (chainAdvance (integerFreq M))^[j] u:=by
      intro j he
      have H:=(chainDelay_iff (integerFreq M) u v j).2 he.symm
      rw [hDel] at H
      contradiction
    simp only [hZ,if_false,smul_zero] at hEval
    exact hEval.unique hasSum_zero
  | some j =>
    let s:Finset (ℕ×Fin m):=({j}:Finset ℕ).product Finset.univ
    have hIff:∀l:ℕ,v=(chainAdvance (integerFreq M))^[l] u ↔ l=j:=by
      intro l
      rw [eq_comm,←chainDelay_iff,hDel,Option.some.injEq,eq_comm]
    simp_rw [hIff] at hEval
    have hZ:∀w:ℕ×Fin m,w∉s→P.coeff w.1 (channelBasis n β) w.2•
      (if w.1=j then channelBasis m w.2 else 0)=0:=by
      intro w hw
      have hNe:w.1 ≠ j:=by
        intro he
        apply hw
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he,Finset.mem_univ _⟩
      simp [hNe]
    have hExact:L g v=(∑w∈s,P.coeff w.1 (channelBasis n β) w.2•
        (if w.1=j then channelBasis m w.2 else 0)):=hEval.unique (hasSum_sum_of_ne_finset_zero hZ)
    rw [hExact]
    have hR:=Finset.sum_product ({j}:Finset ℕ) (Finset.univ:Finset (Fin m))
      (fun w:ℕ×Fin m=>P.coeff w.1 (channelBasis n β) w.2•
        (if w.1=j then channelBasis m w.2 else 0))
    refine hR.trans ?_
    simp only [Finset.sum_singleton,if_pos rfl,Option.elim_some]
    exact (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr _

/-- Exact cancellation of the two physical chart isometries, proved
separately to keep the coefficient comparison transparent. -/
theorem boundedHardyPhysicalSynthesis_chart (a:ℓ²(MultiIndex (d+1) n,ℂ)):
    chainPack A M hA hexp m (R.basis.repr
      (boundedHardyPhysicalSynthesis M R P hA hexp C hC hP a))=
      boundedHardyWholeChain M P C hC hP (chainPack A M hA hexp n a):=by
  change chainPack A M hA hexp m (R.basis.repr (R.basis.repr.symm
    ((chainPack A M hA hexp m).symm (boundedHardyWholeChain M P C hC hP
      (chainPack A M hA hexp n a)))))=_
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

end
end R157
