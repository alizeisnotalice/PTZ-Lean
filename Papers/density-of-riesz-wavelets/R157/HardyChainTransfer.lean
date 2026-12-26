import R157.PhysicalHardyTuple
import R157.HardyParsevalRows
namespace R157
open Set Filter Function Finset
open scoped ENNReal Topology lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {d m n:ℕ}{A:Aut (d+1)}
variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
abbrev IntegerChain (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ):=ChainCoordinates (integerFreq M)

/-- True source synthesis condition, on physical affine atoms in the
actual full-dimensional L². Frame/Parseval conditions are imposed only
when invoking the corresponding implications. -/
def HardyPhysicalSynthesis (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)
    (S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1)):Prop:=
  ∀u:MultiIndex (d+1) n,S (lp.single 2 u 1)=
    actualSpatialAffine A u.1.1 u.1.2 (physicalHardyGenerator R P u.2)

def chainChannelIndex (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A)(q:ℕ):
    (IntegerChain M×Fin q)≃MultiIndex (d+1) q:=
  (actualIntegerChainEquiv A M hA hexp).prodCongr (Equiv.refl _)
def chainPack (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A)(q:ℕ):
    ℓ²(MultiIndex (d+1) q,ℂ)≃ₗᵢ[ℂ]ℓ²(IntegerChain M,VChannel q):=
  (lpReindex (chainChannelIndex A M hA hexp q)).trans (lpChannelPack (IntegerChain M) q)
lemma chainPack_apply (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A)(q:ℕ)
    (f:ℓ²(MultiIndex (d+1) q,ℂ))(u:IntegerChain M)(β:Fin q):
    chainPack A M hA hexp q f u β=f ((chainPhysical (integerFreq M) u),β):=rfl

def physical_to_chain_operator (R:ReferenceMultiwavelet A m)
    (hA:IntegerCompatible A M)(hexp:Expansive A)
    (S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1)):
    ℓ²(IntegerChain M,VChannel n)→L[ℂ]ℓ²(IntegerChain M,VChannel m):=
  (chainPack A M hA hexp m).toLinearIsometry.toContinuousLinearMap.comp
    (R.basis.repr.toLinearIsometry.toContinuousLinearMap.comp
      (S.comp (chainPack A M hA hexp n).symm.toLinearIsometry.toContinuousLinearMap))

lemma chainPack_basis_single (hA:IntegerCompatible A M)(hexp:Expansive A)(q:ℕ)
    (u:IntegerChain M)(β:Fin q):
    chainPack A M hA hexp q (lp.single 2 ((chainPhysical (integerFreq M) u),β) 1)=
      lp.single 2 u (channelBasis q β):=by
  classical
  apply lp.ext;funext v
  apply WithLp.ofLp_injective;funext α
  rw [chainPack_apply,lp.single_apply,lp.single_apply]
  have hInj:=chainPhysical_injective (integerFreq M) (integerFreq_injective A M hA) (integerFreq_zero M)
  by_cases h:v=u
  · subst v
    simp only [Pi.single_eq_same,channelBasis_coords]
    by_cases hα:α=β
    · subst α;simp
    · rw [Pi.single_eq_of_ne (fun H=>hα (congrArg Prod.snd H)),if_neg hα]
  · have hPhys:chainPhysical (integerFreq M) v ≠ chainPhysical (integerFreq M) u:=fun H=>h (hInj H)
    simp [h,hPhys,Prod.ext_iff]

lemma chainPhysical_iterate_advance (u:IntegerChain M)(j:ℕ):
    chainPhysical (integerFreq M) ((chainAdvance (integerFreq M))^[j] u)=
      (((chainPhysical (integerFreq M) u).1+(j:ℤ)),
        ((integerFreq M)^[j]) (chainPhysical (integerFreq M) u).2):=by
  induction j with
  |zero=>simp
  |succ j ih=>
    rw [Function.iterate_succ_apply',actualChainEquiv_advance _ (integerFreq_zero M),ih,
      Function.iterate_succ_apply',Nat.cast_succ,add_assoc]

lemma chainAdvance_unilateral (r:ChainRoot (integerFreq M))(i:ℤ)(k j:ℕ):
    ((chainAdvance (integerFreq M))^[j]) (Sum.inr (r,i,k))=Sum.inr (r,i,k+j):=by
  induction j with
  |zero=>simp
  |succ j ih=>rw [Function.iterate_succ_apply',ih];simp [chainAdvance,Nat.add_assoc]

/-- Full actual column expansion in the physical chain coordinates.
Specifically all outputs of one source atom stay on that same chain. -/
theorem actual_chain_column_expansion (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)
    (hA:IntegerCompatible A M)(hexp:Expansive A)
    (S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1))(hS:HardyPhysicalSynthesis R P S)
    (u:IntegerChain M)(β:Fin n):
    HasSum (fun v:ℕ×Fin m=>P.coeff v.1 (channelBasis n β) v.2 •
      lp.single 2 ((chainAdvance (integerFreq M))^[v.1] u) (channelBasis m v.2))
      (physical_to_chain_operator M R hA hexp S (lp.single 2 u (channelBasis n β))):=by
  let k:=chainPhysical (integerFreq M) u
  let C:FreqL2 (d+1)→L[ℂ]ℓ²(IntegerChain M,VChannel m):=
    (chainPack A M hA hexp m).toLinearIsometry.toContinuousLinearMap.comp
      R.basis.repr.toLinearIsometry.toContinuousLinearMap
  have hP:=physicalHardyGenerator_affine_expansion R P M hA k.1 k.2 β
  have hT:=hP.mapL C
  have hB:(chainPack A M hA hexp n).symm (lp.single 2 u (channelBasis n β))=
      lp.single 2 (k,β) 1:=by
    apply (chainPack A M hA hexp n).injective
    rw [LinearIsometryEquiv.apply_symm_apply,chainPack_basis_single M hA hexp]
  have hR:physical_to_chain_operator M R hA hexp S (lp.single 2 u (channelBasis n β))=
      C (actualSpatialAffine A k.1 k.2 (physicalHardyGenerator R P β)):=by
    change C (S ((chainPack A M hA hexp n).symm (lp.single 2 u (channelBasis n β))))=_
    rw [hB,hS]
  rw [hR]
  refine hT.congr_fun ?_
  rintro ⟨j,α⟩
  symm
  change C (P.coeff j (channelBasis n β) α •
    R.basis (((k.1+(j:ℤ)),(integerFreq M)^[j] k.2),α))=_
  rw [map_smul,show ((k.1+(j:ℤ)),(integerFreq M)^[j] k.2)=
      chainPhysical (integerFreq M) ((chainAdvance (integerFreq M))^[j] u) from
      (chainPhysical_iterate_advance M u j).symm]
  change P.coeff j (channelBasis n β) α •
    chainPack A M hA hexp m (R.basis.repr (R.basis
      (chainPhysical (integerFreq M) ((chainAdvance (integerFreq M))^[j] u),α)))=_
  rw [R.basis.repr_self,chainPack_basis_single M hA hexp]

def unilateralChainEmbedding (r:ChainRoot (integerFreq M))(i:ℤ):ℕ↪IntegerChain M where
  toFun k:=Sum.inr (r,i,k)
  inj':=fun k l h=>congrArg (fun v:ChainRoot (integerFreq M)×ℤ×ℕ=>v.2.2) (Sum.inr.inj h)
lemma unilateralChainEmbedding_apply (r:ChainRoot (integerFreq M))(i:ℤ)(k:ℕ):
    unilateralChainEmbedding M r i k=Sum.inr (r,i,k):=rfl

/-- Actual restriction of true physical synthesis onto one genuine
unilateral chain, with coefficient column precisely the claimed
Toeplitz matrix. Surjectivity/Parseval implications need also the
reducing-block argument below. -/
def actual_unilateral_synthesis (R:ReferenceMultiwavelet A m)
    (hA:IntegerCompatible A M)(hexp:Expansive A)
    (S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1))
    (r:ChainRoot (integerFreq M))(i:ℤ):
    HardySeq (VChannel n)→L[ℂ]HardySeq (VChannel m):=
  (lpRestrict (E:=VChannel m) (unilateralChainEmbedding M r i)).comp
    ((physical_to_chain_operator M R hA hexp S).comp
      (lpInsert (E:=VChannel n) (unilateralChainEmbedding M r i)).toContinuousLinearMap)

end
end R157
