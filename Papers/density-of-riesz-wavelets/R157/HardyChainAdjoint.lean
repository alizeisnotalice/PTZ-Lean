import R157.HardyUnilateralReceiver
import R157.HardyConstantSynthesis
import Mathlib.Analysis.Normed.Operator.Banach
namespace R157
open Set Filter Function
open scoped ENNReal Topology BigOperators lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {E F:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

/-- Actual Hilbert analysis of a surjective bounded synthesis is
bounded below, derived from the Banach open mapping norm-preimage
theorem and the genuine adjoint pairing. -/
theorem surjective_adjoint_lower (S:E→L[ℂ]F)(hS:Surjective S):
    ∃c:ℝ,0<c ∧ ∀y:F,c*‖y‖ ≤ ‖S.adjoint y‖:=by
  obtain ⟨C,hC,hPre⟩:=ContinuousLinearMap.exists_preimage_norm_le S hS
  refine ⟨C⁻¹,inv_pos.mpr hC,?_⟩
  intro y
  by_cases hy:y=0
  · simp [hy]
  obtain ⟨x,hx,hN⟩:=hPre y
  have hP:‖y‖^2 ≤ ‖S.adjoint y‖*C*‖y‖:=by
    calc
      ‖y‖^2=‖inner ℂ (S x) y‖:=by rw [hx,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]
      _=‖inner ℂ x (S.adjoint y)‖:=by rw [ContinuousLinearMap.adjoint_inner_right]
      _ ≤ ‖x‖*‖S.adjoint y‖:=norm_inner_le_norm _ _
      _ ≤ ‖S.adjoint y‖*C*‖y‖:=by
        calc
          _ ≤ (C*‖y‖)*‖S.adjoint y‖:=mul_le_mul_of_nonneg_right hN (norm_nonneg _)
          _=_:=by ring
  have hy':0<‖y‖:=norm_pos_iff.mpr hy
  have h:‖y‖ ≤ ‖S.adjoint y‖*C:=by
    nlinarith [show 0<‖y‖ from hy',show ‖y‖^2 ≤ (‖S.adjoint y‖*C)*‖y‖ from hP]
  rw [←div_eq_inv_mul]
  exact (div_le_iff₀ hC).2 h

lemma adjoint_equiv_apply (e:E≃ₗᵢ[ℂ]F)(y:F):
    e.toLinearIsometry.toContinuousLinearMap.adjoint y=e.symm y:=by
  have h:e.toLinearIsometry.toContinuousLinearMap=(e:E→L[ℂ]F):=rfl
  rw [h,LinearIsometryEquiv.adjoint_eq_symm]
  rfl

variable {d m n:ℕ}{A:Aut (d+1)}
variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
variable (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)
variable (hA:IntegerCompatible A M)(hexp:Expansive A)
variable (S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1))
variable (hS:HardyPhysicalSynthesis R P S)
variable (r:ChainRoot (integerFreq M))(i:ℤ)

lemma actual_chain_operator_adjoint_norm (y:ℓ²(IntegerChain M,VChannel m)):
    ‖(physical_to_chain_operator M R hA hexp S).adjoint y‖=
      ‖S.adjoint (R.basis.repr.symm ((chainPack A M hA hexp m).symm y))‖:=by
  unfold physical_to_chain_operator
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]
  rw [adjoint_equiv_norm,adjoint_equiv_apply,adjoint_equiv_apply]

include hS

lemma actual_unilateral_adjoint_embed (y:HardySeq (VChannel m)):
    (physical_to_chain_operator M R hA hexp S).adjoint
      (lpInsert (unilateralChainEmbedding M r i) y)=
    lpInsert (unilateralChainEmbedding M r i)
      ((actual_unilateral_synthesis M R hA hexp S r i).adjoint y):=by
  have H:=congrArg ContinuousLinearMap.adjoint
    (actual_unilateral_reducing M R P hA hexp S hS r i)
  simp only [ContinuousLinearMap.adjoint_comp,lpRestrict,ContinuousLinearMap.adjoint_adjoint] at H
  exact DFunLike.congr_fun H y

lemma actual_unilateral_adjoint_norm (y:HardySeq (VChannel m)):
    ‖(actual_unilateral_synthesis M R hA hexp S r i).adjoint y‖=
      ‖S.adjoint (R.basis.repr.symm ((chainPack A M hA hexp m).symm
        (lpInsert (unilateralChainEmbedding M r i) y)))‖:=by
  rw [←(lpInsert (unilateralChainEmbedding M r i)).norm_map,
    ←actual_unilateral_adjoint_embed M R P hA hexp S hS r i,
    actual_chain_operator_adjoint_norm M R hA hexp S]

include hA hexp

/-- Actual source Parseval synthesis cannot have positive dilation
coefficients, using the genuine geometry of any unilateral chain. -/
theorem actual_physical_Hardy_parseval_constant
    (hIso:∀y:FreqL2 (d+1),‖S.adjoint y‖=‖y‖):
    (∀v:VChannel m,‖(P.coeff 0).adjoint v‖=‖v‖) ∧ 
      ∀j:ℕ,0<j→P.coeff j=0:=by
  classical
  letI:Nonempty (ChainRoot (integerFreq M)):=ChainRoot_nonempty (integerFreq M)
    (fun k hk=>integerFreq_eventually_not_range A M hA hexp hk)
  let r:=Classical.choice (inferInstance:Nonempty (ChainRoot (integerFreq M)))
  apply actual_parseval_toeplitz_constant P.coeff (actual_unilateral_synthesis M R hA hexp S r 0)
    (actual_unilateral_toeplitz_columns M R P hA hexp S hS r 0)
  intro y
  rw [actual_unilateral_adjoint_norm M R P hA hexp S hS r 0,hIso]
  simp only [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

end
end R157
