import R157.HardyChainAdjoint
import R157.HardyKernelNecessity
namespace R157
open Set Filter Function
open scoped ENNReal Topology BigOperators lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {d m n:ℕ}{A:Aut (d+1)}
variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
variable (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)
variable (hA:IntegerCompatible A M)(hexp:Expansive A)
variable (S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1))
variable (hS:HardyPhysicalSynthesis R P S)
variable (r:ChainRoot (integerFreq M))(i:ℤ)

include hS hA hexp

/-- Actual physical frame sufficiency is NOT assumed here: this is the
necessary matrix Hardy row condition and sharp upper operator norm
direction derived from genuine surjectivity and the kernel test. -/
theorem actual_physical_Hardy_frame_necessary (hSurj:Surjective S):
    ∃c:ℝ,0<c ∧ ∀z:ℂ,‖z‖<1→∀v:VChannel m,
      c*‖v‖ ≤ ‖(hardySymbol P.coeff z).adjoint v‖ ∧ 
      ‖(hardySymbol P.coeff z).adjoint v‖ ≤ ‖S‖*‖v‖:=by
  classical
  obtain ⟨c,hc,hLower⟩:=surjective_adjoint_lower S hSurj
  letI:Nonempty (ChainRoot (integerFreq M)):=ChainRoot_nonempty (integerFreq M)
    (fun k hk=>integerFreq_eventually_not_range A M hA hexp hk)
  let r:=Classical.choice (inferInstance:Nonempty (ChainRoot (integerFreq M)))
  let U:=actual_unilateral_synthesis M R hA hexp S r 0
  have hL:∀y:HardySeq (VChannel m),c*‖y‖ ≤ ‖U.adjoint y‖:=by
    intro y
    rw [actual_unilateral_adjoint_norm M R P hA hexp S hS r 0]
    simpa only [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map] using hLower
      (R.basis.repr.symm ((chainPack A M hA hexp m).symm
        (lpInsert (unilateralChainEmbedding M r 0) y)))
  have hN:‖U‖ ≤ ‖S‖:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    change ‖lpRestrict (unilateralChainEmbedding M r 0)
      (physical_to_chain_operator M R hA hexp S (lpInsert (unilateralChainEmbedding M r 0) y))‖ ≤ _
    refine (lpRestrict_norm_le _ _).trans ?_
    unfold physical_to_chain_operator
    change ‖chainPack A M hA hexp m (R.basis.repr
      (S ((chainPack A M hA hexp n).symm (lpInsert (unilateralChainEmbedding M r 0) y))))‖ ≤ _
    simpa only [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map] using
      S.le_opNorm ((chainPack A M hA hexp n).symm (lpInsert (unilateralChainEmbedding M r 0) y))
  refine ⟨c,hc,?_⟩
  intro z hz v
  obtain ⟨h1,h2⟩:=hardy_symbol_bounds_actual P.coeff U
    (actual_unilateral_toeplitz_columns M R P hA hexp S hS r 0) hc.le hL hz v
  exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))⟩
end
end R157
