import R157.HardyChainPhysicalBase
namespace R157
open Set Filter Finset Function
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {d m n:ℕ}{A:Aut (d+1)}
variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
variable (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n)
variable (hA:IntegerCompatible A M)(hexp:Expansive A)
variable (C:ℝ)(hC:0 ≤ C)(hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)
/-- The genuine single vector is independent of the chosen decidable
equality instance. Normalize this before specializing an abstract
chain to an actual integer lattice so the elaborator need not reduce
the entire orbit classifier to compare two instance terms. -/
lemma lp_single_classical_eq {I E:Type*}[NormedAddCommGroup E]
    (deq:DecidableEq I)(i:I)(x:E):
    @lp.single I (fun _=>E) _ deq 2 i x=
      @lp.single I (fun _=>E) _ (Classical.decEq I) 2 i x:=by
  rw [show deq=Classical.decEq I from Subsingleton.elim _ _]

set_option maxHeartbeats 1000000 in
theorem boundedHardyWholeChain_column (u v:IntegerChain M)(x:VChannel n):
    boundedHardyWholeChain M P C hC hP (lp.single 2 u x) v=
      chartToeplitzEntry (integerFreq M) P.coeff u v x:=by
  classical
  unfold boundedHardyWholeChain
  have H:=actualWholeChainOperator_column (integerFreq M) P.coeff
    (boundedHardyMultiplier P C hC hP) (boundedHardyMultiplier_columns P C hC hP)
    hC (boundedHardyMultiplier_norm_characterization P C hC hP).1 u v x
  simp only [lp_single_classical_eq] at H ⊢
  exact H

set_option maxHeartbeats 1000000 in
theorem boundedHardyPhysical_column_chart (u:IntegerChain M)(β:Fin n):
    boundedHardyWholeChain M P C hC hP (lp.single 2 u (channelBasis n β))=
      chainPack A M hA hexp m (R.basis.repr (actualSpatialAffine A
       (chainPhysical (integerFreq M) u).1 (chainPhysical (integerFreq M) u).2
       (physicalHardyGenerator R P β))):=by
  classical
  apply lp.ext
  funext v
  change boundedHardyWholeChain M P C hC hP (lp.single 2 u (channelBasis n β)) v=
      chainPack A M hA hexp m (R.basis.repr (actualSpatialAffine A
       (chainPhysical (integerFreq M) u).1 (chainPhysical (integerFreq M) u).2
       (physicalHardyGenerator R P β))) v
  exact (boundedHardyWholeChain_column M P C hC hP u v (channelBasis n β)).trans
    (chainAffine_coordinate M R P hA hexp u v β).symm

set_option maxHeartbeats 2000000 in
theorem boundedHardyPhysicalSynthesis_actual:
    HardyPhysicalSynthesis R P (boundedHardyPhysicalSynthesis M R P hA hexp C hC hP):=by
  classical
  intro w
  obtain ⟨u,hu⟩:=(actualIntegerChainEquiv A M hA hexp).surjective w.1
  have hPhys:chainPhysical (integerFreq M) u=w.1:=hu
  have hW:chainPack A M hA hexp n (lp.single 2 w 1)=lp.single 2 u (channelBasis n w.2):=by
    have h:=chainPack_basis_single M hA hexp n u w.2
    rw [hPhys] at h
    simpa using h
  have hCol:=boundedHardyPhysical_column_chart M R P hA hexp C hC hP u w.2
  rw [hPhys] at hCol
  apply R.basis.repr.injective
  apply (chainPack A M hA hexp m).injective
  exact (boundedHardyPhysicalSynthesis_chart M R P hA hexp C hC hP _).trans
    ((congrArg (boundedHardyWholeChain M P C hC hP) hW).trans hCol)
end
end R157
