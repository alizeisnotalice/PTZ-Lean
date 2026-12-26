import R157.HardyPhysicalFrameCriterion
namespace R157
open Set Filter Function
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1400000
variable {K E F:Type*}[Zero K]
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

/-- The genuine unilateral chain supplies the lower norm direction
for the whole operator. Only actual existence of one such orbit is
needed; it is proved separately for expansive integer dilation. -/
theorem actualWholeChainOperator_fiber_lower (f:K→K)
    (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F)){C:ℝ}
    (hC:0 ≤ C)(hU:‖U‖ ≤ C)(hB:‖B‖ ≤ C)(i:ChainLabel f):
    ‖chainFiberOps f U B i‖ ≤ ‖actualWholeChainOperator f U B hC hU hB‖:=by
  let W:=actualWholeChainOperator f U B hC hU hB
  let e:=chainSigmaEquiv f
  let T:=chainFiberOps f U B i
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W)
  intro y
  let a:ℓ²(ChainCoordinates f,E):=(lpReindex e).symm (lpInsert (fiberEmbedding i) y)
  have hF:lpFiber (lpReindex e (W a)) i=T y:=by
    apply lp.ext;funext k
    rw [lpFiber_coord,lpReindex_apply]
    change W a (e ⟨i,k⟩)=_
    rw [actualWholeChainOperator_fiber]
    change T (lpRestrict (fiberEmbedding i) (lpReindex e a)) k=_
    rw [show lpReindex e a=lpInsert (fiberEmbedding i) y from (lpReindex e).apply_symm_apply _,lpRestrict_insert]
  calc
    ‖T y‖=‖lpFiber (lpReindex e (W a)) i‖:=congrArg norm hF.symm
    _ ≤ ‖lpReindex e (W a)‖:=lpRestrict_norm_le _ _
    _=‖W a‖:=LinearIsometryEquiv.norm_map _ _
    _ ≤ ‖W‖*‖a‖:=W.le_opNorm a
    _=‖W‖*‖y‖:=by
      have hN:‖a‖=‖y‖:=(LinearIsometryEquiv.norm_map (lpReindex e).symm _).trans
        ((lpInsert (fiberEmbedding i)).norm_map y)
      rw [hN]

theorem actualWholeChainOperator_lower (f:K→K)(r:ChainRoot f)
    (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F)){C:ℝ}
    (hC:0 ≤ C)(hU:‖U‖ ≤ C)(hB:‖B‖ ≤ C):
    ‖U‖ ≤ ‖actualWholeChainOperator f U B hC hU hB‖:=
  actualWholeChainOperator_fiber_lower f U B hC hU hB (some (r,0))

variable {d m n:ℕ}{A:Aut (d+1)}
variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)

include hA hexp

theorem boundedHardyWholeChain_norm_lower (P:HardyMatrixData m n)(C:ℝ)(hC:0 ≤ C)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C):
    ∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ ‖boundedHardyWholeChain M P C hC hP‖:=by
  letI:Nonempty (ChainRoot (integerFreq M)):=ChainRoot_nonempty (integerFreq M)
    (fun k hk=>integerFreq_eventually_not_range A M hA hexp hk)
  let r:=Classical.choice (inferInstance:Nonempty (ChainRoot (integerFreq M)))
  intro z hz
  refine ((boundedHardyMultiplier_norm_characterization P C hC hP).2 z hz).trans ?_
  exact actualWholeChainOperator_lower (integerFreq M) r _ _ _ _ _

theorem boundedHardyPhysical_norm_exact (R:ReferenceMultiwavelet A m)
    (P:HardyMatrixData m n)(C:ℝ)(hC:0 ≤ C)(hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C):
    ‖boundedHardyPhysicalSynthesis M R P hA hexp C hC hP‖=‖boundedHardyWholeChain M P C hC hP‖:=by
  let S:=boundedHardyPhysicalSynthesis M R P hA hexp C hC hP
  let T:=boundedHardyWholeChain M P C hC hP
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro a
    change ‖R.basis.repr.symm ((chainPack A M hA hexp m).symm (T (chainPack A M hA hexp n a)))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (chainPack A M hA hexp n a)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S)
    intro b
    let a:ℓ²(MultiIndex (d+1) n,ℂ):=(chainPack A M hA hexp n).symm b
    have hEq:‖S a‖=‖T b‖:=by
      change ‖R.basis.repr.symm ((chainPack A M hA hexp m).symm
        (T (chainPack A M hA hexp n ((chainPack A M hA hexp n).symm b))))‖=_
      rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    rw [←hEq,←(chainPack A M hA hexp n).symm.norm_map b]
    exact S.le_opNorm a

theorem boundedHardyPhysicalRight_norm_exact (R:ReferenceMultiwavelet A m)
    (Q:HardyMatrixData n m)(D:ℝ)(hD:0 ≤ D)(hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D):
    ‖boundedHardyPhysicalRight M hA hexp R Q D hD hQ‖=‖boundedHardyWholeChain M Q D hD hQ‖:=by
  let S:=boundedHardyPhysicalRight M hA hexp R Q D hD hQ
  let T:=boundedHardyWholeChain M Q D hD hQ
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro a
    change ‖(chainPack A M hA hexp n).symm (T (chainPack A M hA hexp m (R.basis.repr a)))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm (chainPack A M hA hexp m (R.basis.repr a))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S)
    intro b
    let a:=R.basis.repr.symm ((chainPack A M hA hexp m).symm b)
    have hEq:‖S a‖=‖T b‖:=by
      change ‖(chainPack A M hA hexp n).symm (T (chainPack A M hA hexp m
        (R.basis.repr (R.basis.repr.symm ((chainPack A M hA hexp m).symm b)))))‖=_
      rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map]
    rw [←hEq]
    have H:‖a‖=‖b‖:=by simp [a,LinearIsometryEquiv.norm_map]
    rw [←H]
    exact S.le_opNorm a

/-- True upper and lower characterization of the interior analytic
symbol norm for both actual all-chain synthesis and its inverse,
with no boundary-integral identification premise. -/
theorem actual_Hardy_physical_norm_characterization (R:ReferenceMultiwavelet A m)
    (P:HardyMatrixData m n)(C:ℝ)(hC:0 ≤ C)(hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C):
    ‖boundedHardyPhysicalSynthesis M R P hA hexp C hC hP‖ ≤ C∧
      ∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ ‖boundedHardyPhysicalSynthesis M R P hA hexp C hC hP‖:=by
  refine ⟨boundedHardyPhysicalSynthesis_norm M R P hA hexp C hC hP,?_⟩
  rw [boundedHardyPhysical_norm_exact M hA hexp R P C hC hP]
  exact boundedHardyWholeChain_norm_lower M hA hexp P C hC hP
end
end R157
