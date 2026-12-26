import R157.HardyChainPhysicalSynthesis
import R157.HardyFrameNecessity
namespace R157
open Set Filter Function
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1500000
variable {d m n:ℕ}{A:Aut (d+1)}
variable (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
variable (hA:IntegerCompatible A M)(hexp:Expansive A)

theorem boundedHardyWholeChain_right (P:HardyMatrixData m n)(Q:HardyMatrixData n m)
    (C D:ℝ)(hC:0 ≤ C)(hD:0 ≤ D)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)
    (hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D)
    (hRight:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,hardySymbol P.coeff z (hardySymbol Q.coeff z v)=v):
    (boundedHardyWholeChain M P C hC hP).comp (boundedHardyWholeChain M Q D hD hQ)=1:=by
  have hU:=actual_Hardy_right_inverse P Q C D hC hD hP hQ hRight
  have hB:=actual_bilateral_right_inverse P.coeff Q.coeff
    (boundedHardyMultiplier P C hC hP) (boundedHardyMultiplier Q D hD hQ)
    (boundedHardyMultiplier_columns P C hC hP) (boundedHardyMultiplier_columns Q D hD hQ)
    hC hD (boundedHardyMultiplier_norm_characterization P C hC hP).1
    (boundedHardyMultiplier_norm_characterization Q D hD hQ).1 hU
  exact actualWholeChainOperator_right _ _ _ _ _ _ _ _ _ _ _ hU hB

variable (R:ReferenceMultiwavelet A m)
def boundedHardyPhysicalRight (Q:HardyMatrixData n m)(D:ℝ)(hD:0 ≤ D)
    (hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D):
    FreqL2 (d+1)→L[ℂ]ℓ²(MultiIndex (d+1) n,ℂ):=
  (chainPack A M hA hexp n).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((boundedHardyWholeChain M Q D hD hQ).comp
      ((chainPack A M hA hexp m).toLinearIsometry.toContinuousLinearMap.comp
        R.basis.repr.toLinearIsometry.toContinuousLinearMap))

lemma boundedHardyPhysicalRight_norm (Q:HardyMatrixData n m)(D:ℝ)(hD:0 ≤ D)
    (hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D):
    ‖boundedHardyPhysicalRight M hA hexp R Q D hD hQ‖ ≤ D:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro a
  change ‖(chainPack A M hA hexp n).symm (boundedHardyWholeChain M Q D hD hQ
    (chainPack A M hA hexp m (R.basis.repr a)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  refine ((boundedHardyWholeChain M Q D hD hQ).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (boundedHardyWholeChain_norm M Q D hD hQ) (norm_nonneg _)

lemma boundedHardyPhysical_right (P:HardyMatrixData m n)(Q:HardyMatrixData n m)
    (C D:ℝ)(hC:0 ≤ C)(hD:0 ≤ D)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)
    (hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D)
    (hRight:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,hardySymbol P.coeff z (hardySymbol Q.coeff z v)=v):
    (boundedHardyPhysicalSynthesis M R P hA hexp C hC hP).comp
      (boundedHardyPhysicalRight M hA hexp R Q D hD hQ)=1:=by
  apply ContinuousLinearMap.ext
  intro x
  have H:=DFunLike.congr_fun (boundedHardyWholeChain_right M P Q C D hC hD hP hQ hRight)
    (chainPack A M hA hexp m (R.basis.repr x))
  change boundedHardyWholeChain M P C hC hP (boundedHardyWholeChain M Q D hD hQ
    (chainPack A M hA hexp m (R.basis.repr x)))=chainPack A M hA hexp m (R.basis.repr x) at H
  change R.basis.repr.symm ((chainPack A M hA hexp m).symm
    (boundedHardyWholeChain M P C hC hP (chainPack A M hA hexp n
      ((chainPack A M hA hexp n).symm (boundedHardyWholeChain M Q D hD hQ
        (chainPack A M hA hexp m (R.basis.repr x)))))))=x
  rw [LinearIsometryEquiv.apply_symm_apply,H,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]

include M hA hexp

/-- Actual physical affine frame from a bounded analytic symbol and
a proved bounded analytic right inverse. The matrix Corona receiver
is separated; it is not assumed as part of this theorem's conclusion. -/
theorem actual_Hardy_frame_from_right_inverse (P:HardyMatrixData m n)(Q:HardyMatrixData n m)
    (C D:ℝ)(hC:0 ≤ C)(hD:0 ≤ D)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)
    (hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D)
    (hR:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,hardySymbol P.coeff z (hardySymbol Q.coeff z v)=v):
    ∃S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1),
      HardyPhysicalSynthesis R P S ∧ Surjective S ∧ ‖S‖ ≤ C:=by
  let S:=boundedHardyPhysicalSynthesis M R P hA hexp C hC hP
  let T:=boundedHardyPhysicalRight M hA hexp R Q D hD hQ
  have hST:S.comp T=1:=boundedHardyPhysical_right M hA hexp R P Q C D hC hD hP hQ hR
  refine ⟨S,boundedHardyPhysicalSynthesis_actual M R P hA hexp C hC hP,?_ ,
    boundedHardyPhysicalSynthesis_norm M R P hA hexp C hC hP⟩
  intro x
  exact ⟨T x,DFunLike.congr_fun hST x⟩

theorem boundedHardyPhysical_left (P:HardyMatrixData m m)(Q:HardyMatrixData m m)
    (C D:ℝ)(hC:0 ≤ C)(hD:0 ≤ D)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)
    (hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖ ≤ D)
    (hLeft:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,hardySymbol Q.coeff z (hardySymbol P.coeff z v)=v):
    (boundedHardyPhysicalRight M hA hexp R Q D hD hQ).comp
      (boundedHardyPhysicalSynthesis M R P hA hexp C hC hP)=1:=by
  apply ContinuousLinearMap.ext
  intro x
  have H:=DFunLike.congr_fun (boundedHardyWholeChain_right M Q P D C hD hC hQ hP hLeft)
    (chainPack A M hA hexp m x)
  change boundedHardyWholeChain M Q D hD hQ (boundedHardyWholeChain M P C hC hP
    (chainPack A M hA hexp m x))=chainPack A M hA hexp m x at H
  change (chainPack A M hA hexp m).symm (boundedHardyWholeChain M Q D hD hQ
    (chainPack A M hA hexp m (R.basis.repr (R.basis.repr.symm
      ((chainPack A M hA hexp m).symm (boundedHardyWholeChain M P C hC hP
        (chainPack A M hA hexp m x)))))))=x
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,H,
    LinearIsometryEquiv.symm_apply_apply]

/-- True square all-chain Riesz synthesis criterion. Bounded analytic
inverse follows from the uniform row lower bound in finite dimension;
the entire physical operator then has a bounded inverse. -/
theorem actual_square_Hardy_Riesz (P:HardyMatrixData m m)(C:ℝ)(hC:0 ≤ C)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C){c:ℝ}(hc:0<c)
    (hRow:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,c*‖v‖ ≤ ‖(hardySymbol P.coeff z).adjoint v‖):
    ActualRieszMultiwavelet A (physicalHardyGenerator R P):=by
  obtain ⟨Q,hQ⟩:=actual_square_Hardy_analytic_inverse P hc hRow
  let hN:=fun z hz=>(hQ z hz).2.2
  let S:=boundedHardyPhysicalSynthesis M R P hA hexp C hC hP
  let T:=boundedHardyPhysicalRight M hA hexp R Q c⁻¹ (inv_nonneg.mpr hc.le) hN
  have hST:S.comp T=1:=by
    apply boundedHardyPhysical_right
    intro z hz v
    change (hardySymbol P.coeff z*hardySymbol Q.coeff z) v=v
    rw [(hQ z hz).2.1]
    rfl
  have hTS:T.comp S=1:=by
    apply boundedHardyPhysical_left
    intro z hz v
    change (hardySymbol Q.coeff z*hardySymbol P.coeff z) v=v
    rw [(hQ z hz).1]
    rfl
  let U:=ContinuousLinearEquiv.equivOfInverse S T (fun x=>DFunLike.congr_fun hTS x)
    (fun y=>DFunLike.congr_fun hST y)
  exact ⟨U,boundedHardyPhysicalSynthesis_actual M R P hA hexp C hC hP⟩

/-- The square portion of the source criterion: frame, Riesz basis,
and uniform bounded analytic symbol with uniformly positive row lower
bound are equivalent, in the actual wavelet space. -/
theorem actual_square_Hardy_criterion (P:HardyMatrixData m m):
    ((∃S:ℓ²(MultiIndex (d+1) m,ℂ)→L[ℂ]FreqL2 (d+1),HardyPhysicalSynthesis R P S ∧ Surjective S)↔
      ∃C c:ℝ,0 ≤ C ∧ 0<c ∧ (∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)∧
        (∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,c*‖v‖ ≤ ‖(hardySymbol P.coeff z).adjoint v‖))∧
    ((∃S:ℓ²(MultiIndex (d+1) m,ℂ)→L[ℂ]FreqL2 (d+1),HardyPhysicalSynthesis R P S ∧ Surjective S)↔
      ActualRieszMultiwavelet A (physicalHardyGenerator R P)):=by
  have hNec:(∃S:ℓ²(MultiIndex (d+1) m,ℂ)→L[ℂ]FreqL2 (d+1),HardyPhysicalSynthesis R P S ∧ Surjective S)→
      ∃C c:ℝ,0 ≤ C ∧ 0<c ∧ (∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖ ≤ C)∧
        (∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,c*‖v‖ ≤ ‖(hardySymbol P.coeff z).adjoint v‖):=by
    rintro ⟨S,hS,hSurj⟩
    obtain ⟨c,hc,hR⟩:=actual_physical_Hardy_frame_necessary M R P hA hexp S hS hSurj
    refine ⟨‖S‖,c,norm_nonneg _,hc,?_ ,fun z hz v=>(hR z hz v).1⟩
    intro z hz
    rw [←ContinuousLinearMap.adjoint.norm_map (hardySymbol P.coeff z)]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v=>(hR z hz v).2)
  have hFromRiesz:ActualRieszMultiwavelet A (physicalHardyGenerator R P)→
      ∃S:ℓ²(MultiIndex (d+1) m,ℂ)→L[ℂ]FreqL2 (d+1),HardyPhysicalSynthesis R P S ∧ Surjective S:=by
    rintro ⟨U,hU⟩
    exact ⟨U.toContinuousLinearMap,hU,U.surjective⟩
  refine ⟨⟨hNec,?_⟩,⟨?_ ,hFromRiesz⟩⟩
  · rintro ⟨C,c,hC,hc,hP,hL⟩
    exact hFromRiesz (actual_square_Hardy_Riesz M hA hexp R P C hC hP hc hL)
  · intro h
    obtain ⟨C,c,hC,hc,hP,hL⟩:=hNec h
    exact actual_square_Hardy_Riesz M hA hexp R P C hC hP hc hL
end
end R157
