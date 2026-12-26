import R157.CoronaActualRectangularLower
import R157.HardyBoundedBelowAdjoint
import R157.HardySourceSquareScope
namespace R157
open Set Filter Function
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 750000
variable {d m n:ℕ}{A:Aut (d+1)}

/-- Actual full physical rectangular frame sufficiency, from the
proved analytic polynomial receiver. Genuine Hilbert projection
constructs uniformly bounded right inverses on the unilateral
and bilateral chains. No target-equivalent extra analytic hypothesis
on a Hardy or Toeplitz multiplier remains. -/
theorem actual_rectangular_Hardy_frame
    (R:ReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)(C c:ℝ)(hC:0≤C)(hc:0<c)
    (hP:∀z:ℂ,‖z‖ < 1→‖hardySymbol P.coeff z‖≤C)
    (hRow:∀z:ℂ,‖z‖ < 1→∀v:VChannel m,c*‖v‖≤‖(hardySymbol P.coeff z).adjoint v‖):
    ∃S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1),
      HardyPhysicalSynthesis R P S ∧ Surjective S:=by
  obtain ⟨a,ha,hL⟩:=actual_Hardy_rectangular_adjoint_lower P C c hC hc hP hRow
  let U:=boundedHardyMultiplier P C hC hP
  let hU:=boundedHardyMultiplier_columns P C hC hP
  let hNU:‖U‖≤C:=(boundedHardyMultiplier_norm_characterization P C hC hP).1
  let B:=actualBilateralLift P.coeff U hU hC hNU
  have hB:∀y:ℓ²(ℤ,VChannel m),a*‖y‖≤‖B.adjoint y‖:=
    actualBilateralLift_adjoint_lower _ _ hU hC hNU ha.le hL
  obtain ⟨V,hUV,hV⟩:=actual_right_inverse_of_adjoint_lower U ha hL
  obtain ⟨D,hBD,hD⟩:=actual_right_inverse_of_adjoint_lower B ha hB
  let W:=actualWholeChainOperator (integerFreq M) V D (inv_nonneg.mpr ha.le) hV hD
  let T:FreqL2 (d+1)→L[ℂ]ℓ²(MultiIndex (d+1) n,ℂ):=
    (chainPack A M hA hexp n).symm.toLinearIsometry.toContinuousLinearMap.comp
      (W.comp ((chainPack A M hA hexp m).toLinearIsometry.toContinuousLinearMap.comp
        R.basis.repr.toLinearIsometry.toContinuousLinearMap))
  have hWT:(boundedHardyWholeChain M P C hC hP).comp W=1:=
    actualWholeChainOperator_right (integerFreq M) U B V D hC (inv_nonneg.mpr ha.le)
      hNU (actualBilateralLift_bound _ _ hU hC hNU) hV hD hUV hBD
  let S:=boundedHardyPhysicalSynthesis M R P hA hexp C hC hP
  refine ⟨S,boundedHardyPhysicalSynthesis_actual M R P hA hexp C hC hP,?_⟩
  intro y
  refine ⟨T y,?_⟩
  apply R.basis.repr.injective
  apply (chainPack A M hA hexp m).injective
  rw [show chainPack A M hA hexp m (R.basis.repr (S (T y)))=
    boundedHardyWholeChain M P C hC hP (chainPack A M hA hexp n (T y)) from
      boundedHardyPhysicalSynthesis_chart M R P hA hexp C hC hP _]
  have hT:chainPack A M hA hexp n (T y)=W (chainPack A M hA hexp m (R.basis.repr y)):=by
    change chainPack A M hA hexp n ((chainPack A M hA hexp n).symm
      (W (chainPack A M hA hexp m (R.basis.repr y))))=_
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hT]
  exact DFunLike.congr_fun hWT _

/-- Literal full original frame criterion Theorem 6.1, with arbitrary
rectangular m×n arrays, all interior z, true affine synthesis and the
original translation sign. Square Riesz/analytic inverse/optimal
bounds are the separately proved source square theorems. -/
theorem actual_source_full_Hardy_criterion (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n):
    SourceHardyFrame R P↔
      ∃C lam:ℝ,0≤C∧0<lam∧(∀z:ℂ,‖z‖ < 1→‖hardySymbol P.coeff z‖≤C)∧
        (∀z:ℂ,‖z‖ < 1→let B:=hardySymbol P.coeff z
          (B.comp B.adjoint-(lam:ℂ)•(1:VChannel m→L[ℂ]VChannel m)).IsPositive):=by
  rw [sourceHardyFrame_iff]
  constructor
  · rintro ⟨S,hS,hSurj⟩
    obtain ⟨c,hc,hR⟩:=actual_physical_Hardy_frame_necessary M (plusReferenceFromSource R) P hA hexp S hS hSurj
    refine ⟨‖S‖,c^2,norm_nonneg _,sq_pos_of_pos hc,?_ ,?_⟩
    · intro z hz
      rw [←ContinuousLinearMap.adjoint.norm_map (hardySymbol P.coeff z)]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v=>(hR z hz v).2)
    · intro z hz
      exact (actual_row_lower_iff_positive _ hc.le).1 (fun v=>(hR z hz v).1)
  · rintro ⟨C,lam,hC,hLam,hP,hRow⟩
    have hL:∀z:ℂ,‖z‖ < 1→∀v:VChannel m,Real.sqrt lam*‖v‖≤
        ‖(hardySymbol P.coeff z).adjoint v‖:=by
      intro z hz
      apply (actual_row_lower_iff_positive _ (Real.sqrt_nonneg lam)).2
      rw [Real.sq_sqrt hLam.le]
      exact hRow z hz
    exact actual_rectangular_Hardy_frame (plusReferenceFromSource R) M hA hexp
      P C (Real.sqrt lam) hC (Real.sqrt_pos.mpr hLam) hP hL
end
end R157
