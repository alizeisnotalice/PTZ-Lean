import R157.HardyBilateralInverse
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz
namespace R157
open Set Filter Metric Function
open scoped Topology NNReal ENNReal lp
noncomputable section
set_option maxHeartbeats 650000
variable {E F:Type*}
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

/-- Real Hilbert geometry converts a genuine bounded-below adjoint
to an exact uniformly bounded right inverse. This is a proof using
the actual closed range and actual orthogonal projection, not an
assumed closed-range or Corona theorem. -/
theorem actual_right_inverse_of_adjoint_lower (T:E→L[ℂ]F){c:ℝ}(hc:0<c)
    (h:∀y:F,c*‖y‖≤‖T.adjoint y‖):
    ∃Q:F→L[ℂ]E,T.comp Q=1∧‖Q‖≤c⁻¹:=by
  let e:=T.adjoint
  let t:ℝ≥0:=⟨c⁻¹,inv_nonneg.mpr hc.le⟩
  have hAnti:AntilipschitzWith t e:=by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm,dist_eq_norm,←map_sub]
    change ‖x-y‖≤c⁻¹*‖e (x-y)‖
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using h (x-y))
  have hClosed:IsClosed (Set.range e):=hAnti.isClosed_range e.uniformContinuous
  let U:=e.equivRange hAnti.injective hClosed
  let K:=e.range
  letI:CompleteSpace K:=hClosed.completeSpace_coe
  let L:E→L[ℂ]F:=U.symm.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  have hL:L.comp e=1:=by
    apply ContinuousLinearMap.ext
    intro y
    change U.symm (K.orthogonalProjectionOnto (e y))=y
    have hE:(U y: E)=e y:=rfl
    rw [←hE,K.orthogonalProjectionOnto_mem_subspace_eq_self,U.symm_apply_apply]
  have hInv:‖U.symm.toContinuousLinearMap‖≤c⁻¹:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
    intro y
    have H:=h (U.symm y)
    have hE:e (U.symm y)=y.1:=congrArg Subtype.val (U.apply_symm_apply y)
    change c*‖U.symm y‖≤‖e (U.symm y)‖ at H
    rw [hE] at H
    change c*‖U.symm y‖≤‖y‖ at H
    change ‖U.symm y‖≤c⁻¹*‖y‖
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using H)
  have hNorm:‖L‖≤c⁻¹:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
    intro x
    change ‖U.symm (K.orthogonalProjectionOnto x)‖≤_
    refine (U.symm.toContinuousLinearMap.le_opNorm _).trans ?_
    exact (mul_le_mul_of_nonneg_right hInv (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le _) (inv_nonneg.mpr hc.le))
  refine ⟨L.adjoint,?_ ,?_⟩
  · have H:=congrArg ContinuousLinearMap.adjoint hL
    simpa only [e,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_one] using H
  · rw [LinearIsometryEquiv.norm_map]
    exact hNorm

/-- Actual bilateral strong limit exactly intertwines each causal
unilateral tail embedding with its one-sided Toeplitz operator. -/
theorem actualBilateralLift_insert (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0≤C)(hNorm:‖T‖≤C)(N:ℕ):
    (actualBilateralLift P T hT hC hNorm).comp (lpInsert (bilateralEmbedding N)).toContinuousLinearMap=
      (lpInsert (bilateralEmbedding N)).toContinuousLinearMap.comp T:=by
  apply ContinuousLinearMap.ext
  intro y
  let e:=bilateralEmbedding N
  change actualBilateralLift P T hT hC hNorm (lpInsert e y)=lpInsert e (T y)
  have hL:=bilateralLiftValue_tendsto P T hT hC hNorm (lpInsert e y)
  have hEv:(fun K=>bilateralApprox T K (lpInsert e y)) =ᶠ[atTop] (fun _=>lpInsert e (T y)):=by
    filter_upwards [eventually_ge_atTop N] with K hK
    have H:=DFunLike.congr_fun (bilateralApprox_nested P T hT hK) (lpInsert e y)
    change bilateralApprox T K (bilateralProjection N (lpInsert e y))=
      bilateralApprox T N (lpInsert e y) at H
    have hP:bilateralProjection N (lpInsert e y)=lpInsert e y:=by
      change lpInsert e (lpRestrict e (lpInsert e y))=_
      rw [lpRestrict_insert]
    have hA:bilateralApprox T N (lpInsert e y)=lpInsert e (T y):=by
      change lpInsert e (T (lpRestrict e (lpInsert e y)))=_
      rw [lpRestrict_insert]
    rw [hP,hA] at H
    exact H
  exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' hEv.symm)

/-- Any lower bound for the true one-sided adjoint survives on the
actual full bilateral chain with the SAME constant. This follows
from compression to every causal tail and the strong tail exhaustion,
so no factorization or analytic right inverse on the boundary is
required. -/
theorem actualBilateralLift_adjoint_lower (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0≤C)(hNorm:‖T‖≤C){c:ℝ}(hc:0≤c)
    (hLower:∀y:HardySeq F,c*‖y‖≤‖T.adjoint y‖)(y:ℓ²(ℤ,F)):
    c*‖y‖≤‖(actualBilateralLift P T hT hC hNorm).adjoint y‖:=by
  let B:=actualBilateralLift P T hT hC hNorm
  have hR:∀N:ℕ,c*‖bilateralProjection N y‖≤‖B.adjoint y‖:=by
    intro N
    let e:=bilateralEmbedding N
    have H:=congrArg ContinuousLinearMap.adjoint (actualBilateralLift_insert P T hT hC hNorm N)
    simp only [ContinuousLinearMap.adjoint_comp] at H
    have H':lpRestrict e (B.adjoint y)=T.adjoint (lpRestrict e y):=DFunLike.congr_fun H y
    change c*‖lpInsert e (lpRestrict e y)‖≤_
    rw [LinearIsometry.norm_map]
    refine (hLower (lpRestrict e y)).trans ?_
    rw [←H']
    exact lpRestrict_norm_le _ _
  have H:=continuous_norm.continuousAt.tendsto.comp (bilateralProjection_tendsto y)
  have H':Tendsto (fun N=>c*‖bilateralProjection N y‖) atTop (𝓝 (c*‖y‖)):=H.const_mul c
  exact le_of_tendsto H' (Eventually.of_forall hR)
end
end R157
