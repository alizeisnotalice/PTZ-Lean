import R157.HardyMatrixCoefficientSpace
import R157.HardyAnalyticMatrix
import R157.HardyHurwitzViaJensen
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace R157
open Set Filter Metric Finset Function
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {m n:ℕ}

def hardyMatrixEntries (B:VChannel n→L[ℂ]VChannel m):Matrix (Fin m) (Fin n) ℂ:=
  fun i j=>B (channelBasis n j) i
lemma hardyMatrixEntries_det (B:VChannel m→L[ℂ]VChannel m):
    B.det=(hardyMatrixEntries B).det:=by
  change B.toLinearMap.det=_
  rw [←LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin m) ℂ).toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  rfl
lemma actual_hardy_symbol_entry_analytic (P:HardyMatrixData m n)(i:Fin m)(j:Fin n):
    AnalyticOnNhd ℂ (fun z=>hardyMatrixEntries (hardySymbol P.coeff z) i j) (ball 0 1):=by
  let F: (VChannel n→L[ℂ]VChannel m)→L[ℂ]ℂ:=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis n j))
  intro z hz
  exact (F.analyticAt _).comp (actual_Hardy_symbol_analytic P z hz)

def hardyDet (P:HardyMatrixData m m)(z:ℂ):ℂ:=(hardySymbol P.coeff z).det
lemma actual_hardyDet_analytic (P:HardyMatrixData m m):
    AnalyticOnNhd ℂ (hardyDet P) (ball 0 1):=by
  classical
  have hEq:hardyDet P=fun z=>∑σ:Equiv.Perm (Fin m),
      (Equiv.Perm.sign σ) • ∏i:Fin m,hardyMatrixEntries (hardySymbol P.coeff z) (σ i) i:=by
    funext z
    rw [hardyDet,hardyMatrixEntries_det,Matrix.det_apply]
  rw [hEq]
  apply Finset.analyticOnNhd_fun_sum
  intro σ hσ
  have H:=Finset.analyticOnNhd_fun_prod (Finset.univ:Finset (Fin m))
    (fun i _=>actual_hardy_symbol_entry_analytic P (σ i) i)
  have Hmul:AnalyticOnNhd ℂ (fun z=>((↑(Equiv.Perm.sign σ):ℤ):ℂ)*
      ∏i:Fin m,hardyMatrixEntries (hardySymbol P.coeff z) (σ i) i) (ball 0 1):=
    analyticOnNhd_const.mul H
  simpa only [Units.smul_def,zsmul_eq_mul] using Hmul

lemma actual_symbol_uniformOn_compact (P:HardyMatrixData m n)(Ps:ℕ→HardyMatrixData m n)
    (hP:Tendsto (fun j=>hardyDataToLp (Ps j)) atTop (𝓝 (hardyDataToLp P)))
    (K:Set ℂ)(hK:IsCompact K)(hSub:K⊆ball 0 1):
    TendstoUniformlyOn (fun j z=>hardySymbol (Ps j).coeff z) (hardySymbol P.coeff) atTop K:=by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hEmpty:K=∅
  · simp [hEmpty]
  obtain ⟨z0,hz0,hMax⟩:=hK.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hEmpty) (continuous_norm : Continuous (fun z:ℂ=>‖z‖)).continuousOn
  let r:=‖z0‖
  have hr:0 ≤ r:=norm_nonneg _
  have hr1:r<1:=by simpa [r,Metric.mem_ball,dist_zero_right] using hSub hz0
  let C:ℝ:=(n:ℝ)/(1-r)
  have hC:0 ≤ C:=by unfold C;positivity
  filter_upwards [(Metric.tendsto_nhds.mp hP) (ε/(C+1)) (by positivity)] with j hj z hz
  rw [dist_eq_norm] at hj ⊢
  rw [norm_sub_rev] at ⊢
  have hBound:=actual_Hardy_symbol_local_uniform_bound (Ps j) P hr hr1 (hMax hz)
  have hc:C<C+1:=by linarith
  calc
    _ ≤ C*‖hardyDataToLp (Ps j)-hardyDataToLp P‖:=hBound.trans_eq (by unfold C;ring)
    _ ≤ C*(ε/(C+1)):=mul_le_mul_of_nonneg_left hj.le hC
    _<ε:=by
      rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε (show 0<(C+1)-C by linarith)]

/-- Uniform determinant stability on the actual compact subdisks,
using uniform continuity of determinant on a bounded operator ball
in finite dimension. -/
theorem actual_hardyDet_locallyUniform (P:HardyMatrixData m m)(Ps:ℕ→HardyMatrixData m m)
    (hP:Tendsto (fun j=>hardyDataToLp (Ps j)) atTop (𝓝 (hardyDataToLp P))):
    TendstoLocallyUniformlyOn (fun j=>hardyDet (Ps j)) (hardyDet P) atTop (ball 0 1):=by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
  intro K hSub hK
  have hU:=actual_symbol_uniformOn_compact P Ps hP K hK hSub
  have hC:ContinuousOn (hardySymbol P.coeff) K:=(actual_Hardy_symbol_analytic P).continuousOn.mono hSub
  have hB:Bornology.IsBounded ((hardySymbol P.coeff) '' K):=(hK.image_of_continuousOn hC).isBounded
  obtain ⟨C,hC0⟩:=isBounded_iff_forall_norm_le.mp hB
  let C':ℝ:=max 1 C+1
  have hCompact:=isCompact_closedBall (0:VChannel m→L[ℂ]VChannel m) C'
  have hDetCont:Continuous (fun X:VChannel m→L[ℂ]VChannel m=>X.det):=ContinuousLinearMap.continuous_det
  have hUC:=hCompact.uniformContinuousOn_of_continuous hDetCont.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hD⟩:=(Metric.uniformContinuousOn_iff.mp hUC) ε hε
  have hSmall:0<min δ 1:=lt_min hδ zero_lt_one
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) (min δ 1) hSmall] with j hj z hz
  have hJ:=hj z hz
  have hBz:‖hardySymbol P.coeff z‖ ≤ C:=hC0 _ ⟨z,hz,rfl⟩
  have hPBall:hardySymbol P.coeff z∈closedBall 0 C':=by
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold C'
    linarith [le_max_right (1:ℝ) C]
  have hJBall:hardySymbol (Ps j).coeff z∈closedBall 0 C':=by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hDiff:‖hardySymbol (Ps j).coeff z-hardySymbol P.coeff z‖<1:=by
      rw [dist_eq_norm] at hJ
      rw [norm_sub_rev] at hJ
      exact hJ.trans_le (min_le_right _ _)
    refine (norm_le_norm_add_norm_sub (hardySymbol P.coeff z) (hardySymbol (Ps j).coeff z)).trans ?_
    rw [norm_sub_rev]
    unfold C'
    linarith [le_max_right (1:ℝ) C,hDiff]
  exact hD _ hPBall _ hJBall (hJ.trans_le (min_le_left _ _))

/-- Genuine matrix Hurwitz alternative in the source full Hardy
coefficient topology: every limit of zero-free determinant matrices
has identically zero or nowhere-zero determinant. -/
theorem actual_Hardy_matrix_Hurwitz (P:HardyMatrixData m m)(Ps:ℕ→HardyMatrixData m m)
    (hP:Tendsto (fun j=>hardyDataToLp (Ps j)) atTop (𝓝 (hardyDataToLp P)))
    (hZero:∀j:ℕ,∀z∈ball (0:ℂ) 1,hardyDet (Ps j) z ≠ 0):
    EqOn (hardyDet P) 0 (ball (0:ℂ) 1)∨∀z∈ball (0:ℂ) 1,hardyDet P z ≠ 0:=by
  apply actual_hurwitz_zero_free isOpen_ball (convex_ball _ _).isPreconnected
    (fun j=>actual_hardyDet_analytic (Ps j)) (actual_hardyDet_analytic P) hZero
  exact actual_hardyDet_locallyUniform P Ps hP
end
end R157
