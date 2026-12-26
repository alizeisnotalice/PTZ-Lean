import R157.HardyGeneralPowerSeries
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace R157
open Real
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal BigOperators lp InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {m n:ℕ}

lemma actual_Hardy_symbol_analytic (P:HardyMatrixData m n):
    AnalyticOnNhd ℂ (hardySymbol P.coeff) (ball 0 1):=
  general_power_series_analytic P.coeff (fun r hr hr1=>hardyMatrix_radial_abs P hr hr1)

/-- Every actual bounded analytic matrix function has an honest
Frobenius-square-summable Taylor array. The construction uses the
Banach-valued Taylor expansion and true vector radial Parseval,
rather than postulating a Hardy boundary function. -/
theorem actual_bounded_analytic_Hardy_matrix (F:ℂ→VChannel n→L[ℂ]VChannel m)
    (hF:AnalyticOnNhd ℂ F (ball 0 1))(C:ℝ)(hC:0 ≤ C)
    (hBound:∀z∈ball (0:ℂ) 1,‖F z‖ ≤ C):
    ∃P:HardyMatrixData m n,EqOn (hardySymbol P.coeff) F (ball 0 1):=by
  obtain ⟨a,hAbs,hEq⟩:=actual_Banach_analytic_coefficients hF
  have hColAbs:∀β:Fin n,∀ r:ℝ,0 < r → r < 1 → Summable (fun j=>‖a j (channelBasis n β)‖*r^j):=by
    intro β r hr hr1
    apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun j=>?_ ) (hAbs r hr.le hr1)
    have H:‖channelBasis n β‖=1:=((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal).norm_eq_one β
    exact mul_le_mul_of_nonneg_right (((a j).le_opNorm _).trans_eq (by rw [H,mul_one])) (by positivity)
  have hSeries:∀z∈ball (0:ℂ) 1,∀β:Fin n,
      vectorSeries (fun j=>a j (channelBasis n β)) z=F z (channelBasis n β):=by
    intro z hz β
    have hZ:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    have hS:Summable (fun j=>‖z^j•a j‖):=by
      simpa [norm_smul,norm_pow,mul_comm] using hAbs ‖z‖ (norm_nonneg _) hZ
    have H:=hS.of_norm.hasSum.mapL (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis n β))
    change HasSum (fun j=>z^j•a j (channelBasis n β)) ((∑'j,z^j•a j) (channelBasis n β)) at H
    have hVal:(∑'j:ℕ,z^j•a j)=F z:=hEq hz
    rw [hVal] at H
    exact H.tsum_eq
  have hColSq:∀β:Fin n,Summable (fun j=>‖a j (channelBasis n β)‖^2):=by
    intro β
    let b:=fun j=>a j (channelBasis n β)
    have hbNorm:‖channelBasis n β‖=1:=((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal).norm_eq_one β
    have hEnergy:∀ r:ℝ,0 < r → r < 1 → circleAverage (fun z=>‖vectorSeries b z‖^2) 0 r ≤ C^2:=by
      intro r hr hr1
      have hCon:=((vectorSeries_continuousOn_sphere b hr (hColAbs β r hr hr1)).norm.pow (2:ℕ)).circleIntegrable hr.le
      apply circleAverage_mono_on_of_le_circle hCon
      intro z hz
      have hz':z∈sphere (0:ℂ) r:=by simpa [abs_of_pos hr] using hz
      have hSub:z∈ball (0:ℂ) 1:=closedBall_subset_ball hr1 (sphere_subset_closedBall hz')
      change ‖vectorSeries (fun j=>a j (channelBasis n β)) z‖^2 ≤ C^2
      rw [hSeries z hSub β]
      have H:‖F z (channelBasis n β)‖ ≤ C:=by
        refine ((F z).le_opNorm _).trans ?_
        rw [hbNorm,mul_one]
        exact hBound z hSub
      exact pow_le_pow_left₀ (norm_nonneg _) H 2
    obtain ⟨hMem,_⟩:=vector_radial_energy_to_lp b C hC (hColAbs β) hEnergy
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hMem.summable (by norm_num:0 < (2:ℝ≥0∞).toReal)
  refine ⟨⟨a,summable_sum (s:=Finset.univ) (fun β _=>hColSq β)⟩,?_⟩
  exact hEq

/-- If an actual square matrix has an adjoint lower bound, it is a
unit, with inverse operator bound obtained directly from that
adjoint lower bound and the finite-dimensional rank theorem. -/
theorem actual_square_fiber_inverse (A:VChannel m→L[ℂ]VChannel m){c:ℝ}(hc:0<c)
    (hL:∀v:VChannel m,c*‖v‖ ≤ ‖A.adjoint v‖):
    IsUnit A ∧ ‖Ring.inverse A‖ ≤ c⁻¹:=by
  have hInj:Function.Injective A.adjoint:=by
    intro v w hvw
    have H:=hL (v-w)
    rw [map_sub,hvw,sub_self,norm_zero] at H
    have hn:‖v-w‖ ≤ 0:=by
      by_contra! hh
      exact (not_lt_of_ge H) (mul_pos hc hh)
    have hN:‖v-w‖=0:=le_antisymm hn (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hN)
  have hSurj:Function.Surjective A.adjoint:=(LinearMap.injective_iff_surjective (f:=A.adjoint.toLinearMap)).mp hInj
  have hU:IsUnit A.adjoint:=ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hInj,hSurj⟩
  have hA:IsUnit A:=isUnit_star.mp hU
  refine ⟨hA,?_⟩
  let B:=Ring.inverse A
  have hAB:A*B=1:=Ring.mul_inverse_cancel A hA
  have hBA:B*A=1:=Ring.inverse_mul_cancel A hA
  have hJ:A.adjoint*B.adjoint=1:=by
    have H:=congrArg star hBA
    simpa only [star_mul,star_one,ContinuousLinearMap.star_eq_adjoint] using H
  rw [←ContinuousLinearMap.adjoint.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro v
  have H:=hL (B.adjoint v)
  have hEq:A.adjoint (B.adjoint v)=v:=by
    change (A.adjoint*B.adjoint) v=v
    rw [hJ];rfl
  rw [hEq] at H
  rw [←div_eq_inv_mul]
  exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using H)

/-- In the square case the actual pointwise lower row bound yields a
genuine bounded analytic inverse Taylor series, without the Corona
theorem or any assumed inverse multiplier. -/
theorem actual_square_Hardy_analytic_inverse (P:HardyMatrixData m m)
    {c:ℝ}(hc:0<c)(hL:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,
      c*‖v‖ ≤ ‖(hardySymbol P.coeff z).adjoint v‖):
    ∃Q:HardyMatrixData m m,∀z:ℂ,‖z‖ < 1 → 
      hardySymbol Q.coeff z*hardySymbol P.coeff z=1∧
      hardySymbol P.coeff z*hardySymbol Q.coeff z=1 ∧ ‖hardySymbol Q.coeff z‖ ≤ c⁻¹:=by
  let F:=fun z=>Ring.inverse (hardySymbol P.coeff z)
  have hU:∀z∈ball (0:ℂ) 1,IsUnit (hardySymbol P.coeff z) ∧ ‖F z‖ ≤ c⁻¹:=by
    intro z hz
    exact actual_square_fiber_inverse _ hc (hL z (by simpa [Metric.mem_ball,dist_zero_right] using hz))
  have hA:AnalyticOnNhd ℂ F (ball 0 1):=by
    intro z hz
    obtain ⟨u,hu⟩:=(hU z hz).1
    have H:=analyticAt_inverse (𝕜:=ℂ) u
    rw [hu] at H
    exact H.comp (actual_Hardy_symbol_analytic P z hz)
  obtain ⟨Q,hQ⟩:=actual_bounded_analytic_Hardy_matrix F hA c⁻¹ (inv_nonneg.mpr hc.le)
    (fun z hz=>(hU z hz).2)
  refine ⟨Q,?_⟩
  intro z hz
  have hZ:z∈ball (0:ℂ) 1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
  rw [hQ hZ]
  exact ⟨Ring.inverse_mul_cancel _ (hU z hZ).1,Ring.mul_inverse_cancel _ (hU z hZ).1,(hU z hZ).2⟩
end
end R157
