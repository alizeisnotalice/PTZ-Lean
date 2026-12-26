import R157.CoronaRadialCoefficientData
import R157.CoronaVectorPolynomialReceiver
import R157.HardyFiniteAdjointTesting
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace R157
open Set Filter Metric Function
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 750000
variable {m n:ℕ}

def coronaRowCompactSet (C c:ℝ):Set (VChannel n→L[ℂ]VChannel m):=
  {P|‖P‖≤C∧∀v:VChannel m,c*‖v‖≤‖P.adjoint v‖}

lemma coronaRowCompactSet_compact (C c:ℝ):
    IsCompact (coronaRowCompactSet (m:=m) (n:=n) C c):=by
  have hE:coronaRowCompactSet (m:=m) (n:=n) C c=
      closedBall 0 C∩⋂v:VChannel m,{P:VChannel n→L[ℂ]VChannel m|c*‖v‖≤‖P.adjoint v‖}:=by
    ext P
    simp [coronaRowCompactSet,mem_closedBall_zero_iff]
  rw [hE]
  apply (isCompact_closedBall _ _).inter_right
  apply isClosed_iInter
  intro v
  have H:Continuous (fun P:VChannel n→L[ℂ]VChannel m=>‖P.adjoint v‖):=
    continuous_norm.comp ((ContinuousLinearMap.apply ℂ (VChannel n) v).continuous.comp
      ContinuousLinearMap.adjoint.continuous)
  exact isClosed_le continuous_const H

/-- One uniform polynomial-preimage estimate for every radial
contractive multiplier, using the compact matrix-value reduction and
the actual scalar disk correction. The constants do not depend on
the radius or the polynomial degree. -/
theorem corona_uniform_radial_polynomial_preimages
    (P:HardyMatrixData m n)(C c:ℝ)(hC:0≤C)(hc:0<c)
    (hP:∀z:ℂ,‖z‖ < 1→‖hardySymbol P.coeff z‖≤C)
    (hRow:∀z:ℂ,‖z‖ < 1→∀v:VChannel m,c*‖v‖≤‖(hardySymbol P.coeff z).adjoint v‖):
    ∃D:ℝ,0<D∧∀(r:ℝ)(hr:0<r)(hr1:r<1)(N:ℕ)(y:HardySeq (VChannel m)),
      ∃x:HardySeq (VChannel n),
        boundedHardyMultiplier (coronaRadialData P r hr.le hr1.le) C hC
          (coronaRadialData_symbol_bound P C hP r hr.le hr1) x=coronaVectorTrunc y N∧
        ‖x‖≤D*‖coronaVectorTrunc y N‖:=by
  classical
  let T:=coronaRowCompactSet (m:=m) (n:=n) C c
  let K:=coronaMatrixOfOperator '' T
  have hK:IsCompact K:=(coronaRowCompactSet_compact (m:=m) (n:=n) C c).image
    coronaMatrixOfOperator_continuous
  have hRight:∀A∈K,∃B:Matrix (Fin n) (Fin m) ℂ,A*B=1:=by
    intro A hA
    obtain ⟨G,hG,rfl⟩:=hA
    obtain ⟨Q,hQ⟩:=corona_finite_operator_right_inverse G hc hG.2
    refine ⟨coronaMatrixOfOperator Q,?_⟩
    rw [←coronaMatrixOfOperator_comp,hQ,coronaMatrixOfOperator_one]
  obtain ⟨l,Q,δ,M,hδ,hM,hGap,hDb,hUb⟩:=corona_compact_matrix_factors K hK hRight
  let E:=M*δ⁻¹+(l:ℝ)*M*coronaCorrectionC l M δ⁻¹
  let B:ℝ:=(l:ℝ)*M*E
  have hE:0≤E:=by
    have H:=coronaCorrectionC_nonneg l hM.le (inv_nonneg.mpr hδ.le)
    unfold E;positivity
  have hB:0≤B:=by unfold B;positivity
  let D:=max 1 ((n:ℝ)*(m:ℝ)*B)
  refine ⟨D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro r hr hr1 N y
  let R:ℝ:=(1+r⁻¹)/2
  have hR:1<R:=by unfold R;have H:=(one_lt_inv₀ hr).2 hr1;linarith
  have hRR:r*R<1:=by
    have H:r*r⁻¹=1:=mul_inv_cancel₀ hr.ne'
    unfold R
    rw [←mul_div_assoc,mul_add,mul_one,H]
    linarith
  let Pr:=coronaRadialData P r hr.le hr1.le
  let F:=fun z:ℂ=>coronaMatrixOfOperator (hardySymbol Pr.coeff z)
  have hScale:∀z∈ball (0:ℂ) R,‖(r:ℂ)*z‖<1:=by
    intro z hz
    have hz':‖z‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_lt_mul_of_pos_left hz' hr).trans hRR
  have hMat:∀z∈ball (0:ℂ) R,F z∈K:=by
    intro z hz
    let p:=hardySymbol P.coeff ((r:ℂ)*z)
    refine ⟨p,⟨hP _ (hScale z hz),hRow _ (hScale z hz)⟩,?_⟩
    change coronaMatrixOfOperator p=coronaMatrixOfOperator (hardySymbol Pr.coeff z)
    rw [show hardySymbol Pr.coeff z=p from coronaRadialData_symbol P r hr.le hr1.le z]
  have hAnalytic:AnalyticOnNhd ℂ (hardySymbol Pr.coeff) (ball 0 R):=by
    have H:AnalyticOnNhd ℂ (fun z:ℂ=>(r:ℂ)*z) (ball 0 R):=analyticOnNhd_const.mul analyticOnNhd_id
    have G:AnalyticOnNhd ℂ (fun z=>hardySymbol P.coeff ((r:ℂ)*z)) (ball 0 R):=
      (actual_Hardy_symbol_analytic P).comp H (fun z hz=>by simpa [Metric.mem_ball,dist_zero_right] using hScale z hz)
    have hEq:(hardySymbol Pr.coeff)=(fun z=>hardySymbol P.coeff ((r:ℂ)*z)):=by
      funext z;exact coronaRadialData_symbol P r hr.le hr1.le z
    rw [hEq]
    exact G
  have hFAnal:CoronaEntryAnalytic (ball 0 R) F:=fun t s=>coronaMatrixOfOperator_analytic hAnalytic t s
  have hSub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  have hFb:∀t s z,z∈closedBall (0:ℂ) 1→‖F z t s‖≤C:=by
    intro t s z hz
    rw [show F z t s=hardySymbol Pr.coeff z (channelBasis n s) t from coronaMatrixOfOperator_apply _ _ _]
    refine (PiLp.norm_apply_le _ _).trans ?_
    have H:‖hardySymbol Pr.coeff z (channelBasis n s)‖≤‖hardySymbol Pr.coeff z‖:=by
      simpa only [channelBasis,((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal).norm_eq_one s,mul_one] using
        (hardySymbol Pr.coeff z).le_opNorm (channelBasis n s)
    rw [coronaRadialData_symbol] at H ⊢
    exact H.trans (hP _ (hScale z (hSub hz)))
  let a:=fun t s j=>coronaMatrixOfOperator (Pr.coeff j) t s
  have hData:∀t s,Summable (fun j=>‖a t s j‖)∧
      EqOn (fun z=>F z t s) (fun z=>∑'j,a t s j*z^j) (closedBall 0 1):=
    fun t s=>coronaRadialMatrix_entry_expansion P hr.le hr1 t s
  obtain ⟨x,hX,hN⟩:=corona_actual_matrix_polynomial_solve hR F hFAnal Q δ C M hδ hC hM
    (fun z hz=>hGap _ (hMat z hz)) hFb (fun i z hz=>hDb i _ (hMat z (hSub hz)))
    (fun i z hz=>hUb i _ (hMat z (hSub hz))) a (fun t s=>(hData t s).1)
    (fun t s=>(hData t s).2) (fun t=>coronaVectorCoeff y t) N
  obtain ⟨v,hv,hvN⟩:=corona_vector_polynomial_preimage Pr C hC
    (coronaRadialData_symbol_bound P C hP r hr.le hr1) y N B hB x hX hN
  refine ⟨v,hv,hvN.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- True bounded rectangular Hardy adjoint lower bound on every
coefficient vector, obtained via finite polynomial tests and the
genuine radial coefficient limit. -/
theorem actual_Hardy_rectangular_adjoint_lower
    (P:HardyMatrixData m n)(C c:ℝ)(hC:0≤C)(hc:0<c)
    (hP:∀z:ℂ,‖z‖ < 1→‖hardySymbol P.coeff z‖≤C)
    (hRow:∀z:ℂ,‖z‖ < 1→∀v:VChannel m,c*‖v‖≤‖(hardySymbol P.coeff z).adjoint v‖):
    ∃d:ℝ,0<d∧∀y:HardySeq (VChannel m),
      d*‖y‖≤‖(boundedHardyMultiplier P C hC hP).adjoint y‖:=by
  obtain ⟨D,hD,hPre⟩:=corona_uniform_radial_polynomial_preimages P C c hC hc hP hRow
  let Pj:=fun k=>coronaRadialData P (hardyNearOne k) (hardyNearOne_pos k).le (hardyNearOne_lt k).le
  let Tj:=fun k=>boundedHardyMultiplier (Pj k) C hC
    (coronaRadialData_symbol_bound P C hP (hardyNearOne k) (hardyNearOne_pos k).le (hardyNearOne_lt k))
  refine ⟨D⁻¹,inv_pos.mpr hD,?_⟩
  exact toeplitz_lower_from_polynomial_preimages P.coeff (boundedHardyMultiplier P C hC hP)
    (fun k=>(Pj k).coeff) Tj (boundedHardyMultiplier_columns P C hC hP)
    (fun k=>boundedHardyMultiplier_columns _ _ _ _)
    (coronaRadialData_coeff_tendsto P) D hD
    (fun k N y=>hPre (hardyNearOne k) (hardyNearOne_pos k) (hardyNearOne_lt k) N y)
end
end R157
