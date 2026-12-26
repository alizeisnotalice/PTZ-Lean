import R157.HardyActualMultiplier
import R157.HardyAnalyticMatrix
import R157.CoronaCompactRowFactors
import R157.HardyNearOne
namespace R157
open Set Filter Metric
open scoped Topology ENNReal BigOperators lp
noncomputable section
set_option maxHeartbeats 1300000
variable {m n:ℕ}

def coronaRadialData (P:HardyMatrixData m n)(r:ℝ)(hr:0≤r)(hr1:r≤1):HardyMatrixData m n where
  coeff j:=(r:ℂ)^j•P.coeff j
  H2:=by
    apply Summable.of_nonneg_of_le (fun j=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (fun j=>?_ ) P.H2
    apply Finset.sum_le_sum
    intro β hβ
    rw [ContinuousLinearMap.smul_apply,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg hr _) (pow_le_one₀ hr hr1))

lemma coronaRadialData_coeff (P:HardyMatrixData m n)(r:ℝ)(hr:0≤r)(hr1:r≤1)(j:ℕ):
    (coronaRadialData P r hr hr1).coeff j=(r:ℂ)^j•P.coeff j:=rfl
lemma coronaRadialData_symbol (P:HardyMatrixData m n)(r:ℝ)(hr:0≤r)(hr1:r≤1)(z:ℂ):
    hardySymbol (coronaRadialData P r hr hr1).coeff z=hardySymbol P.coeff ((r:ℂ)*z):=by
  unfold hardySymbol
  apply tsum_congr
  intro j
  rw [coronaRadialData_coeff,smul_smul,mul_pow,mul_comm]
lemma coronaRadialData_abs (P:HardyMatrixData m n){r:ℝ}(hr:0≤r)(hr1:r<1):
    Summable (fun j=>‖(coronaRadialData P r hr hr1.le).coeff j‖):=by
  simpa [coronaRadialData_coeff,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr,mul_comm]
    using hardyMatrix_radial_abs P hr hr1

lemma coronaRadialData_coeff_tendsto (P:HardyMatrixData m n)(j:ℕ):
    Tendsto (fun k:ℕ=>(coronaRadialData P (hardyNearOne k) (hardyNearOne_pos k).le
      (hardyNearOne_lt k).le).coeff j) atTop (𝓝 (P.coeff j)):=by
  have H:Continuous (fun r:ℝ=>(r:ℂ)^j•P.coeff j):=by fun_prop
  simpa [Function.comp_def,coronaRadialData_coeff] using H.continuousAt.tendsto.comp hardyNearOne_tendsto

lemma coronaRadialData_symbol_bound (P:HardyMatrixData m n)
    (C:ℝ)(hP:∀z:ℂ,‖z‖ < 1→‖hardySymbol P.coeff z‖≤C)
    (r:ℝ)(hr:0≤r)(hr1:r<1):
    ∀z:ℂ,‖z‖ < 1→‖hardySymbol (coronaRadialData P r hr hr1.le).coeff z‖≤C:=by
  intro z hz
  rw [coronaRadialData_symbol]
  apply hP
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact (mul_le_of_le_one_right hr hz.le).trans_lt hr1

/-- Actual radial analytic matrix entry Taylor coefficients at all
points of the closed unit disk. No boundary-value theorem is needed
because the radially contracted series is absolutely summable. -/
theorem coronaRadialMatrix_entry_expansion (P:HardyMatrixData m n)
    {r:ℝ}(hr:0≤r)(hr1:r<1)(t:Fin m)(s:Fin n):
    Summable (fun j=>‖coronaMatrixOfOperator ((coronaRadialData P r hr hr1.le).coeff j) t s‖)∧
    EqOn (fun z=>coronaMatrixOfOperator (hardySymbol (coronaRadialData P r hr hr1.le).coeff z) t s)
      (fun z=>∑'j,coronaMatrixOfOperator ((coronaRadialData P r hr hr1.le).coeff j) t s*z^j)
      (closedBall 0 1):=by
  let Q:=coronaRadialData P r hr hr1.le
  have hAbs:Summable (fun j=>‖Q.coeff j‖):=coronaRadialData_abs P hr hr1
  have hCol:‖channelBasis n s‖=1:=((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal).norm_eq_one s
  let L:(VChannel n→L[ℂ]VChannel m)→L[ℂ]ℂ:=
    (PiLp.proj 2 (𝕜:=ℂ) (fun _ : Fin m=>ℂ) t).comp
      (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis n s))
  have hL:∀G:VChannel n→L[ℂ]VChannel m,L G=coronaMatrixOfOperator G t s:=by
    intro G
    exact (coronaMatrixOfOperator_apply G t s).symm
  have hB:∀G:VChannel n→L[ℂ]VChannel m,‖L G‖≤‖G‖:=by
    intro G
    change ‖G (channelBasis n s) t‖≤_
    refine (PiLp.norm_apply_le (G (channelBasis n s)) t).trans ?_
    simpa only [hCol,mul_one] using G.le_opNorm (channelBasis n s)
  constructor
  · refine hAbs.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_ )
    exact (hL (Q.coeff j) ▸ hB (Q.coeff j))
  · intro z hz
    have hz1:=mem_closedBall_zero_iff.mp hz
    have hS:Summable (fun j=>‖z^j•Q.coeff j‖):=
      Summable.of_nonneg_of_le (fun j=>norm_nonneg _) (fun j=>by
        rw [norm_smul,norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz1)) hAbs
    have H:=hS.of_norm.hasSum.mapL L
    have hE:(fun j=>L (z^j•Q.coeff j))=(fun j=>coronaMatrixOfOperator (Q.coeff j) t s*z^j):=by
      funext j
      rw [map_smul,hL,smul_eq_mul,mul_comm]
    change HasSum (fun j=>L (z^j•Q.coeff j)) (L (hardySymbol Q.coeff z)) at H
    rw [hE,hL] at H
    change coronaMatrixOfOperator (hardySymbol Q.coeff z) t s=_
    exact H.tsum_eq.symm
end
end R157
