import R157.HardyCompactFrameReceiver
import R157.DiskAnalyticPerturbation
namespace R157
open Set Filter Function Metric Matrix Finset
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1800000
variable {m n:ℕ}

/-- True coefficient-space scaled perturbation. The displacement
in the actual product Hilbert norm is exactly |ε|‖Q‖₂. -/
def hardyDataPerturb (P Q:HardyMatrixData m n)(ε:ℂ):HardyMatrixData m n:=
  hardyDataFromLp (hardyDataToLp P+ε•hardyDataToLp Q)
lemma hardyDataPerturb_toLp (P Q:HardyMatrixData m n)(ε:ℂ):
    hardyDataToLp (hardyDataPerturb P Q ε)=hardyDataToLp P+ε•hardyDataToLp Q:=
  (hardyDataLpEquiv m n).right_inv _
lemma hardyDataPerturb_coeff (P Q:HardyMatrixData m n)(ε:ℂ)(j:ℕ):
    (hardyDataPerturb P Q ε).coeff j=P.coeff j+ε•Q.coeff j:=by
  apply channel_ext_of_basis
  intro i
  change finiteRankColumns (fun k=>(hardyDataToLp P+ε•hardyDataToLp Q) (j,k))
    (channelBasis n i)=_
  rw [finiteRankColumns_basis]
  rfl
lemma hardyDataPerturb_distance (P Q:HardyMatrixData m n)(ε:ℂ):
    ‖hardyDataToLp (hardyDataPerturb P Q ε)-hardyDataToLp P‖=‖ε‖*‖hardyDataToLp Q‖:=by
  rw [hardyDataPerturb_toLp,add_sub_cancel_left,norm_smul]
lemma hardyDataPerturb_abs (P Q:HardyMatrixData m n)(ε:ℂ)
    (hP:Summable (fun j=>‖P.coeff j‖))(hQ:Summable (fun j=>‖Q.coeff j‖)):
    Summable (fun j=>‖(hardyDataPerturb P Q ε).coeff j‖):=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_ )
    (hP.add (Summable.mul_left ‖ε‖ hQ))
  rw [hardyDataPerturb_coeff]
  simpa only [norm_smul] using norm_add_le (P.coeff j) (ε•Q.coeff j)
lemma hardyDataPerturb_symbol (P Q:HardyMatrixData m n)(ε:ℂ)
    (hP:Summable (fun j=>‖P.coeff j‖))(hQ:Summable (fun j=>‖Q.coeff j‖))
    {z:ℂ}(hz:‖z‖≤1):
    hardySymbol (hardyDataPerturb P Q ε).coeff z=
      hardySymbol P.coeff z+ε•hardySymbol Q.coeff z:=by
  have hS:∀D:HardyMatrixData m n,Summable (fun j=>‖D.coeff j‖)→
      Summable (fun j=>z^j•D.coeff j):=by
    intro D h
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_ ) h
    rw [norm_smul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hPS:=hS P hP
  have hQS:=hS Q hQ
  unfold hardySymbol
  rw [←hQS.tsum_const_smul ε,←hPS.tsum_add (hQS.const_smul ε)]
  apply tsum_congr
  intro j
  rw [hardyDataPerturb_coeff,smul_add,smul_comm]

lemma coronaMatrixOfOperator_add (P Q:VChannel n→L[ℂ]VChannel m):
    coronaMatrixOfOperator (P+Q)=coronaMatrixOfOperator P+coronaMatrixOfOperator Q:=by
  ext i j
  simp [coronaMatrixOfOperator_apply,ContinuousLinearMap.add_apply,PiLp.add_apply]
lemma coronaMatrixOfOperator_smul (ε:ℂ)(P:VChannel n→L[ℂ]VChannel m):
    coronaMatrixOfOperator (ε•P)=ε•coronaMatrixOfOperator P:=by
  ext i j
  simp [coronaMatrixOfOperator_apply,ContinuousLinearMap.smul_apply,PiLp.smul_apply]
lemma coronaMatrixOfOperator_det (P:VChannel m→L[ℂ]VChannel m):
    (coronaMatrixOfOperator P).det=P.det:=by
  unfold coronaMatrixOfOperator
  exact LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin m) ℂ).toBasis P.toLinearMap

/-- A fixed analytic perturbation direction gives actual abs-summable
Hardy perturbation coefficients, preserving every literal matrix
identity on the disk. The genuine coefficient error is arbitrary. -/
theorem actual_Hardy_direction_perturb_data
    (P:HardyMatrixData m n)(hAbs:Summable (fun j=>‖P.coeff j‖))
    (T:ℂ→Matrix (Fin m) (Fin n) ℂ)(hT:EntryAnalytic ClosedHardyDisk T)
    {η:ℝ}(hη:0<η):
    ∃Q:HardyMatrixData m n,∃ε:ℂ,ε≠0 ∧
      ‖hardyDataToLp Q-hardyDataToLp P‖<η ∧
      Summable (fun j=>‖Q.coeff j‖) ∧
      ∀z∈ClosedHardyDisk,coronaMatrixOfOperator (hardySymbol Q.coeff z)=
        coronaMatrixOfOperator (hardySymbol P.coeff z)+ε•T z:=by
  obtain ⟨B,hB,hEq⟩:=actual_closed_disk_Hardy_data (hardyOperatorOfMatrix_analytic hT)
  let ρ:ℝ:=η/(1+‖hardyDataToLp B‖)
  have hρ:0<ρ:=by unfold ρ;positivity
  let ε:ℂ:=ρ
  let Q:=hardyDataPerturb P B ε
  refine ⟨Q,ε,by exact Complex.ofReal_ne_zero.mpr hρ.ne',?_ ,hardyDataPerturb_abs P B ε hAbs hB,?_⟩
  · rw [hardyDataPerturb_distance]
    change ‖(ρ:ℂ)‖*‖hardyDataToLp B‖<η
    rw [Complex.norm_real,Real.norm_of_nonneg hρ.le]
    unfold ρ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  · intro z hz
    rw [hardyDataPerturb_symbol P B ε hAbs hB (mem_closedBall_zero_iff.mp hz),
      coronaMatrixOfOperator_add,coronaMatrixOfOperator_smul,hEq hz,hardyOperatorOfMatrix_left]
end
end R157
