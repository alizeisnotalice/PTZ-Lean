import R157.HardyGeneralPowerSeries
import R157.HardyMatrixCoefficientSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
namespace R157
open Set Filter Function Metric Finset
open scoped Topology ENNReal lp NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1750000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

/-- Analytic at every point of the closed unit disk is enough: a
single slightly larger disk follows from compactness of the actual
analytic locus. The Taylor coefficients are then absolutely summable
at radius one, with literal closed-disk expansion. -/
theorem actual_closed_disk_analytic_expansion {F:ℂ→E}
    (hF:AnalyticOnNhd ℂ F (closedBall 0 1)):
    ∃a:ℕ→E,Summable (fun j=>‖a j‖) ∧
      EqOn (fun z=>∑'j,z^j•a j) F (closedBall 0 1):=by
  let U:={z:ℂ|AnalyticAt ℂ F z}
  have hU:IsOpen U:=isOpen_analyticAt ℂ F
  obtain ⟨δ,hδ,hSub⟩:=(isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open hU hF
  rw [thickening_closedBall hδ zero_le_one] at hSub
  let R:=δ+1
  have hR:1<R:=by unfold R;linarith
  have hR0:0<R:=zero_lt_one.trans hR
  have hRinv:0 ≤ R⁻¹:=inv_nonneg.mpr hR0.le
  have hRinv1:R⁻¹<1:=inv_lt_one_of_one_lt₀ (show 1<R from hR)
  let G:=fun z:ℂ=>F ((R:ℂ)*z)
  have hG:AnalyticOnNhd ℂ G (ball 0 1):=by
    intro z hz
    have hZ:‖z‖<1:=mem_ball_zero_iff.mp hz
    have hM:(R:ℂ)*z∈ball (0:ℂ) (δ+1):=by
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR0.le]
      exact mul_lt_of_lt_one_right hR0 hZ
    exact (hSub hM).comp (by fun_prop)
  obtain ⟨b,hB,hEq⟩:=actual_Banach_analytic_coefficients hG
  let a:=fun j=>(R⁻¹:ℂ)^j•b j
  have hA:Summable (fun j=>‖a j‖):=by
    have H:=hB R⁻¹ hRinv hRinv1
    simpa [a,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hRinv,abs_of_pos hR0,mul_comm] using H
  refine ⟨a,hA,?_⟩
  intro z hz
  let w:ℂ:=(R⁻¹:ℂ)*z
  have hw:w∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff]
    unfold w
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hR0.le]
    exact (mul_le_of_le_one_right hRinv (mem_closedBall_zero_iff.mp hz)).trans_lt hRinv1
  have hE:=hEq hw
  change (∑'j,w^j•b j)=F ((R:ℂ)*w) at hE
  have hW:(R:ℂ)*w=z:=by
    unfold w
    rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR0.ne'),one_mul]
  rw [hW] at hE
  rw [←hE]
  apply tsum_congr
  intro j
  change z^j•((R⁻¹:ℂ)^j•b j)=w^j•b j
  rw [smul_smul]
  unfold w
  rw [mul_pow,mul_comm]

/-- Absolute norm summability of genuine operator Taylor coefficients
gives the source squared Frobenius summability, including zero
channels. -/
def hardyDataOfAbsSummable {m n:ℕ}(a:ℕ→VChannel n→L[ℂ]VChannel m)
    (hA:Summable (fun j=>‖a j‖)):HardyMatrixData m n where
  coeff:=a
  H2:=by
    have hSq:Summable (fun j=>‖a j‖^2):=by
      let C:=∑'j:ℕ,‖a j‖
      apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun j=>?_ )
        (Summable.mul_left C hA)
      have H:=hA.sum_le_tsum ({j}:Finset ℕ) (fun _ _=>norm_nonneg _)
      have Hj:‖a j‖≤C:=by simpa [C] using H
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right Hj (norm_nonneg _)
    apply Summable.of_nonneg_of_le (fun j=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (fun j=>?_ )
      (Summable.mul_left (n:ℝ) hSq)
    calc
      _≤∑i:Fin n,‖a j‖^2:=Finset.sum_le_sum fun i _=>by
        have H:‖a j (channelBasis n i)‖≤‖a j‖:=by
          simpa only [channelBasis,((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal).norm_eq_one i,mul_one]
            using (a j).le_opNorm (channelBasis n i)
        exact pow_le_pow_left₀ (norm_nonneg _) H _
      _=(n:ℝ)*‖a j‖^2:=by simp [Finset.sum_const,nsmul_eq_mul]

theorem actual_closed_disk_Hardy_data {m n:ℕ}
    {F:ℂ→VChannel n→L[ℂ]VChannel m}(hF:AnalyticOnNhd ℂ F (closedBall 0 1)):
    ∃P:HardyMatrixData m n,Summable (fun j=>‖P.coeff j‖)∧
      EqOn (hardySymbol P.coeff) F (closedBall 0 1):=by
  obtain ⟨a,ha,hE⟩:=actual_closed_disk_analytic_expansion hF
  exact ⟨hardyDataOfAbsSummable a ha,ha,hE⟩
end
end R157
