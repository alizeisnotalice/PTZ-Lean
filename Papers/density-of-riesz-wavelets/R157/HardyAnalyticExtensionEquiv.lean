import R157.HardyClosedDiskExpansion
namespace R157
open Set Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {m n:ℕ}

/-- Meaning of the source phrase "holomorphic near the closed disk":
if the interior Hardy function has an analytic extension on some
neighborhood of the closed disk, the actual Taylor series itself is
analytic on a (possibly smaller) neighborhood and equals that
extension there. This removes any artificial dependence on how
the original Hardy function was specified off the open unit disk. -/
theorem actual_Hardy_near_disk_extension (P:HardyMatrixData m n)
    (F:ℂ→VChannel n→L[ℂ]VChannel m)
    (hF:AnalyticOnNhd ℂ F (closedBall 0 1))
    (hAgree:EqOn (hardySymbol P.coeff) F (ball 0 1)):
    AnalyticOnNhd ℂ (hardySymbol P.coeff) (closedBall 0 1) ∧
      EqOn (hardySymbol P.coeff) F (closedBall 0 1):=by
  let U:={z:ℂ|AnalyticAt ℂ F z}
  have hU:IsOpen U:=isOpen_analyticAt ℂ F
  obtain ⟨δ,hδ,hSub⟩:=(isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open hU hF
  rw [thickening_closedBall hδ zero_le_one] at hSub
  let R:=δ+1
  have hR:1<R:=by unfold R;linarith
  have hR0:0<R:=zero_lt_one.trans hR
  have hRinv:0≤R⁻¹:=inv_nonneg.mpr hR0.le
  have hRinv1:R⁻¹<1:=inv_lt_one_of_one_lt₀ hR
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
  have hExt:EqOn (fun z=>∑'j,z^j•a j) F (ball (0:ℂ) R):=by
    intro z hz
    let w:ℂ:=(R⁻¹:ℂ)*z
    have hw:w∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff]
      unfold w
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hR0.le]
      exact (inv_mul_lt_iff₀ hR0).2 (by simpa using mem_ball_zero_iff.mp hz)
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
  have hSame:a=P.coeff:=general_power_series_unique a P.coeff
    (fun r hr hr1=>Summable.of_nonneg_of_le
      (fun _=>by positivity)
      (fun j=>mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr hr1.le)) hA)
    (fun r hr hr1=>hardyMatrix_radial_abs P hr hr1)
    (by
      intro z hz
      exact (hExt (ball_subset_ball hR.le hz)).trans (hAgree hz).symm)
  have hEqFull:EqOn (hardySymbol P.coeff) F (ball (0:ℂ) R):=by
    intro z hz
    change (∑'j,z^j•P.coeff j)=F z
    simpa only [hSame] using hExt hz
  have hAna:AnalyticOnNhd ℂ F (ball (0:ℂ) R):=hSub
  exact ⟨(AnalyticOnNhd.congr isOpen_ball hAna hEqFull.symm).mono (closedBall_subset_ball hR),
    hEqFull.mono (closedBall_subset_ball hR)⟩
end
end R157
