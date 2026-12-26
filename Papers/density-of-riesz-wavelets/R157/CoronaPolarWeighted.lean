import R157.CoronaPolarStokes
namespace R157
open Real
open Set Filter Function Complex MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

def coronaSmoothWeighted (F:ℂ→ℂ)(z:ℂ):ℂ:=
  (1-‖z‖^2:ℝ)•(2*F z+z*wirtingerZ F z)

/-- Exact smooth weighted disk integration by parts, using (1−r²)
rather than a logarithmic singularity, proven by the literal radial
FTC and periodic angular balance. -/
theorem actual_corona_weighted_disk_identity {R:ℝ}(hR:1<R){F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)):
    coronaDiskIntegral F=coronaDiskIntegral (coronaSmoothWeighted F):=by
  let G:=fun r:ℝ=>((r:ℂ)^2*(1-(r:ℂ)^2))*circleAverage F 0 r
  have hF0:ContinuousOn F (closedBall 0 1):=
    hF.continuousOn.mono (closedBall_subset_ball hR)
  have hZ0:ContinuousOn (wirtingerZ F) (closedBall 0 1):=
    (wirtingerZ_continuousOn_ball hF).mono (closedBall_subset_ball hR)
  have hc:ContinuousOn (fun z:ℂ=>2*F z) (closedBall 0 1):=continuousOn_const.mul hF0
  have hzC:ContinuousOn (fun z:ℂ=>z*wirtingerZ F z) (closedBall 0 1):=continuousOn_id.mul hZ0
  have hW:ContinuousOn (coronaSmoothWeighted F) (closedBall 0 1):=
    (continuousOn_const.sub (continuousOn_id.norm.pow 2)).smul (hc.add hzC)
  have hCircle:∀r∈Icc (0:ℝ) 1,
      circleAverage (coronaSmoothWeighted F) 0 r=
        (1-r^2:ℝ)•(2*circleAverage F 0 r+circleAverage (fun z=>z*wirtingerZ F z) 0 r):=by
    intro r hr
    have hSub:sphere (0:ℂ) r⊆closedBall 0 1:=by
      intro z hz
      have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right] using hz
      exact mem_closedBall_zero_iff.mpr (hZ.trans_le hr.2)
    have hEq:EqOn (coronaSmoothWeighted F)
        (fun z=>(1-r^2:ℝ)•(2*F z+z*wirtingerZ F z)) (sphere 0 |r|):=by
      intro z hz
      have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_nonneg hr.1] using hz
      simp [coronaSmoothWeighted,hZ]
    rw [circleAverage_congr_sphere hEq,circleAverage_fun_smul,
      circleAverage_fun_add ((hc.mono hSub).circleIntegrable hr.1)
        ((hzC.mono hSub).circleIntegrable hr.1)]
    rw [show (fun z=>2*F z)=(fun z=>(2:ℂ)•F z) by rfl,circleAverage_fun_smul,smul_eq_mul]
  have hDiff:∀r∈Icc (0:ℝ) 1,HasDerivAt G
      ((2*r:ℝ)•circleAverage (coronaSmoothWeighted F) 0 r-(2*r:ℝ)•circleAverage F 0 r) r:=by
    intro r hr
    have hr':r∈Ioo (-R) R:=⟨by linarith [hr.1],hr.2.trans_lt hR⟩
    have hO:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by
      change HasDerivAt (Complex.ofRealCLM:ℝ→ℂ) 1 r
      exact (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
    have hP:HasDerivAt (fun t:ℝ=>(t:ℂ)^2*(1-(t:ℂ)^2))
        (2*(r:ℂ)-4*(r:ℂ)^3) r:=by
      convert (hO.pow 2).mul ((hasDerivAt_const r (1:ℂ)).sub (hO.pow 2)) using 1
      simp only [Pi.sub_apply,Pi.pow_apply]
      ring
    have hM:=coronaCircleAverage_radial_derivative hF hr'
    have hM' := hM.deriv
    have hZ:=coronaRadialMean_Z_identity hF hr'
    have hD:=hP.mul hM
    convert hD using 1
    rw [hCircle r hr]
    rw [hM'] at hZ
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    linear_combination (-((r:ℂ)*(1-(r:ℂ)^2)))*hZ
  have hDI:∀r∈uIcc (0:ℝ) 1,HasDerivAt G
      ((2*r:ℝ)•circleAverage (coronaSmoothWeighted F) 0 r-(2*r:ℝ)•circleAverage F 0 r) r:=
    fun r hr=>hDiff r (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using hr)
  have hI:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDI
    ((coronaDiskIntegral_integrable hW).sub (coronaDiskIntegral_integrable hF0))
  have hG:G 1-G 0=0:=by simp [G]
  rw [hG,intervalIntegral.integral_sub (coronaDiskIntegral_integrable hW)
      (coronaDiskIntegral_integrable hF0),sub_eq_zero] at hI
  exact hI.symm
end
end R157
