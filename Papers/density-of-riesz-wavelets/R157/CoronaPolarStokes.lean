import R157.CoronaPolarBalance
namespace R157
open Real
open Set Filter Function Complex MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

def coronaPolarBoundaryFactor (F:ℂ→ℂ)(r θ:ℝ):ℂ:=coronaUnitCircle θ*coronaPolarF F r θ
def coronaBoundaryPolarMean (F:ℂ→ℂ)(r:ℝ):ℂ:=
  coronaAngularMean (coronaPolarBoundaryFactor F) r

lemma coronaBoundaryFactor_radial_deriv {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r θ:ℝ}(hr:r∈Ioo (-R) R):
    HasDerivAt (fun t=>coronaPolarBoundaryFactor F t θ)
      (coronaUnitCircle θ*(coronaPolarZ F r θ+coronaPolarBar F r θ)) r:=
  (coronaPolar_derivative_radial hF hr).const_mul _
lemma coronaBoundaryFactor_angular_deriv {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r θ:ℝ}(hr:r∈Ioo (-R) R):
    HasDerivAt (coronaPolarBoundaryFactor F r)
      (I*(coronaPolarBoundaryFactor F r θ+
        (r:ℂ)*coronaUnitCircle θ*(coronaPolarZ F r θ-coronaPolarBar F r θ))) θ:=by
  convert (coronaUnitCircle_hasDerivAt θ).mul (coronaPolar_derivative_angular hF hr) using 1
  · rfl
  · unfold coronaPolarBoundaryFactor
    ring

lemma coronaBoundaryFactor_contDiff {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R)):
    ContDiffOn ℝ 1 (coronaPolarBoundaryFactor F).uncurry (Ioo (-R) R ×ˢ coronaThetaInterval):=by
  exact (((coronaUnitCircle_contDiff.comp contDiff_snd).of_le (by simp)).contDiffOn.mul
    (coronaPolar_contDiff hF))

lemma coronaBoundaryMean_deriv {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r:ℝ}(hr:r∈Ioo (-R) R):
    HasDerivAt (coronaBoundaryPolarMean F)
      (coronaThetaMean (fun θ=>coronaUnitCircle θ*(coronaPolarZ F r θ+coronaPolarBar F r θ))) r:=by
  unfold coronaBoundaryPolarMean
  apply coronaAngularMean_hasDerivAt isOpen_Ioo hr (coronaBoundaryFactor_contDiff hF)
  · exact ((coronaUnitCircle_contDiff.continuous.comp continuous_snd).continuousOn.mul
      ((coronaPolarZ_continuousOn hF).add (coronaPolarBar_continuousOn hF)))
  · exact fun x hx θ _=>coronaBoundaryFactor_radial_deriv hF hx

lemma wirtingerZ_continuousOn_ball {R:ℝ}{F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)):ContinuousOn (wirtingerZ F) (ball 0 R):=by
  have hD:=hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have h1:ContinuousOn (fun z=>(fderiv ℝ F z) 1) (ball 0 R):=
    (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).continuous.comp_continuousOn hD
  have hI:ContinuousOn (fun z=>(fderiv ℝ F z) I) (ball 0 R):=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hD
  exact (h1.sub (continuousOn_const.mul hI)).div_const 2
lemma wirtingerBar_continuousOn_ball {R:ℝ}{F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)):ContinuousOn (wirtingerBar F) (ball 0 R):=by
  have hD:=hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have h1:ContinuousOn (fun z=>(fderiv ℝ F z) 1) (ball 0 R):=
    (ContinuousLinearMap.apply ℝ ℂ (1:ℂ)).continuous.comp_continuousOn hD
  have hI:ContinuousOn (fun z=>(fderiv ℝ F z) I) (ball 0 R):=
    (ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hD
  exact (h1.add (continuousOn_const.mul hI)).div_const 2

lemma coronaBoundaryFactor_periodic (F:ℂ→ℂ)(r:ℝ):
    Periodic (coronaPolarBoundaryFactor F r) (2*Real.pi):=by
  intro θ
  unfold coronaPolarBoundaryFactor coronaPolarF
  rw [coronaUnitCircle_periodic θ]

lemma coronaBoundaryFactor_angularBalance {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r:ℝ}(hr:r∈Ioo (-R) R):
    coronaBoundaryPolarMean F r+(r:ℂ)*
      (coronaThetaMean (fun θ=>coronaUnitCircle θ*coronaPolarZ F r θ)-
       coronaThetaMean (fun θ=>coronaUnitCircle θ*coronaPolarBar F r θ))=0:=by
  let Z:=fun θ=>coronaUnitCircle θ*coronaPolarZ F r θ
  let B:=fun θ=>coronaUnitCircle θ*coronaPolarBar F r θ
  have hZ:(ContinuousOn Z coronaThetaInterval):=
    coronaUnitCircle_contDiff.continuous.continuousOn.mul (coronaPolarZ_cont_at_radius hF hr)
  have hB:(ContinuousOn B coronaThetaInterval):=
    coronaUnitCircle_contDiff.continuous.continuousOn.mul (coronaPolarBar_cont_at_radius hF hr)
  have hG:ContinuousOn (coronaPolarBoundaryFactor F r) coronaThetaInterval:=
    coronaUnitCircle_contDiff.continuous.continuousOn.mul (coronaPolarF_cont_at_radius hF hr)
  let G:=fun θ=>I*(coronaPolarBoundaryFactor F r θ+(r:ℂ)*(Z θ-B θ))
  have hC:ContinuousOn G coronaThetaInterval:=continuousOn_const.mul
    (hG.add (continuousOn_const.mul (hZ.sub hB)))
  have hDer:∀θ∈coronaThetaInterval,HasDerivAt (coronaPolarBoundaryFactor F r) (G θ) θ:=by
    intro θ hθ
    have H:=coronaBoundaryFactor_angular_deriv (θ:=θ) hF hr
    convert H using 1
    unfold G Z B
    ring
  have hI: (∫θ in (0:ℝ)..(2*Real.pi),G θ)=0:=
    periodic_angular_FTC (coronaBoundaryFactor_periodic F r) hDer hC.intervalIntegrable
  have hI0:coronaThetaMean G=0:=by
    unfold coronaThetaMean coronaAngularMean
    rw [hI,smul_zero]
  change coronaThetaMean (fun θ=>I*(coronaPolarBoundaryFactor F r θ+(r:ℂ)*(Z θ-B θ)))=0 at hI0
  have hDiffInt:IntervalIntegrable (fun θ=>(r:ℂ)*(Z θ-B θ)) volume 0 (2*Real.pi):=
    ((continuousOn_const.mul (hZ.sub hB)):ContinuousOn (fun θ=>(r:ℂ)*(Z θ-B θ)) coronaThetaInterval).intervalIntegrable
  have he:coronaThetaMean (fun θ=>coronaPolarBoundaryFactor F r θ+(r:ℂ)*(Z θ-B θ))=
      coronaThetaMean (coronaPolarBoundaryFactor F r)+(r:ℂ)*(coronaThetaMean Z-coronaThetaMean B):=by
    rw [coronaThetaMean_add hG.intervalIntegrable hDiffInt,coronaThetaMean_mul,
      coronaThetaMean_sub hZ.intervalIntegrable hB.intervalIntegrable]
  rw [coronaThetaMean_mul,he] at hI0
  exact (mul_eq_zero.mp hI0).resolve_left Complex.I_ne_zero

lemma coronaBoundaryMean_bar {F:ℂ→ℂ}(r:ℝ):
    coronaThetaMean (fun θ=>coronaUnitCircle θ*coronaPolarBar F r θ)=
      circleAverage (wirtingerBar F) 0 r:=by
  rw [coronaCircleAverage_polar]
  change coronaThetaMean _=coronaThetaMean (coronaPolarF (wirtingerBar F) r)
  apply coronaThetaMean_congr
  intro θ hθ
  unfold coronaPolarBar coronaPolarF
  rw [mul_left_comm,coronaUnitCircle_mul_conj,mul_one]

/-- Exact one-variable Stokes identity for the true circle and disk.
No conjugate-holomorphic or holomorphic correction is assumed. -/
theorem actual_corona_disk_stokes {R:ℝ}(hR:1<R){F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)):
    coronaBoundaryPolarMean F 1=coronaDiskIntegral (wirtingerBar F):=by
  let G:=fun r:ℝ=>(r:ℂ)*coronaBoundaryPolarMean F r
  have hDiff:∀r∈Icc (0:ℝ) 1,HasDerivAt G
      ((2*r:ℝ)•circleAverage (wirtingerBar F) 0 r) r:=by
    intro r hr
    have hr':r∈Ioo (-R) R:=⟨by linarith [hr.1],hr.2.trans_lt hR⟩
    have hO:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by
      change HasDerivAt (Complex.ofRealCLM:ℝ→ℂ) 1 r
      exact (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
    have hD:=hO.mul (coronaBoundaryMean_deriv hF hr')
    have hA:=coronaBoundaryFactor_angularBalance hF hr'
    let Z:=fun θ=>coronaUnitCircle θ*coronaPolarZ F r θ
    let B:=fun θ=>coronaUnitCircle θ*coronaPolarBar F r θ
    have hZ:ContinuousOn Z coronaThetaInterval:=
      coronaUnitCircle_contDiff.continuous.continuousOn.mul (coronaPolarZ_cont_at_radius hF hr')
    have hB:ContinuousOn B coronaThetaInterval:=
      coronaUnitCircle_contDiff.continuous.continuousOn.mul (coronaPolarBar_cont_at_radius hF hr')
    have hEq:coronaThetaMean (fun θ=>coronaUnitCircle θ*(coronaPolarZ F r θ+coronaPolarBar F r θ))=
      coronaThetaMean Z+coronaThetaMean B:=by
      simp_rw [mul_add]
      exact coronaThetaMean_add hZ.intervalIntegrable hB.intervalIntegrable
    rw [hEq] at hD
    have hBeq:coronaThetaMean B=circleAverage (wirtingerBar F) 0 r:=coronaBoundaryMean_bar r
    convert hD using 1
    simp only [one_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [←hBeq]
    change _=coronaBoundaryPolarMean F r+(r:ℂ)*(coronaThetaMean Z+coronaThetaMean B)
    change coronaBoundaryPolarMean F r+(r:ℂ)*(coronaThetaMean Z-coronaThetaMean B)=0 at hA
    linear_combination -hA
  unfold coronaDiskIntegral
  have hDI:∀r∈uIcc (0:ℝ) 1,HasDerivAt G
      ((2*r:ℝ)•circleAverage (wirtingerBar F) 0 r) r:=
    fun r hr=>hDiff r (by simpa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using hr)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDI
    (coronaDiskIntegral_integrable ((wirtingerBar_continuousOn_ball hF).mono (closedBall_subset_ball hR)))]
  simp [G]

end
end R157
