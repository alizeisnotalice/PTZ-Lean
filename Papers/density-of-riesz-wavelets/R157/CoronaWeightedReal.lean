import R157.CoronaWeightedEnergy
import R157.CoronaPolarWeighted
namespace R157
open Real
open Set Filter MeasureTheory Metric Complex Finset
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 250000

/-- Positive smooth area-weighted integral actually on the disk
in normalized polar coordinates, with no invented energy functional. -/
def coronaWeightedReal (F:ℂ→ℝ):ℝ:=
  ∫r in (0:ℝ)..1,coronaDiskWeight r*circleAverage F 0 r

lemma coronaWeightedReal_energy (F:ℂ→ℂ):
    coronaWeightedReal (fun z=>‖F z‖^2)=coronaWeightedEnergy F:=rfl

lemma coronaSphere_sub_disk {r:ℝ}(hr:r∈Icc (0:ℝ) 1):
    sphere (0:ℂ) |r|⊆closedBall 0 1:=by
  intro z hz
  have H:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_nonneg hr.1] using hz
  exact mem_closedBall_zero_iff.mpr (H.trans_le hr.2)

lemma coronaRealMean_continuous {F:ℂ→ℝ}(hF:ContinuousOn F (closedBall 0 1)):
    ContinuousOn (fun r:ℝ=>circleAverage F 0 r) (Icc 0 1):=by
  apply ContinuousOn.circleAverage
  · apply hF.mono
    intro z hz
    exact mem_closedBall_zero_iff.mpr (by simpa [Set.mem_setOf_eq,sub_zero] using hz.2)
  · exact fun r hr=>hr.1

lemma coronaWeightedReal_integrable {F:ℂ→ℝ}(hF:ContinuousOn F (closedBall 0 1)):
    IntervalIntegrable (fun r:ℝ=>coronaDiskWeight r*circleAverage F 0 r) volume 0 1:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  exact (by unfold coronaDiskWeight;fun_prop:Continuous coronaDiskWeight).continuousOn.mul
    (coronaRealMean_continuous hF)

lemma coronaWeightedReal_mono {F G:ℂ→ℝ}
    (hF:ContinuousOn F (closedBall 0 1))(hG:ContinuousOn G (closedBall 0 1))
    (h:∀z∈closedBall (0:ℂ) 1,F z ≤ G z):
    coronaWeightedReal F ≤ coronaWeightedReal G:=by
  apply intervalIntegral.integral_mono_on (by norm_num)
    (coronaWeightedReal_integrable hF) (coronaWeightedReal_integrable hG)
  intro r hr
  have hSub:=coronaSphere_sub_disk hr
  have hSub':sphere (0:ℂ) r⊆closedBall 0 1:=by simpa [abs_of_nonneg hr.1] using hSub
  exact mul_le_mul_of_nonneg_left
    (circleAverage_mono ((hF.mono hSub').circleIntegrable hr.1)
      ((hG.mono hSub').circleIntegrable hr.1) (fun z hz=>h z (hSub hz)))
    (coronaDiskWeight_range hr).1

lemma coronaWeightedReal_add {F G:ℂ→ℝ}
    (hF:ContinuousOn F (closedBall 0 1))(hG:ContinuousOn G (closedBall 0 1)):
    coronaWeightedReal (fun z=>F z+G z)=coronaWeightedReal F+coronaWeightedReal G:=by
  unfold coronaWeightedReal
  rw [←intervalIntegral.integral_add (coronaWeightedReal_integrable hF) (coronaWeightedReal_integrable hG)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)] at hr
  have hSub:sphere (0:ℂ) r⊆closedBall 0 1:=by
    simpa [abs_of_nonneg hr.1] using coronaSphere_sub_disk hr
  change coronaDiskWeight r*circleAverage (fun z=>F z+G z) 0 r = coronaDiskWeight r*circleAverage F 0 r+coronaDiskWeight r*circleAverage G 0 r
  rw [circleAverage_fun_add ((hF.mono hSub).circleIntegrable hr.1)
    ((hG.mono hSub).circleIntegrable hr.1),mul_add]
lemma coronaWeightedReal_scale (c:ℝ)(F:ℂ→ℝ):
    coronaWeightedReal (fun z=>c*F z)=c*coronaWeightedReal F:=by
  unfold coronaWeightedReal
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  change coronaDiskWeight r*circleAverage (fun z=>c*F z) 0 r=c*(coronaDiskWeight r*circleAverage F 0 r)
  have H:=circleAverage_fun_smul (c:=0) (R:=r) (f:=F) (a:=c)
  rw [show circleAverage (fun z=>c*F z) 0 r=c*circleAverage F 0 r from H]
  ring

lemma coronaWeightedReal_sum {ι:Type*}[Fintype ι](F:ι→ℂ→ℝ)
    (hF:∀i,ContinuousOn (F i) (closedBall 0 1)):
    coronaWeightedReal (fun z=>∑i,F i z)=∑i,coronaWeightedReal (F i):=by
  classical
  unfold coronaWeightedReal
  rw [←intervalIntegral.integral_finsetSum (s:=Finset.univ)
    (fun i _=>coronaWeightedReal_integrable (hF i))]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] at hr
  have hSub:sphere (0:ℂ) r⊆closedBall 0 1:=by simpa [abs_of_nonneg hr.1] using coronaSphere_sub_disk hr
  change coronaDiskWeight r*circleAverage (fun z=>∑i,F i z) 0 r=∑i,coronaDiskWeight r*circleAverage (F i) 0 r
  rw [circleAverage_fun_sum (fun i _=>((hF i).mono hSub).circleIntegrable hr.1),Finset.mul_sum]

lemma coronaWeightedReal_nonneg {F:ℂ→ℝ}
    (hF:∀z∈closedBall (0:ℂ) 1,0≤F z):0≤coronaWeightedReal F:=by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro r hr
  exact mul_nonneg (coronaDiskWeight_range hr).1
    (circleAverage_nonneg_of_nonneg (fun z hz=>hF z (coronaSphere_sub_disk hr hz)))

lemma corona_polar_integrand_norm_le {U:ℂ→ℂ}{G:ℂ→ℝ}
    (hU:ContinuousOn U (closedBall 0 1))(hG:ContinuousOn G (closedBall 0 1))
    (hBound:∀z∈closedBall (0:ℂ) 1,‖U z‖≤(1-‖z‖^2)*G z)
    {r:ℝ}(hr:r∈Icc (0:ℝ) 1):
    ‖(2*r:ℝ)•circleAverage U 0 r‖≤coronaDiskWeight r*circleAverage G 0 r:=by
  have hR0:0≤r:=hr.1
  have hW0:0≤1-r^2:=by nlinarith [hr.2]
  have hSub:=coronaSphere_sub_disk hr
  have hB:∀z∈sphere (0:ℂ) |r|,‖U z‖≤(1-r^2)*G z:=by
    intro z hz
    have H:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_nonneg hr.1] using hz
    simpa only [H] using hBound z (hSub hz)
  have hSub':sphere (0:ℂ) r⊆closedBall 0 1:=by
    simpa [abs_of_nonneg hr.1] using hSub
  have HC:CircleIntegrable (fun z=>‖U z‖) 0 r:=(hU.norm.mono hSub').circleIntegrable hr.1
  have HG':ContinuousOn (fun z=>(1-r^2)*G z) (closedBall (0:ℂ) 1):=continuousOn_const.mul hG
  have HG:CircleIntegrable (fun z=>(1-r^2)*G z) 0 r:=(HG'.mono hSub').circleIntegrable hr.1
  have H1:circleAverage (fun z=>‖U z‖) 0 r≤circleAverage (fun z=>(1-r^2)*G z) 0 r:=circleAverage_mono HC HG hB
  have H2:=circleAverage_fun_smul (𝕜:=ℝ) (c:=0) (R:=r) (f:=G) (a:=(1-r^2:ℝ))
  change circleAverage (fun z=>(1-r^2)*G z) 0 r=(1-r^2)*circleAverage G 0 r at H2
  rw [H2] at H1
  have H0:‖circleAverage U 0 r‖≤circleAverage (fun z=>‖U z‖) 0 r:=norm_circleAverage_le_circleAverage_norm
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _≤(2*r)*((1-r^2)*circleAverage G 0 r):=
      mul_le_mul_of_nonneg_left (H0.trans H1) (by positivity)
    _=coronaDiskWeight r*circleAverage G 0 r:=by unfold coronaDiskWeight;ring

/-- Actual weighted identity plus polar norm inequality. -/
theorem corona_disk_norm_from_weighted {R:ℝ}(hR:1<R){F:ℂ→ℂ}
    (hF:ContDiffOn ℝ 1 F (ball 0 R)) (G:ℂ→ℝ)
    (hG:ContinuousOn G (closedBall 0 1))
    (hBound:∀z∈closedBall (0:ℂ) 1,‖2*F z+z*wirtingerZ F z‖≤G z):
    ‖coronaDiskIntegral F‖≤coronaWeightedReal G:=by
  let U:=coronaSmoothWeighted F
  have hFc:ContinuousOn F (closedBall 0 1):=hF.continuousOn.mono (closedBall_subset_ball hR)
  have hZc:ContinuousOn (wirtingerZ F) (closedBall 0 1):=
    (wirtingerZ_continuousOn_ball hF).mono (closedBall_subset_ball hR)
  have hW:ContinuousOn U (closedBall 0 1):=by
    have hId:ContinuousOn (fun z:ℂ=>z) (closedBall 0 1):=continuousOn_id
    have hA:ContinuousOn (fun z:ℂ=>1-‖z‖^2) (closedBall 0 1):=
      continuousOn_const.sub (hId.norm.pow 2)
    have hB:ContinuousOn (fun z:ℂ=>2*F z+z*wirtingerZ F z) (closedBall 0 1):=
      (continuousOn_const.mul hFc).add (continuousOn_id.mul hZc)
    exact hA.smul hB
  have hU:∀z∈closedBall (0:ℂ) 1,‖U z‖≤(1-‖z‖^2)*G z:=by
    intro z hz
    have hSq:‖z‖^2≤1:=by nlinarith [mem_closedBall_zero_iff.mp hz,norm_nonneg z]
    have hPos:0≤1-‖z‖^2:=sub_nonneg.mpr hSq
    change ‖(1-‖z‖^2:ℝ)•(2*F z+z*wirtingerZ F z)‖≤_
    rw [norm_smul,Real.norm_of_nonneg hPos]
    exact mul_le_mul_of_nonneg_left (hBound z hz) hPos
  have hEq:coronaDiskIntegral F=coronaDiskIntegral U:=actual_corona_weighted_disk_identity hR hF
  rw [hEq]
  unfold coronaDiskIntegral coronaWeightedReal
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  apply intervalIntegral.integral_mono_on (by norm_num)
    (coronaDiskIntegral_integrable hW).norm (coronaWeightedReal_integrable hG)
  exact fun r hr=>corona_polar_integrand_norm_le hW hG hU hr
end
end R157
