import R157.HardyNearOne
import R157.HardyEntropyCircle
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

/-- Probability Gibbs inequality on an actual normalized circle;
pointwise positivity on the circle suffices. -/
lemma circle_weighted_log_comparison {r:ℝ}(hr:0<r)(p w:ℂ→ℝ)
    (hp:∀z∈sphere 0 r,0<p z)(hw:∀z∈sphere 0 r,0<w z)
    (hPC:ContinuousOn p (sphere 0 r))(hWC:ContinuousOn w (sphere 0 r))
    (hpMean:circleAverage p 0 r ≤ 1)(hwMean:circleAverage w 0 r=1):
    circleAverage (fun z=>w z*Real.log (p z)) 0 r≤
      circleAverage (fun z=>w z*Real.log (w z)) 0 r:=by
  have hPI:=hPC.circleIntegrable hr.le
  have hWI:=hWC.circleIntegrable hr.le
  have hPL:CircleIntegrable (fun z=>w z*Real.log (p z)) 0 r:=
    (hWC.mul (hPC.log (fun z hz=>(hp z hz).ne'))).circleIntegrable hr.le
  have hWL:CircleIntegrable (fun z=>w z*Real.log (w z)) 0 r:=
    (hWC.mul (hWC.log (fun z hz=>(hw z hz).ne'))).circleIntegrable hr.le
  have hNon:0 ≤ circleAverage (fun z=>w z*Real.log (w z)+(p z-w z)-w z*Real.log (p z)) 0 r:=by
    apply circleAverage_nonneg_of_nonneg
    intro z hz
    rw [abs_of_pos hr] at hz
    have H:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp z hz) (hw z hz))) (hw z hz).le
    rw [Real.log_div (hp z hz).ne' (hw z hz).ne',mul_sub,mul_sub,←mul_div_assoc,
      mul_comm (w z) (p z),mul_div_cancel_right₀ _ (hw z hz).ne',mul_one] at H
    linarith
  have hS:CircleIntegrable (fun z=>p z-w z) 0 r:=(hPI.sub hWI)
  have hAS:CircleIntegrable (fun z=>w z*Real.log (w z)+(p z-w z)) 0 r:=hWL.add hS
  rw [circleAverage_fun_sub hAS hPL,circleAverage_fun_add hWL hS,
    circleAverage_fun_sub hPI hWI,hwMean] at hNon
  linarith

lemma unit_orientation_conj_mul {a:ℂ}(ha:a ≠ 0):
    let u:=a/(‖a‖:ℂ)
    ‖u‖=1 ∧ (conj u*a).re=‖a‖:=by
  dsimp only
  have hN:0<‖a‖:=norm_pos_iff.mpr ha
  constructor
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hN.le,div_self hN.ne']
  · have hEq:conj (a/(‖a‖:ℂ))*a=(‖a‖:ℂ):=by
      rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.conj_mul']
      field_simp [show (‖a‖:ℂ) ≠ 0 by exact_mod_cast hN.ne'] <;> ring
    rw [hEq,Complex.ofReal_re]

/-- Uniform first coefficient bound before taking either radius to the
unit boundary. Only actual radial H² energy is used. -/
theorem zero_free_Hardy_first_coeff_radial {f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 1))(hn:∀z∈ball (0:ℂ) 1,f z ≠ 0)
    {r t:ℝ}(hr:0<r)(hr1:r<1)(ht:0<t)(ht1:t<1)
    (hH:circleAverage (fun z=>‖f z‖^2) 0 r ≤ 1):
    r*‖deriv f 0‖ ≤ (2/hardyCircleCoeff t)*Real.exp (hardyCircleEntropy t/2-1):=by
  have hz0:(0:ℂ)∈ball (0:ℂ) 1:=mem_ball_self zero_lt_one
  have hf0:0<‖f 0‖:=norm_pos_iff.mpr (hn 0 hz0)
  let a:=deriv f 0/f 0
  have hc:0<hardyCircleCoeff t:=hardyCircleCoeff_pos ht
  by_cases ha:a=0
  · have H:deriv f 0=0:=(div_eq_zero_iff.mp ha).resolve_right (hn 0 hz0)
    rw [H,norm_zero,mul_zero]
    positivity
  let u:=a/(‖a‖:ℂ)
  obtain ⟨hu,hRe⟩:=unit_orientation_conj_mul ha
  let p:=fun z=>‖f z‖^2
  let w:=hardyCircleWeight r t u
  have hSub:sphere (0:ℂ) r⊆ball 0 1:=sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  have hP:∀z∈sphere (0:ℂ) r,0<p z:=fun z hz=>sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hn z (hSub hz)))
  have hW:∀z∈sphere (0:ℂ) r,0<w z:=fun z hz=>hardyCircleWeight_pos hr ht ht1 u hu
    (by simpa [Metric.mem_sphere,dist_zero_right] using hz)
  have hPC:ContinuousOn p (sphere 0 r):=(hf.continuousOn.mono hSub).norm.pow _
  have hWC:ContinuousOn w (sphere 0 r):=(hardyCircleWeight_continuous r t u).continuousOn
  have hWM:circleAverage w 0 r=1:=hardyCircleWeight_mean hr t u
  have hEnt:=circle_weighted_log_comparison hr p w hP hW hPC hWC hH hWM
  change circleAverage (fun z=>hardyCircleWeight r t u z*Real.log (‖f z‖^2)) 0 r≤
    circleAverage (fun z=>hardyCircleWeight r t u z*Real.log (hardyCircleWeight r t u z)) 0 r at hEnt
  rw [analytic_weighted_log_normSq hr hr1 hf hn t u,hardyCircleWeight_entropy hr ht ht1 u hu] at hEnt
  let m:=r*‖a‖
  have hm:0<m:=mul_pos hr (norm_pos_iff.mpr ha)
  change (conj u*(deriv f 0/f 0)).re=‖a‖ at hRe
  rw [hRe,mul_assoc] at hEnt
  change 2*Real.log ‖f 0‖+hardyCircleCoeff t*m ≤ hardyCircleEntropy t at hEnt
  have hB:=log_moment_scalar_sharp hf0 hm hc hEnt
  have hEq:‖f 0‖*m=r*‖deriv f 0‖:=by
    unfold m a
    rw [norm_div]
    field_simp [hf0.ne'] <;> ring
  rw [hEq] at hB
  exact hB

/-- Genuine exact first Hardy coefficient estimate given the radial
energy characterization of the actual zero-free analytic H² function.
Both limiting circles remain interior before the two limits. -/
theorem zero_free_Hardy_first_coeff_entropy {f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 1))(hn:∀z∈ball (0:ℂ) 1,f z ≠ 0)
    (hH:∀r:ℝ,0 < r → r < 1 → circleAverage (fun z=>‖f z‖^2) 0 r ≤ 1):
    ‖deriv f 0‖ ≤ Real.sqrt (2/Real.exp 1):=by
  let C:=fun t:ℝ=>(2/hardyCircleCoeff t)*Real.exp (hardyCircleEntropy t/2-1)
  have hC:ContinuousAt C 1:=by
    unfold C hardyCircleCoeff hardyCircleEntropy
    fun_prop (disch := norm_num)
  have hC1:C 1=Real.sqrt (2/Real.exp 1):=by
    unfold C hardyCircleCoeff hardyCircleEntropy
    convert log_moment_endpoint_constant using 1 <;> norm_num
  have hLimit:Tendsto (fun n=>C (hardyNearOne n)) atTop (𝓝 (Real.sqrt (2/Real.exp 1))):=by
    rw [←hC1]
    exact hC.tendsto.comp hardyNearOne_tendsto
  have hFixed:∀r:ℝ,0 < r → r < 1 → r*‖deriv f 0‖ ≤ Real.sqrt (2/Real.exp 1):=by
    intro r hr hr1
    exact ge_of_tendsto hLimit (Eventually.of_forall (fun n=>
      zero_free_Hardy_first_coeff_radial hf hn hr hr1 (hardyNearOne_pos n) (hardyNearOne_lt n) (hH r hr hr1)))
  have hL:Tendsto (fun n=>hardyNearOne n*‖deriv f 0‖) atTop (𝓝 ‖deriv f 0‖):=by
    simpa only [one_mul] using hardyNearOne_tendsto.mul_const ‖deriv f 0‖
  exact le_of_tendsto hL (Eventually.of_forall (fun n=>hFixed _ (hardyNearOne_pos n) (hardyNearOne_lt n)))
end
end R157
