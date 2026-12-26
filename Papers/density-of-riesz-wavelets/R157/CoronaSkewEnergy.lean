import R157.CoronaTrueSkew
import R157.CoronaWeightedReal
namespace R157
open Set Filter MeasureTheory Metric Complex Finset
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 600000

/-- The actual density used in a uniform normalized boundary duality
estimate. Every factor is a true analytic row or analytic test jet. -/
def coronaSkewEnergyDensity (W:ℂ→ℝ)(h q:ℂ→ℂ)(c0 c1:ℝ)(z:ℂ):ℝ:=
  ((3/2)*c0+c1/2)*(W z*‖h z‖)^2+
  (c0/2+c1/2)*(W z*‖q z‖)^2+
  c0*‖q z‖^2+(c0/2)*‖deriv h z‖^2+(c0/2)*‖deriv q z‖^2

/-- Algebraic Young inequalities for the actual weighted IBP term.
This is dimension-free after the true row W-energy is established. -/
lemma corona_skew_Young (c0 c1 W h q h' q':ℝ)
    (hc0:0 ≤ c0)(hc1:0 ≤ c1):
    2*c0*W*h*q+c1*W^2*h*q+c0*W*h'*q+c0*W*h*q' ≤
      ((3/2)*c0+c1/2)*(W*h)^2+(c0/2+c1/2)*(W*q)^2+
      c0*q^2+(c0/2)*(h')^2+(c0/2)*(q')^2:=by
  have A:=mul_nonneg hc0 (sq_nonneg (W*h-q))
  have B:=mul_nonneg (show 0≤c1/2 by positivity) (sq_nonneg (W*h-W*q))
  have C:=mul_nonneg (show 0≤c0/2 by positivity) (sq_nonneg (h'-W*q))
  have D:=mul_nonneg (show 0≤c0/2 by positivity) (sq_nonneg (W*h-q'))
  nlinarith

/-- Uniform actual disk moment bound for normalized analytic h and q,
derived from smooth disk FTC + literal Wirtinger product rule +
positive weighted polar integral. The weighted W-energy inputs are
specific actual quantities that are proved in the downstream
analytic coefficient receiver, not a Corona solution assumption. -/
theorem corona_skew_test_energy {R:ℝ}(hR:1<R){u h q:ℂ→ℂ}(W:ℂ→ℝ)
    (c0 c1 E:ℝ)(hc0:0≤c0)(hc1:0≤c1)(hE:0≤E)
    (hu:ContDiffOn ℝ 1 u (ball 0 R))
    (hh:AnalyticOnNhd ℂ h (ball 0 R))(hq:AnalyticOnNhd ℂ q (ball 0 R))
    (hW:ContinuousOn W (closedBall 0 1))(hWp:∀z∈closedBall (0:ℂ) 1,0≤W z)
    (hU:∀z∈closedBall (0:ℂ) 1,‖u z‖≤c0*W z*‖h z‖)
    (hZ:∀z∈closedBall (0:ℂ) 1,‖wirtingerZ u z‖≤c1*W z^2*‖h z‖+c0*W z*‖deriv h z‖)
    (hQ:coronaWeightedEnergy q≤1)
    (hH':coronaWeightedEnergy (deriv h)≤1)
    (hQ':coronaWeightedEnergy (deriv q)≤1)
    (hWH:coronaWeightedReal (fun z=>(W z*‖h z‖)^2)≤E)
    (hWQ:coronaWeightedReal (fun z=>(W z*‖q z‖)^2)≤E):
    ‖coronaDiskIntegral (fun z=>u z*q z)‖≤2*c0*(E+1)+c1*E:=by
  have hsub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  have hhc:ContinuousOn h (closedBall 0 1):=hh.continuousOn.mono hsub
  have hqc:ContinuousOn q (closedBall 0 1):=hq.continuousOn.mono hsub
  have hhd:ContinuousOn (deriv h) (closedBall 0 1):=hh.deriv.continuousOn.mono hsub
  have hqd:ContinuousOn (deriv q) (closedBall 0 1):=hq.deriv.continuousOn.mono hsub
  have hUQ:ContDiffOn ℝ 1 (fun z=>u z*q z) (ball 0 R):=hu.mul
    ((show AnalyticOnNhd ℝ q (ball 0 R) from hq.restrictScalars).contDiffOn_of_completeSpace)
  let G:=coronaSkewEnergyDensity W h q c0 c1
  let A:=fun z=>(W z*‖h z‖)^2
  let B:=fun z=>(W z*‖q z‖)^2
  let C:=fun z=>‖q z‖^2
  let D:=fun z=>‖deriv h z‖^2
  let V:=fun z=>‖deriv q z‖^2
  let a:=((3/2:ℝ)*c0+c1/2)
  let b:=(c0/2+c1/2)
  have hA:ContinuousOn A (closedBall 0 1):=(hW.mul hhc.norm).pow 2
  have hB:ContinuousOn B (closedBall 0 1):=(hW.mul hqc.norm).pow 2
  have hC:ContinuousOn C (closedBall 0 1):=hqc.norm.pow 2
  have hD:ContinuousOn D (closedBall 0 1):=hhd.norm.pow 2
  have hV:ContinuousOn V (closedBall 0 1):=hqd.norm.pow 2
  have hA':ContinuousOn (fun z=>a*A z) (closedBall 0 1):=continuousOn_const.mul hA
  have hB':ContinuousOn (fun z=>b*B z) (closedBall 0 1):=continuousOn_const.mul hB
  have hC':ContinuousOn (fun z=>c0*C z) (closedBall 0 1):=continuousOn_const.mul hC
  have hD':ContinuousOn (fun z=>(c0/2)*D z) (closedBall 0 1):=continuousOn_const.mul hD
  have hV':ContinuousOn (fun z=>(c0/2)*V z) (closedBall 0 1):=continuousOn_const.mul hV
  have hAB:ContinuousOn (fun z=>a*A z+b*B z) (closedBall 0 1):=hA'.add hB'
  have hABC:ContinuousOn (fun z=>a*A z+b*B z+c0*C z) (closedBall 0 1):=hAB.add hC'
  have hABCD:ContinuousOn (fun z=>a*A z+b*B z+c0*C z+(c0/2)*D z) (closedBall 0 1):=hABC.add hD'
  have hGc:ContinuousOn G (closedBall 0 1):=hABCD.add hV'
  refine (corona_disk_norm_from_weighted hR hUQ G hGc (fun z hz=>?_)).trans ?_
  · have hz':z∈ball (0:ℂ) R:=hsub hz
    have hdU:DifferentiableAt ℝ u z:=
      (hu.contDiffAt (isOpen_ball.mem_nhds hz')).differentiableAt (by norm_num)
    have hdQ:DifferentiableAt ℂ q z:=(hq z hz').differentiableAt
    have hN:‖z‖≤1:=mem_closedBall_zero_iff.mp hz
    rw [wirtingerZ_mul hdU (hdQ.restrictScalars ℝ),holomorphic_wirtingerZ hdQ]
    have hProd:‖wirtingerZ u z*q z+u z*deriv q z‖≤
        ‖wirtingerZ u z‖*‖q z‖+‖u z‖*‖deriv q z‖:=by
      simpa only [norm_mul] using norm_add_le (wirtingerZ u z*q z) (u z*deriv q z)
    calc
      _≤‖2*(u z*q z)‖+‖z*(wirtingerZ u z*q z+u z*deriv q z)‖:=norm_add_le _ _
      _=2*‖u z‖*‖q z‖+‖z‖*‖wirtingerZ u z*q z+u z*deriv q z‖:=by
        simp only [norm_mul,Complex.norm_ofNat]
        ring
      _≤2*‖u z‖*‖q z‖+‖z‖*(‖wirtingerZ u z‖*‖q z‖+‖u z‖*‖deriv q z‖):=
        add_le_add (le_refl (2*‖u z‖*‖q z‖)) (mul_le_mul_of_nonneg_left hProd (norm_nonneg z))
      _≤2*‖u z‖*‖q z‖+(‖wirtingerZ u z‖*‖q z‖+‖u z‖*‖deriv q z‖):=
        add_le_add (le_refl (2*‖u z‖*‖q z‖)) (mul_le_of_le_one_left (show 0≤‖wirtingerZ u z‖*‖q z‖+‖u z‖*‖deriv q z‖ by positivity) hN)
      _≤2*(c0*W z*‖h z‖)*‖q z‖+
          (c1*W z^2*‖h z‖+c0*W z*‖deriv h z‖)*‖q z‖+
          (c0*W z*‖h z‖)*‖deriv q z‖:=by
        have H0:=mul_le_mul_of_nonneg_right (hU z hz) (norm_nonneg (q z))
        have H1:=mul_le_mul_of_nonneg_right (hZ z hz) (norm_nonneg (q z))
        have H2:=mul_le_mul_of_nonneg_right (hU z hz) (norm_nonneg (deriv q z))
        linarith only [H0,H1,H2]
      _≤G z:=by
        unfold G coronaSkewEnergyDensity
        have H:=corona_skew_Young c0 c1 (W z) ‖h z‖ ‖q z‖ ‖deriv h z‖ ‖deriv q z‖ hc0 hc1
        convert H using 1 <;> ring
  · change coronaWeightedReal (fun z=>a*A z+b*B z+c0*C z+(c0/2)*D z+(c0/2)*V z)≤_
    rw [coronaWeightedReal_add hABCD hV',
      coronaWeightedReal_add hABC hD',
      coronaWeightedReal_add hAB hC',
      coronaWeightedReal_add hA' hB']
    simp only [coronaWeightedReal_scale]
    change a*coronaWeightedReal A+b*coronaWeightedReal B+c0*coronaWeightedEnergy q+
      (c0/2)*coronaWeightedEnergy (deriv h)+(c0/2)*coronaWeightedEnergy (deriv q)≤_
    have hAa:0≤a:=by unfold a;positivity
    have hBb:0≤b:=by unfold b;positivity
    change coronaWeightedReal A≤E at hWH
    change coronaWeightedReal B≤E at hWQ
    have HA:=mul_le_mul_of_nonneg_left hWH hAa
    have HB:=mul_le_mul_of_nonneg_left hWQ hBb
    have HC:=mul_le_mul_of_nonneg_left hQ hc0
    have HD:=mul_le_mul_of_nonneg_left hH' (show 0≤c0/2 by positivity)
    have HV:=mul_le_mul_of_nonneg_left hQ' (show 0≤c0/2 by positivity)
    simp only [a,b] at HA HB ⊢
    linarith only [HA,HB,HC,HD,HV]
end
end R157
