import R157.CoronaWeightedReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
namespace R157
open Real
open Set Filter Metric MeasureTheory Complex
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Uniform sup norm on the actual closed disk bounds the normalized
radial-average integral, with total mass exactly one. -/
theorem coronaDiskIntegral_norm_bound {F:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall 0 1)) {C:ℝ}(hC:0 ≤ C)
    (hB:∀z ∈ closedBall (0:ℂ) 1,‖F z‖ ≤ C):
    ‖coronaDiskIntegral F‖ ≤ C:=by
  unfold coronaDiskIntegral
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have hI:IntervalIntegrable (fun r:ℝ=>2*r*C) volume 0 1:=by
    apply Continuous.intervalIntegrable;fun_prop
  have hInt:(∫r in (0:ℝ)..1,2*r*C)=C:=by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [←hInt]
  apply intervalIntegral.integral_mono_on (by norm_num) (coronaDiskIntegral_integrable hF).norm hI
  intro r hr
  have hSub:=coronaSphere_sub_disk hr
  have hSub':sphere (0:ℂ) r⊆closedBall 0 1:=by
    simpa only [abs_of_nonneg hr.1] using hSub
  have hM:circleAverage (fun z=>‖F z‖) 0 r ≤ C:=
    circleAverage_mono_on_of_le_circle ((hF.norm.mono hSub').circleIntegrable hr.1)
      (fun z hz=>hB z (hSub hz))
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) hr.1)]
  exact mul_le_mul_of_nonneg_left (norm_circleAverage_le_circleAverage_norm.trans hM) (mul_nonneg (by norm_num:0≤(2:ℝ)) hr.1)

lemma coronaDiskIntegral_mul_const (F:ℂ→ℂ)(c:ℂ):
    coronaDiskIntegral (fun z=>c*F z)=c*coronaDiskIntegral F:=by
  unfold coronaDiskIntegral
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  have hEq:(fun z=>c*F z)=c•F:=by funext z;rfl
  change (2*r:ℝ)•circleAverage (fun z=>c*F z) 0 r=c*((2*r:ℝ)•circleAverage F 0 r)
  rw [hEq,circleAverage_smul]
  simpa [Complex.real_smul,smul_eq_mul] using (mul_left_comm c (2*(r:ℂ)) (circleAverage F 0 r)).symm

lemma coronaDiskIntegral_sub {F G:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall 0 1))(hG:ContinuousOn G (closedBall 0 1)):
    coronaDiskIntegral (fun z=>F z-G z)=coronaDiskIntegral F-coronaDiskIntegral G:=by
  have hN:ContinuousOn (fun z=>-1*G z) (closedBall 0 1):=continuousOn_const.mul hG
  have H:=coronaDiskIntegral_add hF hN
  rw [coronaDiskIntegral_mul_const G (-1)] at H
  simp only [neg_mul,one_mul,←sub_eq_add_neg] at H
  exact H

lemma coronaDiskIntegral_finite_sum {ι:Type*}(s:Finset ι)(F:ι→ℂ→ℂ)
    (hF:∀i∈s,ContinuousOn (F i) (closedBall 0 1)):
    coronaDiskIntegral (fun z=>∑i∈s,F i z)=∑i∈s,coronaDiskIntegral (F i):=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact coronaDiskIntegral_eq_zero (fun _ _=>rfl)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hI:=hF i (Finset.mem_insert_self i s)
    have hS:∀j∈s,ContinuousOn (F j) (closedBall 0 1):=
      fun j hj=>hF j (Finset.mem_insert_of_mem hj)
    have H:=coronaDiskIntegral_add hI (continuousOn_finsetSum s hS)
    rw [H,ih hS]

/-- Uniform absolutely summable analytic coefficients can pass through
the actual disk integral against any fixed continuous multiplier U.
The proof uses explicit finite polynomial subtraction and the exact
sup-integral bound, not a boundary value or Fubini assumption. -/
theorem coronaDiskIntegral_analytic_product_series (a:ℕ→ℂ)
    (ha:Summable (fun j=>‖a j‖))(F U:ℂ→ℂ)
    (hF:ContinuousOn F (closedBall 0 1))(hU:ContinuousOn U (closedBall 0 1))
    (hEq:EqOn F (fun z=>∑'j,a j*z^j) (closedBall 0 1))
    {C:ℝ}(hC:0 ≤ C)(hB:∀z ∈ closedBall (0:ℂ) 1,‖U z‖ ≤ C):
    coronaDiskIntegral (fun z=>F z*U z)=∑'j,a j*coronaDiskIntegral (fun z=>z^j*U z):=by
  let S:=fun j=>a j*coronaDiskIntegral (fun z=>z^j*U z)
  have hS:Summable S:=by
    apply Summable.of_norm_bounded (Summable.mul_right C ha)
    intro j
    rw [show S j=a j*coronaDiskIntegral (fun z=>z^j*U z) from rfl,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hP:ContinuousOn (fun z:ℂ=>z^j*U z) (closedBall 0 1):=(continuousOn_id.pow j).mul hU
    apply coronaDiskIntegral_norm_bound hP hC
    intro z hz
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))
      |>.trans (hB z hz)
  have hA:∀N:ℕ,ContinuousOn (fun z=>∑i∈Finset.range N,a i*z^i) (closedBall (0:ℂ) 1):=by
    intro N
    apply continuousOn_finsetSum
    intro i hi
    exact continuousOn_const.mul (continuousOn_id.pow i)
  let tail:=fun N=>∑'l:ℕ,‖a (l+N)‖
  have hTail:Tendsto tail atTop (𝓝 0):=by
    have H:=ha.hasSum.tendsto_sum_nat
    have hId:∀N,tail N=(∑'j,‖a j‖)-∑j∈Finset.range N,‖a j‖:=by
      intro N
      have H':=(ha.sum_add_tsum_nat_add N)
      unfold tail
      linarith
    rw [show tail=(fun N=>(∑'j,‖a j‖)-∑j∈Finset.range N,‖a j‖) from funext hId]
    have Hc:Tendsto (fun _:ℕ=>∑'j,‖a j‖) atTop (𝓝 (∑'j,‖a j‖)):=tendsto_const_nhds
    simpa only [sub_self] using (Hc.sub H)
  let I:=coronaDiskIntegral (fun z=>F z*U z)
  have hBnd:∀N:ℕ,‖I-∑j∈Finset.range N,S j‖ ≤ C*tail N:=by
    intro N
    have hFin:coronaDiskIntegral (fun z=>(∑j∈Finset.range N,a j*z^j)*U z)=
      ∑j∈Finset.range N,S j:=by
      have hE:(fun z=>(∑j∈Finset.range N,a j*z^j)*U z)=
        (fun z=>∑j∈Finset.range N,a j*(z^j*U z)):=by
        funext z
        rw [Finset.sum_mul];simp only [mul_assoc]
      have hCsum:∀i∈Finset.range N,ContinuousOn (fun z:ℂ=>a i*(z^i*U z)) (closedBall 0 1):=
        fun i _=>continuousOn_const.mul ((continuousOn_id.pow i).mul hU)
      rw [hE,coronaDiskIntegral_finite_sum _ _ hCsum]
      apply Finset.sum_congr rfl
      intro i hi
      exact coronaDiskIntegral_mul_const _ _
    change ‖coronaDiskIntegral (fun z=>F z*U z)-∑j∈Finset.range N,S j‖ ≤ C*tail N
    have hFc:ContinuousOn (fun z:ℂ=>F z*U z) (closedBall 0 1):=hF.mul hU
    have hPc:ContinuousOn (fun z:ℂ=>(∑j∈Finset.range N,a j*z^j)*U z) (closedBall 0 1):=(hA N).mul hU
    rw [←hFin,←coronaDiskIntegral_sub hFc hPc]
    apply coronaDiskIntegral_norm_bound (hFc.sub hPc)
      (mul_nonneg hC (tsum_nonneg (fun _=>norm_nonneg _)))
    intro z hz
    have hz1:=mem_closedBall_zero_iff.mp hz
    have hAbs:Summable (fun i=>‖a i*z^i‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun i=>by
        rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)) ha
    have H:=hAbs.of_norm.sum_add_tsum_nat_add N
    have he:F z-∑i∈Finset.range N,a i*z^i=∑'l:ℕ,a (l+N)*z^(l+N):=by
      have hOn:F z=∑'j,a j*z^j:=hEq hz
      rw [hOn,←H]
      ring
    change ‖F z*U z-(∑j∈Finset.range N,a j*z^j)*U z‖≤C*tail N
    rw [←sub_mul,norm_mul,he]
    have hT:‖∑'l:ℕ,a (l+N)*z^(l+N)‖≤tail N:=by
      have hAbsTail:Summable (fun l:ℕ=>‖a (l+N)*z^(l+N)‖):=(summable_nat_add_iff N).2 hAbs
      refine (norm_tsum_le_tsum_norm hAbsTail).trans ?_
      apply hAbsTail.tsum_le_tsum (fun l=>?_) ((summable_nat_add_iff N).2 ha)
      rw [norm_mul,norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz1)
    exact (mul_le_mul hT (hB z hz) (norm_nonneg _) (tsum_nonneg (fun _=>norm_nonneg _))).trans_eq (by ring)
  have hLim:Tendsto (fun N=>∑j∈Finset.range N,S j) atTop (𝓝 I):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have H:Tendsto (fun N=>C*tail N) atTop (𝓝 0):=by simpa using hTail.const_mul C
    apply squeeze_zero (fun _=>norm_nonneg _) (fun N=>?_ ) H
    rw [norm_sub_rev]
    exact hBnd N
  exact tendsto_nhds_unique hLim hS.hasSum.tendsto_sum_nat
end
end R157
