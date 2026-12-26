import R157.CoronaAnalyticEnergy
import R157.CoronaPhiCalculus
import Mathlib.Algebra.Order.Chebyshev
namespace R157
open Real
open Set Filter Metric MeasureTheory Finset Complex
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {n:ℕ}

lemma corona_norm_sub_square (a b:ℂ):‖a-b‖^2≤2*‖a‖^2+2*‖b‖^2:=by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) _).trans ?_
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

lemma corona_analytic_boundary_product_bound {R:ℝ}(hR:1<R){f h:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R))(hh:AnalyticOnNhd ℂ h (ball 0 R))
    (M:ℝ)(hM:0≤M)(hF:∀z∈closedBall (0:ℂ) 1,‖f z‖≤M):
    circleAverage (fun z=>‖f z*h z‖^2) 0 1≤
      M^2*circleAverage (fun z=>‖h z‖^2) 0 1:=by
  have hSub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  have hfc:=hf.continuousOn.mono hSub
  have hhc:=hh.continuousOn.mono hSub
  have hci:CircleIntegrable (fun z=>‖f z*h z‖^2) 0 1:=
    (((hfc.mul hhc).norm.pow 2).mono sphere_subset_closedBall).circleIntegrable (by norm_num)
  have hcj:CircleIntegrable (fun z=>M^2*‖h z‖^2) 0 1:=
    ((continuousOn_const.mul (hhc.norm.pow 2)).mono sphere_subset_closedBall).circleIntegrable (by norm_num)
  have H:=circleAverage_mono hci hcj (fun z hz=>by
    change ‖f z*h z‖^2≤M^2*‖h z‖^2
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF z
      (coronaSphere_sub_disk (by norm_num:(1:ℝ)∈Set.Icc 0 1) hz)) _) (sq_nonneg _))
  simpa only [←smul_eq_mul,circleAverage_fun_smul] using H

lemma corona_weighted_multiply_bound {f g:ℂ→ℂ}
    (hf:ContinuousOn f (closedBall 0 1))(hg:ContinuousOn g (closedBall 0 1))
    (M:ℝ)(hM:0≤M)(hF:∀z∈closedBall (0:ℂ) 1,‖f z‖≤M):
    coronaWeightedEnergy (fun z=>f z*g z)≤M^2*coronaWeightedEnergy g:=by
  rw [←coronaWeightedReal_energy,←coronaWeightedReal_energy,←coronaWeightedReal_scale]
  apply coronaWeightedReal_mono ((hf.mul hg).norm.pow 2) (continuousOn_const.mul (hg.norm.pow 2))
  intro z hz
  change ‖f z*g z‖^2≤M^2*‖g z‖^2
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF z hz) _) (sq_nonneg _)

/-- True weighted energy of f' h, bounded by two genuine analytic
boundary energies, using (f h)'−f h'. -/
theorem corona_analytic_first_derivative_product {R:ℝ}(hR:1<R){f h:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R))(hh:AnalyticOnNhd ℂ h (ball 0 R))
    (M:ℝ)(hM:0≤M)(hF:∀z∈closedBall (0:ℂ) 1,‖f z‖≤M):
    coronaWeightedEnergy (fun z=>deriv f z*h z)≤
      4*M^2*circleAverage (fun z=>‖h z‖^2) 0 1:=by
  have hSub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  have hfc:=hf.continuousOn.mono hSub
  have hhc:=hh.continuousOn.mono hSub
  have hfd:=hf.deriv.continuousOn.mono hSub
  have hhd:=hh.deriv.continuousOn.mono hSub
  have hprod:AnalyticOnNhd ℂ (fun z=>f z*h z) (ball 0 R):=hf.mul hh
  have hprodc:=hprod.deriv.continuousOn.mono hSub
  have hP:coronaWeightedEnergy (deriv (fun z=>f z*h z))≤
      M^2*circleAverage (fun z=>‖h z‖^2) 0 1:=
    (corona_analytic_weighted_energy hR hprod).2.trans
      (corona_analytic_boundary_product_bound hR hf hh M hM hF)
  have hQ:coronaWeightedEnergy (fun z=>f z*deriv h z)≤
      M^2*circleAverage (fun z=>‖h z‖^2) 0 1:=
    (corona_weighted_multiply_bound hfc hhd M hM hF).trans
      (mul_le_mul_of_nonneg_left (corona_analytic_weighted_energy hR hh).2 (sq_nonneg _))
  have H:coronaWeightedEnergy (fun z=>deriv f z*h z)≤
      coronaWeightedReal (fun z=>2*‖deriv (fun w=>f w*h w) z‖^2+2*‖f z*deriv h z‖^2):=by
    rw [←coronaWeightedReal_energy]
    apply coronaWeightedReal_mono ((hfd.mul hhc).norm.pow 2)
      ((continuousOn_const.mul (hprodc.norm.pow 2)).add
        (continuousOn_const.mul ((hfc.mul hhd).norm.pow 2)))
    intro z hz
    have hEq:deriv f z*h z=deriv (fun w=>f w*h w) z-f z*deriv h z:=by
      rw [deriv_fun_mul (hf z (hSub hz)).differentiableAt (hh z (hSub hz)).differentiableAt]
      ring
    change ‖deriv f z*h z‖^2≤2*‖deriv (fun w=>f w*h w) z‖^2+2*‖f z*deriv h z‖^2
    rw [hEq]
    exact corona_norm_sub_square _ _
  rw [coronaWeightedReal_add (by fun_prop) (by fun_prop)] at H
  simp only [coronaWeightedReal_scale,coronaWeightedReal_energy] at H
  exact H.trans (by linarith [hP,hQ])

/-- Actual row W-energy. The factor n² is harmless for the finite
scalar Corona theorem and no unknown Carleson embedding is assumed. -/
theorem corona_actual_row_energy {R:ℝ}(hR:1<R)(f:Fin n→ℂ→ℂ){h:ℂ→ℂ}
    (hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))(hh:AnalyticOnNhd ℂ h (ball 0 R))
    (M:ℝ)(hM:0≤M)(hF:∀i z,z∈closedBall (0:ℂ) 1→‖f i z‖≤M):
    coronaWeightedReal (fun z=>(coronaRowW f z*‖h z‖)^2)≤
      4*(n:ℝ)^2*M^2*circleAverage (fun z=>‖h z‖^2) 0 1:=by
  have hsub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  have hhc:=hh.continuousOn.mono hsub
  have hfd:∀i,ContinuousOn (deriv (f i)) (closedBall 0 1):=fun i=>(hf i).deriv.continuousOn.mono hsub
  have hWC:ContinuousOn (coronaRowW f) (closedBall 0 1):=
    continuousOn_finsetSum _ (fun i _=>(hfd i).norm)
  have H:coronaWeightedReal (fun z=>(coronaRowW f z*‖h z‖)^2)≤
      coronaWeightedReal (fun z=>(n:ℝ)*∑i,‖deriv (f i) z*h z‖^2):=by
    apply coronaWeightedReal_mono ((hWC.mul hhc.norm).pow 2)
      (continuousOn_const.mul (continuousOn_finsetSum _ (fun i _=>((hfd i).mul hhc).norm.pow 2)))
    intro z hz
    have H0:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i:Fin n=>‖deriv (f i) z*h z‖)
    have hEq:coronaRowW f z*‖h z‖=∑i,‖deriv (f i) z*h z‖:=by
      simp only [coronaRowW,norm_mul,Finset.sum_mul]
    simpa [hEq,Finset.card_fin] using H0
  rw [coronaWeightedReal_scale,coronaWeightedReal_sum] at H
  · simp only [coronaWeightedReal_energy] at H
    have H' : (n:ℝ)*(∑i:Fin n,coronaWeightedEnergy (fun z=>deriv (f i) z*h z))≤
        (n:ℝ)*∑i:Fin n,4*M^2*circleAverage (fun z=>‖h z‖^2) 0 1:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>
        corona_analytic_first_derivative_product hR (hf i) hh M hM (hF i))) (by positivity)
    refine (H.trans H').trans_eq ?_
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    ring
  · exact fun i=>((hfd i).mul hhc).norm.pow 2
end
end R157
