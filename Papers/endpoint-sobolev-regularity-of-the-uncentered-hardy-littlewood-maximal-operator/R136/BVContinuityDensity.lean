import R136.BVStepScaling
import R136.BVHausdorffAC
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma normalizedBV_mass_real_ball {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    {r:ℝ} (hr:0<r) (s:ℝ):
    ((rescalePolarGradient hu G x hr zero_lt_one 0).mass (ball 0 s)).toReal=
      (G.mass (ball x (r*s))).toReal/r^n:=by
  rw [rescalePolarGradient_mass hu G x hr zero_lt_one 0 measurableSet_ball,rescaleHomeo_ball_image x 0 hr s,
    rescaleHomeo_apply,smul_zero,add_zero,mul_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [pow_succ]
  field_simp [hr.ne']; ring

/-- At a strongly continuous BV point satisfying actual reduced orientation
and finite upper codimension-one density, the variation has density zero.
Thus strong continuity is incompatible with genuine jump mass. -/
theorem strong_continuity_density_zero {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x e:BVSpace (n+1))
    (he:‖e‖=1) (L:ℝ) (hL:strongApproxValue u x L)
    {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0<t→0<G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 0):=by
  let F:=fun r:ℝ=>(G.mass (ball x r)).toReal/r^n
  by_contra H
  rw [tendsto_order] at H
  push_neg at H
  obtain ⟨ε,hε,hN⟩:=H (fun b hb=>(show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).mono fun r hr=>hb.trans_le (div_nonneg ENNReal.toReal_nonneg (pow_nonneg hr.le _)))
  have hN':∀ s:ℝ,0<s→∃r:ℝ,0<r ∧ r<s ∧ ε≤F r:=by
    intro s hs
    have hS:Ioo 0 s∈𝓝[>] (0:ℝ):=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))
    by_contra! hn
    exact hN (Filter.mem_of_superset hS fun r hr=>hn r hr.1 hr.2)
  choose r hr hSmall hBad using fun j:ℕ=>hN' (min (ρ/5) (1/((j:ℝ)+1))) (lt_min (by positivity) (by positivity))
  have hR:Tendsto r atTop (𝓝 0):=squeeze_zero (fun j=>(hr j).le)
    (fun j=>(hSmall j).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  let V:=fun j=>rescaleDatum u x (r j) 1 0 (hr j).ne'
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=rescaleDatum_locallyIntegrable hu x (hr j) 1 0
  have hStep:Tendsto (fun r:ℝ=>posBallAvg (stepError u L L x e) x r) (𝓝[>] 0) (𝓝 0):=by
    have hEq:stepError u L L x e=(fun y=>ENNReal.ofReal |u y-L|):=by funext y;simp [stepError]
    rw [hEq];exact hL
  have hL1:Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 2,‖V j y-L‖) atTop (𝓝 0):=by
    simpa [V,rescaleDatum] using stepDatum_L1_seq hu x e L L hStep r hr hR (by norm_num:0<(2:ℝ))
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hUpper'(j:ℕ):(G.mass (closedBall x (r j*2))).toReal≤(C*2^n)*(r j*2)^n:=by
    have H:=measure_mono (μ:=G.mass) (show closedBall x (r j*2)⊆ball x (r j*4) from closedBall_subset_ball (by linarith [hr j]))
    have hU: G.mass (ball x (r j*4))≤ENNReal.ofReal C*(ENNReal.ofReal (r j*4))^n:=
      hUpper _ (mul_pos (hr j) (by norm_num)) (by linarith [(hSmall j).trans_le (min_le_left _ _)])
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (H.trans hU)).trans_eq ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg (hr j).le (by norm_num:0≤(4:ℝ)))]
    rw [mul_pow,mul_pow,show (4:ℝ)^n=2^n*2^n by rw [←mul_pow];norm_num]
    ring
  have hErr:=normalizedBV_polar_error_seq hu G x e hr hR (by norm_num:0<(2:ℝ)) hMass
    (show 0<C*2^n by positivity) hUpper' hRatio
  obtain ⟨φ,hφ,hK,hSupp,hPos,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace (n+1)) 1)
    isOpen_ball (closedBall_subset_ball (by norm_num: (1:ℝ)<2))
  have hM(j:ℕ):ε≤((P j).mass (ball 0 1)).toReal:=by
    unfold P;rw [normalizedBV_mass_real_ball hu G x (hr j),mul_one];exact hBad j
  have H:=axialDistribution_positive_test P hVL measurableSet_ball measurableSet_ball
    (ball_subset_ball (by norm_num: (1:ℝ)≤2))
    (localIntegrable_ball (locallyIntegrable_const L) 0 2) (fun j=>localIntegrable_ball (hVL j) 0 2)
    hL1 e he hErr hM φ hφ hK hSupp (fun y=>(hPos y).1) (fun y hy=>(hOne y (ball_subset_closedBall hy)).ge)
  have hZ:(∫ y,L*fderiv ℝ φ y e)=0:=by rw [integral_const_mul,integral_test_deriv_zero φ hφ hK e,mul_zero]
  rw [hZ,neg_zero] at H
  exact (not_le_of_gt hε) H

/-- Actual variation at Hausdorff-typical continuity points has upper
codimension-one density zero; the orientation comes from variation
differentiation, while finite upper density comes from H^n-a.e. bounds
and absolute continuity of variation with respect to H^n. -/
theorem actualBV_continuity_density_zero_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass,x∈strongContinuityLocus u→
      Tendsto (fun r:ℝ=>(G.mass (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  filter_upwards [polar_reduced_orientation_ae G,actual_polar_ratio_ae G,
    (actualBV_mass_ac_hausdorff hu G).ae_le (hausdorff_ae_finite_upper_density G.mass n)] with x hx hRatio hD hL
  obtain ⟨he,hM,_,_,_⟩:=hx
  obtain ⟨C,hC,ρ,hρ,hU⟩:=hD
  obtain ⟨L,hL⟩:=hL
  exact strong_continuity_density_zero hu G x _ he L hL hC hρ hU hM hRatio

end
end R136
