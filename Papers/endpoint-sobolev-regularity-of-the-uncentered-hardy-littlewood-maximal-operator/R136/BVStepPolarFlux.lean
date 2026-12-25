import R136.BVJumpMeasureSupport
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact real transverse test integral; Euclidean volume normalization
comes from the Haar-preserving coordinate chart. -/
lemma plane_integral_eq {n:ℕ} (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    (φ:BVSpace (n+1)→ℝ):
    (∫ z:Fin n→ℝ,φ (lineChart B i (0,z)))=
      ∫ z:BVSpace n,φ (planeChart B i 0 z):=by
  exact ((EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).integral_comp
    (EuclideanSpace.measurableEquiv (Fin n)).measurableEmbedding (fun z=>φ (lineChart B i (0,z)))).symm

lemma plane_integral_bounds {n:ℕ} [Nonempty (Fin n)] (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {φ:BVSpace (n+1)→ℝ} (hφ:Continuous φ) {a b:ℝ} (ha:0<a) (hb:a<b)
    (hRange:∀ y,0≤φ y ∧ φ y≤1) (hOne:∀y∈closedBall (0:BVSpace (n+1)) a,φ y=1)
    (hSupp:tsupport φ⊆ball 0 b):
    (unitVolume n).toReal*a^n≤∫ z:Fin n→ℝ,φ (lineChart B i (0,z)) ∧
      (∫ z:Fin n→ℝ,φ (lineChart B i (0,z)))≤(unitVolume n).toReal*b^n:=by
  rw [plane_integral_eq]
  let F:=fun z:BVSpace n=>φ (planeChart B i 0 z)
  have hFC:Continuous F:=hφ.comp (planeChart_isometry B i).continuous
  have hFsupp:HasCompactSupport F:=by
    apply HasCompactSupport.intro (K:=closedBall (0:BVSpace n) b) (isCompact_closedBall _ _)
    intro z hz
    change φ (planeChart B i 0 z)=0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have H:=hSupp h
    rw [mem_ball,dist_zero_right,planeChart_norm] at H
    exact hz (by rw [mem_closedBall,dist_zero_right];exact H.le)
  have hFI:Integrable F volume:=hFC.integrable_of_hasCompactSupport hFsupp
  have hLower:∀ z:BVSpace n,(ball 0 a).indicator (fun _=>1:BVSpace n→ℝ) z≤F z:=by
    intro z
    by_cases hz:z∈ball (0:BVSpace n) a
    · rw [indicator_of_mem hz]
      have H:planeChart B i 0 z∈closedBall (0:BVSpace (n+1)) a:=by
        rw [mem_closedBall,dist_zero_right,planeChart_norm]
        simpa only [dist_zero_right] using (show dist z 0<a from hz).le
      rw [show F z=1 from hOne _ H]
    · rw [indicator_of_notMem hz];exact (hRange _).1
  have hUpper:∀ z:BVSpace n,F z≤(ball 0 b).indicator (fun _=>1:BVSpace n→ℝ) z:=by
    intro z
    by_cases hz:z∈ball (0:BVSpace n) b
    · rw [indicator_of_mem hz];exact (hRange _).2
    · rw [indicator_of_notMem hz]
      suffices F z=0 from this.le
      change φ (planeChart B i 0 z)=0
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have H:=hSupp h
      rw [mem_ball,dist_zero_right,planeChart_norm] at H
      exact hz (by simpa using H)
  have hI(s:ℝ):Integrable ((ball (0:BVSpace n) s).indicator (fun _=>1:BVSpace n→ℝ)) volume:=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne))
  have hL:=integral_mono (hI a) hFI hLower
  have hU:=integral_mono hFI (hI b) hUpper
  rw [integral_indicator measurableSet_ball,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one,
    volume_ball_scale 0 ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ha.le _)] at hL
  have hb':0<b:=ha.trans hb
  rw [integral_indicator measurableSet_ball,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one,
    volume_ball_scale 0 hb',ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hb'.le _)] at hU
  exact ⟨by simpa only [mul_comm] using hL,by simpa only [mul_comm] using hU⟩

/-- At a reduced-orientation BV point with a real strong step tangent,
actual rescaled test actions converge to the halfspace flux. This is
an exact vector-distribution identity for every compact test. -/
theorem normalized_step_test_flux {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x ν:BVSpace (n+1))
    (hν:‖ν‖=1) (B:OrthonormalBasis (Fin (n+1)) ℝ (BVSpace (n+1))) (i:Fin (n+1))
    {a b:ℝ} (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x (B i)) x r) (𝓝[>] 0) (𝓝 0))
    {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    (hMass:∀ t:ℝ,0<t→0<G.mass (closedBall x t))
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-ν‖ ∂G.mass)/G.mass (closedBall x t))
      (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0<r j) (hR:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0<s) (hSmall:∀j,2*r j*s<ρ)
    (φ:BVSpace (n+1)→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (hSupp:tsupport φ⊆ball 0 s)
    (v:BVSpace (n+1)):
    Tendsto (fun j=>@inner ℝ _ _ ν v*
      (∫ y in ball (0:BVSpace (n+1)) s,φ y ∂(rescalePolarGradient hu G x (hr j) zero_lt_one 0).mass))
      atTop (𝓝 ((b-a)*@inner ℝ _ _ (B i) v*(∫ z:Fin n→ℝ,φ (lineChart B i (0,z))))):=by
  let V:=fun j=>rescaleDatum u x (r j) 1 0 (hr j).ne'
  let P:=fun j=>rescalePolarGradient hu G x (hr j) zero_lt_one 0
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=rescaleDatum_locallyIntegrable hu x (hr j) 1 0
  have hL1:Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) s,‖V j y-stepReal a b (B i) y‖) atTop (𝓝 0):=by
    simpa [V,rescaleDatum,stepReal] using stepDatum_L1_seq hu x (B i) a b hE r hr hR hs
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hUpper'(j:ℕ):(G.mass (closedBall x (r j*s))).toReal≤(C*2^n)*(r j*s)^n:=by
    have H:=measure_mono (μ:=G.mass) (show closedBall x (r j*s)⊆ball x (2*r j*s) from
      closedBall_subset_ball (by nlinarith [mul_pos (hr j) hs]))
    have hU:=hUpper _ (mul_pos (mul_pos (by norm_num) (hr j)) hs) (hSmall j)
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (H.trans hU)).trans_eq ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) (hr j).le) hs.le)]
    rw [mul_assoc (2:ℝ),mul_pow]
    ring
  have hErr:=normalizedBV_polar_error_seq hu G x ν hr hR hs hMass
    (show 0<C*2^n by positivity) hUpper' hRatio
  have hAct: Tendsto (fun j=> -(∫ y,V j y*fderiv ℝ φ y v)) atTop
    (𝓝 ((b-a)*@inner ℝ _ _ (B i) v*(∫ z:Fin n→ℝ,φ (lineChart B i (0,z))))):=by
    have H:=(test_local_L1_tendsto measurableSet_ball (localIntegrable_ball (stepReal_local a b (B i)) 0 s)
      (fun j=>localIntegrable_ball (hVL j) 0 s) hL1 φ hφ hK hSupp v).neg
    rwa [halfspaceFlux_vector B i a b hφ hK v] at H
  obtain ⟨L,hL⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hB(j:ℕ):‖(@inner ℝ _ _ ν v*(∫ y in ball (0:BVSpace (n+1)) s,φ y ∂(P j).mass))-
      (-(∫ y,V j y*fderiv ℝ φ y v))‖ ≤ L*‖v‖*(∫ y in ball (0:BVSpace (n+1)) s,‖(P j).polar y-ν‖ ∂(P j).mass):=by
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact polar_test_error (hVL j) (P j) measurableSet_ball ν v φ hφ hK hSupp hL
  have hB':Tendsto (fun j=>L*‖v‖*(∫ y in ball (0:BVSpace (n+1)) s,‖(P j).polar y-ν‖ ∂(P j).mass)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=L*‖v‖)).mul hErr
  have hZ:=squeeze_zero_norm hB hB'
  have H:=hZ.add hAct
  simpa only [sub_add_cancel,zero_add] using H

end
end R136
