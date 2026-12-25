import R136.BVPolarLimit
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

/-- Positive axial and zero transverse distributional derivatives; a concrete
condition on actual test integrals, no profile assumption. -/
def AxialDistribution {d:ℕ} (D:Set (BVSpace d)) (h:BVSpace d→ℝ) (e:BVSpace d):Prop:=
  ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
    (∀ v:BVSpace d,@inner ℝ _ _ e v=0→(∫ x,h x*fderiv ℝ φ x v)=0) ∧
      ((∀ x,0 ≤ φ x)→0 ≤ -(∫ x,h x*fderiv ℝ φ x e))

/-- Actual polar limits are axial and monotone at the distributional level.
No weak measure compactness is assumed: compact test actions suffice. -/
theorem axialDistribution_of_L1_polar_limit {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hu:IntegrableOn u D volume)
    (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0)):
    AxialDistribution D u e:=by
  intro φ hφ hK hs
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  constructor
  · intro v hv
    have H(n:ℕ):|∫ x,us n x*fderiv ℝ φ x v| ≤ B*‖v‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass):=by
      simpa [hv] using polar_test_error (husloc n) (G n) hD e v φ hφ hK hs hB
    have HT:=test_local_L1_tendsto hD hu hus hT φ hφ hK hs v
    have H0:Tendsto (fun n=>∫ x,us n x*fderiv ℝ φ x v) atTop (𝓝 0):=by
      have HL:Tendsto (fun n=>B*‖v‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) atTop (𝓝 0):=by
        simpa using (tendsto_const_nhds (x:=B*‖v‖)).mul herr
      exact squeeze_zero_norm (fun n=>by simpa [Real.norm_eq_abs] using H n) HL
    exact tendsto_nhds_unique HT H0
  · intro hpos
    have H(n:ℕ):-(B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) ≤ -(∫ x,us n x*fderiv ℝ φ x e):=by
      have H:=polar_test_error (husloc n) (G n) hD e e φ hφ hK hs hB
      have Hpos:0 ≤ @inner ℝ _ _ e e*(∫ x in D,φ x ∂(G n).mass):=
        mul_nonneg real_inner_self_nonneg (integral_nonneg hpos)
      linarith [(abs_le.mp H).1]
    have HT:=(test_local_L1_tendsto hD hu hus hT φ hφ hK hs e).neg
    have HL:Tendsto (fun n=>-(B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass))) atTop (𝓝 0):=by
      simpa using ((tendsto_const_nhds (x:=B*‖e‖)).mul herr).neg
    exact le_of_tendsto_of_tendsto' HL HT H

/-- A fixed nonzero amount of actual variation on an inner set of the
positive tests makes the limiting axial derivative strictly nonzero. -/
theorem axialDistribution_positive_test {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {D S:Set (BVSpace d)} (hD:MeasurableSet D) (hS:MeasurableSet S) (hSD:S⊆D)
    (hu:IntegrableOn u D volume) (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    {c:ℝ} (hmass:∀ n,c ≤ ((G n).mass S).toReal)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hpos:∀ x,0 ≤ φ x) (hge:∀ x∈S,1 ≤ φ x):
    c ≤ -(∫ x,u x*fderiv ℝ φ x e) :=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  have H(n:ℕ):c-B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) ≤ -(∫ x,us n x*fderiv ℝ φ x e):=by
    letI:IsFiniteMeasure (G n).mass:=⟨(G n).finite⟩
    have H:=polar_test_error (husloc n) (G n) hD e e φ hφ hK hs hB
    have hI:Integrable φ ((G n).mass.restrict D):=
      (integrable_const B).mono' hφ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
    have hI':Integrable (S.indicator (fun _=>1:BVSpace d→ℝ)) ((G n).mass.restrict D):=
      (integrable_const _).indicator hS
    have HI:(∫ x,S.indicator (fun _=>1:BVSpace d→ℝ) x ∂(G n).mass.restrict D) ≤ ∫ x in D,φ x ∂(G n).mass :=by
      apply integral_mono hI' hI
      intro x
      by_cases hx:x∈S
      · simpa [hx] using hge x hx
      · simpa [hx] using hpos x
    rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hSD,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one] at HI
    rw [real_inner_self_eq_norm_sq,he,one_pow,one_mul] at H
    rw [he]
    linarith [hmass n,(abs_le.mp H).1]
  have HL:Tendsto (fun n=>c-B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) atTop (𝓝 c):=by
    simpa using (tendsto_const_nhds (x:=c)).sub ((tendsto_const_nhds (x:=B*‖e‖)).mul herr)
  exact le_of_tendsto_of_tendsto' HL (test_local_L1_tendsto hD hu hus hT φ hφ hK hs e).neg H

end
end R136
