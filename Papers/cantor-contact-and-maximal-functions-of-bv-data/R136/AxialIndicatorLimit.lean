import R136.PerimeterSupport
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- A local L1 limit of actual indicator functions is an indicator almost
everywhere. This is a direct distance-to-{0,1} argument, without weak
compactness or a preexisting finite-perimeter theorem. -/
lemma actual_indicator_L1_limit {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hDf:volume D<⊤)
    (hu:IntegrableOn u D volume) (hus:∀ j,IntegrableOn (us j) D volume)
    (h01:∀ j y,us j y=0∨us j y=1)
    (hT:Tendsto (fun j=>∫ y in D,‖us j y-u y‖) atTop (𝓝 0)):
    ∀ᵐ y ∂volume.restrict D,u y=0∨u y=1:=by
  let μ:=volume.restrict D
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact hDf⟩
  let err:=fun y=>min |u y| |u y-1|
  have hE:Integrable err μ:=by
    apply hu.abs.mono' ((hu.aestronglyMeasurable.aemeasurable.abs).min
      ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    change ‖min |u y| |u y-1|‖≤|u y|
    rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))]
    exact min_le_left _ _
  have hN:∀ y,0≤err y:=fun _=>le_min (abs_nonneg _) (abs_nonneg _)
  have hB(j:ℕ):(∫ y,err y ∂μ)≤∫ y,‖us j y-u y‖ ∂μ:=by
    apply integral_mono hE ((hus j).sub hu).norm
    intro y
    change min |u y| |u y-1|≤‖us j y-u y‖
    rcases h01 j y with h|h
    · rw [h,_root_.zero_sub,norm_neg,Real.norm_eq_abs];exact min_le_left _ _
    · rw [h,Real.norm_eq_abs,abs_sub_comm 1];exact min_le_right _ _
  have hZero:(∫ y,err y ∂μ)=0:=le_antisymm (ge_of_tendsto' hT hB) (integral_nonneg hN)
  have hAe:err=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hN) hE).mp hZero
  filter_upwards [hAe] with y hy
  have H:=min_eq_iff.mp hy
  rcases H with H|H
  · exact Or.inl (abs_eq_zero.mp H.1)
  · exact Or.inr (sub_eq_zero.mp (abs_eq_zero.mp H.1))

/-- Exact actual strong phase information at every inner ball identifies
the unique centered halfspace among all monotone axial indicator profiles. -/
theorem axial_indicator_centered_halfspace {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) {R:ℝ} (hR:0<R) (e:BVSpace d) (he:‖e‖=1)
    (hAx:AxialDistribution (ball 0 R) u e)
    (h01:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) R),u y=0∨u y=1)
    (hPos:∀ s:ℝ,0<s→s<R→0<∫ y in ball (0:BVSpace d) s,u y)
    (hNeg:∀ s:ℝ,0<s→s<R→0<∫ y in ball (0:BVSpace d) s,(1-u y)):
    ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) R),u y=setIndicator (highHalf 0 e) y:=by
  obtain ⟨F,hF,hEq⟩:=axialDistribution_monotone_profile hu R e he hAx
  have points(s:ℝ) (hs:0<s) (hsR:s<R):
      (∃ y∈ball (0:BVSpace d) s,u y=1 ∧ u y=F (@inner ℝ _ _ e y)) ∧
      (∃ y∈ball (0:BVSpace d) s,u y=0 ∧ u y=F (@inner ℝ _ _ e y)):=by
    have hA:=ae_mono (Measure.restrict_mono (ball_subset_ball hsR.le) (le_refl _)) h01
    have hB:=ae_mono (Measure.restrict_mono (ball_subset_ball hsR.le) (le_refl _)) hEq
    have hY:=ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=s))
    constructor
    · by_contra! h
      have hZ:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) s),u y=0:=by
        filter_upwards [hA,hB,hY] with y hy hE hyS
        rcases hy with h0|h1
        · exact h0
        · exfalso;exact h y hyS h1 hE
      have H:∫ y in ball (0:BVSpace d) s,u y=∫ y in ball (0:BVSpace d) s,(0:ℝ):=integral_congr_ae hZ
      rw [integral_zero] at H
      exact (hPos s hs hsR).ne' H
    · by_contra! h
      have hZ:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) s),1-u y=0:=by
        filter_upwards [hA,hB,hY] with y hy hE hyS
        rcases hy with h0|h1
        · exfalso;exact h y hyS h0 hE
        · rw [h1,_root_.sub_self]
      have H:∫ y in ball (0:BVSpace d) s,(1-u y)=∫ y in ball (0:BVSpace d) s,(0:ℝ):=integral_congr_ae hZ
      rw [integral_zero] at H
      exact (hNeg s hs hsR).ne' H
  have hHyper:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) R),@inner ℝ _ _ e y≠0:=by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simpa using axial_hyperplane_null e he 0
  filter_upwards [h01,hEq,hHyper,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))]
    with y hy hEqy hNz hyB
  let t:=@inner ℝ _ _ e y
  have ht:t∈Ioo (-R) R:=axialCoord_mem e he hyB
  have hH:y∈highHalf (0:BVSpace d) e↔0<t:=by
    change 0<@inner ℝ _ _ (y-0) e↔0<@inner ℝ _ _ e y
    rw [_root_.sub_zero,real_inner_comm]
  unfold setIndicator
  by_cases h:y∈highHalf (0:BVSpace d) e
  · rw [indicator_of_mem h]
    have hT:=hH.mp h
    obtain ⟨⟨z,hz,hz1,hzF⟩,_⟩:=points (t/2) (by positivity) (by linarith [ht.2])
    have hzR:z∈ball (0:BVSpace d) R:=ball_subset_ball (by linarith [ht.2]) hz
    have hzT:@inner ℝ _ _ e z<t:=(axialCoord_mem e he hz).2.trans (by linarith)
    have H:=hF (axialCoord_mem e he hzR) ht hzT.le
    rw [←hEqy,←hzF,hz1] at H
    exact hy.resolve_left (by intro h0;rw [h0] at H;norm_num at H)
  · rw [indicator_of_notMem h]
    have hT:t<0:=lt_of_le_of_ne (le_of_not_gt fun h'=>h (hH.mpr h')) hNz
    obtain ⟨_,⟨z,hz,hz0,hzF⟩⟩:=points (-t/2) (by linarith) (by linarith [ht.1])
    have hzR:z∈ball (0:BVSpace d) R:=ball_subset_ball (by linarith [ht.1]) hz
    have hzT:t<@inner ℝ _ _ e z:=by linarith [(axialCoord_mem e he hz).1]
    have H:=hF ht (axialCoord_mem e he hzR) hzT.le
    rw [←hEqy,←hzF,hz0] at H
    exact hy.resolve_right (by intro h1;rw [h1] at H;norm_num at H)

end
end R136
