import R136.ActualContinuousContact
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma largeMax_le_posMax {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0<t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀ y,0≤g y)
    (x:BVSpace d) (hU:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    largeMax α t g x≤(posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal:=by
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα ht g x)
  rintro _ ⟨s,v,hs,hv,rfl⟩
  have H:=posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) (ht.trans_le hs)
    (show dist (x+v) x≤α*s by simpa [dist_eq_norm] using hv)
  rw [posBallAvg_real hg hn (x+v) (ht.trans_le hs)] at H
  have hn':0≤ballAvg g (x+v) s:=div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_ofReal hn'] using ENNReal.toReal_mono hU H

lemma strong_const_stepError {d:ℕ} {g:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (hL:strongApproxValue g x L) (e:BVSpace d):
    Tendsto (fun r:ℝ=>posBallAvg (stepError g L L x e) x r) (𝓝[>] 0) (𝓝 0):=by
  unfold stepError
  simpa only [ite_self] using hL

lemma strong_input_max_finite {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L):
    posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤ ∧
      ENNReal.ofReal L≤posMax α (fun y=>ENNReal.ofReal (g y)) x:=by
  let e:=EuclideanSpace.single (Classical.choice (inferInstance:Nonempty (Fin d))) (1:ℝ)
  have he:‖e‖=1:=by simp [e]
  have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hL
  refine ⟨step_model_finite_value hα hL0 le_rfl hm hg hn x e (strong_const_stepError hL e),?_⟩
  simpa only [tsub_self,zero_mul,add_zero] using
    step_model_contact_lower hα hL0 le_rfl hm hn x e he (strong_const_stepError hL e)

lemma small_radius_uniform_from_strong {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L) {η:ℝ≥0∞} (hη:0<η):
    ∃t:ℝ,0<t ∧ ∀ r : ℝ, 0 < r → r < t → ∀ z : BVSpace d, dist z x ≤ α*r →
      posBallAvg (fun y=>ENNReal.ofReal (g y)) z r≤ENNReal.ofReal L+η:=by
  let E:=fun y=>ENNReal.ofReal |g y-L|
  let K:=ENNReal.ofReal ((1+α)^d)
  have hT:Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    simpa using (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      (stepError_scaling_tends hL (by positivity:0<1+α))
  obtain ⟨t,ht,hB⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hT.eventually (Iio_mem_nhds hη))
  refine ⟨t,ht,?_⟩
  intro r hr hrt z hz
  have hErr:=posBallAvg_shifted_error hα E x z hr hz
  have hErr':posBallAvg E z r≤η:=hErr.trans (hB ⟨hr,hrt⟩).le
  calc
    _≤posBallAvg (fun y=>ENNReal.ofReal L+E y) z r:=by
      apply posBallAvg_mono
      intro y
      change ENNReal.ofReal (g y) ≤ ENNReal.ofReal L + ENNReal.ofReal |g y-L|
      rw [←ENNReal.ofReal_add (strongApproxValue_nonneg hg.locallyIntegrable hn hL) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (g y-L)])
    _=ENNReal.ofReal L+posBallAvg E z r:=by rw [posAvg_add aemeasurable_const,posAvg_const z hr]
    _≤_:=add_le_add_left hErr' _

/-- At an actual strong continuity point with strict maximal detachment, all
small radii can be discarded. There is a dyadic cutoff with exact equality
to the genuine large-radius maximal function. -/
theorem strict_contact_large_radius {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤g y)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue g x L)
    (hStrict:ENNReal.ofReal L<posMax α (fun y=>ENNReal.ofReal (g y)) x):
    ∃ k:ℕ,(posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal=largeMax α (dyadicRadius k) g x:=by
  let U:=posMax α (fun y=>ENNReal.ofReal (g y)) x
  have hFin:U≠⊤:=(strong_input_max_finite hα hm hg hn hL).1
  have hL0:=strongApproxValue_nonneg hg.locallyIntegrable hn hL
  let η:ℝ≥0∞:=ENNReal.ofReal ((U.toReal-L)/2)
  have hLT:L<U.toReal:=by
    have h:=ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hFin |>.mpr hStrict
    simpa only [ENNReal.toReal_ofReal hL0] using h
  have hη:0<η:=ENNReal.ofReal_pos.mpr (by linarith)
  have hgap:ENNReal.ofReal L+η<U:=by
    change ENNReal.ofReal L+ENNReal.ofReal ((U.toReal-L)/2)<U
    rw [←ENNReal.ofReal_add hL0 (by linarith:0≤(U.toReal-L)/2)]
    conv_rhs => rw [←ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_lt_ofReal_iff (by have := ENNReal.toReal_nonneg (a:=U);linarith) |>.mpr (by linarith)
  obtain ⟨t,ht,hsmall⟩:=small_radius_uniform_from_strong hα hm hg hn hL hη
  obtain ⟨k,hk⟩:=(dyadicRadius_tends.eventually (Iio_mem_nhds ht)).exists
  let s:=dyadicRadius k
  have hs:0<s:=dyadicRadius_pos _
  refine ⟨k,le_antisymm ?_ (largeMax_le_posMax hs hα hg hn x hFin)⟩
  have H : U ≤ max (ENNReal.ofReal L+η) (ENNReal.ofReal (largeMax α s g x)):=by
    unfold U posMax posApertureAvg
    apply iSup_le;intro r;apply iSup_le;intro z
    split_ifs with hz
    · by_cases hh:r<s
      · exact (hsmall r hz.1 (hh.trans hk) z hz.2).trans (le_max_left _ _)
      · have hzr:‖z-x‖≤α*r:=by simpa [dist_eq_norm] using hz.2
        have HA:=largeMax_ge_avg hs hg x (z-x) (le_of_not_gt hh) hzr
        rw [show x+(z-x)=z by abel] at HA
        rw [posBallAvg_real hg hn z hz.1]
        exact (ENNReal.ofReal_le_ofReal HA).trans (le_max_right _ _)
    · exact bot_le
  have HB:U≤ENNReal.ofReal (largeMax α s g x):=(le_max_iff.mp H).resolve_left (not_le_of_gt hgap)
  simpa only [ENNReal.toReal_ofReal (largeMax_nonneg hs hα hg hn x)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top HB

end
end R136
