import R136.ActualLargeRadiusLipschitz
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma posMax_ae_congr_all {d:ℕ} {f h:BVSpace d→ℝ≥0∞} (he:f=ᵐ[(volume:Measure (BVSpace d))]h) (α:ℝ):
    posMax α f=posMax α h:=by
  have HB(x:BVSpace d) (r:ℝ):posBallAvg f x r=posBallAvg h x r:=by
    unfold posBallAvg
    rw [lintegral_congr_ae (ae_restrict_of_ae he)]
  unfold posMax posApertureAvg
  simp_rw [HB]

lemma strongApproxValue_nonneg {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hn:∀y,0≤u y) {x:BVSpace d} {L:ℝ} (hL:strongApproxValue u x L):0≤L:=
  strongApproxValue_order (locallyIntegrable_const 0) hn (strongApproxValue_const x 0) hL

lemma strongApproxValue_continuous {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d}
    (hu:ContinuousAt u x):strongApproxValue u x (u x):=by
  unfold strongApproxValue
  rw [tendsto_order]
  refine ⟨fun a ha=>False.elim (not_lt_of_ge (zero_le a) ha),?_⟩
  intro a ha
  obtain ⟨b,hb,hba⟩:=exists_between ha
  have hfin:b≠⊤:=ne_top_of_lt hba
  have hT:0<b.toReal:=ENNReal.toReal_pos hb.ne' hfin
  have hE:∀ᶠ y in 𝓝 x,|u y-u x|<b.toReal:=by
    exact (hu.sub continuousAt_const).abs.eventually (Iio_mem_nhds (by simpa using hT))
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hE
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  apply lt_of_le_of_lt _ hba
  rw [←posAvg_const x hr.1 b]
  unfold posBallAvg
  apply ENNReal.div_le_div_right
  apply setLIntegral_mono' measurableSet_ball
  intro y hy
  rw [←ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (hE (ball_subset_ball hr.2.le hy)).le

lemma posMax_nonnegative_ae_finite {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤g y):
    ∀ᵐ y ∂volume,posMax α (fun y=>ENNReal.ofReal (g y)) y≠⊤:=by
  have hd:0<d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  apply apertureMax_ae_finite hd hα
  rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hn)]
  exact ENNReal.ofReal_ne_top

lemma indicator_posAvg_density {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) (r:ℝ):
    posBallAvg (fun y=>ENNReal.ofReal (setIndicator E y)) x r=volume (ball x r∩E)/volume (ball x r):=by
  unfold posBallAvg setIndicator
  have he:(fun y:BVSpace d=>ENNReal.ofReal (E.indicator (fun _=>(1:ℝ)) y))=E.indicator (fun _=>(1:ℝ≥0∞)):=by
    funext y
    by_cases hy:y∈E <;> simp [hy]
  rw [he,lintegral_indicator hE,setLIntegral_one,Measure.restrict_apply hE,inter_comm]

lemma strong_superlevelOne_density {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u)
    {x:BVSpace d} {t:ℝ} (h:strongApproxValue (superlevelIndicator u t) x 1):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ t<u y}/volume (ball x r)) (𝓝[>] 0) (𝓝 1):=by
  let E:Set (BVSpace d):={y|t<u y}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hEq:superlevelIndicator u t=setIndicator E:=by
    funext y
    unfold superlevelIndicator setIndicator E
    by_cases hy:t<u y <;> simp [hy]
  have hL:strongApproxValue (setIndicator E) x 1:=by rwa [hEq] at h
  have hA:=indicator_mean_tends_one hE x hL
  have hA':=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA
  rw [ENNReal.ofReal_one] at hA'
  apply hA'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change ENNReal.ofReal (realBallMean (setIndicator E) x r)=volume (ball x r∩E)/volume (ball x r)
  rw [←posBallAvg_real_local (setIndicator_localIntegrable hE) (fun y=>(setIndicator_bounds E y).1) x hr,
    indicator_posAvg_density hE x r]

lemma strong_superlevelZero_density {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u)
    {x:BVSpace d} {t:ℝ} (h:strongApproxValue (superlevelIndicator u t) x 0):
    Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ t<u y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
  let E:Set (BVSpace d):={y|t<u y}
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hEq:superlevelIndicator u t=setIndicator E:=by
    funext y
    unfold superlevelIndicator setIndicator E
    by_cases hy:t<u y <;> simp [hy]
  rw [hEq] at h
  unfold strongApproxValue at h
  simp_rw [sub_zero,abs_of_nonneg (setIndicator_bounds E _).1,indicator_posAvg_density hE] at h
  exact h

end
end R136
