import R17.PotentialAssembly
import R17.ActualStrongMax

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The actual maximal function of a bounded input is globally finite;
no exceptional points need to be introduced in the band comparison. -/
lemma posMax_bounded {f:X d→ℝ} {B:ℝ} (hB:0≤B) (hf:∀z,f z≤B)
    (α:ℝ) (x:X d):
    R136.posMax α (fun z=>ENNReal.ofReal (f z)) x≤ENNReal.ofReal B := by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with hr
  · exact (R136.posBallAvg_mono y r (fun z=>ENNReal.ofReal_le_ofReal (hf z))).trans_eq
      (posBallAvg_const _ _ hr.1)
  · exact zero_le _

/-- Actual signed average after subtracting a constant, controlled by
the positive aperture maximal function of the local absolute deviation.
The ball is required to lie in the actual geometric receiver U. -/
theorem unitAvg_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤B) (hb:∀z∈U,|g z-c₀|≤B)
    {α r:ℝ} {x y:X d} (hr:0<r) (hxy:dist y x≤α*r)
    (hball:ball y r⊆U) :
    |unitAvg g y r-c₀|≤ maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  let f:=U.indicator fun z=>|g z-c₀|
  have hf0:∀z,0≤f z:=fun z=>indicator_nonneg (fun _ _=>abs_nonneg _) z
  have hfb:∀z,f z≤B:=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB
  have htop:(R136.posMax α (fun z=>ENNReal.ofReal (f z)) x)≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hfb α x)
  have hfi:IntegrableOn g (ball y r) volume :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall y r) |>.mono_set ball_subset_closedBall
  have hI:IntegrableOn (fun z=>g z-c₀) (ball y r) volume:=
    hfi.sub (integrableOn_const measure_ball_lt_top.ne)
  have hV:0<(volume (ball y r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have he:unitAvg g y r-c₀=(∫z in ball y r,g z-c₀ ∂volume)/(volume (ball y r)).toReal:=by
    rw [unitAvg_eq_ballAvg g y hr]
    unfold R136.ballAvg
    rw [integral_sub hfi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,Measure.real_def,smul_eq_mul]
    field_simp [hV.ne']
  rw [he,abs_div,abs_of_pos hV]
  have H1:=div_le_div_of_nonneg_right (norm_integral_le_integral_norm (fun z=>g z-c₀)
      (μ:=volume.restrict (ball y r))) hV.le
  simp only [Real.norm_eq_abs] at H1
  refine H1.trans ?_
  have H2 : ∫⁻z in ball y r,ENNReal.ofReal (f z) ∂volume=
      ENNReal.ofReal (∫z in ball y r,|g z-c₀| ∂volume):=by
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [show f z=|g z-c₀| from indicator_of_mem (hball hz) _]
  have H3 : ENNReal.ofReal ((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal)≤
      R136.posMax α (fun z=>ENNReal.ofReal (f z)) x:=by
    refine (le_of_eq ?_).trans (R136.posAvg_le_max hr hxy)
    unfold R136.posBallAvg
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,H2]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp H3

/-- Actual maximizing radius and center lie in the finite band, so the
same local positive maximal function controls the whole signed band. -/
theorem signedBand_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤B) (hb:∀z∈U,|g z-c₀|≤B)
    {α:ℝ} (hα:0≤α) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJpos:∀r∈J,0<r) (x:X d)
    (hball:∀r∈J,∀y:X d,dist y x≤α*r→ball y r⊆U) :
    |signedBand J α g x-c₀|≤ maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg hJ hJn hα x
  have hr:0<p.1:=hJpos p.1 hp.1
  have hxy:dist (x-p.1 • p.2) x≤α*p.1 := by
    have hv:‖p.2‖≤α:=by simpa using hp.2
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,mul_comm α]
    exact mul_le_mul_of_nonneg_left hv hr.le
  rw [he,bandValue]
  exact unitAvg_local_abs_le_max hg hUm c₀ hB hb hr hxy (hball p.1 hp.1 _ hxy)

end
end R17
