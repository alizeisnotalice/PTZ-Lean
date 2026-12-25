import R17.VectorAverageContinuity
import R17.ActualMaxDerivativeSelection
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}[Nonempty (Fin d)]

lemma vector_sample_error {F H:X d→X d}(hF:Integrable F volume)(hH:Integrable H volume)
    (c:X d){r:ℝ}(hr:0<r):
    ‖vectorBallAvg F c r-vectorBallAvg H c r‖≤ballAvg (fun y=>‖F y-H y‖) c r:=by
  rw [vectorBallAvg_eq _ _ hr,vectorBallAvg_eq _ _ hr,←smul_sub,
    ←integral_sub hF.integrableOn hH.integrableOn,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq (by unfold ballAvg;ring)

lemma scalar_sample_error {g h:X d→ℝ}(hg:Integrable g volume)(hh:Integrable h volume)
    (c:X d){r:ℝ}(hr:0<r):
    |ballAvg g c r-ballAvg h c r|≤ballAvg (fun y=>|g y-h y|) c r:=by
  unfold ballAvg
  rw [←sub_div,←integral_sub hg.integrableOn hh.integrableOn,abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
  exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y=>g y-h y) (μ:=volume.restrict (ball c r))) ENNReal.toReal_nonneg

lemma actual_vector_strong_ae {F:X d→X d}(hF:Integrable F volume):
    ∀ᵐx∂(volume:Measure (X d)),
      Tendsto (fun r:ℝ=>posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r) (𝓝[>] 0) (𝓝 0):=by
  have H:=(Besicovitch.vitaliFamily (volume:Measure (X d))).ae_tendsto_lintegral_enorm_sub_div hF.locallyIntegrable
  filter_upwards [H] with x hx
  have ht:=hx.comp (Besicovitch.tendsto_filterAt volume x)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he:closedBall x r=ᵐ[(volume:Measure (X d))] ball x r:=
    (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (X d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  change (∫⁻ y in closedBall x r,‖F y-F x‖ₑ)/volume (closedBall x r)=posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r
  rw [Measure.restrict_congr_set he,Measure.addHaar_closedBall_eq_addHaar_ball]
  simp only [posBallAvg,←ofReal_norm_eq_enorm]

lemma vector_sample_error_const {F:X d→X d}(hF:Integrable F volume)
    (c v:X d){r:ℝ}(hr:0<r):
    ENNReal.ofReal ‖vectorBallAvg F c r-v‖≤posBallAvg (fun y=>ENNReal.ofReal ‖F y-v‖) c r:=by
  have hV:0<(volume (ball c r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have hC:IntegrableOn (fun _=>v) (ball c r) volume:=integrableOn_const measure_ball_lt_top.ne
  have hi:IntegrableOn (fun y=>F y-v) (ball c r) volume:=hF.integrableOn.sub hC
  have he:vectorBallAvg F c r-v=((volume (ball c r)).toReal)⁻¹ • ∫y in ball c r,F y-v ∂volume:=by
    rw [vectorBallAvg_eq _ _ hr,integral_sub hF.integrableOn hC,setIntegral_const,Measure.real_def,smul_sub,smul_smul,inv_mul_cancel₀ hV.ne',one_smul]
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hV.le)]
  have hB:=norm_integral_le_integral_norm (fun y=>F y-v) (μ:=volume.restrict (ball c r))
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hV.le))).trans_eq ?_
  unfold posBallAvg
  rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (Eventually.of_forall fun _=>norm_nonneg _),
    mul_comm,←div_eq_mul_inv,ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma scalar_sample_error_const {g:X d→ℝ}(hg:Integrable g volume)
    (c v:X d){r:ℝ}(hr:0<r):
    ENNReal.ofReal |ballAvg g c r-g v|≤posBallAvg (fun y=>ENNReal.ofReal |g y-g v|) c r:=by
  have hV:0<(volume (ball c r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  have hC:IntegrableOn (fun _=>g v) (ball c r) volume:=integrableOn_const measure_ball_lt_top.ne
  have hI:IntegrableOn (fun y=>g y-g v) (ball c r) volume:=hg.integrableOn.sub hC
  have he:ballAvg g c r-g v=(∫y in ball c r,g y-g v ∂volume)/(volume (ball c r)).toReal:=by
    unfold ballAvg
    rw [integral_sub hg.integrableOn hC,setIntegral_const,Measure.real_def,smul_eq_mul]
    field_simp
  rw [he,abs_div,abs_of_pos hV]
  have hB:|∫y in ball c r,g y-g v ∂volume|≤∫y in ball c r,|g y-g v| ∂volume:=by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y=>g y-g v) (μ:=volume.restrict (ball c r))
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hB hV.le)).trans_eq ?_
  unfold posBallAvg
  rw [←ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _),
    ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

lemma strong_scale_error {f:X d→ℝ≥0∞}{x:X d}{A:ℝ}(hA:0≤A)
    (hT:Tendsto (fun r:ℝ=>posBallAvg f x r) (𝓝[>] 0) (𝓝 0)):
    ∀ ε:ℝ,0 < ε → ∃ t:ℝ,0 < t ∧ ∀ r:ℝ,0 < r → r < t → ∀ c:X d,dist c x ≤ A*r →
      posBallAvg f c r<ENNReal.ofReal ε:=by
  intro ε hε
  have hP:0<1+A:=by linarith
  have hScale:Tendsto (fun r:ℝ=>(1+A)*r) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have H:Continuous (fun r:ℝ=>(1+A)*r):=continuous_const.mul continuous_id
      simpa only [mul_zero] using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hP hr
  have hL:Tendsto (fun r:ℝ=>ENNReal.ofReal ((1+A)^d)*posBallAvg f x ((1+A)*r)) (𝓝[>] 0) (𝓝 0):=by
    simpa using (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp (hT.comp hScale)
  obtain ⟨t,ht,hB⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hL.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  exact ⟨t,ht,fun r hr hrt c hc=>(posBallAvg_shifted_error hA f x c hr hc).trans_lt (hB ⟨hr,hrt⟩)⟩

end
end R17
