import R136.StepTraceCore
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

lemma step_average_global_bound {d:ℕ} [Nonempty (Fin d)] {a b:ℝ≥0∞} (hab:a≤b)
    (x y e:X d) {r:ℝ} (hr:0<r):
    posBallAvg (stepData a b x e) y r≤b := by
  rw [step_ball_average a b x y e hr]
  calc
    a+(b-a)*capRate (@inner ℝ _ _ (y-x) e/r) e ≤ a+(b-a)*1 :=
      add_le_add_left (mul_le_mul_left' (capRate_le_one _ _) _) _
    _ = b :=by rw [mul_one,add_tsub_cancel_of_le hab]

theorem step_model_finite_value {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤a) (hab:a≤b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤g y) (x e:X d)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤ := by
  let E:=stepError g a b x e
  let K:=ENNReal.ofReal ((1+α)^d)
  let P:=stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hE':Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<1+α))
    simpa using H
  obtain ⟨t,ht0,ht⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hE'.eventually (Iio_mem_nhds (by norm_num: (0:ℝ≥0∞)<1)))
  let B:=max (ENNReal.ofReal b+1) ((∫⁻ y,ENNReal.ofReal (g y))/(volume (ball x t)))
  have hG:(∫⁻ y,ENNReal.ofReal (g y))≠⊤ :=by
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact ENNReal.ofReal_ne_top
  have hB:B≠⊤:=by
    unfold B
    exact max_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,by simp⟩)
      (ENNReal.div_ne_top hG (measure_ball_pos volume x ht0).ne')
  apply ne_top_of_le_ne_top (b:=B) hB
  unfold posMax posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with hy
  · by_cases hr:r<t
    · have hker:K*posBallAvg E x ((1+α)*r)<1:=ht ⟨hy.1,hr⟩
      calc
        posBallAvg (fun y=>ENNReal.ofReal (g y)) y r≤posBallAvg (fun y=>P y+E y) y r:=
          posBallAvg_mono y r (data_le_step_add_error ha hab x e)
        _ = posBallAvg P y r+posBallAvg E y r:=posBallAvg_add _ _ (stepData_measurable _ _ x e) y r
        _≤ENNReal.ofReal b+1:=add_le_add (step_average_global_bound (ENNReal.ofReal_le_ofReal hab) x y e hy.1)
          ((posBallAvg_shifted_error hα E x y hy.1 hy.2).trans hker.le)
        _≤B:=le_max_left _ _
    · have hr':t≤r:=le_of_not_gt hr
      unfold posBallAvg
      apply le_trans _ (le_max_right _ _)
      apply ENNReal.div_le_div
      · exact lintegral_mono' Measure.restrict_le_self le_rfl
      · rw [volume_ball_scale x ht0,volume_ball_scale y hy.1]
        exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht0.le hr' _)) _
  · exact bot_le

end
end R136
