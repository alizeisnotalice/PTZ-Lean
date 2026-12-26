import R136.StepVolume
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

theorem step_ball_average {d:ℕ} [Nonempty (Fin d)] (a b:ℝ≥0∞) (x y e:X d)
    {r:ℝ} (hr:0<r):
    posBallAvg (stepData a b x e) y r =
      a+(b-a)*capRate (@inner ℝ _ _ (y-x) e/r) e := by
  have hB0:volume (ball y r)≠0:=(measure_ball_pos volume y hr).ne'
  have hBt:volume (ball y r)≠⊤:=measure_ball_lt_top.ne
  have hR:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  unfold posBallAvg stepData
  rw [lintegral_add_left measurable_const,lintegral_const_mul _ (measurable_const.indicator (measurableSet_highHalf x e)),
    setLIntegral_const,lintegral_indicator_const (measurableSet_highHalf x e),Measure.restrict_apply (measurableSet_highHalf x e),inter_comm,ENNReal.add_div,
    ENNReal.mul_div_cancel_right hB0 hBt]
  -- cancellation after splitting the quotient into two nonnegative terms
  rw [mul_div_assoc,step_cap_volume x y e hr,volume_ball_scale y hr,one_mul,ENNReal.mul_div_mul_left _ _ hR ENNReal.ofReal_ne_top,capRate]

lemma step_average_low_bound {d:ℕ} [Nonempty (Fin d)] {α:ℝ}
    (a b:ℝ≥0∞) (x y z e:X d) (he:‖e‖=1) {r:ℝ} (hr:0<r)
    (hxy:@inner ℝ _ _ (y-x) e≤0) (hzy:dist z y≤α*r):
    posBallAvg (stepData a b x e) z r≤a+(b-a)*capRate α e := by
  rw [step_ball_average a b x z e hr]
  apply add_le_add_left
  apply mul_le_mul_left'
  apply capRate_mono
  apply (div_le_iff₀ hr).mpr
  rw [show z-x=(z-y)+(y-x) by abel,inner_add_left]
  have H:=real_inner_le_norm (z-y) e
  rw [he,mul_one,←dist_eq_norm] at H
  linarith

lemma step_average_exact_shift {d:ℕ} [Nonempty (Fin d)] (a b:ℝ≥0∞)
    (x e:X d) (he:‖e‖=1) {r α:ℝ} (hr:0<r):
    posBallAvg (stepData a b x e) (x+(α*r)•e) r=a+(b-a)*capRate α e := by
  rw [step_ball_average a b x (x+(α*r)•e) e hr,
    show x+(α*r)•e-x=(α*r)•e by abel,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
  congr 2
  field_simp

end
end R136
