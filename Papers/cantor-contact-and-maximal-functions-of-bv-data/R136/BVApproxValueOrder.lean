import R136.BVIndicatorApprox
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma posAvg_const {d:ℕ} (x:BVSpace d) {r:ℝ} (hr:0<r) (c:ℝ≥0∞):
    posBallAvg (fun _=>c) x r=c:=by
  unfold posBallAvg
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_div_cancel_right (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

lemma posAvg_add {d:ℕ} {f g:BVSpace d→ℝ≥0∞} (hf:AEMeasurable f volume) (x:BVSpace d) (r:ℝ):
    posBallAvg (fun y=>f y+g y) x r=posBallAvg f x r+posBallAvg g x r:=by
  unfold posBallAvg
  rw [lintegral_add_left' hf.restrict,ENNReal.add_div]

lemma posAvg_mul_const {d:ℕ} {f:BVSpace d→ℝ≥0∞} (hf:AEMeasurable f volume)
    (x:BVSpace d) (r:ℝ) (C:ℝ≥0∞):
    posBallAvg (fun y=>C*f y) x r=C*posBallAvg f x r:=by
  unfold posBallAvg
  rw [lintegral_const_mul'' _ hf.restrict,mul_div_assoc]

/-- Ordering of true strong approximate values from pointwise ordering of
locally integrable functions, independent of a BV structure theorem. -/
theorem strongApproxValue_order {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L M:ℝ} (huw:∀ y,u y≤w y) (hL:strongApproxValue u x L) (hM:strongApproxValue w x M):
    L≤M:=by
  by_contra h
  have hlt:0<L-M:=sub_pos.mpr (lt_of_not_ge h)
  have H(r:ℝ) (hr:0<r):ENNReal.ofReal (L-M)≤
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r+
      posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r:=by
    rw [←posAvg_add ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal),←posAvg_const x hr (ENNReal.ofReal (L-M))]
    unfold posBallAvg
    apply mul_le_mul_right'
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (L-M)≤ENNReal.ofReal |u y-L|+ENNReal.ofReal |w y-M|
    rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (u y-L),le_abs_self (w y-M),huw y])
  have hT:Tendsto (fun r=>posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r+
      posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using hL.add hM
  have HC:ENNReal.ofReal (L-M)≤0:=ge_of_tendsto hT ((show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).mono H)
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hlt)) HC

lemma strongApproxValue_const {d:ℕ} (x:BVSpace d) (c:ℝ):
    strongApproxValue (fun _=>c) x c:=by
  unfold strongApproxValue
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp_rw [_root_.sub_self,abs_zero,ENNReal.ofReal_zero]
  exact (posAvg_const x hr 0).symm

end
end R136
