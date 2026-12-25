import R136.BVRescale
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma rescaleHomeo_dist {d:ℕ} (c x y:BVSpace d) {r:ℝ} (hr:0< r):
    dist (rescaleHomeo c r hr.ne' x) (rescaleHomeo c r hr.ne' y)=r*dist x y:=by
  rw [rescaleHomeo_apply,rescaleHomeo_apply,dist_eq_norm,dist_eq_norm,
    show (c+r•x)-(c+r•y)=r•(x-y) by rw [smul_sub];abel,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

lemma rescaleHomeo_ball_preimage {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (rescaleHomeo c r hr.ne') ⁻¹' (ball (rescaleHomeo c r hr.ne' x) (r*s))=ball x s:=by
  ext y
  change dist (rescaleHomeo c r hr.ne' y) (rescaleHomeo c r hr.ne' x)< r*s ↔ dist y x< s
  rw [rescaleHomeo_dist c y x hr,mul_lt_mul_left hr]

lemma rescaleHomeo_ball_image {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (rescaleHomeo c r hr.ne') '' (ball x s)=ball (rescaleHomeo c r hr.ne' x) (r*s):=by
  rw [←rescaleHomeo_ball_preimage c x hr s,Set.image_preimage_eq _ (rescaleHomeo c r hr.ne').surjective]

lemma rescaleHomeo_ball_volume {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    volume (ball x s)=(ENNReal.ofReal (r^d))⁻¹*volume (ball (rescaleHomeo c r hr.ne' x) (r*s)):=by
  have H:=congrArg (fun μ:Measure (BVSpace d)=>μ (ball (rescaleHomeo c r hr.ne' x) (r*s))) (rescaleHomeo_map_volume c hr)
  change Measure.map (rescaleHomeo c r hr.ne') volume (ball (rescaleHomeo c r hr.ne' x) (r*s))=(ENNReal.ofReal (r^d))⁻¹ • volume (ball (rescaleHomeo c r hr.ne' x) (r*s)) at H
  rw [Measure.map_apply (rescaleHomeo c r hr.ne').continuous.measurable measurableSet_ball,smul_eq_mul,rescaleHomeo_ball_preimage c x hr s] at H
  exact H

lemma affine_ball_integral {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ) (f:BVSpace d→ℝ):
    (∫ y in ball x s,f (rescaleHomeo c r hr.ne' y))=(r^d)⁻¹*(∫ y in ball (rescaleHomeo c r hr.ne' x) (r*s),f y):=by
  let T:=rescaleHomeo c r hr.ne'
  let Q:=ball (T x) (r*s)
  rw [←integral_indicator measurableSet_ball,←integral_indicator (measurableSet_ball (x:=T x) (ε:=r*s))]
  have H:(fun y=> (ball x s).indicator (fun y=>f (T y)) y)=fun y=>(Q.indicator f) (T y):=by
    funext y
    by_cases hy:y∈ball x s
    · have hy':T y∈Q:=by
        change y∈T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_mem hy,indicator_of_mem hy']
    · have hy':T y∉Q:=by
        change y∉T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_notMem hy,indicator_of_notMem hy']
  rw [H]
  exact affine_integral c hr (Q.indicator f)

lemma affine_ball_lintegral {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ) (f:BVSpace d→ℝ≥0∞):
    (∫⁻ y in ball x s,f (rescaleHomeo c r hr.ne' y))=(ENNReal.ofReal (r^d))⁻¹*(∫⁻ y in ball (rescaleHomeo c r hr.ne' x) (r*s),f y):=by
  let T:=rescaleHomeo c r hr.ne'
  let Q:=ball (T x) (r*s)
  rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator (measurableSet_ball (x:=T x) (ε:=r*s))]
  have H:(fun y=> (ball x s).indicator (fun y=>f (T y)) y)=fun y=>(Q.indicator f) (T y):=by
    funext y
    by_cases hy:y∈ball x s
    · have hy':T y∈Q:=by
        change y∈T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_mem hy,indicator_of_mem hy']
    · have hy':T y∉Q:=by
        change y∉T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_notMem hy,indicator_of_notMem hy']
  rw [H]
  calc
    _ = ∫⁻ y,Q.indicator f y ∂Measure.map T volume := (lintegral_map_equiv (Q.indicator f) T.toMeasurableEquiv).symm
    _ = _ := by rw [rescaleHomeo_map_volume c hr,lintegral_smul_measure,smul_eq_mul]

lemma affine_ballAvg {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) {s:ℝ} (hs:0< s) (f:BVSpace d→ℝ):
    ballAvg (fun y=>f (rescaleHomeo c r hr.ne' y)) x s=ballAvg f (rescaleHomeo c r hr.ne' x) (r*s):=by
  unfold ballAvg
  rw [affine_ball_integral c x hr s f,rescaleHomeo_ball_volume c x hr s,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_pos hr _).ne')

lemma affine_posBallAvg {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) {s:ℝ} (hs:0< s) (f:BVSpace d→ℝ≥0∞):
    posBallAvg (fun y=>f (rescaleHomeo c r hr.ne' y)) x s=posBallAvg f (rescaleHomeo c r hr.ne' x) (r*s):=by
  have h0:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have ht:ENNReal.ofReal (r^d)≠⊤:=ENNReal.ofReal_ne_top
  unfold posBallAvg
  rw [affine_ball_lintegral c x hr s f,rescaleHomeo_ball_volume c x hr s]
  rw [ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr h0)]

lemma rescaleDatum_ballAvg {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r a:ℝ} (hr:0< r) (ha:0<a) {s:ℝ} (hs:0< s):
    ballAvg (rescaleDatum u c r a 0 hr.ne') x s=ballAvg u (rescaleHomeo c r hr.ne' x) (r*s)/a:=by
  have heq:rescaleDatum u c r a 0 hr.ne'=fun y=>a⁻¹*u (rescaleHomeo c r hr.ne' y):=by funext y;simp [rescaleDatum,div_eq_inv_mul]
  rw [heq]
  unfold ballAvg
  rw [integral_const_mul,affine_ball_integral c x hr s u,rescaleHomeo_ball_volume c x hr s,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hV:0<(volume (ball (rescaleHomeo c r hr.ne' x) (r*s))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (mul_pos hr hs)).ne' measure_ball_lt_top.ne
  field_simp [hr.ne',ha.ne',hV.ne']
  ring

end
end R136
