import R17.GeneralClippedSchedule
import R17.BVSignedCompactApprox
import R136.BVAbsoluteValueBudget
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}

lemma scaledDensity_bound_positive (k:GeneralDensity d B) {r:ℝ} (hr:0<r) (z:X d):
    ‖scaledDensity k r z‖≤B/(r^d):=by
  rw [Real.norm_of_nonneg (scaledDensity_nonneg k hr z),scaledDensity,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (k.bounded _) (inv_nonneg.mpr (pow_nonneg hr.le _))

lemma kernelAvg_product_integrable (k:GeneralDensity d B) {g:X d→ℝ} (hg:Integrable g volume)
    (c:X d) {r:ℝ} (hr:0<r):
    Integrable (fun y=>g y*scaledDensity k r (y-c)) volume:=by
  simp_rw [mul_comm (g _)]
  apply hg.bdd_mul
  · exact ((scaledDensity_measurable k r).comp (by fun_prop : Measurable (fun y:X d=>y-c))).aestronglyMeasurable
  · exact ⟨B/r^d,fun y=>scaledDensity_bound_positive k hr (y-c)⟩

lemma kernelAvg_L1_bound (k:GeneralDensity d B) {f g:X d→ℝ} (hf:Integrable f volume)
    (hg:Integrable g volume) (c:X d) {r a:ℝ} (ha:0<a) (har:a≤r):
    |kernelAvg k f c r-kernelAvg k g c r|≤(B/a^d)*(∫ y,|f y-g y| ∂volume):=by
  have hr:=ha.trans_le har
  have hB:0≤B:=(k.nonnegative 0).trans (k.bounded 0)
  rw [kernelAvg_density k f c hr,kernelAvg_density k g c hr,←integral_sub
    (kernelAvg_product_integrable k hf c hr) (kernelAvg_product_integrable k hg c hr),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun y=>f y*scaledDensity k r (y-c)-g y*scaledDensity k r (y-c)) volume:=
    (kernelAvg_product_integrable k hf c hr).sub (kernelAvg_product_integrable k hg c hr)
  rw [←integral_const_mul]
  refine integral_mono hI.norm ((hf.sub hg).abs.const_mul _) ?_
  intro y
  change ‖f y*scaledDensity k r (y-c)-g y*scaledDensity k r (y-c)‖≤(B/a^d)*|f y-g y|
  rw [←sub_mul,norm_mul,Real.norm_eq_abs (f y-g y),mul_comm]
  exact mul_le_mul_of_nonneg_right ((scaledDensity_bound_positive k hr _).trans
    (div_le_div_of_nonneg_left hB (pow_pos ha _) (pow_le_pow_left₀ ha.le har _))) (abs_nonneg _)

lemma kernelAvg_ae_congr (k:GeneralDensity d B) {g h:X d→ℝ}
    (he:g=ᵐ[(volume:Measure (X d))]h) (c:X d) {r:ℝ}(hr:0<r):
    kernelAvg k g c r=kernelAvg k h c r:=by
  rw [kernelAvg_density k _ c hr,kernelAvg_density k _ c hr]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

/-- True continuity of each actual rough-kernel sample for BV data.
Uniform L1 approximation of the input is sufficient; the density is
only bounded and measurable. -/
lemma kernelAvg_continuous_BV (k:GeneralDensity d B) {g:X d→ℝ}
    (hg:Integrable g volume) (G:R136.PolarGradient univ g) {r:ℝ}(hr:0<r):
    Continuous (fun c=>kernelAvg k g c r):=by
  let ε:=fun n:ℕ=>1/((n:ℝ)+1)
  have he(n:ℕ):0<ε n:=by unfold ε;positivity
  choose f hf hfK hfe hD using (fun n=>actual_signed_BV_smooth_compact_approx hg G (he n))
  have hi(n:ℕ):Integrable (f n) volume:=(hf n).continuous.integrable_of_hasCompactSupport (hfK n)
  have hT:TendstoUniformly (fun n c=>kernelAvg k (f n) c r) (fun c=>kernelAvg k g c r) atTop:=by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hB:0≤B:=(k.nonnegative 0).trans (k.bounded 0)
    have ht:Tendsto (fun n=>(B/r^d)*ε n) atTop (𝓝 0):=by
      simpa only [mul_zero] using (show Tendsto ε atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (B/r^d)
    filter_upwards [ht.eventually (Iio_mem_nhds hη)] with n hn c
    rw [Real.dist_eq,abs_sub_comm]
    refine (kernelAvg_L1_bound k (hi n) hg c hr le_rfl).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left (hfe n).le (div_nonneg hB (pow_nonneg hr.le _))).trans_lt hn
  exact hT.continuous (Eventually.of_forall fun n=>(kernelAvg_continuous k (f n) (hf n).continuous).comp
    (show Continuous (fun x:X d=>(x,r)) by fun_prop))

/-- Actual sample domination for integrable data (not only continuous).
A doubled ball contains the entire density support; the source
normalization B r^(-d) is retained exactly. -/
lemma kernelAvg_abs_le_max (k:GeneralDensity d B) {g:X d→ℝ} (hg:Integrable g volume)
    (c x:X d) {r:ℝ}(hr:0<r)(hxy:dist c x≤r)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |kernelAvg k g c r|≤generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x:=by
  have hB:0≤B:=(k.nonnegative 0).trans (k.bounded 0)
  have hratio:0≤generalKernelBallRatio d B:=generalKernelBallRatio_nonneg hB
  let q:=fun y:X d=>scaledDensity k r (y-c)
  have hqs:Function.support q⊆ball c (2*r):=by
    intro y hy
    have H:=scaledDensity_support k hr (show scaledDensity k r (y-c)≠0 from hy)
    have hN:‖y-c‖≤r:=by simpa using H
    rw [mem_ball,dist_eq_norm];linarith
  have hdom:∀y,‖g y*q y‖≤(ball c (2*r)).indicator (fun y=>(B/r^d)*|g y|) y:=by
    intro y
    by_cases hy:y∈ball c (2*r)
    · rw [indicator_of_mem hy,norm_mul,Real.norm_eq_abs (g y),mul_comm]
      exact mul_le_mul_of_nonneg_right (scaledDensity_bound_positive k hr _) (abs_nonneg _)
    · have hq:q y=0:=not_not.mp (fun hn=>hy (hqs hn))
      simp [hq,indicator_of_notMem hy]
  have hI:Integrable (fun y=>g y*q y) volume:=kernelAvg_product_integrable k hg c hr
  have hII:Integrable ((ball c (2*r)).indicator (fun y=>(B/r^d)*|g y|)) volume:=
    (hg.abs.const_mul _).indicator measurableSet_ball
  rw [kernelAvg_density k g c hr,←Real.norm_eq_abs]
  change ‖∫y,g y*q y ∂volume‖≤_
  have H:‖∫y,g y*q y ∂volume‖≤(B/r^d)*(∫y in ball c (2*r),|g y| ∂volume):=by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm hII hdom).trans_eq ?_)
    rw [integral_indicator measurableSet_ball,integral_const_mul]
  refine H.trans ?_
  have hv:0<(volume (ball c (2*r))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' measure_ball_lt_top.ne
  have hEq:generalKernelBallRatio d B/(volume (ball c (2*r))).toReal=B/r^d:=by
    rw [Measure.addHaar_ball_of_pos (volume:Measure (X d)) c (by positivity),finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤(2*r)^d)]
    unfold generalKernelBallRatio
    rw [mul_pow]
    field_simp [pow_ne_zero _ hr.ne',(unitVolume_real_pos d).ne'] <;> ring
  have hA:ENNReal.ofReal (R136.ballAvg (fun y=>|g y|) c (2*r))≤
      R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x:=by
    rw [actual_ballAvg_ofReal hg.abs (fun _=>abs_nonneg _) c (by positivity)]
    apply R136.posAvg_le_max (by positivity)
    simpa using hxy.trans (by linarith : r≤2*r)
  have hA':R136.ballAvg (fun y=>|g y|) c (2*r) ≤ maxReal 1 (fun y=>|g y|) x:=by
    have HH:=ENNReal.toReal_mono hM hA
    unfold R136.ballAvg at HH
    rwa [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _=>abs_nonneg _) ENNReal.toReal_nonneg)] at HH
  calc
    _=generalKernelBallRatio d B*R136.ballAvg (fun y=>|g y|) c (2*r):=by
      rw [←hEq]
      unfold R136.ballAvg
      ring
    _≤_:=mul_le_mul_of_nonneg_left hA' hratio

end
end R17
