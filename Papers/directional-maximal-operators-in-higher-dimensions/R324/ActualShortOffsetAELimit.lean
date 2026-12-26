import R324.ActualShortOffsetL2
import R324.ActualAnnulusAELimit
namespace R324
open MeasureTheory Set Filter Real Finset Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000

lemma heatConvolution_measurable_actual (v:ℝ≥0){f:Plane→ℂ}(hm:Measurable f):Measurable (heatConvolution v f):=by
  unfold heatConvolution
  have hM:Measurable (fun p:Plane×Plane=>f (p.1-p.2)):=hm.comp (measurable_fst.sub measurable_snd)
  exact hM.stronglyMeasurable.integral_prod_right'.measurable
lemma heatDifference_measurable_actual (j:ℤ){f:Plane→ℂ}(hm:Measurable f):Measurable (heatDifference j f):=
  (heatConvolution_measurable_actual _ hm).sub (heatConvolution_measurable_actual _ hm)
lemma heatDifference_bound_actual (j:ℤ){f:Plane→ℂ}(hm:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    ‖heatDifference j f x‖≤2*M:=by
  have h1:=heatConvolution_bound (heatScale j) hm hM x
  have h2:=heatConvolution_bound (heatScale (j+1)) hm hM x
  exact (norm_sub_le _ _).trans (by linarith)
lemma actual_heatDifference_ae_limit (j:ℤ)(g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤M)(hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>heatDifference j (g n) x) atTop (𝓝 (heatDifference j f x)):=by
  have h:∀v:ℝ≥0,∀ᵐx:Plane ∂volume,Tendsto (fun n=>heatConvolution v (g n) x) atTop (𝓝 (heatConvolution v f x)):=by
    intro v
    simp_rw [heatConvolution_eq_shift]
    exact actual_shiftConvolution_ae_limit (planeGaussian v) measurable_const (integrable_const _) measurable_id g f hmg hmf hM hLim
  filter_upwards [h (heatScale j),h (heatScale (j+1))] with x h1 h2
  exact h1.sub h2

lemma shortAbsAmplitude_eq_integral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortAbsAmplitude K R f x=ENNReal.ofReal (∫t in Ioc (1:ℝ) 2,‖circularConvolution K (R*t) f x‖):=by
  let η:=radialUnitMeasure
  have hm:Measurable (fun t:ℝ=>‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm
  have hi:Integrable (fun t:ℝ=>‖circularConvolution K (R*t) f x‖) η:=by
    apply (integrable_const (M*(∫z,‖K z‖ ∂circleProb))).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun t=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact shiftConvolution_bound circleProb K _ f hK (circularShift_measurable _) hmf hM _
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _)).symm
theorem actual_shortAbsAmplitude_ae_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ)(g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f)
    {M:ℝ}(hM:∀n x,‖g n x‖≤M)(hMf:∀x,‖f x‖≤M)
    (hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>shortAbsAmplitude K R (g n) x) atTop (𝓝 (shortAbsAmplitude K R f x)):=by
  let η:=radialUnitMeasure
  let C:=fun n (p:ℝ×Plane)=>circularConvolution K (R*p.1) (g n) p.2
  let D:=fun p:ℝ×Plane=>circularConvolution K (R*p.1) f p.2
  have hmC:∀n,Measurable (C n):=fun n=>(circularConvolution_joint_measurable hmK (hmg n)).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hmD:Measurable D:=(circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hEach:∀t:ℝ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>C n (t,x)) atTop (𝓝 (D (t,x))):=
    fun t=>actual_shiftConvolution_ae_limit circleProb hmK hK (circularShift_measurable (R*t)) g f hmg hmf hM hLim
  have hSet:MeasurableSet {p:ℝ×Plane|Tendsto (fun n=>C n p) atTop (𝓝 (D p))}:=measurableSet_tendsto_fun hmC hmD
  have hJoint:∀ᵐx:Plane ∂volume,∀ᵐt:ℝ ∂η,Tendsto (fun n=>C n (t,x)) atTop (𝓝 (D (t,x))):=
    (Measure.ae_ae_comm hSet).mp (Eventually.of_forall hEach)
  filter_upwards [hJoint] with x hx
  have heG:∀n,shortAbsAmplitude K R (g n) x=ENNReal.ofReal (∫t,‖C n (t,x)‖ ∂η):=
    fun n=>shortAbsAmplitude_eq_integral hmK hK R (hmg n) (hM n) x
  have heF:shortAbsAmplitude K R f x=ENNReal.ofReal (∫t,‖D (t,x)‖ ∂η):=
    shortAbsAmplitude_eq_integral hmK hK R hmf hMf x
  simp_rw [heG,heF]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply tendsto_integral_of_dominated_convergence (bound:=fun _=>M*(∫z,‖K z‖ ∂circleProb))
  · intro n;exact ((hmC n).comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun t=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact shiftConvolution_bound circleProb K _ (g n) hK (circularShift_measurable _) (hmg n) (hM n) _
  · exact hx.mono fun t ht=>ht.norm

theorem actual_short_offset_L2_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(A:ℝ≥0∞)(hLA:circularEnergyL1 K≤A)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M):
    (∫⁻x,∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤
      1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let g:=inputMollified f
  have hg:∀n,Measurable (g n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hMg:∀n x,‖g n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have hLim:=actual_inputMollified_ae_tendsto hmf hM
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto
      (fun n=>shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (g n)) x) atTop
      (𝓝 (shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)):=by
    intro j
    exact actual_shortAbsAmplitude_ae_limit hmK hK _ _ _
      (fun n=>heatDifference_measurable_actual _ (hg n)) (heatDifference_measurable_actual _ hmf)
      (fun n=>heatDifference_bound_actual _ (hg n) (hMg n)) (heatDifference_bound_actual _ hmf hM)
      (actual_heatDifference_ae_limit (j-h) g f hg hmf hMg hLim)
  have hAll:=ae_all_iff.mpr hEach
  let F:=fun n x=>∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) (g n)) x)^2
  have hmF:∀n,Measurable (F n):=fun n=>Finset.measurable_sum _ (fun j _=>
    (shortAbsAmplitude_measurable hmK _ (heatDifference_measurable_actual _ (hg n))).pow_const (2:ℕ))
  have hP:∀ᵐx:Plane ∂volume,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)≤liminf (fun n=>F n x) atTop:=by
    filter_upwards [hAll] with x hx
    have hT:Tendsto (fun n=>F n x) atTop
        (𝓝 (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)):=tendsto_finset_sum _ (fun j _=>by
          have ht:=(ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (hx j)
          simpa [ENNReal.rpow_natCast] using ht)
    exact hT.liminf_eq.ge
  refine (lintegral_mono_ae hP).trans ((lintegral_liminf_le hmF).trans ?_)
  have hBd:∀n,(∫⁻x,F n x)≤1024*A*shortOffsetFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    intro n
    exact (actual_short_offset_L2_class hmK hK hZero m A hLA hAtom S h
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n))).trans
      (mul_le_mul_left' (actual_inputMollified_L2_contraction hmf n) _)
  exact (liminf_le_liminf (Eventually.of_forall hBd)).trans_eq (liminf_const _)
end
end R324
