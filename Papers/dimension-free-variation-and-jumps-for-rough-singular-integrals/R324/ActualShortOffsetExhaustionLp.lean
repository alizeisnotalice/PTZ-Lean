import R324.ActualShortSummedOffsetsLp
import R324.ActualOffsetExhaustion
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma heat_difference_telescopes_actual (j:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):
    ∑k∈Finset.range n,heatDifference (j+(k:ℤ)) f x=
      heatConvolution (heatScale j) f x-heatConvolution (heatScale (j+(n:ℤ))) f x:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,heatDifference]
    push_cast
    ring
lemma actual_shortOffsetSumInput_telescopes (j:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):
    shortOffsetSumInput (centeredOffsets n) j f x=
      heatConvolution (heatScale (j-(n:ℤ))) f x-heatConvolution (heatScale (j+(n:ℤ)+1)) f x:=by
  unfold shortOffsetSumInput centeredOffsets
  rw [Finset.sum_image (fun a _ b _ he=>by omega)]
  have he:∀k:ℕ,j-((n:ℤ)-(k:ℤ))=j-(n:ℤ)+(k:ℤ):=by intro k;ring
  simp_rw [he]
  rw [heat_difference_telescopes_actual]
  push_cast
  rw [show j-(n:ℤ)+(2*(n:ℤ)+1)=j+(n:ℤ)+1 by ring]
lemma actual_shortOffsetSumInput_uniform (j:ℤ)(n:ℕ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hB:∀x,‖f x‖≤M)(x:Plane):
    ‖shortOffsetSumInput (centeredOffsets n) j f x‖≤2*M:=by
  rw [actual_shortOffsetSumInput_telescopes]
  exact (norm_sub_le _ _).trans (by
    have h1:=heatConvolution_bound (heatScale (j-(n:ℤ))) hmf hB x
    have h2:=heatConvolution_bound (heatScale (j+(n:ℤ)+1)) hmf hB x
    linarith)
lemma FourierFunctionClass.shortSum (H:Finset ℤ)(j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (shortOffsetSumInput H j f):=
  FourierFunctionClass.sum _ _ (fun h _=>hf.heatDifference _)
lemma FourierFunctionClass.circular {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (circularConvolution K R f):=
  hf.shift circleProb hmK hK (circularShift_measurable _)
lemma actual_shortOffsetSum_fourier (j:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (shortOffsetSumInput (centeredOffsets n) j f) ξ=
      ((heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ):ℝ)*𝓕 f ξ:=by
  unfold shortOffsetSumInput
  rw [actual_fourier_sum _ _ (fun h _=>(hf.heatDifference _).integrable)]
  simp_rw [actual_heatDifference_fourier _ hf ξ]
  rw [←Finset.sum_mul,←Complex.ofReal_sum,centeredOffsets_telescopes]
lemma actual_short_circular_offset_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(j:ℤ)(R:ℝ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>circularConvolution K R (shortOffsetSumInput (centeredOffsets n) j f) x) atTop
      (𝓝 (circularConvolution K R f x)):=by
  let g:=fun n=>circularConvolution K R (shortOffsetSumInput (centeredOffsets n) j f)
  let B:=∫z,‖K z‖ ∂circleProb
  have he:∀n ξ,𝓕 (g n) ξ=circularSymbol K R ξ*
     (((heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ):ℝ)*𝓕 f ξ):=by
    intro n ξ
    unfold g circularConvolution circularSymbol
    rw [actual_shiftConvolution_fourier _ hmK hK (circularShift_measurable _) (hf.shortSum _ _).continuous.measurable (hf.shortSum _ _).integrable,actual_shortOffsetSum_fourier _ _ hf]
  have heF:∀ξ,𝓕 (circularConvolution K R f) ξ=circularSymbol K R ξ*𝓕 f ξ:=by
    intro ξ
    exact actual_shiftConvolution_fourier _ hmK hK (circularShift_measurable _) hf.continuous.measurable hf.integrable ξ
  apply actual_fourier_dominated_pointwise_limit g _ (fun n=>(hf.shortSum _ _).circular hmK hK R)
    (hf.circular hmK hK R) (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centeredOffsets_prefactor_nonneg j n ξ)]
    calc
      _≤‖circularSymbol K R ξ‖*(1*‖𝓕 f ξ‖):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (centeredOffsets_prefactor_le_one j n ξ) (norm_nonneg _)) (norm_nonneg _)
      _≤_:=by rw [one_mul];exact mul_le_mul_of_nonneg_right (shiftMultiplier_bound _ ξ) (norm_nonneg _)
  · intro ξ
    simp_rw [he,heF]
    by_cases hξ:ξ=0
    · subst ξ
      simp [circularSymbol_at_zero,hZero]
    · have ht:Tendsto (fun n:ℕ=>heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ) atTop (𝓝 1):=by
        simpa using (heatPhi_left_tendsto j ξ).sub (heatPhi_right_tendsto j hξ)
      have hC:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
      simpa using (hC.mul_const (𝓕 f ξ)).const_mul (circularSymbol K R ξ)
lemma actual_short_abs_offset_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(j:ℤ)(R:ℝ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>shortAbsAmplitude K R (shortOffsetSumInput (centeredOffsets n) j f) x) atTop
      (𝓝 (shortAbsAmplitude K R f x)):=by
  obtain ⟨M,hB⟩:=hf.bounded
  have hm:∀n,Measurable (shortOffsetSumInput (centeredOffsets n) j f):=fun n=>(hf.shortSum _ _).continuous.measurable
  have hM:=actual_shortOffsetSumInput_uniform j
  have he:∀n,shortAbsAmplitude K R (shortOffsetSumInput (centeredOffsets n) j f) x=
      ENNReal.ofReal (∫t in Ioc (1:ℝ) 2,‖circularConvolution K (R*t) (shortOffsetSumInput (centeredOffsets n) j f) x‖):=
    fun n=>shortAbsAmplitude_eq_integral hmK hK R (hm n) (hM n hf.continuous.measurable hB) x
  simp_rw [he,shortAbsAmplitude_eq_integral hmK hK R hf.continuous.measurable hB x]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply tendsto_integral_of_dominated_convergence (bound:=fun _=>2*M*(∫z,‖K z‖ ∂circleProb))
  · intro n
    exact ((circularConvolution_joint_measurable hmK (hm n)).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun t=>by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact shiftConvolution_bound circleProb K _ _ hK (circularShift_measurable _) (hm n) (hM n hf.continuous.measurable hB) x
  · exact Eventually.of_forall fun t=>(actual_short_circular_offset_limit hmK hK hZero j (R*t) hf x).norm
end
end R324
