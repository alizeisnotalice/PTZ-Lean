import R324.ActualShiftMultiplier
namespace R324
open MeasureTheory Filter Set Complex Real Finset
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]
variable {I P:Type*}[MeasurableSpace P]

lemma shiftConvolution_square_integrable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hf:Integrable f)(hfc:Continuous f)
    {M:ℝ}(hM:∀x,‖f x‖≤M):
    Integrable (fun x=>‖shiftConvolution ν h z f x‖^2):=by
  have hi:Integrable (fun x=>‖shiftConvolution ν h z f x‖):=
    (shiftConvolution_integrable ν hmh hh hmz hfc.measurable hf).norm
  have hB:=shiftConvolution_bound ν h z f hh hmz hfc.measurable hM
  simpa only [pow_two] using hi.bdd_mul hi.aestronglyMeasurable
    ⟨_,fun x=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hB x⟩

/-- Actual finite Euclidean square-function receiver: a pointwise bound
on the genuine convolution Fourier multipliers controls the spatial
square sum with exactly the same constant. -/
theorem actual_shift_multiplier_square_bound (S:Finset I)(ν:I→Measure P)
    [∀ i,SigmaFinite (ν i)](h:I→P→ℂ)(z:I→P→V)
    (hmh:∀i∈S,Measurable (h i))(hh:∀i∈S,Integrable (h i) (ν i))
    (hmz:∀i∈S,Measurable (z i))(f:SchwartzMap V ℂ)
    {B:ℝ}(hB:∀w:V,∑i∈S,‖shiftMultiplier (ν i) (h i) (z i) w‖^2≤B):
    (∫x,∑i∈S,‖shiftConvolution (ν i) (h i) (z i) (f:V→ℂ) x‖^2)≤B*(∫x,‖f x‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hBound:∀x,‖f x‖≤M:=fun x=>by simpa using hM x
  have hI:∀i∈S,Integrable (fun x=>‖shiftConvolution (ν i) (h i) (z i) (f:V→ℂ) x‖^2):=
    fun i hi=>shiftConvolution_square_integrable _ (hmh i hi) (hh i hi) (hmz i hi) f.integrable f.continuous hBound
  have hFi:Integrable (fun w=>‖𝓕 (f:V→ℂ) w‖):=(schwartz_fourier_integrable f).norm
  have hFbound:∀w,‖𝓕 (f:V→ℂ) w‖≤∫x,‖f x‖:=fun w=>VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hF2:Integrable (fun w=>‖𝓕 (f:V→ℂ) w‖^2):=by
    simpa only [pow_two] using hFi.bdd_mul hFi.aestronglyMeasurable
      ⟨_,fun w=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hFbound w⟩
  have hJ:∀i∈S,Integrable (fun w=>‖shiftMultiplier (ν i) (h i) (z i) w‖^2*‖𝓕 (f:V→ℂ) w‖^2):=by
    intro i hi
    have hm:AEStronglyMeasurable (fun w:V=>‖shiftMultiplier (ν i) (h i) (z i) w‖^2) volume:=((shiftMultiplier_measurable (ν i) (hmh i hi) (hmz i hi)).norm.pow_const (2:ℕ)).aestronglyMeasurable
    refine hF2.bdd_mul hm ⟨(∫p,‖h i p‖ ∂ν i)^2,fun w=>?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (shiftMultiplier_bound (ν i) w) 2
  rw [integral_finset_sum S hI]
  have he:∀i∈S,(∫x,‖shiftConvolution (ν i) (h i) (z i) (f:V→ℂ) x‖^2)=
      ∫w,‖shiftMultiplier (ν i) (h i) (z i) w‖^2*‖𝓕 (f:V→ℂ) w‖^2:=fun i hi=>
    actual_shiftConvolution_L2 _ (hmh i hi) (hh i hi) (hmz i hi) f.integrable f.continuous
      (schwartz_fourier_integrable f) ⟨M,hBound⟩
  rw [Finset.sum_congr rfl he,←integral_finset_sum S hJ,←actual_schwartz_parseval f,←integral_const_mul]
  apply integral_mono (integrable_finset_sum S hJ) (hF2.const_mul B)
  intro w
  change (∑i∈S,‖shiftMultiplier (ν i) (h i) (z i) w‖^2*‖𝓕 (f:V→ℂ) w‖^2)≤_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hB w) (sq_nonneg _)
end
end R324
