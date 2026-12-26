import R324.ActualGaussianSemigroup
import R324.ActualFiniteAnnuliAtom
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- A genuine Fourier-integrable test-function class. Every field is
checked by actual integrability/continuity, not a theorem premise. -/
structure FourierFunctionClass (f:Plane→ℂ):Prop where
  integrable:Integrable f
  continuous:Continuous f
  bounded:∃M:ℝ,∀x,‖f x‖≤M
  fourier:Integrable (𝓕 f)

lemma fourierFunction_schwartz (f:SchwartzMap Plane ℂ):FourierFunctionClass f:=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  exact ⟨f.integrable,f.continuous,⟨M,fun x=>by simpa using hM x⟩,schwartz_fourier_integrable f⟩

lemma actual_fourier_add {f g:Plane→ℂ}(hf:Integrable f)(hg:Integrable g)(ξ:Plane):
    𝓕 (fun x=>f x+g x) ξ=𝓕 f ξ+𝓕 g ξ:=by
  simp only [Real.fourierIntegral_eq,smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)
lemma actual_fourier_sub {f g:Plane→ℂ}(hf:Integrable f)(hg:Integrable g)(ξ:Plane):
    𝓕 (fun x=>f x-g x) ξ=𝓕 f ξ-𝓕 g ξ:=by
  simp only [Real.fourierIntegral_eq,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)
lemma actual_fourier_sum {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i∈S,Integrable (f i))(ξ:Plane):
    𝓕 (fun x=>∑i∈S,f i x) ξ=∑i∈S,𝓕 (f i) ξ:=by
  simp only [Real.fourierIntegral_eq,smul_sum]
  exact integral_finset_sum S (fun i hi=>(Real.fourierIntegral_convergent_iff ξ).2 (hf i hi))

lemma FourierFunctionClass.sub {f g:Plane→ℂ}(hf:FourierFunctionClass f)(hg:FourierFunctionClass g):
    FourierFunctionClass (fun x=>f x-g x):=by
  obtain ⟨M,hM⟩:=hf.bounded
  obtain ⟨L,hL⟩:=hg.bounded
  refine ⟨hf.integrable.sub hg.integrable,hf.continuous.sub hg.continuous,
    ⟨M+L,fun x=>(norm_sub_le _ _).trans (add_le_add (hM x) (hL x))⟩,?_⟩
  change Integrable (fun ξ=>𝓕 (fun x=>f x-g x) ξ)
  simp_rw [actual_fourier_sub hf.integrable hg.integrable]
  exact hf.fourier.sub hg.fourier

lemma FourierFunctionClass.sum {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(h:∀i∈S,FourierFunctionClass (f i)):
    FourierFunctionClass (fun x=>∑i∈S,f i x):=by
  let b:I→ℝ:=fun i=>if hi:i∈S then Classical.choose (h i hi).bounded else 0
  have hB:∀i∈S,∀x,‖f i x‖≤b i:=by intro i hi x;simpa [b,hi] using (Classical.choose_spec (h i hi).bounded x)
  refine ⟨integrable_finset_sum S (fun i hi=>(h i hi).integrable),
    continuous_finset_sum S (fun i hi=>(h i hi).continuous),⟨∑i∈S,b i,fun x=>?_⟩,?_⟩
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi=>hB i hi x))
  · change Integrable (fun ξ=>𝓕 (fun x=>∑i∈S,f i x) ξ)
    simp_rw [actual_fourier_sum S f (fun i hi=>(h i hi).integrable)]
    exact integrable_finset_sum S (fun i hi=>(h i hi).fourier)

lemma FourierFunctionClass.shift {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Plane}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (shiftConvolution ν w z f):=by
  obtain ⟨M,hM⟩:=hf.bounded
  refine ⟨shiftConvolution_integrable ν hmw hw hmz hf.continuous.measurable hf.integrable,
    shiftConvolution_continuous ν hw hmz hf.continuous hM,
    ⟨_,shiftConvolution_bound ν w z f hw hmz hf.continuous.measurable hM⟩,?_⟩
  change Integrable (fun ξ=>𝓕 (shiftConvolution ν w z f) ξ)
  simp_rw [actual_shiftConvolution_fourier ν hmw hw hmz hf.continuous.measurable hf.integrable]
  exact hf.fourier.bdd_mul (shiftMultiplier_measurable ν hmw hmz).aestronglyMeasurable ⟨_,shiftMultiplier_bound ν⟩
lemma FourierFunctionClass.heat (v:ℝ≥0){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (heatConvolution v f):=by
  rw [heatConvolution_eq_shift]
  exact hf.shift (planeGaussian v) measurable_const (integrable_const _) measurable_id

local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma FourierFunctionClass.annulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (dyadicAnnulusOperator K j f):=
  hf.shift annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK) (annulusShift_measurable _)

lemma fourierFunction_square_integrable {f:Plane→ℂ}(hf:FourierFunctionClass f):
    Integrable (fun x=>‖f x‖^2):=by
  obtain ⟨M,hM⟩:=hf.bounded
  simpa only [pow_two] using hf.integrable.norm.bdd_mul hf.integrable.norm.aestronglyMeasurable
    ⟨M,fun x=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM x⟩
lemma fourierFunction_fourier_square_integrable {f:Plane→ℂ}(hf:FourierFunctionClass f):
    Integrable (fun x=>‖𝓕 f x‖^2):=by
  simpa only [pow_two] using hf.fourier.norm.bdd_mul hf.fourier.norm.aestronglyMeasurable
    ⟨∫x,‖f x‖,fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
lemma fourierFunction_parseval {f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2))=∫⁻ξ,ENNReal.ofReal (‖𝓕 f ξ‖^2):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (fourierFunction_square_integrable hf) (Eventually.of_forall fun _=>sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal (fourierFunction_fourier_square_integrable hf) (Eventually.of_forall fun _=>sq_nonneg _)]
  exact congrArg ENNReal.ofReal (actual_fourier_parseval_L2 hf.integrable hf.fourier hf.continuous hf.bounded).symm

end
end R324
