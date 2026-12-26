import R324.ActualFourierFunctionClass
import R324.ActualOffsetSymbolBudgets
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def heatDifference (j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  heatConvolution (heatScale j) f x-heatConvolution (heatScale (j+1)) f x
def localizedAnnulusOperator (K:Circle→ℂ)(j h:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  dyadicAnnulusOperator K j (heatDifference (j-h) f)
def localizedTotalOperator (K:Circle→ℂ)(S:Finset ℤ)(h:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,localizedAnnulusOperator K j h f x
def localizedTailOperator (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S.filter (fun j=>l ≤ j),localizedAnnulusOperator K j h f x
def localizedBoundaryOperator (K:Circle→ℂ)(S:Finset ℤ)(h l:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  localizedTailOperator K S h l f x-heatConvolution (heatScale (l-h)) (localizedTotalOperator K S h f) x

lemma FourierFunctionClass.heatDifference (j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (heatDifference j f):=(hf.heat _).sub (hf.heat _)
lemma FourierFunctionClass.localizedAnnulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedAnnulusOperator K j h f):=
  (hf.heatDifference (j-h)).annulus hmK hK j
lemma FourierFunctionClass.localizedTotal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedTotalOperator K S h f):=
  FourierFunctionClass.sum S _ (fun j _=>hf.localizedAnnulus hmK hK j h)
lemma FourierFunctionClass.localizedTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedTailOperator K S h l f):=
  hf.localizedTotal hmK hK (S.filter (fun j=>l ≤ j)) h
lemma FourierFunctionClass.localizedBoundary {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (localizedBoundaryOperator K S h l f):=
  (hf.localizedTail hmK hK S h l).sub ((hf.localizedTotal hmK hK S h).heat (heatScale (l-h)))

lemma actual_heatDifference_fourier (j:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (heatDifference j f) ξ=(heatPhiDiff j ξ:ℂ)*𝓕 f ξ:=by
  unfold heatDifference
  rw [actual_fourier_sub (hf.heat _).integrable (hf.heat _).integrable]
  simp_rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier (planeGaussian _) measurable_const (integrable_const _) measurable_id hf.continuous.measurable hf.integrable]
  change gaussianMultiplier (heatScale j) ξ*𝓕 f ξ-gaussianMultiplier (heatScale (j+1)) ξ*𝓕 f ξ=_
  rw [heatPhi_eq_multiplier,heatPhi_eq_multiplier]
  unfold heatPhiDiff
  push_cast
  ring
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma actual_localizedAnnulus_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedAnnulusOperator K j h f) ξ=localizedAnnularSymbol K j h ξ*𝓕 f ξ:=by
  unfold localizedAnnulusOperator dyadicAnnulusOperator
  rw [actual_shiftConvolution_fourier annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
    (annulusShift_measurable _) (hf.heatDifference _).continuous.measurable (hf.heatDifference _).integrable,actual_heatDifference_fourier _ hf]
  unfold localizedAnnularSymbol actualAnnularSymbol;ring

lemma actual_localizedTotal_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedTotalOperator K S h f) ξ=localizedTotalSymbol K S h ξ*𝓕 f ξ:=by
  unfold localizedTotalOperator localizedTotalSymbol
  rw [actual_fourier_sum S _ (fun j _=>(hf.localizedAnnulus hmK hK j h).integrable)]
  simp_rw [actual_localizedAnnulus_fourier hmK hK _ h hf ξ]
  rw [Finset.sum_mul]
lemma actual_localizedTail_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedTailOperator K S h l f) ξ=localizedTailSymbol K S h l ξ*𝓕 f ξ:=
  actual_localizedTotal_fourier hmK hK (S.filter (fun j=>l ≤ j)) h hf ξ
lemma actual_localizedBoundary_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (localizedBoundaryOperator K S h l f) ξ=localizedBoundarySymbol K S h l ξ*𝓕 f ξ:=by
  unfold localizedBoundaryOperator
  rw [actual_fourier_sub (hf.localizedTail hmK hK S h l).integrable ((hf.localizedTotal hmK hK S h).heat _).integrable,
    actual_localizedTail_fourier hmK hK S h l hf ξ]
  rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier _ measurable_const (integrable_const _) measurable_id
    (hf.localizedTotal hmK hK S h).continuous.measurable (hf.localizedTotal hmK hK S h).integrable,
    actual_localizedTotal_fourier hmK hK S h hf ξ]
  change localizedTailSymbol K S h l ξ*𝓕 f ξ-gaussianMultiplier (heatScale (l-h)) ξ*(localizedTotalSymbol K S h ξ*𝓕 f ξ)=_
  rw [heatPhi_eq_multiplier]
  unfold localizedBoundarySymbol
  ring
end
end R324
