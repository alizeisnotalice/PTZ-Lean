import R324.ActualHeatPairSynthesisLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma BoundedData.annulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f:Plane→ℂ}(hf:BoundedData volume f):BoundedData volume (actualAnnulusAt K R f):=by
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  have hmW:=annulusWeight_measurable hmK
  have hW:=annulusWeight_integrable hmK hK
  have hS:=annulusShift_measurable R
  refine ⟨actualAnnulusAt_measurable hmK hK R hmf,shiftConvolution_integrable _ hmW hW hS hmf hif,
    M*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure),by positivity,
    shiftConvolution_bound _ _ _ _ hW hS hmf hB⟩
lemma heat_annulus_commute_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)(t:ℝ≥0)
    {f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatConvolution t (actualAnnulusAt K R f) x=actualAnnulusAt K R (heatConvolution t f) x:=by
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let ν:=planeGaussian t
  let W:=annulusWeight K
  let z:=annulusShift R
  let A:=fun p:Plane×(Circle×ℝ)=>W p.2*f (x-p.1-z p.2)
  have hmW:=annulusWeight_measurable hmK
  have hW:=annulusWeight_integrable hmK hK
  have hz:=annulusShift_measurable R
  have hW2:Integrable (fun p:Plane×(Circle×ℝ)=>W p.2) (ν.prod annulusParamMeasure):=by
    apply (integrable_prod_iff (hmW.comp measurable_snd).aestronglyMeasurable).2
    exact ⟨Eventually.of_forall fun _=>hW,integrable_const (μ:=ν) (∫p,‖W p‖ ∂annulusParamMeasure)⟩
  have hmF:Measurable (fun p:Plane×(Circle×ℝ)=>f (x-p.1-z p.2)):=
    hmf.comp ((measurable_const.sub measurable_fst).sub (hz.comp measurable_snd))
  have hI:Integrable A (ν.prod annulusParamMeasure):=by
    simpa [A,mul_comm] using hW2.bdd_mul hmF.aestronglyMeasurable ⟨M,fun p=>hB _⟩
  calc
    _=∫y,(∫p,A (y,p) ∂annulusParamMeasure) ∂ν:=rfl
    _=∫p,∫y,A (y,p) ∂ν ∂annulusParamMeasure:=by
      rw [←integral_prod _ hI,integral_prod_symm _ hI]
    _=_:=by
      unfold actualAnnulusAt shiftConvolution
      apply integral_congr_ae (Eventually.of_forall _)
      intro p
      change (∫y,W p*f (x-y-z p) ∂ν)=W p*heatConvolution t f (x-z p)
      rw [integral_const_mul]
      congr 1
      apply integral_congr_ae (Eventually.of_forall _)
      intro y
      congr 1
      abel
lemma annulus_input_sub_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    actualAnnulusAt K R (f-g) x=actualAnnulusAt K R f x-actualAnnulusAt K R g x:=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  let W:=annulusWeight K
  let z:=annulusShift R
  have hW:=annulusWeight_integrable hmK hK
  have hz:=annulusShift_measurable R
  have hIf:Integrable (fun p=>W p*f (x-z p)) annulusParamMeasure:=by
    simpa only [mul_comm] using hW.bdd_mul (hmf.comp (measurable_const.sub hz)).aestronglyMeasurable ⟨M,fun p=>hBf _⟩
  have hIg:Integrable (fun p=>W p*g (x-z p)) annulusParamMeasure:=by
    simpa only [mul_comm] using hW.bdd_mul (hmg.comp (measurable_const.sub hz)).aestronglyMeasurable ⟨N,fun p=>hBg _⟩
  unfold actualAnnulusAt shiftConvolution
  simp only [Pi.sub_apply,mul_sub]
  exact integral_sub hIf hIg
lemma heatPair_annulus_commute {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    (u v:ℝ≥0)(j:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatPairDifference u v j (actualAnnulusAt K R f) x=actualAnnulusAt K R (heatPairDifference u v j f) x:=by
  unfold heatPairDifference
  rw [heat_annulus_commute_actual hmK hK R _ hf,heat_annulus_commute_actual hmK hK R _ hf]
  symm
  exact annulus_input_sub_actual hmK hK R (hf.heat _) (hf.heat _) x
end
end R324
