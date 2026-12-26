import R324.ActualHeatPairSquareLp
import R324.ActualComplexDualLp
import R324.ActualShortOffsetOperator
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma BoundedData.heat {f:Plane→ℂ}(hf:BoundedData volume f)(t:ℝ≥0):BoundedData volume (heatConvolution t f):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  exact ⟨heatConvolution_measurable_actual t hm,heatConvolution_integrable t hm hi,M,hM,heatConvolution_bound t hm hB⟩
lemma BoundedData.sub_plane {f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):BoundedData volume (f-g):=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  refine ⟨hmf.sub hmg,hif.sub hig,M+N,add_nonneg hM hN,fun x=>?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hBf x) (hBg x))
lemma BoundedData.heatPair {f:Plane→ℂ}(hf:BoundedData volume f)(u v:ℝ≥0)(j:ℤ):
    BoundedData volume (heatPairDifference u v j f):=(hf.heat _).sub_plane (hf.heat _)
lemma actual_heat_pairing (t:ℝ≥0){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):
    (∫x,heatConvolution t f x*conj (g x))=∫x,f x*conj (heatConvolution t g x):=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  let ν:=planeGaussian t
  let A:=fun z:Plane×Plane=>f (z.2-z.1)*conj (g z.2)
  have hmA:Measurable A:=(hmf.comp (measurable_snd.sub measurable_fst)).mul (Complex.continuous_conj.measurable.comp (hmg.comp measurable_snd))
  have hI:Integrable A (ν.prod volume):=by
    have ha:Integrable (fun z:Plane×Plane=>f (z.2-z.1)) (ν.prod volume):=by
      simpa only [one_mul] using shiftConvolution_pair_integrable ν (h:=fun _=>(1:ℂ)) (z:=id) measurable_const (integrable_const _) measurable_id hmf hif
    simpa only [A,mul_comm,Function.comp_apply] using ha.bdd_mul (Complex.continuous_conj.measurable.comp (hmg.comp measurable_snd)).aestronglyMeasurable ⟨N,fun z=>by simpa using hBg z.2⟩
  let B:=fun z:Plane×Plane=>f z.2*conj (g (z.2+z.1))
  have hmB:Measurable B:=(hmf.comp measurable_snd).mul (Complex.continuous_conj.measurable.comp (hmg.comp (measurable_snd.add measurable_fst)))
  have hIB:Integrable B (ν.prod volume):=by
    have hF:Integrable (fun z:Plane×Plane=>f z.2) (ν.prod volume):=by
      change Integrable (f ∘ Prod.snd) (ν.prod volume)
      apply (integrable_prod_iff (hmf.comp measurable_snd).aestronglyMeasurable).2
      refine ⟨Eventually.of_forall (fun _=>hif),?_⟩
      exact integrable_const (μ:=ν) (∫x,‖f x‖)
    simpa only [B,mul_comm,Function.comp_apply] using hF.bdd_mul (Complex.continuous_conj.measurable.comp (hmg.comp (measurable_snd.add measurable_fst))).aestronglyMeasurable ⟨N,fun z=>by simpa using hBg (z.2+z.1)⟩
  have he:∀z,(∫x,A (z,x))=∫x,B (z,x):=by
    intro z
    calc
      _=∫x,A (z,x+z):=(integral_add_right_eq_self (fun x=>A (z,x)) z).symm
      _=_:=by apply integral_congr_ae (Eventually.of_forall _);intro x;simp [A,B]
  calc
    _=∫x,∫z,A (z,x) ∂ν:=by
      apply integral_congr_ae (Eventually.of_forall _)
      intro x
      unfold heatConvolution A ν
      exact (integral_mul_const _ _).symm
    _=∫z,(∫x,A (z,x)) ∂ν:=by rw [←integral_prod_symm _ hI,integral_prod _ hI]
    _=∫z,(∫x,B (z,x)) ∂ν:=integral_congr_ae (Eventually.of_forall he)
    _=∫x,∫z,B (z,x) ∂ν:=by rw [←integral_prod _ hIB,integral_prod_symm _ hIB]
    _=_:=by
      apply integral_congr_ae (Eventually.of_forall _)
      intro x
      change (∫z,f x*conj (g (x+z)) ∂ν)=_
      rw [integral_const_mul,integral_conj]
      congr 2
      have hm:Measurable (fun z:Plane=>g (x+z)):=hmg.comp (measurable_const.add measurable_id)
      rw [show (∫z,g (x+z) ∂ν)=∫z,g (x-z) ∂ν from ?_]
      · rfl
      · conv_lhs=> rw [show ν=Measure.map (fun y:Plane=>-y) ν from (planeGaussian_symmetric t).symm]
        rw [integral_map continuous_neg.measurable.aemeasurable hm.aestronglyMeasurable]
        simp_rw [←sub_eq_add_neg]

lemma actual_heatPair_pairing (u v:ℝ≥0)(j:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g):
    (∫x,heatPairDifference u v j f x*conj (g x))=∫x,f x*conj (heatPairDifference u v j g x):=by
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  have hL:∀t:ℝ≥0,Integrable (fun x=>heatConvolution t f x*conj (g x)):=fun t=>
    by simpa only [mul_comm,Function.comp_apply] using (heatConvolution_integrable t hmf hif).bdd_mul (Complex.continuous_conj.measurable.comp hmg).aestronglyMeasurable ⟨N,fun x=>by simpa using hBg x⟩
  have hR:∀t:ℝ≥0,Integrable (fun x=>f x*conj (heatConvolution t g x)):=fun t=>
    by simpa only [mul_comm,Function.comp_apply] using hif.bdd_mul (Complex.continuous_conj.measurable.comp (heatConvolution_measurable_actual t hmg)).aestronglyMeasurable ⟨N,fun x=>by simpa using heatConvolution_bound t hmg hBg x⟩
  unfold heatPairDifference
  simp_rw [sub_mul,map_sub,mul_sub]
  rw [integral_sub (hL _) (hL _),integral_sub (hR _) (hR _),
    actual_heat_pairing _ ⟨hmf,hif,M,hM,hBf⟩ ⟨hmg,hig,N,hN,hBg⟩,actual_heat_pairing _ ⟨hmf,hif,M,hM,hBf⟩ ⟨hmg,hig,N,hN,hBg⟩]
end
end R324
