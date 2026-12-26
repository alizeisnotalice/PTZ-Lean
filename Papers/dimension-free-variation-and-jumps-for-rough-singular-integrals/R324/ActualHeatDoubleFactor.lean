import R324.ActualHeatPairAdjoint
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
def doubleHeatCoeff (k:ℕ):ℕ:=if k≤5 then 4*(k+1) else 29-k
def heatDoubleFactor (j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  (4:ℂ)*heatDifference j f x-heatDifference (j+1) f x
def heatSmallPair (k:ℕ)(j:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  heatPairDifference ((k+1:ℕ)/2:ℝ≥0) ((k+2:ℕ)/2:ℝ≥0) j f
lemma actual_doubleHeat_coeff_identity (a:ℕ→ℂ):
    (∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*(a (k+2)-2*a (k+3)+a (k+4)))=
      4*a 2-5*a 8+a 32:=by
  norm_num [Finset.sum_range_succ,doubleHeatCoeff]
  ring
lemma heatConvolution_sub_bounded (t:ℝ≥0){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    heatConvolution t (f-g) x=heatConvolution t f x-heatConvolution t g x:=by
  obtain ⟨hmf,hif,M,hM,hBf⟩:=hf
  obtain ⟨hmg,hig,N,hN,hBg⟩:=hg
  have hIf:Integrable (fun z:Plane=>f (x-z)) (planeGaussian t):=by
    exact (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>hBf _)
  have hIg:Integrable (fun z:Plane=>g (x-z)) (planeGaussian t):=by
    exact (integrable_const N).mono' (hmg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>hBg _)
  unfold heatConvolution
  simp only [Pi.sub_apply]
  exact integral_sub hIf hIg
lemma actual_heatSmallPair_twice (k:ℕ)(j:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatSmallPair 0 j (heatSmallPair k j f) x=
      heatConvolution (((k+2:ℕ)/2:ℝ≥0)*heatScale j) f x-
      2*heatConvolution (((k+3:ℕ)/2:ℝ≥0)*heatScale j) f x+
      heatConvolution (((k+4:ℕ)/2:ℝ≥0)*heatScale j) f x:=by
  unfold heatSmallPair heatPairDifference
  change heatConvolution (((0+1:ℕ):ℝ≥0)/2*heatScale j)
      (heatConvolution (((k+1:ℕ):ℝ≥0)/2*heatScale j) f-heatConvolution (((k+2:ℕ):ℝ≥0)/2*heatScale j) f) x-
    heatConvolution (((0+2:ℕ):ℝ≥0)/2*heatScale j)
      (heatConvolution (((k+1:ℕ):ℝ≥0)/2*heatScale j) f-heatConvolution (((k+2:ℕ):ℝ≥0)/2*heatScale j) f) x=_
  rw [heatConvolution_sub_bounded _ (hf.heat _) (hf.heat _),heatConvolution_sub_bounded _ (hf.heat _) (hf.heat _)]
  simp_rw [actual_heat_semigroup _ _ hf.1 hf.2.2.choose_spec.2]
  norm_num
  have e1:(2:ℝ≥0)⁻¹*heatScale j+((k:ℝ≥0)+1)/2*heatScale j=((k:ℝ≥0)+2)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  have e2:(2:ℝ≥0)⁻¹*heatScale j+((k:ℝ≥0)+2)/2*heatScale j=((k:ℝ≥0)+3)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  have e3:heatScale j+((k:ℝ≥0)+1)/2*heatScale j=((k:ℝ≥0)+3)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  have e4:heatScale j+((k:ℝ≥0)+2)/2*heatScale j=((k:ℝ≥0)+4)/2*heatScale j:=by apply NNReal.eq; push_cast; ring
  rw [e1,e2,e3,e4]
  ring

theorem actual_heatDoubleFactor_identity (j:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    heatDoubleFactor j f x=∑k∈Finset.range 29,(doubleHeatCoeff k:ℂ)*heatSmallPair 0 j (heatSmallPair k j f) x:=by
  let a:=fun k:ℕ=>heatConvolution (((k:ℕ)/2:ℝ≥0)*heatScale j) f x
  have he:∀k:ℕ,heatSmallPair 0 j (heatSmallPair k j f) x=a (k+2)-2*a (k+3)+a (k+4):=fun k=>actual_heatSmallPair_twice k j hf x
  simp_rw [he,actual_doubleHeat_coeff_identity]
  unfold a heatDoubleFactor heatDifference
  norm_num
  rw [heatScale_succ_four j,heatScale_succ_four (j+1),heatScale_succ_four j]
  rw [show (8/2:ℝ≥0)=4 by apply NNReal.eq; norm_num,show (32/2:ℝ≥0)=16 by apply NNReal.eq; norm_num]
  ring
end
end R324
