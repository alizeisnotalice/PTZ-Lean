import Directional.ActualAxisAE
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {V W:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

theorem actual_lineAverage_conjugation (T:V≃ₗ[ℝ]W) (f:W→ℝ≥0∞) (x u:V) (t:ℝ):
    lineAverage (f∘T) x u t=lineAverage f (T x) (T u) t:=by
  unfold lineAverage
  simp only [Function.comp_apply,map_add,map_smul]

theorem actual_lineMax_conjugation (T:V≃ₗ[ℝ]W) (S:Set V) (f:W→ℝ≥0∞) (x:V):
    lineMax S (f∘T) x=lineMax (T '' S) f (T x):=by
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    rw [actual_lineAverage_conjugation]
    have hmem:T u.val∈Set.image (fun v=>T v) S:=⟨u.val,u.property,rfl⟩
    exact lineAverage_le _ _ _ hmem t.property
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    obtain ⟨v,hv,he⟩:=u.property
    rw [←he,←actual_lineAverage_conjugation]
    exact lineAverage_le _ _ _ hv t.property

/-- Under a general invertible linear coordinate change, the exact
centered line maximal energy inequality holds with precisely the same
constant; changes of Haar normalization cancel. -/
theorem actual_strong_line_conjugation
    (T:V≃ₗ[ℝ]W) (S:Set V) (μ:Measure V) (ν:Measure W)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {p C:ℝ}
    (h:StrongEnergy (lineMax (T '' S)) ν p C):
    StrongEnergy (lineMax S) μ p C:=by
  intro f hf hfE
  let L:=T.toContinuousLinearEquiv
  let e:=L.toHomeomorph.toMeasurableEquiv
  let ρ:Measure W:=μ.map L
  letI :ρ.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L μ
  let c:=Measure.addHaarScalarFactor ρ ν
  have hc:0<c:=Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ρ ν
  have he:ρ=c•ν:=Measure.isAddLeftInvariant_eq_smul ρ ν
  let F:W→ℝ≥0∞:=fun y=>f (T.symm y)
  have hF':AEMeasurable F ρ:=by
    let G:W→ℝ≥0∞:=fun y=>hf.mk f (T.symm y)
    refine ⟨G,hf.measurable_mk.comp L.symm.continuous.measurable,?_⟩
    apply e.measurableEmbedding.ae_map_iff.mpr
    change ∀ᵐ x ∂μ,f (T.symm (T x))=hf.mk f (T.symm (T x))
    simpa only [LinearEquiv.symm_apply_apply] using hf.ae_eq_mk
  have hF:AEMeasurable F ν:=by
    rw [he] at hF'
    exact (aemeasurable_smul_measure_iff (ENNReal.coe_ne_zero.mpr hc.ne')).mp hF'
  have hI (g:W→ℝ≥0∞):(∫⁻ y,g (T y) ∂μ)=(c:ℝ≥0∞)*(∫⁻ z,g z ∂ν):=by
    have H:=e.measurableEmbedding.lintegral_map (μ:=μ) g
    change (∫⁻ z,g z ∂ρ)=(∫⁻ y,g (T y) ∂μ) at H
    rw [he,lintegral_smul_measure] at H
    exact H.symm
  have hInt:(∫⁻ x,f x^p ∂μ)=(c:ℝ≥0∞)*(∫⁻ z,F z^p ∂ν):=by
    simpa only [F,LinearEquiv.symm_apply_apply] using (hI (fun z=>F z^p))
  have hFE:(∫⁻ z,F z^p ∂ν)≠⊤:=by
    intro hn
    apply hfE
    rw [hInt,hn,ENNReal.mul_top]
    exact ENNReal.coe_ne_zero.mpr hc.ne'
  obtain ⟨hM,hME⟩:=h F hF hFE
  let M:=lineMax (T '' S) F
  have hMF:lineMax S f=M∘T:=by
    have hId:F∘T=f:=funext (fun x=>by simp [F])
    funext x
    rw [←hId,actual_lineMax_conjugation]
    rfl
  have hMρ:AEMeasurable M ρ:=by
    rw [he];exact (aemeasurable_smul_measure_iff (ENNReal.coe_ne_zero.mpr hc.ne')).mpr hM
  refine ⟨?_,?_⟩
  · rw [hMF]
    exact hMρ.comp_measurable L.continuous.measurable
  · have hMI:(∫⁻ x,lineMax S f x^p ∂μ)=(c:ℝ≥0∞)*(∫⁻ z,M z^p ∂ν):=by
      simpa only [hMF,Function.comp_apply] using hI (fun z=>M z^p)
    rw [hMI,hInt]
    let A:=ENNReal.ofReal (C^p)
    change (c:ℝ≥0∞)*(∫⁻ z,M z^p ∂ν) ≤ A*((c:ℝ≥0∞)*(∫⁻ z,F z^p ∂ν))
    rw [←mul_assoc,mul_comm A (c:ℝ≥0∞),mul_assoc]
    exact mul_le_mul_left' hME _
end
end Directional
