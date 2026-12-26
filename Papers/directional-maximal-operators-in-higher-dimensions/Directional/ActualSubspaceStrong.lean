import Directional.ActualAxisRescale
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000
variable {d m:ℕ}

lemma actual_lineAverage_affine_image (A:EVec m→ₗ[ℝ]EVec d)
    (f:EVec d→ℝ≥0∞)(z:EVec d)(x u:EVec m)(t:ℝ):
    lineAverage f (A x+z) (A u) t=lineAverage (fun y=>f (A y+z)) x u t:=by
  unfold lineAverage
  congr 1
  apply lintegral_congr
  intro s
  congr 1
  rw [map_add,map_smul]
  abel

lemma actual_lineMax_affine_image (A:EVec m→ₗ[ℝ]EVec d)
    (f:EVec d→ℝ≥0∞)(z:EVec d)(x:EVec m)(S:Set (EVec m)):
    lineMax (A '' S) f (A x+z)=lineMax S (fun y=>f (A y+z)) x:=by
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    obtain ⟨v,hv,he⟩:=u.property
    rw [←he,actual_lineAverage_affine_image]
    exact lineAverage_le _ _ _ hv t.property
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    rw [←actual_lineAverage_affine_image]
    have hm:A u.val∈(A '' S):=⟨u.val,u.property,rfl⟩
    exact lineAverage_le _ _ _ hm t.property

/-- True disintegration along the range of an injective linear map
gives the same strong constant in every containing Euclidean ambient
space, independent of angles or conditioning. -/
theorem actual_strong_line_linear_image (A:EVec m→ₗ[ℝ]EVec d)
    (hA:Function.Injective A)(S:Set (EVec m))(hS:S.Countable)
    {p C:ℝ}(hp:1<p)(hC:1≤C)
    (hs:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (lineMax (A '' S)) volume p C:=by
  classical
  intro f hf hfE
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hImg:(A '' S).Countable:=hS.image A
  have hfg:lineMax (A '' S) f=ᵐ[volume]lineMax (A '' S) g:=
    actual_countable_axis_ae_invariant volume hImg hf.ae_eq_mk
  have hMg:Measurable (lineMax (A '' S) g):=actual_lineMax_countable_measurable _ hImg hg
  refine ⟨hMg.aemeasurable.congr hfg.symm,?_⟩
  have hMenergy:(∫⁻ x,lineMax (A '' S) f x^p)=(∫⁻ x,lineMax (A '' S) g x^p):=
    lintegral_congr_ae (hfg.fun_comp (fun x=>x^p))
  have hFenergy:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=
    lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun x=>x^p))
  rw [hMenergy,hFenergy]
  let P:=LinearMap.range A
  let Q:=Pᗮ
  let B:EVec m≃ₗ[ℝ]P:=LinearEquiv.ofInjective A hA
  let T:(EVec m×Q)≃ₗ[ℝ]EVec d:=(LinearEquiv.prodCongr B (LinearEquiv.refl ℝ Q)).trans
    (P.prodEquivOfIsCompl Q Submodule.isCompl_orthogonal_of_completeSpace)
  have hT:∀ y:EVec m,∀ z:Q,T (y,z)=A y+z.val:=fun _ _=>rfl
  let L:=T.symm.toContinuousLinearEquiv
  let e:=L.toHomeomorph.toMeasurableEquiv
  let ν:Measure Q:=Measure.addHaar
  let ρ:Measure (EVec m×Q):=volume.prod ν
  letI :ν.IsAddHaarMeasure:=by dsimp [ν];infer_instance
  letI :ρ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let μ':Measure (EVec m×Q):=volume.map L
  letI :μ'.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L volume
  let c:=Measure.addHaarScalarFactor μ' ρ
  have he:μ'=c•ρ:=Measure.isAddLeftInvariant_eq_smul μ' ρ
  let G:EVec m×Q→ℝ≥0∞:=fun z=>g (T z)
  let M:EVec m×Q→ℝ≥0∞:=fun z=>lineMax (A '' S) g (T z)
  have hG:Measurable G:=hg.comp T.toContinuousLinearEquiv.continuous.measurable
  have hM:Measurable M:=hMg.comp T.toContinuousLinearEquiv.continuous.measurable
  have hMeq:∀ y:EVec m,∀ z:Q,M (y,z)=lineMax S (fun x=>G (x,z)) y:=by
    intro y z
    unfold M
    rw [hT,actual_lineMax_affine_image]
    rfl
  let K:=ENNReal.ofReal (C^p)
  have hK:0<K:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hC) _)
  have hSlice:∀ z:Q,(∫⁻ y,M (y,z)^p)≤K*(∫⁻ y,G (y,z)^p):=by
    intro z
    by_cases hGfin:(∫⁻ y,G (y,z)^p)=⊤
    · rw [hGfin,ENNReal.mul_top]
      exact le_top
      exact hK.ne'
    · have hSmeas:Measurable (fun y=>G (y,z)):=hG.comp (measurable_id.prodMk measurable_const)
      simp_rw [hMeq]
      exact (hs _ hSmeas.aemeasurable hGfin).2
  have hE:(∫⁻ z,M z^p ∂ρ)≤K*(∫⁻ z,G z^p ∂ρ):=by
    have hm1:Measurable (fun z=>M z^p):=ENNReal.continuous_rpow_const.measurable.comp hM
    have hm2:Measurable (fun z=>G z^p):=ENNReal.continuous_rpow_const.measurable.comp hG
    rw [show ρ=volume.prod ν from rfl,lintegral_prod_symm' _ hm1,
      lintegral_prod_symm' _ hm2,←lintegral_const_mul' _ _]
    · exact lintegral_mono hSlice
    · exact ENNReal.ofReal_ne_top
  have hTransport (f0:EVec d→ℝ≥0∞):(∫⁻ x,f0 x)=(c:ℝ≥0∞)*(∫⁻ z,f0 (T z) ∂ρ):=by
    have H:=e.measurableEmbedding.lintegral_map (μ:=volume) (fun z=>f0 (T z))
    change (∫⁻ z,f0 (T z) ∂μ')=(∫⁻ x,f0 (T (T.symm x))) at H
    rw [he,lintegral_smul_measure] at H
    simpa only [LinearEquiv.apply_symm_apply] using H.symm
  rw [hTransport (fun x=>lineMax (A '' S) g x^p),hTransport (fun x=>g x^p)]
  change (c:ℝ≥0∞)*(∫⁻ z,M z^p ∂ρ)≤K*((c:ℝ≥0∞)*(∫⁻ z,G z^p ∂ρ))
  rw [←mul_assoc,mul_comm K (c:ℝ≥0∞),mul_assoc]
  exact mul_le_mul_left' hE _
end
end Directional
