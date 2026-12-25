import R136.BVProjectionNull
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual variation is absolutely continuous with respect to codimension-one
Hausdorff measure, proved without invoking any BV structure theorem. -/
theorem actualBV_mass_ac_hausdorff {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):G.mass≪μH[(n:ℝ)]:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  intro A hA
  let B:=toMeasurable (μH[(n:ℝ)]) A
  have hB:MeasurableSet B:=measurableSet_toMeasurable _ _
  have hB0:μH[(n:ℝ)] B=0:=by rw [measure_toMeasurable,hA]
  suffices h0:G.mass B=0 from measure_mono_null (subset_toMeasurable _ _) h0
  by_contra h
  obtain ⟨K,hKB,hK,hKG⟩:=hB.exists_lt_isCompact (zero_lt_iff.mpr h)
  have hKH:μH[(n:ℝ)] K=0:=measure_mono_null hKB hB0
  have hCoord(i:Fin (n+1)):∀ᵐ x ∂G.mass.restrict K,G.polar x i=0:=by
    let S:=dropCoord i '' K
    have hS:IsCompact S:=hK.image (dropCoord i).continuous
    have hS0:volume S=0:=dropCoord_Hausdorff_null i hKH
    have H:=actualBV_directional_projection_null hu G i S hS hS0
    have hsub:K⊆dropCoord i ⁻¹' S:=fun x hx=>Set.mem_image_of_mem _ hx
    exact ae_mono (Measure.restrict_mono hsub (le_refl _)) H
  have hAll:∀ᵐ x ∂G.mass.restrict K,∀ i:Fin (n+1),G.polar x i=0:=
    ae_all_iff.mpr hCoord
  have H:∀ᵐ x ∂G.mass.restrict K,G.polar x=0:=hAll.mono (fun x hx=>by ext i;exact hx i)
  letI:NeBot (ae (G.mass.restrict K)):=measure_restrict_neBot G.mass hKG
  obtain ⟨x,hx,hxu⟩:=(H.and (ae_restrict_of_ae G.polar_unit)).exists
  rw [hx,norm_zero] at hxu
  norm_num at hxu

end
end R136
