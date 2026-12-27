import Caloric.ActualJWInfinityPerron
import Caloric.ActualJWFiniteContentPooling

/-! Actual finite compact class split at infinity. At the original
finite coordinate z=0, the complement of each nonzero compact
physical piece is the complement of its genuine compact inverse
image. Pathwise first-hit inclusion gives the original measure
domination. In particular this does not assume equilibrium identity
or Brownian conformal invariance at an explosion time. Source-only. -/
noncomputable section
namespace Caloric.Actual
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
open Set Filter Metric Complex MeasureTheory
set_option maxHeartbeats 1500000

theorem jw_complex_inv_image_eq_preimage (F:Set ℂ):
    (Inv.inv:ℂ→ℂ) '' F=(Inv.inv:ℂ→ℂ) ⁻¹' F:=by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa only [mem_preimage,inv_inv] using hw
  · intro hz
    exact ⟨z⁻¹,hz,inv_inv z⟩

theorem jwInfinityChart_compl_inverse_image {F:Set ℂ}(h0:0∉F):
    jwInfinityChart F=((Inv.inv:ℂ→ℂ) '' F)ᶜ:=by
  rw [jw_complex_inv_image_eq_preimage]
  ext z
  change (z=0∨z⁻¹∉F)↔z⁻¹∉F
  constructor
  · rintro (h|h)
    · rw [h,inv_zero]
      exact h0
    · exact h
  · exact Or.inr

theorem jw_inverse_compact {F:Set ℂ}(hF:IsCompact F)(h0:0∉F):
    IsCompact ((Inv.inv:ℂ→ℂ) '' F):=
  hF.image_of_continuousOn (fun z hz=>
    (continuousAt_inv₀ (fun h=>h0 (h ▸ hz))).continuousWithinAt)

theorem jwInfinityChart_open_of_avoids_zero {F:Set ℂ}(hF:IsCompact F)(h0:0∉F):
    IsOpen (jwInfinityChart F):=by
  rw [jwInfinityChart_compl_inverse_image h0]
  exact (jw_inverse_compact hF h0).isClosed.isOpen_compl

theorem jwComplexExit_subset_first_hit_le {D F:Set ℂ}
    (hD:IsOpen D)(hF:IsClosed F)(hSub:F⊆Dᶜ)(x:ℂ)
    {E:Set ℂ}(hE:MeasurableSet E):
    jwComplexExit D x (E∩F)≤jwComplexExit Fᶜ x E:=by
  let A:=diskCoordinate ⁻¹' D
  let P:=diskCoordinate ⁻¹' F
  have hA:IsOpen A:=hD.preimage diskCoordinate.continuous
  have hP:IsClosed P:=hF.preimage diskCoordinate.continuous
  have hAP:P⊆Aᶜ:=fun y hy=>hSub hy
  unfold jwComplexExit
  rw [Measure.map_apply diskCoordinate.continuous.measurable (hE.inter hF.measurableSet),
      Measure.map_apply diskCoordinate.continuous.measurable hE,Set.preimage_inter,Set.preimage_compl]
  exact harmonicMeasure_subset_first_hit_le hA hP hAP (diskCoordinate.symm x)
    (hE.preimage diskCoordinate.continuous.measurable)

theorem jwInfinityChartLaw_subset_first_hit_le {K F:Set ℂ}
    (hO:IsOpen (jwInfinityChart K))(hF:IsCompact F)(h0:0∉F)(hFK:F⊆K)
    {E:Set ℂ}(hE:MeasurableSet E):
    jwInfinityChartLaw K (E∩F)≤jwInfinityChartLaw F E:=by
  let P:=(Inv.inv:ℂ→ℂ) '' F
  have hP:IsClosed P:=(jw_inverse_compact hF h0).isClosed
  have hSub:P⊆(jwInfinityChart K)ᶜ:=by
    rintro w ⟨z,hz,rfl⟩
    rintro (hw|hw)
    · exact inv_ne_zero (fun h=>h0 (h ▸ hz)) hw
    · exact hw (by simpa only [inv_inv] using hFK hz)
  unfold jwInfinityChartLaw
  rw [Measure.map_apply measurable_inv (hE.inter hF.isClosed.measurableSet),
      Measure.map_apply measurable_inv hE,Set.preimage_inter,
      ←jw_complex_inv_image_eq_preimage F,jwInfinityChart_compl_inverse_image h0]
  exact jwComplexExit_subset_first_hit_le hO hP hSub 0 (hE.preimage measurable_inv)

theorem jwInfinityChartLaw_boundary_full {K:Set ℂ}(hO:IsOpen (jwInfinityChart K)):
    jwInfinityChartLaw K (((Inv.inv:ℂ→ℂ) '' frontier (jwInfinityChart K))ᶜ)=0:=by
  have hF:MeasurableSet (((Inv.inv:ℂ→ℂ) '' frontier (jwInfinityChart K))ᶜ):=by
    rw [jw_complex_inv_image_eq_preimage]
    exact (isClosed_frontier.measurableSet.preimage measurable_inv).compl
  unfold jwInfinityChartLaw
  rw [Measure.map_apply measurable_inv hF,Set.preimage_compl,
    jw_complex_inv_image_eq_preimage]
  have hEq:(Inv.inv:ℂ→ℂ) ⁻¹' ((Inv.inv:ℂ→ℂ) ⁻¹' frontier (jwInfinityChart K))=
      frontier (jwInfinityChart K):=by
    ext z
    simp only [mem_preimage,inv_inv]
  rw [hEq]
  exact jwComplexExit_frontier_full hO (show (0:ℂ)∈jwInfinityChart K from Or.inl rfl)

/-- Exact finite color pooling of genuine infinity-chart measures.
The chart boundary image, rather than an arbitrary abstract exterior
boundary, is covered by the actual compact pieces. All pieces avoid
the chosen inversion pole. Local dimension/content conclusions are
not supplied here. -/
theorem actual_JW_pool_infinity_closed_classes {K:Set ℂ}{I:Type*}[Fintype I]
    (hO:IsOpen (jwInfinityChart K))
    (F:I→Set ℂ)(hF:∀i,IsCompact (F i))(h0:∀i,0∉F i)(hFK:∀i,F i⊆K)
    (hCover:(Inv.inv:ℂ→ℂ) '' frontier (jwInfinityChart K)⊆⋃i,F i)
    (A:I→Set ℂ)(hA:∀i,MeasurableSet (A i)){s:ℝ}(hs:0<s)
    (c e:I→ℝ≥0∞)(hC:∀i,Caloric.JWFrostman.jwHausdorffContent s (A i)<c i)
    (hE:∀i,jwInfinityChartLaw (F i) (A i)ᶜ≤e i):
    ∃G:Set ℂ,MeasurableSet G∧jwInfinityChartLaw K Gᶜ≤∑i:I,e i∧
      Caloric.JWFrostman.jwHausdorffContent s G≤∑i:I,c i:=by
  exact jw_pool_dominated_classes (jwInfinityChartLaw K) (fun i=>jwInfinityChartLaw (F i)) F
    (fun i=>(hF i).isClosed.measurableSet)
    (measure_mono_null (compl_subset_compl.mpr hCover) (jwInfinityChartLaw_boundary_full hO))
    (fun i E hE=>jwInfinityChartLaw_subset_first_hit_le hO (hF i) (h0 i) (hFK i) hE)
    A hA hs c e hC hE

end Caloric.Actual
