import Caloric.ActualJWInfinitySupport

/-! Finite color classes may be padded by a common tiny physical
disk around the inversion reference. Even when a compact piece
contains zero, the exact original chart law comparison holds:
the finite chart's pole zero is interior, not an exit point, and
its physical inverse is a harmless null singleton. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter Metric Complex MeasureTheory
set_option maxHeartbeats 1200000

theorem jwInfinityChartLaw_zero_null {K:Set ℂ}(hO:IsOpen (jwInfinityChart K)):
    jwInfinityChartLaw K {0}=0:=by
  have hSub:({0}:Set ℂ)⊆(frontier (jwInfinityChart K))ᶜ:=by
    rintro z hz hF
    have Hz:z=0:=hz
    subst z
    rw [frontier,hO.interior_eq] at hF
    exact hF.2 (Or.inl rfl)
  unfold jwInfinityChartLaw
  rw [Measure.map_apply measurable_inv (measurableSet_singleton (0:ℂ))]
  have he:(Inv.inv:ℂ→ℂ) ⁻¹' {0}={0}:=by
    ext z; simp [inv_eq_zero]
  rw [he]
  exact measure_mono_null hSub (jwComplexExit_frontier_full hO
    (show (0:ℂ)∈jwInfinityChart K from Or.inl rfl))

theorem jwInfinityChart_compl_preimage (F:Set ℂ):
    (jwInfinityChart F)ᶜ=(Inv.inv:ℂ→ℂ) ⁻¹' (F\{0}):=by
  ext z
  change ¬(z=0∨z⁻¹∉F) ↔ z⁻¹∈F∧z⁻¹≠0
  rw [not_or]
  constructor
  · exact fun h=>⟨not_not.mp h.2,inv_ne_zero h.1⟩
  · exact fun h=>⟨fun he=>h.2 (by rw [he,inv_zero]),not_not.mpr h.1⟩

theorem jwInfinityChartLaw_compact_piece_le {K F:Set ℂ}
    (hO:IsOpen (jwInfinityChart K))(hF:IsCompact F)(hFK:F⊆K)
    {E:Set ℂ}(hE:MeasurableSet E):
    jwInfinityChartLaw K (E∩F)≤jwInfinityChartLaw F E:=by
  let P:=(jwInfinityChart F)ᶜ
  have hP:IsClosed P:=(jwInfinityChart_open_compact hF).isClosed_compl
  have hSub:P⊆(jwInfinityChart K)ᶜ:=by
    intro z hz hK
    apply hz
    rcases hK with h|h
    · exact Or.inl h
    · exact Or.inr (fun h'=>h (hFK h'))
  let μ:=jwInfinityChartLaw K
  have hae:∀ᵐz∂μ,z∉({0}:Set ℂ):=ae_iff.mpr (by
    simpa using jwInfinityChartLaw_zero_null hO)
  have hEq:μ (E∩F)=μ (E∩(F\{0})):=by
    apply measure_congr
    filter_upwards [hae] with z hz
    simp [hz]
  change μ (E∩F)≤_
  rw [hEq]
  unfold μ jwInfinityChartLaw
  rw [Measure.map_apply measurable_inv (hE.inter (hF.isClosed.measurableSet.diff (measurableSet_singleton (0:ℂ)))),
    Measure.map_apply measurable_inv hE,Set.preimage_inter,←jwInfinityChart_compl_preimage F]
  simpa only [P,compl_compl] using jwComplexExit_subset_first_hit_le hO hP hSub 0 (hE.preimage measurable_inv)

theorem actual_JW_pool_infinity_padded_classes {K:Set ℂ}{I:Type*}[Fintype I]
    (hO:IsOpen (jwInfinityChart K))
    (F:I→Set ℂ)(hF:∀i,IsCompact (F i))(hFK:∀i,F i⊆K)
    (hCover:(Inv.inv:ℂ→ℂ) '' frontier (jwInfinityChart K)⊆⋃i,F i)
    (A:I→Set ℂ)(hA:∀i,MeasurableSet (A i)){s:ℝ}(hs:0<s)
    (c e:I→ℝ≥0∞)(hC:∀i,Caloric.JWFrostman.jwHausdorffContent s (A i)<c i)
    (hE:∀i,jwInfinityChartLaw (F i) (A i)ᶜ≤e i):
    ∃G:Set ℂ,MeasurableSet G∧jwInfinityChartLaw K Gᶜ≤∑i:I,e i∧
      Caloric.JWFrostman.jwHausdorffContent s G≤∑i:I,c i:=by
  exact jw_pool_dominated_classes (jwInfinityChartLaw K) (fun i=>jwInfinityChartLaw (F i)) F
    (fun i=>(hF i).isClosed.measurableSet)
    (measure_mono_null (compl_subset_compl.mpr hCover) (jwInfinityChartLaw_boundary_full hO))
    (fun i E hE=>jwInfinityChartLaw_compact_piece_le hO (hF i) (hFK i) hE)
    A hA hs c e hC hE

end Caloric.Actual
