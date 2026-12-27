import Caloric.ActualJWInfinityPooling

/-! Genuine infinity chart geometry for arbitrary compact sets,
probability for a bounded chart containing zero, and support in
the original compact set. The equilibrium identity is separate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Complex MeasureTheory

theorem jwInfinityChart_open_compact {K:Set ℂ}(hK:IsCompact K):
    IsOpen (jwInfinityChart K):=by
  obtain ⟨R,hR,hBound⟩:=hK.isBounded.exists_pos_norm_lt
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases hz0:z=0
  · subst z
    have hBall:ball (0:ℂ) (1/R)⊆jwInfinityChart K:=by
      intro w hw
      by_cases hw0:w=0
      · exact Or.inl hw0
      · apply Or.inr
        intro hKmem
        have hN:‖w‖<1/R:=by simpa [dist_zero_right] using mem_ball.mp hw
        have hN':0<‖w‖:=norm_pos_iff.mpr hw0
        have hBad:=hBound (w⁻¹) hKmem
        rw [norm_inv,inv_lt_iff_one_lt_mul₀ hN'] at hBad
        have hGood:‖w‖*R<1:=(lt_div_iff₀ hR).mp hN
        nlinarith
    exact Filter.mem_of_superset (ball_mem_nhds _ (one_div_pos.mpr hR)) hBall
  · have hzK:z⁻¹∉K:=hz.resolve_left hz0
    have hC:ContinuousAt (Inv.inv:ℂ→ℂ) z:=continuousAt_inv₀ hz0
    exact Filter.mem_of_superset (hC.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK))
      (fun w hw=>Or.inr hw)

theorem jwInfinityChart_bounded_of_inner_ball {K:Set ℂ}{r:ℝ}(hr:0<r)
    (hBall:ball 0 r⊆K):Bornology.IsBounded (jwInfinityChart K):=by
  apply (isBounded_closedBall (x:=(0:ℂ)) (r:=1/r)).subset
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  have hz0:z≠0:=by
    intro he
    rw [he,norm_zero] at h
    linarith [one_div_pos.mpr hr]
  have hzK:z⁻¹∉K:=hz.resolve_left hz0
  apply hzK
  apply hBall
  rw [mem_ball,dist_zero_right,norm_inv,inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr hz0)]
  have hh:1<‖z‖*r:=(div_lt_iff₀ hr).mp h
  simpa [mul_comm] using hh

theorem jwInfinityChartLaw_probability {K:Set ℂ}
    (hO:IsOpen (jwInfinityChart K))(hB:Bornology.IsBounded (jwInfinityChart K)):
    IsProbabilityMeasure (jwInfinityChartLaw K):=by
  let D:=jwInfinityChart K
  haveI:IsProbabilityMeasure (harmonicMeasure (diskCoordinate ⁻¹' D) (diskCoordinate.symm 0)):=
    ellipticMeasure_probability_all (by norm_num) (hO.preimage diskCoordinate.continuous)
      (complexChart_bounded hB) _
  have hMap:IsProbabilityMeasure (jwComplexExit D 0):=by
    unfold jwComplexExit
    exact (Measure.isProbabilityMeasure_map_iff diskCoordinate.continuous.measurable.aemeasurable).2 inferInstance
  letI:=hMap
  unfold jwInfinityChartLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance

theorem jwInfinityChart_boundary_image_subset {K:Set ℂ}(hO:IsOpen (jwInfinityChart K)):
    (Inv.inv:ℂ→ℂ) '' frontier (jwInfinityChart K)⊆K:=by
  rintro w ⟨z,hz,rfl⟩
  have hNE:z∉jwInfinityChart K:=by
    rw [frontier,hO.interior_eq] at hz
    exact hz.2
  by_contra hk
  exact hNE (Or.inr hk)

theorem jwInfinityChartLaw_supported {K:Set ℂ}(hO:IsOpen (jwInfinityChart K)):
    jwInfinityChartLaw K Kᶜ=0:=
  measure_mono_null (compl_subset_compl.mpr (jwInfinityChart_boundary_image_subset hO))
    (jwInfinityChartLaw_boundary_full hO)

end Caloric.Actual
