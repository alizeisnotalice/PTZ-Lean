import Caloric.ActualJWInversionPerronCovariance

/-! Equality of true finite spatial exit measures under nonsingular
inversion on bounded charts, derived from exact analytic PWB
covariance and actual bounded resolutivity. All finite measure
identification is against bounded continuous tests.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex
set_option maxHeartbeats 1200000

theorem jwComplexExit_bounded_probability {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(z:ℂ):
    IsProbabilityMeasure (jwComplexExit D z):=by
  haveI:IsProbabilityMeasure (harmonicMeasure (diskCoordinate ⁻¹' D) (diskCoordinate.symm z)):=
    ellipticMeasure_probability_all (by norm_num) (hD.preimage diskCoordinate.continuous)
      (complexChart_bounded hB) _
  unfold jwComplexExit
  exact (Measure.isProbabilityMeasure_map_iff diskCoordinate.continuous.measurable.aemeasurable).2 inferInstance

theorem jwComplexExit_inversion_actual {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(h0:0∉closure D){z:ℂ}(hz:z∈D):
    Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit D z)=
      jwComplexExit (jwPuncturedInverse D) z⁻¹:=by
  let E:=jwPuncturedInverse D
  have hE:IsOpen E:=jw_inverse_open hD
  have hEB:Bornology.IsBounded E:=jw_inverse_bounded hB h0
  have hz0:z≠0:=fun he=>h0 (he ▸ subset_closure hz)
  have hzE:z⁻¹∈E:=⟨inv_ne_zero hz0,by simpa using hz⟩
  letI:=jwComplexExit_bounded_probability hD hB z
  letI:=jwComplexExit_bounded_probability hE hEB z⁻¹
  haveI:IsFiniteMeasure (Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit D z)):=inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hK:IsCompact (frontier D):=
    (isCompact_iff_isClosed_bounded).2 ⟨isClosed_frontier,hB.closure.subset frontier_subset_closure⟩
  have hC:ContinuousOn (fun w:ℂ=>f w⁻¹) (frontier D):=
    fun w hw=>(f.continuous.continuousAt.comp
      (continuousAt_inv₀ (fun he=>h0 (he ▸ frontier_subset_closure hw)))).continuousWithinAt
  obtain ⟨g,hg⟩:=ellipticContinuousOn_compact_extend hK hC
  have hEq:EqOn g (fun w:ℂ=>f w⁻¹) (frontier D):=hg
  have hEq':EqOn (g∘Inv.inv) f (frontier E):=by
    intro w hw
    have hW:w⁻¹∈frontier D:=by
      change w∈frontier (jwPuncturedInverse D) at hw
      rw [jw_inverse_frontier hD hB h0,jw_complex_inv_image_eq_preimage] at hw
      exact hw
    simpa only [Function.comp_apply,inv_inv] using hg _ hW
  have hP:=jwPerronUpper_inversion hD hB h0 g z
  rw [jw_complexPerronUpper_frontier_congr hEq'] at hP
  rw [(actual_complex_PWB_resolutive hD hB g hz).1,
    (actual_complex_PWB_resolutive hE hEB f hzE).1] at hP
  have hI:=EReal.coe_eq_coe_iff.mp hP
  change (∫w,g w∂jwComplexExit D z)=∫w,f w∂jwComplexExit E z⁻¹ at hI
  rw [integral_map measurable_inv.aemeasurable f.continuous.measurable.aestronglyMeasurable,←hI]
  apply integral_congr_ae
  filter_upwards [ae_iff.mpr (jwComplexExit_frontier_full hD hz)] with w hw
  exact (hEq hw).symm

end Caloric.Actual
