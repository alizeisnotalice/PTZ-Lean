import Caloric.ActualRenewalSiblingRecords
import Caloric.ActualRenewalProjectedLiveTailL7

/-! Product/count phase shuffle with exactly one physical
Lebesgue Jacobian. No probability scaling from the label or old
clock, and the new phase really remains integrated. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

theorem actual_pair_time_denormalize_lintegral {d:ℝ≥0}(hd:0<d)
    (F:ℝ×Bool→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂(volume:Measure ℝ).prod (Measure.count:Measure Bool))=
      (d:ℝ≥0∞)*∫⁻v,F ((d:ℝ)*v.1,v.2)∂(volume:Measure ℝ).prod (Measure.count:Measure Bool):=by
  have hT:Measurable (fun v:ℝ×Bool=>F ((d:ℝ)*v.1,v.2)):=
    hF.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod_symm' _ hF,lintegral_prod_symm' _ hT,lintegral_count,lintegral_count]
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  exact actual_time_denormalize_integral hd _ (hF.comp (measurable_id.prodMk measurable_const))

/-- One external old-data block remains after removing the time
scale; it may contain a large finite parent count and all older
physical clocks, with no factor in the resulting estimate. -/
theorem actual_pair_phase_scale_block {A W:Type*}[MeasurableSpace A][MeasurableSpace W]
    (μ:Measure A)[SigmaFinite μ](τ:Measure W)[SigmaFinite τ]
    {d:ℝ≥0}(hd:0<d)
    (F:(A×W)×(ℝ×Bool)→ℝ≥0∞)(hF:Measurable F):
    (∫⁻z,F z∂(μ.prod τ).prod ((volume:Measure ℝ).prod (Measure.count:Measure Bool)))=
      (d:ℝ≥0∞)*∫⁻a,∫⁻v,∫⁻w,F ((a,w),((d:ℝ)*v.1,v.2))∂τ
        ∂(volume:Measure ℝ).prod (Measure.count:Measure Bool)∂μ:=by
  let V:Measure (ℝ×Bool):=(volume:Measure ℝ).prod Measure.count
  let e:((A×W)×(ℝ×Bool))≃ᵐA×(W×(ℝ×Bool)):=MeasurableEquiv.prodAssoc
  let Q:A×(W×(ℝ×Bool))→ℝ≥0∞:=fun z=>F ((z.1,z.2.1),z.2.2)
  have he:MeasurePreserving e ((μ.prod τ).prod V) (μ.prod (τ.prod V)):=
    measurePreserving_prodAssoc μ τ V
  have hQ:Measurable Q:=hF.comp e.symm.measurable
  let T:A×((ℝ×Bool)×W)→ℝ≥0∞:=fun z=>F ((z.1,z.2.2),((d:ℝ)*z.2.1.1,z.2.1.2))
  have hT:Measurable T:=hF.comp ((measurable_fst.prodMk measurable_snd.snd).prodMk
    ((measurable_const.mul measurable_snd.fst.fst).prodMk measurable_snd.fst.snd))
  have hInt:=actual_nested_measurable V τ T hT
  calc
    _=∫⁻z,Q z∂μ.prod (τ.prod V):=by rw [←he.map_eq,lintegral_map hQ he.measurable];rfl
    _=∫⁻a,∫⁻v,∫⁻w,F ((a,w),v)∂τ∂V∂μ:=by
      rw [lintegral_prod _ hQ.aemeasurable]
      apply lintegral_congr
      intro a
      let X:W×(ℝ×Bool)→ℝ≥0∞:=fun v=>F ((a,v.1),v.2)
      have hX:Measurable X:=hQ.comp (measurable_const.prodMk measurable_id)
      exact lintegral_prod_symm' X hX
    _=∫⁻a,(d:ℝ≥0∞)*(∫⁻v,∫⁻w,F ((a,w),((d:ℝ)*v.1,v.2))∂τ∂V)∂μ:=by
      apply lintegral_congr
      intro a
      let X:(ℝ×Bool)×W→ℝ≥0∞:=fun v=>F ((a,v.2),v.1)
      have hX:Measurable X:=hF.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
      exact actual_pair_time_denormalize_lintegral hd _ hX.lintegral_prod_right'
    _=_:=lintegral_const_mul _ hInt

end Caloric.Actual
