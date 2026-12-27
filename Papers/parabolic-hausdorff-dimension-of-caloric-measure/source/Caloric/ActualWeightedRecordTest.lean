import Caloric.ActualRecordedKernelJoint

/-! Testing the true output marginal of a weighted recorded joint.
The weight never uses newly sampled state or future clock. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function

variable {X Y U V:Type*}[MeasurableSpace X][MeasurableSpace Y]
  [MeasurableSpace U][MeasurableSpace V]

theorem actualWeightedRecordTest (μ:Measure X)[SFinite μ]
    (κ:Kernel X Y)[IsFiniteKernel κ](L:X×Y→U)(J:X→V)
    (hL:Measurable L)(hJ:Measurable J)
    (f:V→ℝ≥0∞)(hf:Measurable f)(H:U→ℝ≥0∞)(hH:Measurable H):
    (∫⁻v,H v∂Measure.map Prod.fst ((actualRecordedKernelJoint μ κ L J).withDensity (f∘Prod.snd)))=
      ∫⁻x,f (J x)*(∫⁻y,H (L (x,y))∂κ x)∂μ:=by
  rw [lintegral_map hH measurable_fst]
  change (∫⁻z,(H∘Prod.fst) z∂(actualRecordedKernelJoint μ κ L J).withDensity (f∘Prod.snd))=_
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp measurable_snd) (hH.comp measurable_fst)]
  let Q:U×V→ℝ≥0∞:=fun z=>f z.2*H z.1
  have hQ:Measurable Q:=(hf.comp measurable_snd).mul (hH.comp measurable_fst)
  change (∫⁻z,Q z∂actualRecordedKernelJoint μ κ L J)=_
  rw [actualRecordedKernelJoint_test μ κ L J hL hJ Q hQ]
  apply lintegral_congr
  intro x
  have h:Measurable (fun y:Y=>H (L (x,y))):=hH.comp (hL.comp (measurable_const.prodMk measurable_id))
  change (∫⁻y,f (J x)*H (L (x,y))∂κ x)=_
  exact lintegral_const_mul (f (J x)) h

end Caloric.Actual
