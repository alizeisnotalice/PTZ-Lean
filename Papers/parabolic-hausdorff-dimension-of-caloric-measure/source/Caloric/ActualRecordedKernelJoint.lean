import Caloric.ActualRenewalAggregateCorrection

/-! Actual recorded kernel joint, independent of signed residual construction. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

variable {X Y U V:Type*}[MeasurableSpace X][MeasurableSpace Y]
  [MeasurableSpace U][MeasurableSpace V]

/-- For any retained output and input records, the entire true
joint transport before weighting. The output map is allowed to
record original clocks and actual spatial labels. -/
def actualRecordedKernelJoint (μ:Measure X)(κ:Kernel X Y)
    (L:X×Y→U)(J:X→V):Measure (U×V):=
  Measure.map (fun v=>(L v,J v.1)) (μ⊗ₘκ)

theorem actualRecordedKernelJoint_mono (μ:Measure X)[SFinite μ]
    (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]
    (h:∀x,κ x≤η x)(L:X×Y→U)(J:X→V)(hL:Measurable L)(hJ:Measurable J):
    actualRecordedKernelJoint μ κ L J≤actualRecordedKernelJoint μ η L J:=by
  have hF:Measurable (fun v:X×Y=>(L v,J v.1)):=hL.prodMk (hJ.comp measurable_fst)
  apply Measure.map_mono _ hF
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.compProd_apply hS,Measure.compProd_apply hS]
  exact lintegral_mono (fun x=>Measure.le_iff'.mp (h x) _)

theorem actualRecordedKernelJoint_add (μ:Measure X)[SFinite μ]
    (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]
    (L:X×Y→U)(J:X→V)(hL:Measurable L)(hJ:Measurable J):
    actualRecordedKernelJoint μ (κ+η) L J=
      actualRecordedKernelJoint μ κ L J+actualRecordedKernelJoint μ η L J:=by
  unfold actualRecordedKernelJoint
  have hF:Measurable (fun v:X×Y=>(L v,J v.1)):=hL.prodMk (hJ.comp measurable_fst)
  rw [Measure.compProd_add_right,Measure.map_add _ _ hF]

/-- True joint integral for arbitrary measurable retained records. -/
theorem actualRecordedKernelJoint_test (μ:Measure X)[SFinite μ]
    (κ:Kernel X Y)[IsFiniteKernel κ](L:X×Y→U)(J:X→V)
    (hL:Measurable L)(hJ:Measurable J)(H:U×V→ℝ≥0∞)(hH:Measurable H):
    (∫⁻z,H z∂actualRecordedKernelJoint μ κ L J)=
      ∫⁻x,∫⁻y,H (L (x,y),J x)∂κ x∂μ:=by
  let F:X×Y→U×V:=fun v=>(L v,J v.1)
  have hF:Measurable F:=hL.prodMk (hJ.comp measurable_fst)
  unfold actualRecordedKernelJoint
  rw [lintegral_map hH hF]
  change (∫⁻v,(H∘F) v∂μ⊗ₘκ)=_
  rw [Measure.lintegral_compProd (hH.comp hF)]
  rfl

end Caloric.Actual
