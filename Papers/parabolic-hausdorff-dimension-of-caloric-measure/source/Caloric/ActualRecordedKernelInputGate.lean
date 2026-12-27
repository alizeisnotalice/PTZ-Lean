import Caloric.ActualRecordedKernelJoint

/-! Generic actual gate measured on the retained original input
variables, possibly read from the output clock record. Its
restriction commutes with the actual joint transport, provided
the gate is visibly independent of the newly sampled output.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000
variable {X Y U V:Type*}[MeasurableSpace X][MeasurableSpace Y]
  [MeasurableSpace U][MeasurableSpace V]

theorem actualCompProd_input_restrict (μ:Measure X)[SFinite μ](κ:Kernel X Y)[IsFiniteKernel κ]
    {E:Set X}(hE:MeasurableSet E):
    (μ⊗ₘκ).restrict (E×ˢ(univ:Set Y))=(μ.restrict E)⊗ₘκ:=by
  ext S hS
  rw [Measure.restrict_apply hS,Measure.compProd_apply (hS.inter (hE.prod MeasurableSet.univ)),
    Measure.compProd_apply hS,←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈E
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp [hx]
  · rw [indicator_of_notMem hx]
    have hs:Prod.mk x ⁻¹' (S∩(E×ˢ(univ:Set Y)))=∅:=by ext y;simp [hx]
    rw [hs,measure_empty]

theorem actualRecordedKernelJoint_input_restrict (μ:Measure X)[SFinite μ](κ:Kernel X Y)[IsFiniteKernel κ]
    (L:X×Y→U)(J:X→V)(hL:Measurable L)(hJ:Measurable J)
    {E:Set X}(hE:MeasurableSet E){A:Set (U×V)}(hA:MeasurableSet A)
    (hGate:∀x y,(L (x,y),J x)∈A↔x∈E):
    (actualRecordedKernelJoint μ κ L J).restrict A=actualRecordedKernelJoint (μ.restrict E) κ L J:=by
  let F:X×Y→U×V:=fun v=>(L v,J v.1)
  have hF:Measurable F:=hL.prodMk (hJ.comp measurable_fst)
  have hPre:F ⁻¹' A=E×ˢ(univ:Set Y):=by
    ext v
    exact (hGate v.1 v.2).trans (by simp)
  unfold actualRecordedKernelJoint
  change (Measure.map F (μ⊗ₘκ)).restrict A=Measure.map F ((μ.restrict E)⊗ₘκ)
  rw [Measure.restrict_map hF hA,hPre,actualCompProd_input_restrict μ κ hE]

end Caloric.Actual
