import Caloric.ActualRecordedKernelJoint
import Caloric.ActualKernelTVBind

/-! True positive variation joint of a physical comparison. The
pointwise signed residual is realized by two genuine measurable
finite residual kernels. Retaining the original input datum and
clock realization allows the same positive joint to receive both
adapted interpolation powers. In particular finite weighted TV
bounds are not silently replaced by pointwise density bounds.
Source-only until primary ActualKernelTVBind is verified. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

variable {X Y U V:Type*}[MeasurableSpace X][MeasurableSpace Y]
  [MeasurableSpace U][MeasurableSpace V]
  [MeasurableEq Y][MeasurableSpace.CountablyGenerated Y]

def actualVariationKernel (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]:Kernel X Y:=
  actualResidualKernel κ η+actualResidualKernel η κ

instance (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]:
    IsFiniteKernel (actualVariationKernel κ η):=by unfold actualVariationKernel;infer_instance

theorem actualVariationKernel_mass (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η](x:X):
    actualVariationKernel κ η x univ=signedMeasureTV (κ x) (η x):=by
  unfold actualVariationKernel
  rw [Kernel.add_apply,Measure.add_apply,actualResidualKernel_apply,actualResidualKernel_apply,
    actual_signed_tv_residual]

theorem actualVariationKernel_le (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η](x:X):
    actualVariationKernel κ η x≤(κ+η) x:=by
  rw [actualVariationKernel,Kernel.add_apply,Kernel.add_apply,
    actualResidualKernel_apply,actualResidualKernel_apply]
  exact add_le_add (fun s=>Measure.sub_le s) (fun s=>Measure.sub_le s)

theorem actualVariationKernel_domination (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η](x:X):
    κ x≤(η+actualVariationKernel κ η) x:=by
  obtain ⟨hκ,hη⟩:=genuine_common_part_decomposition (κ x) (η x)
  have hC:commonCouplingPart (κ x) (η x)≤η x:=by
    calc
      _≤commonCouplingPart (κ x) (η x)+(η x-κ x):=Measure.le_add_right (le_rfl : commonCouplingPart (κ x) (η x)≤commonCouplingPart (κ x) (η x))
      _=_:=hη
  have hR:κ x-η x≤(κ x-η x)+(η x-κ x):=Measure.le_add_right (le_rfl : κ x-η x≤κ x-η x)
  rw [Kernel.add_apply,actualVariationKernel,Kernel.add_apply,actualResidualKernel_apply,actualResidualKernel_apply]
  calc
    κ x=commonCouplingPart (κ x) (η x)+(κ x-η x):=hκ.symm
    _≤η x+(κ x-η x):=add_le_add hC le_rfl
    _≤η x+((κ x-η x)+(η x-κ x)):=add_le_add le_rfl hR

theorem actualVariationKernel_zero (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]
    (x:X)(h:κ x=η x):actualVariationKernel κ η x=0:=by
  simp [actualVariationKernel,actualResidualKernel_apply,h]

/-- Gate on the *physical input* only, when both actual
outputs coincide on closed starts. This exact equality is
required to avoid incorrectly charging the singular
instantaneous component in the strong estimate. -/
theorem actualRecordedVariationJoint_open_gate (μ:Measure X)[SFinite μ]
    (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]{E:Set X}
    (hE:MeasurableSet E)(hEq:∀x∉E,κ x=η x)(L:X×Y→U)(J:X→V):
    actualRecordedKernelJoint μ (actualVariationKernel κ η) L J=
      actualRecordedKernelJoint (μ.restrict E) (actualVariationKernel κ η) L J:=by
  let T:=actualVariationKernel κ η
  have hJ:μ⊗ₘT=(μ.restrict E)⊗ₘT:=by
    ext S hS
    rw [Measure.compProd_apply hS,Measure.compProd_apply hS,←lintegral_indicator hE]
    apply lintegral_congr
    intro x
    by_cases hx:x∈E
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h:T x=0:=actualVariationKernel_zero κ η x (hEq x hx)
      simp [h]
  unfold actualRecordedKernelJoint
  rw [hJ]

/-- The actual positive comparison joint, supported on starts
inside the newborn open gate, is dominated by the sum of the
two open-gated true physical joint transports. -/
theorem actualRecordedVariationJoint_le_open_sum (μ:Measure X)[SFinite μ]
    (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η]{E:Set X}
    (hE:MeasurableSet E)(hEq:∀x∉E,κ x=η x)(L:X×Y→U)(J:X→V)
    (hL:Measurable L)(hJ:Measurable J):
    actualRecordedKernelJoint μ (actualVariationKernel κ η) L J≤
      actualRecordedKernelJoint (μ.restrict E) κ L J+
      actualRecordedKernelJoint (μ.restrict E) η L J:=by
  rw [actualRecordedVariationJoint_open_gate μ κ η hE hEq L J,
    ←actualRecordedKernelJoint_add (μ.restrict E) κ η L J hL hJ]
  exact actualRecordedKernelJoint_mono (μ.restrict E) _ _ (actualVariationKernel_le κ η) L J hL hJ

theorem actualRecordedVariationJoint_upper (μ:Measure X)[SFinite μ]
    (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η](L:X×Y→U)(J:X→V)
    (hL:Measurable L)(hJ:Measurable J):
    actualRecordedKernelJoint μ κ L J≤actualRecordedKernelJoint μ η L J+
      actualRecordedKernelJoint μ (actualVariationKernel κ η) L J:=by
  rw [←actualRecordedKernelJoint_add μ η (actualVariationKernel κ η) L J hL hJ]
  exact actualRecordedKernelJoint_mono μ _ _ (actualVariationKernel_domination κ η) L J hL hJ

/-- Common positive joint for all input weights, with the true
integral of signed pointwise variation for its L1 mass. No
finite-global-mass premise: input can be arbitrary sigma-finite. -/
theorem actualRecordedVariationJoint_weighted_mass (μ:Measure X)[SFinite μ]
    (κ η:Kernel X Y)[IsFiniteKernel κ][IsFiniteKernel η](L:X×Y→U)(J:X→V)
    (hL:Measurable L)(hJ:Measurable J)(f:V→ℝ≥0∞)(hf:Measurable f):
    ((actualRecordedKernelJoint μ (actualVariationKernel κ η) L J).withDensity (f∘Prod.snd)) univ=
      ∫⁻x,f (J x)*signedMeasureTV (κ x) (η x)∂μ:=by
  let T:=actualVariationKernel κ η
  let F:X×Y→U×V:=fun v=>(L v,J v.1)
  have hF:Measurable F:=hL.prodMk (hJ.comp measurable_fst)
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻z,(f∘Prod.snd) z∂Measure.map F (μ⊗ₘT))=_
  rw [lintegral_map (hf.comp measurable_snd) hF]
  let G:X×Y→ℝ≥0∞:=fun v=>f (J v.1)
  have hG:Measurable G:=hf.comp (hJ.comp measurable_fst)
  change (∫⁻v,G v∂μ⊗ₘT)=_
  rw [Measure.lintegral_compProd hG]
  apply lintegral_congr
  intro x
  simp only [G,lintegral_const]
  rw [actualVariationKernel_mass κ η x]

end Caloric.Actual
