import Caloric.ActualRenewalLabelAcceptedState

/-! Comparison on the true TIME/LABEL output, not full spatial
point output. Distinct actual positions in one child group and
its representative both have the identical labelled dirac law
on closed starts. This is the rigorous zero gate needed for
the positive signed-variation operator. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 800000

variable {I:Type*}[MeasurableSpace I][Fintype I][MeasurableSingletonClass I]

def renewalStateLabelRecord (label:Spatial 1→I)(s:RenewalReleaseState):ℝ×I:=
  (s.1,label s.2)

theorem renewalStateLabelRecord_measurable (label:Spatial 1→I)(hl:Measurable label):
    Measurable (renewalStateLabelRecord label):=
  measurable_fst.prodMk (hl.comp measurable_snd)

def renewalLabelAcceptedOutputKernel (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i))
    (label:Spatial 1→I):Kernel ((I×RenewalReleaseState)×RenewalPhase) (ℝ×I):=
  (renewalLabelAcceptedStateKernel C hC S hS).map (renewalStateLabelRecord label)

instance (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i))
    (label:Spatial 1→I):
    IsFiniteKernel (renewalLabelAcceptedOutputKernel C hC S hS label):=by
  unfold renewalLabelAcceptedOutputKernel
  infer_instance

theorem renewalLabelAcceptedOutputKernel_apply (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i))
    (label:Spatial 1→I)(hl:Measurable label)(v:(I×RenewalReleaseState)×RenewalPhase):
    renewalLabelAcceptedOutputKernel C hC S hS label v=
      Measure.map (renewalStateLabelRecord label) (renewalAcceptedStateKernel (hC v.1.1) (v.2,S v.1.1 v.1.2)):=by
  rw [renewalLabelAcceptedOutputKernel,Kernel.map_apply _ (renewalStateLabelRecord_measurable label hl)]
  rfl

/-- Closed-start comparison equality at the level actually used
in the manuscript (time and descendant label). The full states
may differ, but both deterministic start labels coincide. -/
theorem renewalLabelAcceptedComparison_closed (C D:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (hD:∀i,IsClosed (D i))(S T:I→RenewalReleaseState→RenewalReleaseState)
    (hS:∀i,Measurable (S i))(hT:∀i,Measurable (T i))
    (label:Spatial 1→I)(hl:Measurable label)(v:(I×RenewalReleaseState)×RenewalPhase)
    (hInC:(S v.1.1 v.1.2).2∈C v.1.1)(hInD:(T v.1.1 v.1.2).2∈D v.1.1)
    (hTime:(S v.1.1 v.1.2).1=v.1.2.1)(hTime':(T v.1.1 v.1.2).1=v.1.2.1)
    (hLabel:label (S v.1.1 v.1.2).2=v.1.1)(hLabel':label (T v.1.1 v.1.2).2=v.1.1)
    (hClosed:¬renewalActualOpenAt v.1.2.1 v.2):
    renewalLabelAcceptedOutputKernel C hC S hS label v=
      renewalLabelAcceptedOutputKernel D hD T hT label v:=by
  have hclosedS:¬renewalActualOpenAt (S v.1.1 v.1.2).1 v.2:=by rwa [hTime]
  have hclosedT:¬renewalActualOpenAt (T v.1.1 v.1.2).1 v.2:=by rwa [hTime']
  rw [renewalLabelAcceptedOutputKernel_apply C hC S hS label hl v,
    renewalLabelAcceptedOutputKernel_apply D hD T hT label hl v,
    renewalAcceptedStateKernel_closed (hC v.1.1) v.2 _ hInC hclosedS,
    renewalAcceptedStateKernel_closed (hD v.1.1) v.2 _ hInD hclosedT,
    Measure.map_dirac' (renewalStateLabelRecord_measurable label hl) _,
    Measure.map_dirac' (renewalStateLabelRecord_measurable label hl) _]
  unfold renewalStateLabelRecord
  rw [hTime,hTime',hLabel,hLabel']

end Caloric.Actual
