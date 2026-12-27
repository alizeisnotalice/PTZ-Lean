import Caloric.ActualRenewalAcceptedStateKernel

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

variable {I:Type*}[MeasurableSpace I][Fintype I][MeasurableSingletonClass I]

/-- Generic finite measurable selection avoids any unfolding of
the actual stopped Wiener kernel in the measurability proof. -/
def actualFiniteKernelSelector {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (K:I→Kernel X Y):Kernel (X×I) Y where
  toFun v:=K v.2 v.1
  measurable':=measurable_from_prod_countable_left (fun i=>(K i).measurable)

theorem actualFiniteKernelSelector_apply {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (K:I→Kernel X Y)(x:X)(i:I):actualFiniteKernelSelector K (x,i)=K i x:=rfl

def renewalLabelAcceptedStateOne {I:Type*}
    (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i))(i:I):
    Kernel (RenewalReleaseState×RenewalPhase) RenewalReleaseState:=
  (renewalAcceptedStateKernel (hC i)).comap (fun v=>(v.2,S i v.1))
    (measurable_snd.prodMk ((hS i).comp measurable_fst))

theorem renewalLabelAcceptedStateOne_apply {I:Type*}
    (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i))(i:I)
    (v:RenewalReleaseState×RenewalPhase):
    renewalLabelAcceptedStateOne C hC S hS i v=
      renewalAcceptedStateKernel (hC i) (v.2,S i v.1):=rfl

def renewalLabelAcceptedStateIndex (v:(I×RenewalReleaseState)×RenewalPhase):
    (RenewalReleaseState×RenewalPhase)×I:=((v.1.2,v.2),v.1.1)

theorem renewalLabelAcceptedStateIndex_measurable:Measurable (renewalLabelAcceptedStateIndex (I:=I)):=
  (measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst

def renewalLabelAcceptedStateKernel (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i)):
    Kernel ((I×RenewalReleaseState)×RenewalPhase) RenewalReleaseState:=
  (actualFiniteKernelSelector (renewalLabelAcceptedStateOne C hC S hS)).comap
    renewalLabelAcceptedStateIndex renewalLabelAcceptedStateIndex_measurable

theorem renewalLabelAcceptedStateKernel_apply (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i))
    (v:(I×RenewalReleaseState)×RenewalPhase):
    renewalLabelAcceptedStateKernel C hC S hS v=
      renewalAcceptedStateKernel (hC v.1.1) (v.2,S v.1.1 v.1.2):=rfl

instance (C:I→Set (Spatial 1))(hC:∀i,IsClosed (C i))
    (S:I→RenewalReleaseState→RenewalReleaseState)(hS:∀i,Measurable (S i)):
    IsFiniteKernel (renewalLabelAcceptedStateKernel C hC S hS):=by
  refine ⟨1,by norm_num,?_⟩
  intro v
  rw [renewalLabelAcceptedStateKernel_apply]
  have hR:Measurable (fun p:SpatialPath 1=>renewalAcceptedRecord (C v.1.1) v.2 (S v.1.1 v.1.2,p)):=
    (renewalAcceptedRecord_measurable (hC v.1.1) v.2).comp (measurable_const.prodMk measurable_id)
  rw [renewalAcceptedStateKernel_apply,Measure.map_apply hR MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ

end Caloric.Actual
