import Caloric.ActualPairContactKernel
import Caloric.ActualRenewalFirstTerminalDomination

/-! True joint measurable single-clock accepted first-hit
kernel, with variable initial state and newest phase. The
pointwise physical law is exactly the fixed realized-clock
measure used in actual L8 pointwise TV. Finite labels can
select compact sibling targets and representative starts
without losing joint measurability. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

abbrev RenewalStateInput:=RenewalPhase×RenewalReleaseState
abbrev RenewalStateInputSample:=RenewalStateInput×SpatialPath 1

def renewalStateInputProject:RenewalStateInputSample→RenewalPhase×RenewalReleaseSample:=
  fun v=>(v.1.1,(v.1.2,v.2))

theorem renewalStateInputProject_measurable:Measurable renewalStateInputProject:=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)

def renewalStateInputElapsed (C:Set (Spatial 1)):RenewalStateInputSample→ℝ≥0∞:=
  (fun v:RenewalPhase×RenewalReleaseSample=>renewalAcceptedRunTime C v.1 v.2)∘renewalStateInputProject

theorem renewalStateInputElapsed_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (renewalStateInputElapsed C):=
  (renewalAcceptedRunTime_joint_measurable hC).comp renewalStateInputProject_measurable

def renewalStateInputRecord (C:Set (Spatial 1)):RenewalStateInputSample→RenewalReleaseState:=
  (fun v:RenewalPhase×RenewalReleaseSample=>renewalAcceptedRecord C v.1 v.2)∘renewalStateInputProject

theorem renewalStateInputRecord_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (renewalStateInputRecord C):=
  (renewalAcceptedRecord_joint_measurable hC).comp renewalStateInputProject_measurable

def renewalStateInputSuccess (C:Set (Spatial 1)):Set RenewalStateInputSample:=
  {v|renewalStateInputElapsed C v≠⊤}

theorem renewalStateInputSuccess_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    MeasurableSet (renewalStateInputSuccess C):=
  (measurableSet_eq_fun (renewalStateInputElapsed_measurable hC) measurable_const).compl

def renewalAcceptedStateKernel {C:Set (Spatial 1)}(hC:IsClosed C):Kernel RenewalStateInput RenewalReleaseState:=
  ((Kernel.id ×ₖ Kernel.const RenewalStateInput (wienerMeasure 1)).restrict
    (renewalStateInputSuccess_measurable hC)).map (renewalStateInputRecord C)

instance {C:Set (Spatial 1)}(hC:IsClosed C):IsFiniteKernel (renewalAcceptedStateKernel hC):=by
  unfold renewalAcceptedStateKernel
  infer_instance

/-- Exact physical state output measure for every realized newest
phase and arbitrary original initial position/time. -/
theorem renewalAcceptedStateKernel_apply {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):
    renewalAcceptedStateKernel hC (w,s)=
      Measure.map (fun p=>renewalAcceptedRecord C w (s,p))
        ((wienerMeasure 1).restrict {p|renewalAcceptedRunTime C w (s,p)≠⊤}):=by
  let Z:=renewalStateInputRecord C
  let A:=renewalStateInputSuccess C
  have hZ:Measurable Z:=renewalStateInputRecord_measurable hC
  have hA:MeasurableSet A:=renewalStateInputSuccess_measurable hC
  ext E hE
  have hR:Measurable (fun p:SpatialPath 1=>renewalAcceptedRecord C w (s,p)):=
    (renewalAcceptedRecord_measurable hC w).comp (measurable_const.prodMk measurable_id)
  unfold renewalAcceptedStateKernel
  rw [Kernel.map_apply' _ hZ _ hE,Kernel.restrict_apply' _ _ _ (hZ hE),
    Kernel.id_prod_apply' _ _ ((hZ hE).inter hA),Kernel.const_apply,
    Measure.map_apply hR hE,Measure.restrict_apply (hR hE)]
  congr 1

/-- For closed starts on the carrier this is the genuine
instantaneous output. Thus comparison kernels constructed from
two carriers including the initial representative agree if
the initial point is the same; no release occurs. -/
theorem renewalAcceptedStateKernel_physical_hit {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState):
    Measure.map renewalStateST (renewalAcceptedStateKernel hC (w,s))=
      actualPhysicalHitKernel (renewalAcceptedDomain_open hC w) (renewalStateST s):=by
  have hR:Measurable (fun p:SpatialPath 1=>renewalAcceptedRecord C w (s,p)):=
    (renewalAcceptedRecord_measurable hC w).comp (measurable_const.prodMk measurable_id)
  rw [renewalAcceptedStateKernel_apply hC w s,Measure.map_map renewalStateST_measurable hR,
    actualPhysicalHitKernel_measure (renewalAcceptedDomain_open hC w) (renewalStateST s)]
  congr 1

/-- Actual closed input yields the exact point mass at the
original state. The zero-at-origin Wiener property is used
only a.e.; no exceptional path is counted as a contact. -/
theorem renewalAcceptedStateKernel_closed {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(s:RenewalReleaseState)(hx:s.2∈C)(hw:¬renewalActualOpenAt s.1 w):
    renewalAcceptedStateKernel hC (w,s)=Measure.dirac s:=by
  let P:=wienerMeasure 1
  let A:Set (SpatialPath 1):={p|renewalAcceptedRunTime C w (s,p)≠⊤}
  have he:∀ᵐp∂P,p∈A∧renewalAcceptedRecord C w (s,p)=s:=by
    filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
    exact renewalAcceptedRecord_at_closed hC hx hw hp
  rw [renewalAcceptedStateKernel_apply hC w s]
  change Measure.map (fun p=>renewalAcceptedRecord C w (s,p)) (P.restrict A)=_
  rw [Measure.restrict_eq_self_of_ae_mem (he.mono fun _ h=>h.1),
    Measure.map_congr (he.mono fun _ h=>h.2),Measure.map_const,measure_univ,one_smul]

end Caloric.Actual
