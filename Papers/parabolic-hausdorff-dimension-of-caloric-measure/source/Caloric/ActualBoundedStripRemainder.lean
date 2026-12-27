import Caloric.ActualBoundedStripGeometry
import Caloric.ActualLocalGaugeAssembly

/-! The source cut family is locally finite inside the box, hence
the actual remainder is open, with true connected central component.
The boundary cover consists of outer box faces and real closed
obstacle pieces; spatial seams are excluded and temporal seams
handled by the actual deterministic-time null law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1200000

lemma sourceOpenBox_inner_exhaust {n:ℕ}{z:SpaceTime n}(hz:z∈sourceOpenBox n 1):
    ∃N,z∈sourceOpenBox n (sourceStripBase N):=by
  have hX:∀i:Fin n,∀ᶠj in atTop,|z.1 i|<sourceStripBase j:=
    fun i=>sourceStripBase_tendsto.eventually (Ioi_mem_nhds (hz.1 i))
  have hT:∀ᶠj in atTop,|timeValue z.2|<sourceStripBase j:=
    sourceStripBase_tendsto.eventually (Ioi_mem_nhds hz.2)
  have h:=((eventually_all.2 hX).and hT)
  exact h.exists

lemma sourceInnerBox_disjoint_tail {n N:ℕ}(I:SourceStripIndex n)(hI:N≤I.2.1):
    Disjoint (sourceOpenBox (n+1) (sourceStripBase N)) (sourceStripClosed I):=by
  apply Set.disjoint_left.mpr
  intro z hz hZ
  have hLow:sourceStripBase I.2.1≤|sourceStripCoordinate I z|:=
    sourceStripInterval_noncentral _ _ hZ
  have hUp:|sourceStripCoordinate I z|<sourceStripBase N:=by
    rcases I with ⟨b,j,i⟩
    cases i with
    | none=>exact hz.2
    | some i=>exact hz.1 i
  exact (not_lt_of_ge ((sourceStripBase_mono hI).trans hLow)) hUp

def sourceStripTruncate {n N:ℕ}(I:Bool×Fin N×Option (Fin (n+1))):SourceStripIndex n:=
  (I.1,I.2.1.val,I.2.2)

def sourceFiniteCutUnion {n:ℕ}(D:Set (SpaceTime 1))(N:ℕ):Set (SpaceTime (n+1)):=
  ⋃I:Bool×Fin N×Option (Fin (n+1)), sourceCutStripObstacle D (sourceStripTruncate I)

lemma sourceFiniteCutUnion_closed {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)(N:ℕ):
    IsClosed (sourceFiniteCutUnion (n:=n) D N):=
  isClosed_iUnion_of_finite (fun I=>sourceCutStripObstacle_closed hD hX hT _)

lemma sourceInnerBox_minus_finite {n:ℕ}(D:Set (SpaceTime 1))(N:ℕ):
    sourceOpenBox (n+1) (sourceStripBase N)\sourceFiniteCutUnion D N⊆sourceBoundedRemainder D:=by
  intro z hz
  have hR:sourceStripBase N<1:=(sourceStripBase_bounds N).2
  refine ⟨⟨fun i=>(hz.1.1 i).trans hR,hz.1.2.trans hR⟩,?_⟩
  intro h
  obtain ⟨I,hI⟩:=mem_iUnion.mp h
  by_cases ht:N≤I.2.1
  · exact Set.disjoint_left.mp (sourceInnerBox_disjoint_tail I ht) hz.1 hI.2
  · have hi:I.2.1<N:=lt_of_not_ge ht
    apply hz.2
    exact mem_iUnion.mpr ⟨(I.1,⟨I.2.1,hi⟩,I.2.2),hI⟩

theorem sourceBoundedRemainder_open {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7):
    IsOpen (sourceBoundedRemainder (n:=n) D):=by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨N,hN⟩:=sourceOpenBox_inner_exhaust hz.1
  let U:=sourceOpenBox (n+1) (sourceStripBase N)\sourceFiniteCutUnion D N
  have hU:IsOpen U:=(sourceOpenBox_open _ _).sdiff (sourceFiniteCutUnion_closed hD hX hT N)
  have hzU:z∈U:=by
    refine ⟨hN,?_⟩
    intro h
    obtain ⟨I,hI⟩:=mem_iUnion.mp h
    exact hz.2 (mem_iUnion.mpr ⟨sourceStripTruncate I,hI⟩)
  exact mem_of_superset (hU.mem_nhds hzU) (sourceInnerBox_minus_finite D N)

theorem sourceBoundedDomain_open {n:ℕ}{D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7):
    IsOpen (sourceBoundedDomain (n:=n) D):=actual_component_open (sourceBoundedRemainder_open hD hX hT) _

theorem sourceBoundedDomain_zero {n:ℕ}(D:Set (SpaceTime 1)):
    (0,timeMake 0)∈sourceBoundedDomain (n:=n) D:=by
  apply mem_connectedComponentIn
  apply sourceBoundedRemainder_central D
  exact ⟨fun _=>by simp,by simp⟩

theorem sourceBoundedDomain_connected {n:ℕ}(D:Set (SpaceTime 1)):
    IsConnected (sourceBoundedDomain (n:=n) D):=
  ⟨⟨_,sourceBoundedDomain_zero D⟩,isPreconnected_connectedComponentIn⟩

theorem sourceBoundedDomain_subset_box {n:ℕ}(D:Set (SpaceTime 1)):
    sourceBoundedDomain (n:=n) D⊆sourceOpenBox (n+1) 1:=
  (connectedComponentIn_subset _ _).trans diff_subset

def sourceOuterFace (n:ℕ):Set (SpaceTime n):=
  {z|(∃i:Fin n,|z.1 i|=1)∨|timeValue z.2|=1}

lemma sourceOuterFace_measurable (n:ℕ):MeasurableSet (sourceOuterFace n):=by
  have he:sourceOuterFace n=(⋃i:Fin n,{z:SpaceTime n| |z.1 i|=1})∪{z| |timeValue z.2|=1}:=by
    ext z;simp [sourceOuterFace]
  rw [he]
  exact (MeasurableSet.iUnion (fun i=>measurableSet_eq_fun
    (((PiLp.continuous_apply 2 _ i).comp continuous_fst).abs.measurable) measurable_const)).union
      (measurableSet_eq_fun ((continuous_timeValue.comp continuous_snd).abs.measurable) measurable_const)

end Caloric.Actual
