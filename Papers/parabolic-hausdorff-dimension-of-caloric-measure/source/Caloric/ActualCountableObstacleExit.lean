import Caloric.ActualAllPoleBackwardBlock

/-! Countably many true obstacles, no implicit independent
hit experiments. On one actual path the first finite hit
of the union is exactly a first hit of one member at the
same absolute time and position. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

def finiteExitTarget {n:ℕ}(c:Clock)(Ω:Set (SpaceTime n))(z:SpaceTime n)
    (E:Set (SpaceTime n)):Set (SpatialPath n):=
  {p|exitTime c Ω z p≠⊤∧exitPoint c Ω z p∈E}

theorem caloricMeasure_finiteExitTarget {n:ℕ}(P:Measure (SpatialPath n))(c:Clock)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n)
    {E:Set (SpaceTime n)}(hE:MeasurableSet E):
    caloricMeasure P c Ω z E=P (finiteExitTarget c Ω z E):=by
  rw [caloricMeasure_apply P hΩ z hE]
  congr 1
  ext p
  change (exitPoint c Ω z p∈E∧exitTime c Ω z p≠⊤)↔(exitTime c Ω z p≠⊤∧exitPoint c Ω z p∈E)
  exact and_comm

theorem finiteExitTarget_iUnion_subset {n:ℕ}{I:Type*}(c:Clock)(D:I→Set (SpaceTime n))
    (hD:∀i,IsClosed (D i))(hU:IsClosed (⋃i,D i))(z:SpaceTime n)(E:Set (SpaceTime n)):
    finiteExitTarget c (⋃i,D i)ᶜ z E⊆⋃i,finiteExitTarget c (D i)ᶜ z E:=by
  let Ω:=(⋃i,D i)ᶜ
  have hΩ:IsOpen Ω:=hU.isOpen_compl
  intro p hp
  obtain ⟨hFin,hE⟩:=hp
  have hHit:exitPoint c Ω z p∉Ω:=(exitTime_isLeast hΩ hFin).1
  have hHit':exitPoint c Ω z p∈⋃i,D i:=by
    change ¬exitPoint c Ω z p∈(⋃i,D i)ᶜ at hHit
    exact not_not.mp hHit
  obtain ⟨i,hi⟩:=mem_iUnion.mp hHit'
  have hSub:Ω⊆(D i)ᶜ:=compl_subset_compl.mpr (subset_iUnion D i)
  have hLe:exitTime c Ω z p≤exitTime c (D i)ᶜ z p:=
    exitTime_mono_domain hΩ (hD i).isOpen_compl hSub z p
  let t:ℝ≥0:=(exitTime c Ω z p).toNNReal
  have hti:t∈hitTimes c (D i)ᶜ z p:=by
    change trajectory c z p t∉(D i)ᶜ
    exact not_not_intro hi
  have hOther:exitTime c (D i)ᶜ z p≤(t:ℝ≥0∞):=
    ((exitTime_le_iff_hit (hD i).isOpen_compl z p t).mpr ⟨t,le_rfl,hti⟩)
  have hT:(t:ℝ≥0∞)=exitTime c Ω z p:=ENNReal.coe_toNNReal hFin
  have he:exitTime c (D i)ᶜ z p=exitTime c Ω z p:=
    le_antisymm (hOther.trans_eq hT) hLe
  have hP:exitPoint c (D i)ᶜ z p=exitPoint c Ω z p:=by
    unfold exitPoint
    rw [he]
  refine mem_iUnion.mpr ⟨i,?_,?_⟩
  · change exitTime c (D i)ᶜ z p≠⊤
    rwa [he]
  · change exitPoint c (D i)ᶜ z p∈E
    rwa [hP]

theorem actual_countable_obstacle_exit_le {n:ℕ}{I:Type*}[Countable I]
    (P:Measure (SpatialPath n))(c:Clock)(D:I→Set (SpaceTime n))
    (hD:∀i,IsClosed (D i))(hU:IsClosed (⋃i,D i))(z:SpaceTime n):
    caloricMeasure P c (⋃i,D i)ᶜ z≤Measure.sum (fun i=>caloricMeasure P c (D i)ᶜ z):=by
  apply Measure.le_iff.mpr
  intro E hE
  rw [caloricMeasure_finiteExitTarget P c hU.isOpen_compl z hE,Measure.sum_apply _ hE]
  have hEach:∀i,caloricMeasure P c (D i)ᶜ z E=P (finiteExitTarget c (D i)ᶜ z E):=
    fun i=>caloricMeasure_finiteExitTarget P c (hD i).isOpen_compl z hE
  simp_rw [hEach]
  exact (measure_mono (finiteExitTarget_iUnion_subset c D hD hU z E)).trans (measure_iUnion_le _)

theorem actual_countable_obstacle_null {n:ℕ}{I:Type*}[Countable I]
    (P:Measure (SpatialPath n))(c:Clock)(D:I→Set (SpaceTime n))
    (hD:∀i,IsClosed (D i))(hU:IsClosed (⋃i,D i))(z:SpaceTime n)
    {E:Set (SpaceTime n)}(hE:MeasurableSet E)
    (hNull:∀i,caloricMeasure P c (D i)ᶜ z E=0):
    caloricMeasure P c (⋃i,D i)ᶜ z E=0:=by
  have h:=actual_countable_obstacle_exit_le P c D hD hU z E
  rw [Measure.sum_apply _ hE] at h
  simp_rw [hNull,tsum_zero] at h
  exact le_antisymm h zero_le

theorem actual_countable_obstacle_null_from_exterior {n:ℕ}{I:Type*}[Countable I]
    (P:Measure (SpatialPath n))(c:Clock)(D:I→Set (SpaceTime n))
    (hD:∀i,IsClosed (D i))(hU:IsClosed (⋃i,D i)){z:SpaceTime n}(hz:z∉⋃i,D i)
    {E:Set (SpaceTime n)}(hE:MeasurableSet E)
    (hNull:∀i,∀y∉D i,caloricMeasure P c (D i)ᶜ y E=0):
    caloricMeasure P c (⋃i,D i)ᶜ z E=0:=by
  apply actual_countable_obstacle_null P c D hD hU z hE
  intro i
  exact hNull i z (fun h=>hz (mem_iUnion.mpr ⟨i,h⟩))

end Caloric.Actual
