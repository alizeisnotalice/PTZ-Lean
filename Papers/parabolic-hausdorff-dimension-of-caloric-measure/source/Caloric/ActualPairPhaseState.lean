import Caloric.ActualPairSteadyLabels
import Caloric.ActualPairReflect

/-! Literal coordinates of the physical pair states in a fixed sampled
renewal phase. The label/residual and closure/age parametrizations
are affine and the genuine state residual is exactly h. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def pairPointCoord (side:Bool) : ℝ := if side=false then pairRightPoint else pairLeftPoint
def pairPoint (side:Bool) : Spatial 1 := (lineSpaceTime (pairPointCoord side)).1
def physicalPair : Set (Spatial 1) := symmetricPair pairRightPoint

lemma physicalPair_closed : IsClosed physicalPair := symmetricPair_closed _
lemma pairPoint_mem (side:Bool) : pairPoint side∈physicalPair := by
  cases side <;> simp [pairPoint,pairPointCoord,physicalPair,symmetricPair,lineSpaceTime_coord,pair_left_neg_right,pairLeftPoint,pairRightPoint] <;> right <;> ring

lemma linePoint_injective (x:Spatial 1) : (lineSpaceTime (x 0)).1=x := by
  ext i
  have hi:i=0:=Subsingleton.elim _ _
  rw [hi,lineSpaceTime_coord]

lemma pairPoint_coord (side:Bool) : pairPoint side 0=pairPointCoord side := lineSpaceTime_coord _

lemma physicalPair_is_two : physicalPair={pairPoint false,pairPoint true} := by
  ext x
  change x 0=pairRightPoint ∨ x 0= -pairRightPoint ↔ x=pairPoint false∨x=pairPoint true
  constructor
  · rintro (h|h)
    · left
      rw [←linePoint_injective x,h]
      rfl
    · right
      rw [←linePoint_injective x,h,pair_left_neg_right]
      rfl
  · rintro (rfl|rfl)
    · exact Or.inl (pairPoint_coord false)
    · right
      rw [pairPoint_coord]
      exact pair_left_neg_right.symm

def pairOpenState (w:RenewalPhase) (j:ℤ) (side:Bool) (h:ℝ) : RenewalReleaseState :=
  (renewalOnset w j+1-h,pairPoint side)

def pairAgeState (w:RenewalPhase) (j:ℤ) (side:Bool) (r:ℝ) : RenewalReleaseState :=
  (renewalOnset w j+1+r,pairPoint side)

lemma pairOpenState_measurable (w:RenewalPhase) (j:ℤ) (side:Bool) :
    Measurable (pairOpenState w j side) := measurable_const.sub measurable_id |>.prodMk measurable_const

lemma pairAgeState_measurable (w:RenewalPhase) (j:ℤ) (side:Bool) :
    Measurable (pairAgeState w j side) := measurable_const.add measurable_id |>.prodMk measurable_const

lemma pair_openState_cycle (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ} (hh:h∈Ioo (0:ℝ) 1) :
    palmCycle w.1 (w.2+(pairOpenState w j side h).1)=j := by
  apply (palmCycle_eq_iff _ _ _).2
  unfold pairOpenState renewalOnset
  have hg:=renewalGap_ge w.1 j
  rw [palmOnset_succ]
  constructor <;> linarith [hh.1,hh.2]

lemma pair_openState_live (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ} (hh:h∈Ioo (0:ℝ) 1) :
    pairOpenState w j side h∈renewalReleaseLive physicalPair w := by
  refine ⟨pairPoint_mem side,?_⟩
  unfold renewalActualOpenAt clockOpenWindows
  apply mem_iUnion.mpr
  exact ⟨j,by unfold pairOpenState;constructor <;> linarith [hh.1,hh.2]⟩

lemma pair_openState_residual (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ} (hh:h∈Ioo (0:ℝ) 1) :
    renewalStateResidual w (pairOpenState w j side h)=h.toNNReal := by
  have hLive:=pair_openState_live w j side hh
  have he:=renewalStateResidual_exact hLive
  have hC := pair_openState_cycle w j side hh
  have hRes:renewalResidualOpen (pairOpenState w j side h).1 w=h := by
    unfold renewalResidualOpen renewalHistory renewalPastView renewalPhaseShift
    rw [hC]
    unfold pairOpenState renewalOnset renewalBranch
    ring
  rw [hRes] at he
  exact NNReal.eq (by rw [Real.coe_toNNReal _ hh.1.le];exact he)

lemma pair_staticDomain_eq :
    renewalCompactReturnDomain physicalPair=staticPairDomain pairLeftPoint pairRightPoint := by
  ext z
  change ¬(z.1 0=pairRightPoint∨z.1 0= -pairRightPoint)↔
      z.1 0≠pairLeftPoint∧z.1 0≠pairRightPoint
  rw [pair_left_neg_right]
  push_neg
  exact and_comm

lemma pair_closure_releaseFrame (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ}
    (hh:h∈Ioo (0:ℝ) 1) (p:SpatialPath 1) :
    renewalStateClosure w (pairOpenState w j side h,p)=
      lineSpaceTime (releaseFrame (pairPointCoord side) h.toNNReal p).1 := by
  unfold renewalStateClosure renewalReleasePole
  rw [pair_openState_residual w j side hh]
  apply Prod.ext
  · exact (linePoint_injective (physicalPos (pairPoint side) h.toNNReal p)).symm
  · rfl

lemma pair_shift_releaseFrame (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ}
    (hh:h∈Ioo (0:ℝ) 1) (p:SpatialPath 1) :
    renewalStateShift w (pairOpenState w j side h,p)=
      (releaseFrame (pairPointCoord side) h.toNNReal p).2 := by
  unfold renewalStateShift
  rw [pair_openState_residual w j side hh]
  rfl

lemma pair_staticReturn_releaseFrame (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ}
    (hh:h∈Ioo (0:ℝ) 1) (p:SpatialPath 1) :
    renewalStateStaticReturn physicalPair w (pairOpenState w j side h,p)=
      releaseJointTime pairLeftPoint pairRightPoint (releaseFrame (pairPointCoord side) h.toNNReal p) := by
  unfold renewalStateStaticReturn renewalCompactReturnTime releaseJointTime
  rw [pair_staticDomain_eq,pair_closure_releaseFrame w j side hh,pair_shift_releaseFrame w j side hh]
  rfl

lemma pair_stateNext_time (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ}
    (hh:h∈Ioo (0:ℝ) 1) (p:SpatialPath 1) :
    (renewalStateNext physicalPair w (pairOpenState w j side h,p)).1=
      renewalOnset w j+1+(releaseJointTime pairLeftPoint pairRightPoint
        (releaseFrame (pairPointCoord side) h.toNNReal p)).toReal := by
  unfold renewalStateNext
  rw [pair_openState_residual w j side hh,pair_staticReturn_releaseFrame w j side hh,Real.coe_toNNReal _ hh.1.le]
  unfold pairOpenState
  ring

lemma pair_stateNext_coord (w:RenewalPhase) (j:ℤ) (side:Bool) {h:ℝ}
    (hh:h∈Ioo (0:ℝ) 1) (p:SpatialPath 1) :
    (renewalStateNext physicalPair w (pairOpenState w j side h,p)).2 0=
      releaseJointEnd pairLeftPoint pairRightPoint (releaseFrame (pairPointCoord side) h.toNNReal p) := by
  unfold renewalStateNext releaseJointEnd
  rw [pair_closure_releaseFrame w j side hh,pair_shift_releaseFrame w j side hh,
    pair_staticReturn_releaseFrame w j side hh]
  rfl

end Caloric.Actual
