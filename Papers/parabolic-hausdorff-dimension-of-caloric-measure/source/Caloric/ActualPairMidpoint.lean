import Caloric.ActualPairReflect
import Caloric.ActualExitSupport

/-! Split the genuine accepted-pair trajectory at its FIRST hit of
either the midpoint or the original target. The cut exit is supported
on midpoint or closed right endpoint, by actual boundary support and
the pathwise first-exit restart. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

def pairRightCut (a:ℝ) (w:RenewalPhase) : Set (SpaceTime 1) :=
  renewalAcceptedDomain (symmetricPair a) w∩{z|0<z.1 0}

lemma pairRightCut_open (a:ℝ) (w:RenewalPhase) : IsOpen (pairRightCut a w) :=
  (renewalAcceptedDomain_open (symmetricPair_closed a) w).inter
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_fst))

lemma pairRightCut_compl_nonempty (a:ℝ) (w:RenewalPhase) : (pairRightCut a w)ᶜ.Nonempty :=
  ⟨((0:Spatial 1),timeMake 0),by simp [pairRightCut]⟩

lemma pairRightCut_subset (a:ℝ) (w:RenewalPhase) :
    pairRightCut a w⊆renewalAcceptedDomain (symmetricPair a) w := inter_subset_left

def pairCutTime (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) (p:SpatialPath 1) : ℝ≥0∞ :=
  exitTime .forward (pairRightCut a w) (renewalStateST s) p

lemma pairCutTime_le_accepted (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) (p:SpatialPath 1) :
    pairCutTime a w s p≤renewalAcceptedRunTime (symmetricPair a) w (s,p) :=
  exitTime_mono_domain (pairRightCut_open a w)
    (renewalAcceptedDomain_open (symmetricPair_closed a) w) (pairRightCut_subset a w) _ _

def pairCutFrame (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) (p:SpatialPath 1) : StopFrame 1 :=
  actualFrame s.2 p (pairCutTime a w s p).toNNReal

def pairCutFutureState (s:ℝ) (q:StopFrame 1) : RenewalReleaseSample :=
  ((s+(q.1.1:ℝ),q.1.2),q.2)

lemma pairCutFutureState_measurable (s:ℝ) : Measurable (pairCutFutureState s) :=
  ((measurable_const.add (measurable_coe_nnreal_real.comp measurable_fst.fst)).prodMk
    measurable_fst.snd).prodMk measurable_snd

lemma pairCutFrame_measurable (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) :
    Measurable (pairCutFrame a w s) :=
  (actualFrame_joint_continuous s.2).measurable.comp
    (measurable_id.prodMk (exitNNReal_measurable (pairRightCut_open a w) (renewalStateST s)))

lemma pairCut_time_restart (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) (p:SpatialPath 1)
    (hF:pairCutTime a w s p≠⊤) :
    renewalAcceptedRunTime (symmetricPair a) w (s,p)=pairCutTime a w s p+
      renewalAcceptedRunTime (symmetricPair a) w (pairCutFutureState s.1 (pairCutFrame a w s p)) := by
  let T := (pairCutTime a w s p).toNNReal
  have hT : (T:ℝ≥0∞)=pairCutTime a w s p := ENNReal.coe_toNNReal hF
  have hs : (T:ℝ≥0∞)≤renewalAcceptedRunTime (symmetricPair a) w (s,p) := hT.symm ▸ pairCutTime_le_accepted a w s p
  have he := exitTime_restart_eq (renewalAcceptedDomain_open (symmetricPair_closed a) w)
    (renewalStateST s) p T hs
  change _=(T:ℝ≥0∞)+renewalAcceptedRunTime (symmetricPair a) w (pairCutFutureState s.1 (pairCutFrame a w s p)) at he
  rw [hT] at he
  exact he

lemma pairCut_record_restart (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) (p:SpatialPath 1)
    (hF:pairCutTime a w s p≠⊤)
    (hE:renewalAcceptedRunTime (symmetricPair a) w (s,p)≠⊤) :
    renewalAcceptedRecord (symmetricPair a) w (s,p)=
      renewalAcceptedRecord (symmetricPair a) w (pairCutFutureState s.1 (pairCutFrame a w s p)) := by
  let q := pairCutFutureState s.1 (pairCutFrame a w s p)
  let T := (pairCutTime a w s p).toNNReal
  have h := pairCut_time_restart a w s p hF
  have hQ : renewalAcceptedRunTime (symmetricPair a) w q≠⊤ := by
    rw [h,ENNReal.add_ne_top] at hE
    exact hE.2
  have hSum : (renewalAcceptedRunTime (symmetricPair a) w (s,p)).toNNReal=
      T+(renewalAcceptedRunTime (symmetricPair a) w q).toNNReal := by
    rw [h,ENNReal.toNNReal_add hF hQ]
  unfold renewalAcceptedRecord
  rw [hSum,actual_trajectory_restart]
  rfl

lemma pairCut_test_restart (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) (p:SpatialPath 1)
    (side:Bool) (f:ℝ→ℝ≥0∞) :
    pairSideTest a w side f (s,p)=
      {p:SpatialPath 1|pairCutTime a w s p≠⊤}.indicator
        (fun p=>pairSideTest a w side f (pairCutFutureState s.1 (pairCutFrame a w s p))) p := by
  by_cases hF:pairCutTime a w s p≠⊤
  · rw [indicator_of_mem hF]
    have ht := pairCut_time_restart a w s p hF
    have hff : renewalAcceptedRunTime (symmetricPair a) w (s,p)≠⊤↔
        renewalAcceptedRunTime (symmetricPair a) w (pairCutFutureState s.1 (pairCutFrame a w s p))≠⊤ := by
      rw [ht,ENNReal.add_ne_top]
      simp [hF]
    by_cases hE:renewalAcceptedRunTime (symmetricPair a) w (s,p)≠⊤
    · have hRecord := pairCut_record_restart a w s p hF hE
      unfold pairSideTest
      rw [hRecord]
      by_cases hP:(renewalAcceptedRecord (symmetricPair a) w (pairCutFutureState s.1 (pairCutFrame a w s p))).2 0=(if side=false then a else -a)
      · rw [if_pos ⟨hE,hP⟩,if_pos ⟨hff.mp hE,hP⟩]
      · rw [if_neg (fun h=>hP h.2),if_neg (fun h=>hP h.2)]
    · unfold pairSideTest
      simp only [hE,false_and,if_false,not_false_eq_true,show ¬(renewalAcceptedRunTime (symmetricPair a) w
          (pairCutFutureState s.1 (pairCutFrame a w s p))≠⊤) from fun h=>hE (hff.mpr h)]
  · rw [indicator_of_notMem hF]
    have ht : renewalAcceptedRunTime (symmetricPair a) w (s,p)=⊤ := by
      have h := pairCutTime_le_accepted a w s p
      rw [not_ne_iff.mp hF] at h
      exact top_le_iff.mp h
    simp [pairSideTest,ht]

/-- At the cut exit every finite stopping position is either zero
(the midpoint) or the right endpoint at a closed time. -/
theorem pairCut_exit_type {a:ℝ} (ha:0<a) (w:RenewalPhase) (s:RenewalReleaseState)
    (hs:renewalStateST s∈pairRightCut a w) (p:SpatialPath 1) (hp:p 0=0)
    (hF:pairCutTime a w s p≠⊤) :
    let q := (pairCutFutureState s.1 (pairCutFrame a w s p)).1
    q.2=0 ∨ q.2 0=a ∧ ¬renewalActualOpenAt q.1 w := by
  let z:=renewalStateST s
  let T:ℝ≥0:=(pairCutTime a w s p).toNNReal
  let y:=trajectory .forward z p T
  have hY : y∈frontier (pairRightCut a w) :=
    exitPoint_mem_frontier (pairRightCut_open a w) hs hp hF
  have hC : IsClosed {v:SpaceTime 1|0≤v.1 0} :=
    isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
  have hSub : pairRightCut a w⊆{v:SpaceTime 1|0≤v.1 0} := by
    intro v hv
    change 0≤v.1 0
    exact le_of_lt hv.2
  have hy : 0≤y.1 0 := closure_minimal hSub hC (frontier_subset_closure hY)
  have hOut : y∉pairRightCut a w := by
    have h := (exitTime_isLeast (pairRightCut_open a w) hF).1
    exact h
  change y.1=0 ∨ y.1 0=a ∧ ¬renewalActualOpenAt (timeValue y.2) w
  rcases hy.eq_or_lt with h0|h0
  · left
    ext i
    have hi:i=0:=Subsingleton.elim _ _
    rw [hi,←h0]
    rfl
  · right
    have hN : y∉renewalAcceptedDomain (symmetricPair a) w := fun h=>hOut ⟨h,h0⟩
    change ¬(y.1∉symmetricPair a∨renewalActualOpenAt (timeValue y.2) w) at hN
    push_neg at hN
    refine ⟨?_,hN.2⟩
    rcases hN.1 with h|h
    · exact h
    · linarith

end Caloric.Actual
