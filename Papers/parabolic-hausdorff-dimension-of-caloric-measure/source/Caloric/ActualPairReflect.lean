import Caloric.ActualRenewalAcceptedOutput
import Caloric.ActualPointReturn

/-! Exact reflection symmetry of the whole accepted pair exit law.
The comparison is for arbitrary nonnegative Borel terminal-time tests,
not just the probability of a side or a static attempt. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

def symmetricPair (a:ℝ) : Set (Spatial 1) := {x|x 0=a ∨ x 0= -a}

lemma symmetricPair_closed (a:ℝ) : IsClosed (symmetricPair a) := by
  let f : Spatial 1→ℝ := fun x=>x 0
  have hf : Continuous f := PiLp.continuous_apply 2 _ 0
  exact (isClosed_singleton.preimage hf : IsClosed {x:Spatial 1|x 0=a}).union
    (isClosed_singleton.preimage hf : IsClosed {x:Spatial 1|x 0= -a})

lemma symmetricPair_neg_iff (a:ℝ) (x:Spatial 1) : -x∈symmetricPair a↔x∈symmetricPair a := by
  change -(x 0)=a ∨ -(x 0)= -a ↔ x 0=a ∨ x 0= -a
  constructor <;> rintro (h|h)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

def reflectSpatialST (z:SpaceTime 1) : SpaceTime 1 := (-z.1,z.2)

lemma symmetricPair_domain_reflect (a:ℝ) (w:RenewalPhase) (z:SpaceTime 1) :
    reflectSpatialST z∈renewalAcceptedDomain (symmetricPair a) w↔
      z∈renewalAcceptedDomain (symmetricPair a) w := by
  unfold reflectSpatialST renewalAcceptedDomain
  simp only [mem_setOf_eq,symmetricPair_neg_iff]

lemma reflectSpatialTrajectory (c:Clock) (z:SpaceTime 1) (p:SpatialPath 1) (u:ℝ≥0) :
    trajectory c (reflectSpatialST z) (-p) u=reflectSpatialST (trajectory c z p u) := by
  apply Prod.ext
  · change -z.1+√(2:ℝ) • (-p) u=-(z.1+√(2:ℝ) • p u)
    simp [smul_neg,add_comm]
  · rfl

theorem symmetricPair_exit_reflect (a:ℝ) (w:RenewalPhase) (z:SpaceTime 1) (p:SpatialPath 1) :
    exitTime .forward (renewalAcceptedDomain (symmetricPair a) w) (reflectSpatialST z) (-p)=
      exitTime .forward (renewalAcceptedDomain (symmetricPair a) w) z p := by
  have h : hitTimes .forward (renewalAcceptedDomain (symmetricPair a) w) (reflectSpatialST z) (-p)=
      hitTimes .forward (renewalAcceptedDomain (symmetricPair a) w) z p := by
    ext u
    simp only [hitTimes,mem_setOf_eq,reflectSpatialTrajectory,symmetricPair_domain_reflect]
  unfold exitTime
  rw [h]

def pairSideTest (a:ℝ) (w:RenewalPhase) (side:Bool) (f:ℝ→ℝ≥0∞)
    (v:RenewalReleaseSample) : ℝ≥0∞ :=
  if renewalAcceptedRunTime (symmetricPair a) w v≠⊤ ∧
    (renewalAcceptedRecord (symmetricPair a) w v).2 0=(if side=false then a else -a)
  then f (renewalAcceptedRecord (symmetricPair a) w v).1 else 0

lemma pairSideTest_measurable (a:ℝ) (w:RenewalPhase) (side:Bool) {f:ℝ→ℝ≥0∞}
    (hf:Measurable f) : Measurable (pairSideTest a w side f) := by
  have hC := symmetricPair_closed a
  have hR := renewalAcceptedRecord_measurable hC w
  exact Measurable.ite ((measurableSet_eq_fun (renewalAcceptedRunTime_measurable hC w) measurable_const).compl.inter
    (measurableSet_eq_fun ((PiLp.continuous_apply 2 _ 0).measurable.comp hR.snd) measurable_const))
    (hf.comp hR.fst) measurable_const

theorem pairSideTest_reflect (a:ℝ) (w:RenewalPhase) (f:ℝ→ℝ≥0∞)
    (s:RenewalReleaseState) (p:SpatialPath 1) :
    pairSideTest a w false f ((s.1,-s.2),-p)=pairSideTest a w true f (s,p) := by
  have he := symmetricPair_exit_reflect a w (renewalStateST s) p
  change renewalAcceptedRunTime (symmetricPair a) w ((s.1,-s.2),-p)=
    renewalAcceptedRunTime (symmetricPair a) w (s,p) at he
  have hRecord : renewalAcceptedRecord (symmetricPair a) w ((s.1,-s.2),-p)=
      ((renewalAcceptedRecord (symmetricPair a) w (s,p)).1,
        -(renewalAcceptedRecord (symmetricPair a) w (s,p)).2) := by
    unfold renewalAcceptedRecord
    rw [he]
    change (timeValue (trajectory .forward (reflectSpatialST (renewalStateST s)) (-p) _).2,
       (trajectory .forward (reflectSpatialST (renewalStateST s)) (-p) _).1)=_
    rw [reflectSpatialTrajectory]
    rfl
  unfold pairSideTest
  rw [he,hRecord]
  simp only [if_pos rfl,if_true,if_neg (by decide : true≠false)]
  have hCond : (-(renewalAcceptedRecord (symmetricPair a) w (s,p)).2) 0=a ↔
      (renewalAcceptedRecord (symmetricPair a) w (s,p)).2 0= -a := by
    change -(renewalAcceptedRecord (symmetricPair a) w (s,p)).2 0=a ↔ _
    constructor <;> intro h <;> linarith
  simp only [hCond]

def pairSideExpect (a:ℝ) (w:RenewalPhase) (side:Bool) (f:ℝ→ℝ≥0∞)
    (s:RenewalReleaseState) : ℝ≥0∞ :=
  ∫⁻p,pairSideTest a w side f (s,p) ∂wienerMeasure 1

lemma pairSideExpect_measurable (a:ℝ) (w:RenewalPhase) (side:Bool) {f:ℝ→ℝ≥0∞}
    (hf:Measurable f) : Measurable (pairSideExpect a w side f) :=
  (pairSideTest_measurable a w side hf).lintegral_prod_right'

theorem actual_pair_midpoint_equal (a:ℝ) (w:RenewalPhase) {f:ℝ→ℝ≥0∞}
    (hf:Measurable f) (s:ℝ) :
    pairSideExpect a w false f (s,0)=pairSideExpect a w true f (s,0) := by
  let F (p:SpatialPath 1) := pairSideTest a w false f ((s,0),p)
  have hF : Measurable F := (pairSideTest_measurable a w false hf).comp
    (measurable_const.prodMk measurable_id)
  have hm : Measure.map (fun p:SpatialPath 1=>-p) (wienerMeasure 1)=wienerMeasure 1 :=
    actual_wiener_neg (wienerLaw_actual 1)
  change (∫⁻p,F p ∂wienerMeasure 1)=_
  calc
    _=∫⁻p,F p ∂Measure.map (fun p:SpatialPath 1=>-p) (wienerMeasure 1) := by rw [hm]
    _=∫⁻p,F (-p) ∂wienerMeasure 1 := lintegral_map hF spatialPath_neg_measurable
    _=_ := by
      unfold F pairSideExpect
      apply lintegral_congr
      intro p
      simpa using pairSideTest_reflect a w f (s,0) p

end Caloric.Actual
