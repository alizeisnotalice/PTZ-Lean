import Caloric.ActualSourceTimeFaceImmediate
import Caloric.ActualImmediateAffineTransfer
import Caloric.ActualGaussianHalf
import Caloric.ActualPointReturn

/-! All outer spatial faces and time faces are true immediate-return
points for both clocks. For spatial faces a single free Gaussian
coordinate has outward sign with probability 1/2 at every positive
lag, and the actual germ law upgrades it. The inward time faces
use the genuine complete-strip recurrence, not a zero-time exit.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

theorem actual_wiener_coordinate_negative_half {n:ℕ}(i:Fin n){t:ℝ≥0}(ht:0<t):
    wienerMeasure n {p|√(2:ℝ)*p t i<0}=1/2:=by
  let S:Set (SpatialPath n):={p|0<√(2:ℝ)*p t i}
  have hme:Measurable (fun p:SpatialPath n=>p t i):=
    (PiLp.continuous_apply 2 (fun _:Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)
  have hM:MeasurableSet S:=measurableSet_lt measurable_const (measurable_const.mul hme)
  have he:{p:SpatialPath n|√(2:ℝ)*p t i<0}=(fun p:SpatialPath n=>-p)⁻¹'S:=by
    ext p
    simp only [S,mem_setOf_eq,mem_preimage,ContinuousMap.neg_apply,PiLp.neg_apply,mul_neg,neg_pos]
  rw [he,←Measure.map_apply spatialPath_neg_measurable hM,actual_wiener_neg (wienerLaw_actual n)]
  exact actual_wiener_coordinate_positive_half i ht

theorem actual_spatial_face_immediate {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (i:Fin n)(hBox:∀w∈Ω,|w.1 i|<1)(c:Clock)(z:SpaceTime n)
    (hz:|z.1 i|=1):
    wienerMeasure n (actualImmediateReturn c Ω z)=1:=by
  have hC:Ωᶜ.Nonempty:=⟨z,fun h=>by linarith [hBox z h]⟩
  apply actualImmediateReturn_of_small_hits (c:=c) hΩ hC z (q:=1/2) (by norm_num)
  intro s hs
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hz with hpos|hneg
  · rw [←actual_wiener_coordinate_positive_half i hs]
    apply measure_mono
    intro p hp
    refine ⟨s,hs,le_rfl,?_⟩
    intro hIn
    have hh:=hBox _ hIn
    change |z.1 i+√(2:ℝ)*p s i|<1 at hh
    have hR:0<√(2:ℝ)*p s i:=hp
    linarith [(abs_lt.mp hh).2]
  · rw [←actual_wiener_coordinate_negative_half i hs]
    apply measure_mono
    intro p hp
    refine ⟨s,hs,le_rfl,?_⟩
    intro hIn
    have hh:=hBox _ hIn
    change |z.1 i+√(2:ℝ)*p s i|<1 at hh
    have hR:√(2:ℝ)*p s i<0:=hp
    linarith [(abs_lt.mp hh).1]

theorem actual_time_outward_immediate {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hBox:∀w∈Ω,|timeValue w.2|<1)(c:Clock)(z:SpaceTime n)
    (hz:match c with |.forward=>timeValue z.2=1|.backward=>timeValue z.2= -1):
    wienerMeasure n (actualImmediateReturn c Ω z)=1:=by
  have hEq:actualImmediateReturn c Ω z=univ:=by
    ext p
    constructor
    · intro _;exact mem_univ _
    · intro _ s hs
      refine ⟨s,hs,le_rfl,?_⟩
      intro h
      have hh:=hBox _ h
      cases c
      · change timeValue z.2= -1 at hz
        change |timeValue z.2-(s:ℝ)|<1 at hh
        linarith [(abs_lt.mp hh).1,show 0<(s:ℝ) from hs]
      · change timeValue z.2=1 at hz
        change |timeValue z.2+(s:ℝ)|<1 at hh
        linarith [(abs_lt.mp hh).2,show 0<(s:ℝ) from hs]
  rw [hEq,measure_univ]

theorem actual_source_outer_face_immediate {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    (c:Clock)(z:SpaceTime (n+1))(hz:z∈sourceOuterFace (n+1)):
    wienerMeasure (n+1) (actualImmediateReturn c (sourceBoundedDomain D) z)=1:=by
  let Ω:=sourceBoundedDomain (n:=n) D
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hD hX hT
  rcases hz with ⟨i,hi⟩|ht
  · exact actual_spatial_face_immediate hΩ i (fun w hw=>(sourceBoundedDomain_subset_box D hw).1 i) c z hi
  · have hBox:∀w∈Ω,|timeValue w.2|<1:=fun w hw=>(sourceBoundedDomain_subset_box D hw).2
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp ht with hpos|hneg
    · cases c
      · have hZ:timeValue (timeReflect z).2= -1:=by simp [timeReflect,hpos]
        have hR:=actual_source_time_inward_immediate hD hX hT hBase (timeReflect z) hZ
        have hC:Ωᶜ.Nonempty:=⟨z,fun h=>by linarith [hBox z h]⟩
        have h:=actual_immediate_reflect 0 .backward hΩ hC z
        have he:actualBlockReflect 0 ⁻¹' Ω=Ω:=by
          have he':actualBlockReflect 0 '' Ω=Ω:=by
            have hEq:actualBlockReflect (n:=n+1) 0=timeReflect:=by
              funext w
              simp [actualBlockReflect,timeReflect]
            rw [hEq]
            exact sourceBoundedDomain_timeReflect (n:=n) D
          rwa [←actualBlockReflect_image]
        rw [he] at h
        exact h.trans (by simpa [actualBlockReflect,timeReflect,oppositeClock] using hR)
      · exact actual_time_outward_immediate hΩ hBox .forward z hpos
    · cases c
      · exact actual_time_outward_immediate hΩ hBox .backward z hneg
      · exact actual_source_time_inward_immediate hD hX hT hBase z hneg

end Caloric.Actual
