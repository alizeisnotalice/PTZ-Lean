import Caloric.ActualSourceOuterFaceForward

/-! Actual bounded domain time reflection and both-clock outer
face null transfer. Each spatial strip is fixed, each temporal
strip is paired with its opposite sign, original periodic obstacle
is symmetric, and the component containing zero is preserved.
Source-only pending primary geometry and own foreground replay. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

def sourceMirrorStrip {n:ℕ}(I:SourceStripIndex n):SourceStripIndex n:=
  match I.2.2 with
  | none=>(!I.1,I.2.1,none)
  | some _=>I

theorem sourceMirrorStrip_involutive {n:ℕ}:Involutive (@sourceMirrorStrip n):=by
  rintro ⟨b,j,i⟩
  cases i <;> cases b <;> rfl

theorem sourceMirrorStrip_length {n:ℕ}(I:SourceStripIndex n):
    sourceStripLength (sourceMirrorStrip I)=sourceStripLength I:=by
  rcases I with ⟨b,j,i⟩
  cases i <;> rfl

theorem sourceMirrorStrip_shift {n:ℕ}(I:SourceStripIndex n):
    sourceStripShift (sourceMirrorStrip I)=sourceStripShift I:=by
  rcases I with ⟨b,j,i⟩
  cases i <;> rfl

theorem sourceMirrorStrip_axis {n:ℕ}(I:SourceStripIndex n):
    sourceStripAxis (sourceMirrorStrip I)=sourceStripAxis I:=by
  rcases I with ⟨b,j,i⟩
  cases i <;> rfl

theorem sourceMirrorStrip_closed {n:ℕ}(I:SourceStripIndex n)(z:SpaceTime (n+1)):
    timeReflect z∈sourceStripClosed (sourceMirrorStrip I)↔z∈sourceStripClosed I:=by
  rcases I with ⟨side,j,i⟩
  cases i with
  | some i=>rfl
  | none=>
    cases side
    · change -timeValue z.2∈Icc (sourceStripBase j) (sourceStripBase (j+1))↔
        timeValue z.2∈Icc (-sourceStripBase (j+1)) (-sourceStripBase j)
      constructor <;> intro h <;> exact ⟨by linarith [h.2],by linarith [h.1]⟩
    · change -timeValue z.2∈Icc (-sourceStripBase (j+1)) (-sourceStripBase j)↔
        timeValue z.2∈Icc (sourceStripBase j) (sourceStripBase (j+1))
      constructor <;> intro h <;> exact ⟨by linarith [h.2],by linarith [h.1]⟩

theorem sourceMirrorStrip_obstacle {n:ℕ}(D:Set (SpaceTime 1))(I:SourceStripIndex n)
    (z:SpaceTime (n+1)):
    timeReflect z∈sourceCutStripObstacle D (sourceMirrorStrip I)↔z∈sourceCutStripObstacle D I:=by
  unfold sourceCutStripObstacle sourceFullStripObstacle
  rw [sourceMirrorStrip_axis,sourceMirrorStrip_shift,sourceMirrorStrip_length]
  change (timeReflect z∈actualSourceScaledPeriodic (sourceStripAxis I) (sourceStripLength I^2) (sourceStripShift I) D∧
    timeReflect z∈sourceStripClosed (sourceMirrorStrip I))↔_
  rw [sourceMirrorStrip_closed]
  have hd:0<sourceStripLength I^2:=pow_pos (sourceStripLength_pos I) _
  let C:=actualSourceScaledPeriodic (sourceStripAxis I) (sourceStripLength I^2) (sourceStripShift I) D
  have hS:timeReflect '' C=C:=actualSourceScaledPeriodic_symmetry _ hd _ _
  have hEq:timeReflect z∈C↔z∈C:=by
    constructor
    · intro hz
      have he:timeReflect (timeReflect z)∈timeReflect '' C:=mem_image_of_mem _ hz
      rwa [hS,timeReflect_involutive] at he
    · intro hz
      rw [←hS]
      exact mem_image_of_mem _ hz
  rw [hEq]
  rfl

theorem sourceBoundedRemainder_timeReflect {n:ℕ}(D:Set (SpaceTime 1)):
    timeReflect '' sourceBoundedRemainder (n:=n) D=sourceBoundedRemainder D:=by
  let U:=sourceBoundedRemainder (n:=n) D
  have hMap:MapsTo timeReflect U U:=by
    intro z hz
    change z∈sourceOpenBox (n+1) 1∧z∉⋃I:SourceStripIndex n,sourceCutStripObstacle D I at hz
    change timeReflect z∈sourceOpenBox (n+1) 1∧timeReflect z∉⋃I:SourceStripIndex n,sourceCutStripObstacle D I
    refine ⟨?_,?_⟩
    · exact ⟨hz.1.1,by simpa [timeReflect,abs_neg] using hz.1.2⟩
    · intro h
      obtain ⟨I,hI⟩:=mem_iUnion.mp h
      have hJ:timeReflect z∈sourceCutStripObstacle D (sourceMirrorStrip (sourceMirrorStrip I)):=by
        rwa [sourceMirrorStrip_involutive]
      exact hz.2 (mem_iUnion.2 ⟨sourceMirrorStrip I,(sourceMirrorStrip_obstacle D _ z).mp hJ⟩)
  apply le_antisymm (image_subset_iff.mpr hMap)
  intro z hz
  exact ⟨timeReflect z,hMap hz,timeReflect_involutive z⟩

def sourceTimeReflectHomeomorph (n:ℕ):SpaceTime n≃ₜ SpaceTime n where
  toFun:=timeReflect
  invFun:=timeReflect
  left_inv:=timeReflect_involutive
  right_inv:=timeReflect_involutive
  continuous_toFun:=timeReflect_isometry.continuous
  continuous_invFun:=timeReflect_isometry.continuous

theorem sourceBoundedDomain_timeReflect {n:ℕ}(D:Set (SpaceTime 1)):
    timeReflect '' sourceBoundedDomain (n:=n) D=sourceBoundedDomain D:=by
  let U:=sourceBoundedRemainder (n:=n) D
  let z:SpaceTime (n+1):=(0,timeMake 0)
  have hz:z∈U:=sourceBoundedRemainder_central D (by simp [sourceOpenBox,z])
  let R:=sourceTimeReflectHomeomorph (n+1)
  have h:=R.image_connectedComponentIn hz
  change timeReflect '' connectedComponentIn U z=
    connectedComponentIn (timeReflect '' U) (timeReflect z) at h
  have hZ:timeReflect z=z:=by simp [timeReflect,z]
  rwa [sourceBoundedRemainder_timeReflect,hZ] at h

theorem actual_source_all_outer_faces_forward {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    {z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) D):
    caloricMeasure (wienerMeasure (n+1)) .forward (sourceBoundedDomain D) z (sourceOuterFace (n+1))=0:=by
  let μ:=caloricMeasure (wienerMeasure (n+1)) .forward (sourceBoundedDomain D) z
  let S(i:Fin (n+1))(b:Bool):Set (SpaceTime (n+1)):={w|sourceSignedCoordinate b i w=1}
  let T(b:Bool):Set (SpaceTime (n+1)):={w|timeValue w.2=if b then 1 else -1}
  have hS(i:Fin (n+1))(b:Bool):μ (S i b)=0:=
    actual_source_spatial_face_forward hD hX hT hBase b i hz
  have hTime(b:Bool):μ (T b)=0:=by
    cases b
    · exact actual_source_initial_time_face_forward hD hX hT hz
    · exact actual_source_terminal_time_face_forward hD hX hT hBase hz
  have hSub:sourceOuterFace (n+1)⊆(⋃i:Fin (n+1),⋃b:Bool,S i b)∪(⋃b:Bool,T b):=by
    intro w hw
    rcases hw with ⟨i,hi⟩|ht
    · rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hi with h|h
      · exact Or.inl (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨true,h⟩⟩)
      · exact Or.inl (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨false,by change -w.1 i=1;linarith⟩⟩)
    · rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp ht with h|h
      · exact Or.inr (mem_iUnion.2 ⟨true,h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨false,h⟩)
  apply measure_mono_null hSub
  apply measure_union_null
  · exact measure_iUnion_null fun i=>measure_iUnion_null (hS i)
  · exact measure_iUnion_null hTime

theorem actual_source_all_outer_faces_both {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    (c:Clock){z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) D):
    caloricMeasure (wienerMeasure (n+1)) c (sourceBoundedDomain D) z (sourceOuterFace (n+1))=0:=by
  let Ω:=sourceBoundedDomain (n:=n) D
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hD hX hT
  cases c
  · have hZ:timeReflect z∈Ω:=by
      have h:timeReflect z∈timeReflect '' Ω:=mem_image_of_mem _ hz
      rwa [sourceBoundedDomain_timeReflect] at h
    have h:=reflection_caloricMeasure (wienerMeasure (n+1)) .forward hΩ (timeReflect z)
    rw [sourceBoundedDomain_timeReflect,timeReflect_involutive] at h
    change caloricMeasure (wienerMeasure (n+1)) .backward Ω z=_
      at h
    rw [h,Measure.map_apply timeReflect_isometry.continuous.measurable (sourceOuterFace_measurable _)]
    have hEq:timeReflect ⁻¹' sourceOuterFace (n+1)=sourceOuterFace (n+1):=by
      ext w;simp [sourceOuterFace,timeReflect,abs_neg]
    rw [hEq]
    exact actual_source_all_outer_faces_forward hD hX hT hBase hZ
  · exact actual_source_all_outer_faces_forward hD hX hT hBase hz

end Caloric.Actual
