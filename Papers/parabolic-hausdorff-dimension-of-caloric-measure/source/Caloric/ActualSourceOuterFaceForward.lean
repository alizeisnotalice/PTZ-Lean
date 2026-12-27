import Caloric.ActualTimeStripCharge
import Caloric.ActualBoundedStripRemainder

/-! Exact source spatial strip midpoint and time edge application
of the genuine nested survival recurrence. Source geometry imported
only after primary actual kernel verification (currently draft).
Both spatial signs for the forward clock; the lower time face is
impossible by monotonic physical time. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1800000

def sourceSignedCoordinate {n:ℕ}(side:Bool)(i:Fin (n+1))(z:SpaceTime (n+1)):ℝ:=
  if side then z.1 i else -z.1 i

theorem sourceSignedCoordinate_continuous {n:ℕ}(side:Bool)(i:Fin (n+1)):
    Continuous (sourceSignedCoordinate side i):=by
  cases side <;> unfold sourceSignedCoordinate <;> simp only [Bool.false_eq_true,if_false,if_true]
  · exact ((PiLp.continuous_apply 2 _ i).comp continuous_fst).neg
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst

def sourceStripMid (j:ℕ):ℝ:=sourceStripBase j+(sourceStripWidth j:ℝ)/2

theorem sourceStripMid_bounds (j:ℕ):
    sourceStripBase j<sourceStripMid j∧sourceStripMid j<sourceStripBase (j+1):=by
  have h:0<(sourceStripWidth j:ℝ):=sourceStripWidth_pos j
  have hW:=sourceStripBase_width j
  unfold sourceStripMid
  constructor <;> linarith

theorem sourceStripMid_mono:Monotone sourceStripMid:=by
  apply monotone_nat_of_le_succ
  intro j
  exact ((sourceStripMid_bounds j).2.trans (sourceStripMid_bounds (j+1)).1).le

theorem sourceStripMid_lt_one (j:ℕ):sourceStripMid j<1:=
  (sourceStripMid_bounds j).2.trans (sourceStripBase_bounds (j+1)).2

theorem sourceStripMid_tendsto:Tendsto sourceStripMid atTop (𝓝 1):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le sourceStripBase_tendsto
    (sourceStripBase_tendsto.comp (tendsto_add_atTop_nat 1))
    (fun j=>(sourceStripMid_bounds j).1.le) (fun j=>(sourceStripMid_bounds j).2.le)

theorem sourceBoundedDomain_active {n:ℕ}(D:Set (SpaceTime 1))(I:SourceStripIndex n):
    sourceBoundedDomain D∩sourceStripClosed I⊆(sourceFullStripObstacle D I)ᶜ:=by
  intro w hw hD
  have hz: w∈sourceBoundedRemainder (n:=n) D:=connectedComponentIn_subset _ _ hw.1
  exact hz.2 (mem_iUnion.2 ⟨I,⟨hD,hw.2⟩⟩)

theorem sourceSpatialStrip_mid_active {n:ℕ}(side:Bool)(i:Fin (n+1))(j:ℕ)
    {w y:SpaceTime (n+1)}(hw:sourceSignedCoordinate side i w=sourceStripMid j)
    (hy:|y.1 i-w.1 i|<(sourceStripWidth j:ℝ)/2):
    y∈sourceStripOpen (side,j,some i)∧sourceSignedCoordinate side i y<sourceStripMid (j+1):=by
  have hW:=sourceStripBase_width j
  have hM:=sourceStripMid_bounds (j+1)
  have hY:=abs_lt.mp hy
  cases side
  · change -(w.1 i)=sourceStripMid j at hw
    change y.1 i∈Ioo (-sourceStripBase (j+1)) (-sourceStripBase j)∧
      -(y.1 i)<sourceStripMid (j+1)
    unfold sourceStripMid at hw
    exact ⟨⟨by linarith [hY.1],by linarith [hY.2]⟩,by linarith [hY.1,hM.1]⟩
  · change w.1 i=sourceStripMid j at hw
    change y.1 i∈Ioo (sourceStripBase j) (sourceStripBase (j+1))∧
      y.1 i<sourceStripMid (j+1)
    unfold sourceStripMid at hw
    exact ⟨⟨by linarith [hY.1],by linarith [hY.2]⟩,by linarith [hY.2,hM.1]⟩

theorem actual_source_spatial_face_forward {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    (side:Bool)(i:Fin (n+1)){z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) D):
    caloricMeasure (wienerMeasure (n+1)) .forward (sourceBoundedDomain D) z
      {w|sourceSignedCoordinate side i w=1}=0:=by
  let Ω:=sourceBoundedDomain (n:=n) D
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hD hX hT
  have hΩC:Ωᶜ.Nonempty:=by
    refine ⟨(0,timeMake 2),?_⟩
    intro h
    have hBox:=sourceBoundedDomain_subset_box D h
    norm_num [sourceOpenBox] at hBox
  let f:=sourceSignedCoordinate side i
  have hf:=sourceSignedCoordinate_continuous side i
  have hz1:f z<1:=by
    have h:= (sourceBoundedDomain_subset_box D hz).1 i
    cases side
    · exact (neg_le_abs _).trans_lt h
    · exact (le_abs_self _).trans_lt h
  obtain ⟨j0,hj0⟩:=eventually_atTop.1 (sourceStripMid_tendsto.eventually (lt_mem_nhds hz1))
  let r(m:ℕ):ℝ:=sourceStripMid (j0+m)
  have hr:Monotone r:=sourceStripMid_mono.comp (monotone_const.add monotone_id)
  have hzR:z∈actualOpenCut Ω f (r 0):=⟨hz,by simpa [r] using hj0 j0 le_rfl⟩
  apply actual_cut_terminal_face_null hΩ hΩC hf r hr (fun m=>sourceStripMid_lt_one _) hzR
    (c:=1-1/16384) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by norm_num))
  intro m w hw hfw
  let j:=j0+m
  let I:SourceStripIndex n:=(side,j,some i)
  have hLoc:∀y,|y.1 i-w.1 i|<(sourceStripWidth j:ℝ)/2→
      y∈sourceStripOpen I∧f y<r (m+1):=by
    intro y hy
    have hfW:sourceSignedCoordinate side i w=sourceStripMid j:=hfw
    have h:=sourceSpatialStrip_mid_active side i j hfW hy
    change y∈sourceStripOpen I ∧ sourceSignedCoordinate side i y<sourceStripMid (j+1)
    exact h
  have hAct:Ω∩{y| |y.1 i-w.1 i|<(sourceStripWidth j:ℝ)/2}⊆
      (actualSourceScaledPeriodic i ((sourceStripWidth j/4096)^2) (sourceStripShift I) D)ᶜ:=by
    intro y hy
    change y∉sourceFullStripObstacle D I
    exact sourceBoundedDomain_active D I ⟨hy.1,sourceStripOpen_sub_closed I ((hLoc y hy.2).1)⟩
  exact actual_source_spatial_cut_charge i hD hX hT hBase hΩ hf (r (m+1)) (sourceStripShift I)
    w (sourceStripWidth j) (sourceStripWidth_pos j) hAct (fun y hy=>(hLoc y hy).2)

theorem actual_source_terminal_time_face_forward {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    {z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) D):
    caloricMeasure (wienerMeasure (n+1)) .forward (sourceBoundedDomain D) z {w|timeValue w.2=1}=0:=by
  let Ω:=sourceBoundedDomain (n:=n) D
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hD hX hT
  have hΩC:Ωᶜ.Nonempty:=by
    refine ⟨(0,timeMake 2),?_⟩
    intro h
    have hBox:=sourceBoundedDomain_subset_box D h
    norm_num [sourceOpenBox] at hBox
  let f(w:SpaceTime (n+1)):=timeValue w.2
  have hf:Continuous f:=continuous_timeValue.comp continuous_snd
  have hz1:f z<1:=(le_abs_self _).trans_lt (sourceBoundedDomain_subset_box D hz).2
  obtain ⟨j0,hj0⟩:=eventually_atTop.1 (sourceStripBase_tendsto.eventually (lt_mem_nhds hz1))
  let r(m:ℕ):ℝ:=sourceStripBase (j0+m)
  have hr:Monotone r:=sourceStripBase_mono.comp (monotone_const.add monotone_id)
  have hzR:z∈actualOpenCut Ω f (r 0):=⟨hz,by simpa [r] using hj0 j0 le_rfl⟩
  apply actual_cut_terminal_face_null hΩ hΩC hf r hr (fun m=>(sourceStripBase_bounds _).2) hzR
    (c:=1-1/8192) (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by norm_num))
  intro m w hw hfw
  let j:=j0+m
  let I:SourceStripIndex n:=(true,j,none)
  have hW:=sourceStripBase_width j
  have hfw':timeValue w.2=sourceStripBase j:=hfw
  have hNext:timeValue w.2+(sourceStripWidth j:ℝ)=r (m+1):=by
    rw [hfw']
    change sourceStripBase j+(sourceStripWidth j:ℝ)=sourceStripBase (j+1)
    linarith
  have hAct:Ω∩{y|timeValue y.2∈Icc (timeValue w.2) (timeValue w.2+(sourceStripWidth j:ℝ))}⊆
      (actualSourceScaledPeriodic (0:Fin (n+1)) ((sourceStripWidth j/16)^2) 0 D)ᶜ:=by
    intro y hy
    change y∉sourceFullStripObstacle D I
    apply sourceBoundedDomain_active D I
    refine ⟨hy.1,?_⟩
    change timeValue y.2∈Icc (sourceStripBase j) (r (m+1))
    rw [←hfw',←hNext]
    exact hy.2
  have hCharge:=actual_source_time_strip_charge hD hX hT hBase hΩ w (sourceStripWidth j)
    (sourceStripWidth_pos j) (sourceStripWidth_le_one j) hAct
  rwa [hNext] at hCharge

theorem actual_source_initial_time_face_forward {n:ℕ}
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    {z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) D):
    caloricMeasure (wienerMeasure (n+1)) .forward (sourceBoundedDomain D) z {w|timeValue w.2= -1}=0:=by
  let Ω:=sourceBoundedDomain (n:=n) D
  have hΩ:IsOpen Ω:=sourceBoundedDomain_open hD hX hT
  have hZ: -1<timeValue z.2:=(abs_lt.mp (sourceBoundedDomain_subset_box D hz).2).1
  let F:Set (SpaceTime (n+1)):={w|timeValue w.2= -1}
  have hF:MeasurableSet F:=measurableSet_eq_fun (continuous_timeValue.comp continuous_snd).measurable measurable_const
  rw [caloricMeasure_apply _ hΩ _ hF]
  have he:exitPoint .forward Ω z ⁻¹' F∩finiteExitSet .forward Ω z=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro p ⟨hp,hfin⟩
    change timeValue z.2+((exitTime .forward Ω z p).toNNReal:ℝ)= -1 at hp
    linarith [(exitTime .forward Ω z p).toNNReal.2]
  rw [he,measure_empty]

end Caloric.Actual
