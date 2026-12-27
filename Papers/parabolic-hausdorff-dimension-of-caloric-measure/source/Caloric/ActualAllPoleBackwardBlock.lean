import Caloric.ActualAllPoleOpenBlock

/-! Literal reflection about the midpoint of a block [0,L].
The backward kernel is proved equal to actual backward
Wiener first exit, not postulated from an arbitrary forward
kernel. The reflected reference is exactly the actual
same weighted entrance at time L. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1400000

def actualBlockReflect {n:ℕ}(L:ℝ)(z:SpaceTime n):SpaceTime n:=
  (z.1,timeMake (L-timeValue z.2))

theorem actualBlockReflect_involutive {n:ℕ}(L:ℝ):
    Function.Involutive (actualBlockReflect (n:=n) L):=by
  intro z
  unfold actualBlockReflect
  simp only [timeValue_make]
  rw [show L-(L-timeValue z.2)=timeValue z.2 by ring,timeMake_value]

theorem actualBlockReflect_continuous {n:ℕ}(L:ℝ):Continuous (actualBlockReflect (n:=n) L):=
  continuous_fst.prodMk (continuous_timeMake.comp (continuous_const.sub (continuous_timeValue.comp continuous_snd)))

theorem actualBlockReflect_image {n:ℕ}(L:ℝ)(Ω:Set (SpaceTime n)):
    actualBlockReflect L '' Ω=actualBlockReflect L ⁻¹' Ω:=by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    change actualBlockReflect L (actualBlockReflect L y)∈Ω
    rwa [actualBlockReflect_involutive L y]
  · intro hz
    exact ⟨actualBlockReflect L z,hz,actualBlockReflect_involutive L z⟩

theorem actualBlockReflect_open {n:ℕ}(L:ℝ){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    IsOpen (actualBlockReflect L '' Ω):=by
  rw [actualBlockReflect_image]
  exact hΩ.preimage (actualBlockReflect_continuous L)

theorem actualBlockReflect_trajectory {n:ℕ}(L:ℝ)(c:Clock)(z:SpaceTime n)(p:SpatialPath n)(u:ℝ≥0):
    actualBlockReflect L (trajectory c z p u)=
      trajectory (oppositeClock c) (actualBlockReflect L z) p u:=by
  cases c <;> simp [trajectory,actualBlockReflect,oppositeClock,clockTime] <;> ring

theorem actualBlockReflect_exitTime {n:ℕ}(L:ℝ)(c:Clock)(Ω:Set (SpaceTime n))
    (z:SpaceTime n)(p:SpatialPath n):
    exitTime (oppositeClock c) (actualBlockReflect L '' Ω) (actualBlockReflect L z) p=
      exitTime c Ω z p:=by
  have he:hitTimes (oppositeClock c) (actualBlockReflect L '' Ω) (actualBlockReflect L z) p=
      hitTimes c Ω z p:=by
    ext u
    unfold hitTimes
    rw [actualBlockReflect_image]
    simp only [mem_setOf_eq,←actualBlockReflect_trajectory,mem_preimage]
    rw [actualBlockReflect_involutive L (trajectory c z p u)]
  unfold exitTime
  rw [he]

theorem actualBlockReflect_caloricMeasure {n:ℕ}(L:ℝ)(c:Clock)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    caloricMeasure (wienerMeasure n) (oppositeClock c) (actualBlockReflect L '' Ω) (actualBlockReflect L z)=
      Measure.map (actualBlockReflect L) (caloricMeasure (wienerMeasure n) c Ω z):=by
  have hFinite:finiteExitSet (oppositeClock c) (actualBlockReflect L '' Ω) (actualBlockReflect L z)=finiteExitSet c Ω z:=by
    ext p
    simp [finiteExitSet,actualBlockReflect_exitTime]
  unfold caloricMeasure
  rw [hFinite,Measure.map_map (actualBlockReflect_continuous L).measurable (exitPoint_measurable hΩ z)]
  congr 1
  funext p
  unfold exitPoint
  rw [actualBlockReflect_exitTime]
  exact (actualBlockReflect_trajectory L c z p _).symm

theorem actualPhysicalHitKernel_caloric {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    actualPhysicalHitKernel hΩ z=caloricMeasure (wienerMeasure n) .forward Ω z:=
  actualPhysicalHitKernel_measure hΩ z

def actualBackwardHitKernel {n:ℕ}(L:ℝ){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    Kernel (SpaceTime n) (SpaceTime n):=
  ((actualPhysicalHitKernel (actualBlockReflect_open L hΩ)).comap
    (actualBlockReflect L) (actualBlockReflect_continuous L).measurable).map (actualBlockReflect L)

instance {n:ℕ}(L:ℝ){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    IsFiniteKernel (actualBackwardHitKernel L hΩ):=by
  unfold actualBackwardHitKernel
  infer_instance

theorem actualBackwardHitKernel_caloric {n:ℕ}(L:ℝ){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    actualBackwardHitKernel L hΩ z=caloricMeasure (wienerMeasure n) .backward Ω z:=by
  have hR:Measurable (actualBlockReflect (n:=n) L):=(actualBlockReflect_continuous L).measurable
  unfold actualBackwardHitKernel
  rw [Kernel.map_apply _ hR,Kernel.comap_apply,actualPhysicalHitKernel_caloric]
  have h:=actualBlockReflect_caloricMeasure L .backward hΩ z
  change caloricMeasure (wienerMeasure n) .forward (actualBlockReflect L '' Ω) (actualBlockReflect L z)=_ at h
  rw [h,Measure.map_map hR hR]
  have he:actualBlockReflect (n:=n) L∘actualBlockReflect L=id:=funext (actualBlockReflect_involutive L)
  rw [he,Measure.map_id]

def actualBlockBackwardReference {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(C:Set (Spatial 1))(L:ℝ):
    Measure (SpaceTime 1):=
  (Measure.map (actualBlockReflect L) (allPoleEntranceLaw C)).bind (actualBackwardHitKernel L hΩ)

theorem actualBlockBackwardReference_reflect {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(C:Set (Spatial 1))(L:ℝ):
    actualBlockBackwardReference hΩ C L=
      Measure.map (actualBlockReflect L) (actualReferenceHit (actualBlockReflect_open L hΩ) C):=by
  let R:=actualBlockReflect (n:=1) L
  have hR:Measurable R:=(actualBlockReflect_continuous L).measurable
  let K:=actualPhysicalHitKernel (actualBlockReflect_open L hΩ)
  let η:=allPoleEntranceLaw C
  let B:=actualBackwardHitKernel L hΩ
  ext E hE
  change ((Measure.map R η).bind B) E=Measure.map R (η.bind K) E
  rw [Measure.bind_apply hE (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hE) hR,
    Measure.map_apply hR hE,Measure.bind_apply (hR hE) (Kernel.measurable _).aemeasurable]
  apply lintegral_congr
  intro z
  change actualBackwardHitKernel L hΩ (R z) E=K z (R ⁻¹' E)
  unfold actualBackwardHitKernel
  rw [Kernel.map_apply _ hR,Kernel.comap_apply]
  change Measure.map R (K (R (R z))) E=K z (R ⁻¹' E)
  rw [show R (R z)=z from actualBlockReflect_involutive L z,Measure.map_apply hR hE]

theorem actualBlockBackwardReference_entrance (C:Set (Spatial 1))(L:ℝ):
    Measure.map (actualBlockReflect L) (allPoleEntranceLaw C)=
      Measure.map (fun x:Spatial 1=>(x,timeMake L)) ((volume:Measure (Spatial 1)).withDensity (allPoleEntranceWeight C)):=by
  unfold allPoleEntranceLaw
  have hEntrance:Measurable (fun x:Spatial 1=>(x,timeMake 0)):=measurable_id.prodMk measurable_const
  rw [Measure.map_map (actualBlockReflect_continuous L).measurable hEntrance]
  congr 1
  funext x
  simp [actualBlockReflect]

/-- All actual backward hits from any interior pole are
absolutely continuous with respect to the genuine same
weighted reference entrance at the upper block face. -/
theorem actualAllPole_backward_reference_ac {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    (hNull:(volume:Measure (Spatial 1)) C=0){Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)
    (hSub:actualStaticCarrierDomain C⊆Ω)(L:ℝ)
    (hTime:∀y:SpaceTime 1,y∉Ω→timeValue y.2≤L)
    {z:SpaceTime 1}(hz:z∈Ω):
    caloricMeasure (wienerMeasure 1) .backward Ω z≪actualBlockBackwardReference hΩ C L:=by
  let R:=actualBlockReflect (n:=1) L
  let U:=R '' Ω
  have hR:Measurable R:=(actualBlockReflect_continuous L).measurable
  have hU:IsOpen U:=actualBlockReflect_open L hΩ
  have hUn:Uᶜ.Nonempty:=by
    obtain ⟨y,hy⟩:=hOn
    refine ⟨R y,?_⟩
    rw [show U=R ⁻¹' Ω from actualBlockReflect_image L Ω]
    change R (R y)∉Ω
    rw [show R (R y)=y from actualBlockReflect_involutive L y]
    exact hy
  have hSubU:actualStaticCarrierDomain C⊆U:=by
    intro y hy
    rw [show U=R ⁻¹' Ω from actualBlockReflect_image L Ω]
    exact hSub hy
  have hTimeU:∀y:SpaceTime 1,y∉U→0≤timeValue y.2:=by
    intro y hy
    rw [show U=R ⁻¹' Ω from actualBlockReflect_image L Ω] at hy
    have hY:=hTime (R y) hy
    change L-timeValue y.2≤L at hY
    linarith
  have hStart:R z∈U:=mem_image_of_mem R hz
  have hAC:=actualAllPole_reference_ac hC hCn hNull hU hUn hSubU hTimeU hStart
  rw [←actualBackwardHitKernel_caloric L hΩ z,actualBlockBackwardReference_reflect]
  unfold actualBackwardHitKernel
  rw [Kernel.map_apply _ hR,Kernel.comap_apply]
  apply Measure.AbsolutelyContinuous.mk
  intro E hE he
  rw [Measure.map_apply hR hE] at he ⊢
  exact hAC he

end Caloric.Actual
