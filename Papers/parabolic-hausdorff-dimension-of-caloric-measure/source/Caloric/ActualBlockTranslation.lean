import Caloric.ActualCountableObstacleExit

/-! True space/time translations, both physical clocks, exact
finite-hit law on translated obstacles. Affine motion of the
same continuous Wiener path, no new stochastic experiment.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def actualBlockTranslate {n:ℕ}(a:Spatial n)(b:ℝ)(z:SpaceTime n):SpaceTime n:=
  (z.1+a,timeMake (timeValue z.2+b))

theorem actualBlockTranslate_continuous {n:ℕ}(a:Spatial n)(b:ℝ):
    Continuous (actualBlockTranslate a b):=
  (continuous_fst.add continuous_const).prodMk
    (continuous_timeMake.comp ((continuous_timeValue.comp continuous_snd).add continuous_const))

theorem actualBlockTranslate_inverse {n:ℕ}(a:Spatial n)(b:ℝ)(z:SpaceTime n):
    actualBlockTranslate (-a) (-b) (actualBlockTranslate a b z)=z:=by
  unfold actualBlockTranslate
  simp

theorem actualBlockTranslate_inverse' {n:ℕ}(a:Spatial n)(b:ℝ)(z:SpaceTime n):
    actualBlockTranslate a b (actualBlockTranslate (-a) (-b) z)=z:=by
  simpa only [neg_neg] using actualBlockTranslate_inverse (-a) (-b) z

theorem actualBlockTranslate_isometry {n:ℕ}(a:Spatial n)(b:ℝ):
    Isometry (actualBlockTranslate a b):=by
  apply Isometry.of_dist_eq
  intro z w
  rw [parabolic_dist,parabolic_dist]
  unfold actualBlockTranslate
  simp only [timeValue_make]
  rw [show z.1+a-(w.1+a)=z.1-w.1 by abel]
  rw [show timeValue z.2+b-(timeValue w.2+b)=timeValue z.2-timeValue w.2 by ring]

theorem actualBlockReflect_isometry {n:ℕ}(L:ℝ):
    Isometry (actualBlockReflect (n:=n) L):=by
  apply Isometry.of_dist_eq
  intro z w
  rw [parabolic_dist,parabolic_dist]
  unfold actualBlockReflect
  simp only [timeValue_make]
  rw [show L-timeValue z.2-(L-timeValue w.2)=-(timeValue z.2-timeValue w.2) by ring,abs_neg]

theorem actualBlockTranslate_image {n:ℕ}(a:Spatial n)(b:ℝ)(D:Set (SpaceTime n)):
    actualBlockTranslate a b '' D=actualBlockTranslate (-a) (-b) ⁻¹' D:=by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    change actualBlockTranslate (-a) (-b) (actualBlockTranslate a b y)∈D
    rwa [actualBlockTranslate_inverse]
  · intro hz
    exact ⟨actualBlockTranslate (-a) (-b) z,hz,actualBlockTranslate_inverse' a b z⟩

theorem actualBlockTranslate_trajectory {n:ℕ}(a:Spatial n)(b:ℝ)(c:Clock)
    (z:SpaceTime n)(p:SpatialPath n)(u:ℝ≥0):
    actualBlockTranslate a b (trajectory c z p u)=trajectory c (actualBlockTranslate a b z) p u:=by
  apply Prod.ext
  · change z.1+√(2:ℝ)•p u+a=z.1+a+√(2:ℝ)•p u
    abel
  · cases c <;> simp [actualBlockTranslate,trajectory,clockTime] <;> ring

theorem actualBlockTranslate_exitTime {n:ℕ}(a:Spatial n)(b:ℝ)(c:Clock)(Ω:Set (SpaceTime n))
    (z:SpaceTime n)(p:SpatialPath n):
    exitTime c (actualBlockTranslate a b ⁻¹' Ω) z p=exitTime c Ω (actualBlockTranslate a b z) p:=by
  have he:hitTimes c (actualBlockTranslate a b ⁻¹' Ω) z p=
      hitTimes c Ω (actualBlockTranslate a b z) p:=by
    ext u
    unfold hitTimes
    change actualBlockTranslate a b (trajectory c z p u)∉Ω↔trajectory c (actualBlockTranslate a b z) p u∉Ω
    rw [actualBlockTranslate_trajectory]
  unfold exitTime
  rw [he]

theorem actualBlockTranslate_caloric {n:ℕ}(a:Spatial n)(b:ℝ)(c:Clock)(P:Measure (SpatialPath n))
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    Measure.map (actualBlockTranslate a b) (caloricMeasure P c (actualBlockTranslate a b ⁻¹' Ω) z)=
      caloricMeasure P c Ω (actualBlockTranslate a b z):=by
  let T:=actualBlockTranslate a b
  have hT:Measurable T:=(actualBlockTranslate_continuous a b).measurable
  let U:=T⁻¹' Ω
  have hU:IsOpen U:=hΩ.preimage (actualBlockTranslate_continuous a b)
  ext E hE
  rw [Measure.map_apply hT hE,caloricMeasure_finiteExitTarget P c hU z (hT hE),
    caloricMeasure_finiteExitTarget P c hΩ (T z) hE]
  congr 1
  ext p
  change (exitTime c (actualBlockTranslate a b ⁻¹' Ω) z p≠⊤∧
    actualBlockTranslate a b (exitPoint c (actualBlockTranslate a b ⁻¹' Ω) z p)∈E)↔
    (exitTime c Ω (actualBlockTranslate a b z) p≠⊤∧exitPoint c Ω (actualBlockTranslate a b z) p∈E)
  unfold exitPoint
  rw [actualBlockTranslate_exitTime,actualBlockTranslate_trajectory]

/-- Forward/backward original laws of a translated compact
obstacle: exact pushforward by the true translation. -/
theorem actualBlockTranslate_obstacle_caloric {n:ℕ}(a:Spatial n)(b:ℝ)(c:Clock)(P:Measure (SpatialPath n))
    {D:Set (SpaceTime n)}(hD:IsClosed D)(z:SpaceTime n):
    caloricMeasure P c (actualBlockTranslate a b '' D)ᶜ z=
      Measure.map (actualBlockTranslate a b)
        (caloricMeasure P c Dᶜ (actualBlockTranslate (-a) (-b) z)):=by
  have hClosed:IsClosed (actualBlockTranslate a b '' D):=by
    rw [actualBlockTranslate_image]
    exact hD.preimage (actualBlockTranslate_continuous (-a) (-b))
  have h:=actualBlockTranslate_caloric a b c P hClosed.isOpen_compl
    (actualBlockTranslate (-a) (-b) z)
  have he:actualBlockTranslate a b ⁻¹' (actualBlockTranslate a b '' D)ᶜ=Dᶜ:=by
    rw [actualBlockTranslate_image]
    ext y
    change (actualBlockTranslate (-a) (-b) (actualBlockTranslate a b y)∉D)↔y∉D
    rw [actualBlockTranslate_inverse]
  rw [he,actualBlockTranslate_inverse'] at h
  exact h.symm

end Caloric.Actual
