import Caloric.ActualDeterministicHitContinuation
import Caloric.ActualAllPoleSurvivorPositive

/-! The original weighted, independent Brownian entrance's
actual alive-position sublaw at a deterministic positive
time. Static exterior survival is a true submeasure of
dynamic survival; reference-null future targets transfer to
Lebesgue-almost every middle state. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1800000

def actualReferenceAlive (C:Set (Spatial 1))(Ω:Set (SpaceTime 1))(T:ℝ≥0):Measure (Spatial 1):=
  Measure.map (fun v:Spatial 1×SpatialPath 1=>(reverseInitial T v).1)
    (((volume:Measure (Spatial 1)).prod (wienerMeasure 1)).withDensity
      (fun v=>allPoleEntranceWeight C v.1*strictSurvivalWeight .forward Ω 0 T v))

theorem actualReferenceAlive_test (C:Set (Spatial 1)){Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(T:ℝ≥0)
    (g:Spatial 1→ℝ≥0∞)(hg:Measurable g):
    (∫⁻x,g x∂actualReferenceAlive C Ω T)=
      ∫⁻y,allPoleEntranceWeight C y*(∫⁻x,g x∂killedPositionLaw .forward Ω ((y,timeMake 0),T))∂volume:=by
  have hw:=allPoleEntranceWeight_measurable C
  let F:Spatial 1×SpatialPath 1→ℝ≥0∞:=fun v=>allPoleEntranceWeight C v.1*strictSurvivalWeight .forward Ω 0 T v
  have hF:Measurable F:=(hw.comp measurable_fst).mul (strictSurvivalWeight_measurable hΩ .forward 0 T)
  have hG:Measurable (fun v:Spatial 1×SpatialPath 1=>g (reverseInitial T v).1):=
    hg.comp (reverseInitial_measurable T).fst
  unfold actualReferenceAlive
  rw [lintegral_map hg (reverseInitial_measurable T).fst,lintegral_withDensity_eq_lintegral_mul _ hF hG]
  rw [lintegral_prod _ (hF.mul hG).aemeasurable]
  apply lintegral_congr
  intro y
  let Q:SpatialPath 1→ℝ≥0∞:=fun p=>strictSurvivalWeight .forward Ω 0 T (y,p)*g (physicalPos y T p)
  have hQ:Measurable Q:=((strictSurvivalWeight_measurable hΩ .forward 0 T).comp
    (measurable_const.prodMk measurable_id)).mul (hg.comp (physicalPos_variable_measurable y measurable_const))
  calc
    _=∫⁻p,allPoleEntranceWeight C y*Q p∂wienerMeasure 1:=by
      apply lintegral_congr
      intro p
      change (allPoleEntranceWeight C y*strictSurvivalWeight .forward Ω 0 T (y,p))*
        g (physicalPos y T p)=allPoleEntranceWeight C y*(strictSurvivalWeight .forward Ω 0 T (y,p)*g (physicalPos y T p))
      exact mul_assoc _ _ _
    _=allPoleEntranceWeight C y*(∫⁻p,Q p∂wienerMeasure 1):=lintegral_const_mul _ hQ
    _=_:=by rw [←killedAction_law .forward hΩ 0 T hg y];rfl

theorem actualReferenceAlive_static_le {C:Set (Spatial 1)}(hC:IsClosed C)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hSub:actualStaticCarrierDomain C⊆Ω)(T:ℝ≥0):
    allPoleStaticSurvivor C hC T≤actualReferenceAlive C Ω T:=by
  unfold allPoleStaticSurvivor actualReferenceAlive
  apply Measure.map_mono _ (reverseInitial_measurable T).fst
  apply withDensity_mono
  apply ae_of_all
  intro v
  apply mul_le_mul_right
  unfold strictSurvivalWeight
  by_cases h:(T:ℝ≥0∞)<exitTime .forward (actualStaticCarrierDomain C) (v.1,timeMake 0) v.2
  · have hD:=h.trans_le (exitTime_mono_domain (actualStaticCarrierDomain_open hC) hΩ hSub (v.1,timeMake 0) v.2)
    rw [if_pos h,if_pos hD]
  · rw [if_neg h]
    exact zero_le

theorem actualReferenceAlive_dominates_volume {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hSub:actualStaticCarrierDomain C⊆Ω)(T:ℝ≥0):
    (volume:Measure (Spatial 1))≪actualReferenceAlive C Ω T:=
  (allPoleStaticSurvivor_dominates_volume hC hCn hNull T).trans
    (Measure.absolutelyContinuous_of_le (actualReferenceAlive_static_le hC hΩ hSub T))

def actualReferenceHit {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(C:Set (Spatial 1)):Measure (SpaceTime 1):=
  (allPoleEntranceLaw C).bind (actualPhysicalHitKernel hΩ)

/-- Exact future-first-hit conditional action of the real
reference alive measure is at most the untruncated genuine
reference hit law. No strict-survival probability is lost by
renormalization. -/
theorem actualReferenceAlive_future_le {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)
    (C:Set (Spatial 1))(T:ℝ≥0){E:Set (SpaceTime 1)}(hE:MeasurableSet E):
    (∫⁻x,actualPhysicalHitKernel hΩ (x,timeMake (T:ℝ)) E∂actualReferenceAlive C Ω T)
      ≤actualReferenceHit hΩ C E:=by
  let g:Spatial 1→ℝ≥0∞:=fun x=>actualPhysicalHitKernel hΩ (x,timeMake (T:ℝ)) E
  have hg:Measurable g:=(Kernel.measurable_coe _ hE).comp (measurable_id.prodMk measurable_const)
  change (∫⁻x,g x∂actualReferenceAlive C Ω T)≤_
  rw [actualReferenceAlive_test C hΩ T g hg]
  unfold actualReferenceHit allPoleEntranceLaw
  have hEntrance:Measurable (fun x:Spatial 1=>(x,timeMake 0)):=measurable_id.prodMk measurable_const
  have hTest:Measurable (fun y:Spatial 1=>actualPhysicalHitKernel hΩ (y,timeMake 0) E):=
    (Kernel.measurable_coe _ hE).comp hEntrance
  rw [Measure.bind_apply hE (Kernel.measurable _).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hE) hEntrance]
  change _≤∫⁻y,actualPhysicalHitKernel hΩ (y,timeMake 0) E∂volume.withDensity (allPoleEntranceWeight C)
  rw [lintegral_withDensity_eq_lintegral_mul _ (allPoleEntranceWeight_measurable C) hTest]
  apply lintegral_mono
  intro y
  apply mul_le_mul_right
  have he:actualDelayedHitLaw Ω (y,timeMake 0) T E=
      ∫⁻x,g x∂killedPositionLaw .forward Ω ((y,timeMake 0),T):=by
    rw [actualDelayedHit_eval hΩ hOn (y,timeMake 0) T hE]
    apply lintegral_congr
    intro x
    unfold actualAdvanceTime g
    simp [clockTime]
  rw [←he]
  exact actualDelayedHitLaw_le hΩ (y,timeMake 0) T E

theorem actualReference_null_middle_states {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    (hNull:(volume:Measure (Spatial 1)) C=0)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hOn:Ωᶜ.Nonempty)(hSub:actualStaticCarrierDomain C⊆Ω)
    (T:ℝ≥0){E:Set (SpaceTime 1)}(hE:MeasurableSet E)(hRef:actualReferenceHit hΩ C E=0):
    ∀ᵐx∂(volume:Measure (Spatial 1)),actualPhysicalHitKernel hΩ (x,timeMake (T:ℝ)) E=0:=by
  let g:Spatial 1→ℝ≥0∞:=fun x=>actualPhysicalHitKernel hΩ (x,timeMake (T:ℝ)) E
  have hg:Measurable g:=(Kernel.measurable_coe _ hE).comp (measurable_id.prodMk measurable_const)
  have hI:(∫⁻x,g x∂actualReferenceAlive C Ω T)=0:=
    le_antisymm ((actualReferenceAlive_future_le hΩ hOn C T hE).trans_eq hRef) zero_le
  have hAE:∀ᵐx∂actualReferenceAlive C Ω T,g x=0:=(lintegral_eq_zero_iff hg).mp hI
  exact (actualReferenceAlive_dominates_volume hC hCn hNull hΩ hSub T).ae_le hAE

end Caloric.Actual
