import Caloric.ActualRenewalTailScale

/-! True spatial translation of continuous absorbed trajectories
and their physical first-hit measures. No new Wiener
transformation is required: the Brownian increments are
identical on both sides. Source-only isolated next-stage proof. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 600000

def actualSpatialTranslate {n:ℕ}(a:Spatial n)(z:SpaceTime n):SpaceTime n:=
  (z.1+a,z.2)

theorem actualSpatialTranslate_continuous {n:ℕ}(a:Spatial n):
    Continuous (actualSpatialTranslate a):=
  (continuous_fst.add continuous_const).prodMk continuous_snd

theorem actualSpatialTranslate_trajectory {n:ℕ}(a:Spatial n)(c:Clock)
    (z:SpaceTime n)(p:SpatialPath n)(u:ℝ≥0):
    actualSpatialTranslate a (trajectory c z p u)=
      trajectory c (actualSpatialTranslate a z) p u:=by
  apply Prod.ext
  · change z.1+Real.sqrt 2•p u+a=z.1+a+Real.sqrt 2•p u
    abel
  · rfl

theorem actualSpatialTranslate_hitTimes {n:ℕ}(a:Spatial n)(D:Set (SpaceTime n))(c:Clock)
    (z:SpaceTime n)(p:SpatialPath n):
    hitTimes c (actualSpatialTranslate a ⁻¹' D) z p=
      hitTimes c D (actualSpatialTranslate a z) p:=by
  ext u
  unfold hitTimes
  change actualSpatialTranslate a (trajectory c z p u)∉D↔
      trajectory c (actualSpatialTranslate a z) p u∉D
  rw [actualSpatialTranslate_trajectory]

theorem actualSpatialTranslate_exitTime {n:ℕ}(a:Spatial n)(D:Set (SpaceTime n))(c:Clock)
    (z:SpaceTime n)(p:SpatialPath n):
    exitTime c (actualSpatialTranslate a ⁻¹' D) z p=
      exitTime c D (actualSpatialTranslate a z) p:=by
  unfold exitTime
  rw [actualSpatialTranslate_hitTimes]

theorem actualSpatialTranslate_exitRecord {n:ℕ}(a:Spatial n)(D:Set (SpaceTime n))
    (z:SpaceTime n)(p:SpatialPath n):
    actualSpatialTranslate a (actualPhysicalExitRecord (actualSpatialTranslate a ⁻¹' D) (z,p))=
      actualPhysicalExitRecord D (actualSpatialTranslate a z,p):=by
  unfold actualPhysicalExitRecord
  rw [actualSpatialTranslate_exitTime,actualSpatialTranslate_trajectory]

theorem actualPhysicalHitKernel_spatial_translate {n:ℕ}(a:Spatial n)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(z:SpaceTime n):
    Measure.map (actualSpatialTranslate a) (actualPhysicalHitKernel
      (hD.preimage (actualSpatialTranslate_continuous a)) z)=
      actualPhysicalHitKernel hD (actualSpatialTranslate a z):=by
  let T:=actualSpatialTranslate a
  have hT:Measurable T:=(actualSpatialTranslate_continuous a).measurable
  let U:=T⁻¹' D
  have hU:IsOpen U:=hD.preimage (actualSpatialTranslate_continuous a)
  change Measure.map T (actualPhysicalHitKernel hU z)=actualPhysicalHitKernel hD (T z)
  ext S hS
  rw [Measure.map_apply hT hS,actualPhysicalHitKernel_apply hU z (hT hS),actualPhysicalHitKernel_apply hD (T z) hS]
  congr 1
  ext p
  change (exitTime .forward (actualSpatialTranslate a ⁻¹' D) z p≠⊤∧
    actualSpatialTranslate a (actualPhysicalExitRecord (actualSpatialTranslate a ⁻¹' D) (z,p))∈S)↔
    (exitTime .forward D (actualSpatialTranslate a z) p≠⊤∧actualPhysicalExitRecord D (actualSpatialTranslate a z,p)∈S)
  rw [actualSpatialTranslate_exitTime,actualSpatialTranslate_exitRecord]

end Caloric.Actual
