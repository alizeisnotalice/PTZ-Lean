import Caloric.ActualRenewalLiteralInputEnergy

/-! Unified true source previous-hit scalar law at EVERY finite
stage, including stage zero with no clocks. Concrete location
support on the physical carrier and true earlier-closed time
support. This is a sum-free definition of the actual original
stage law, not an abstract induction premise. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1050000

def actualLiteralStageKernel {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]:
    (n:ℕ)→Kernel (RenewalFamily n) (ℝ×ℝ)
  | 0 => Kernel.const _ (actualStaticBaseScalar hC η)
  | n+1 => renewalMixedHitKernel (n:=n) hB ha hC 0 renewalScalarReportCoord η

instance {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](n:ℕ):
    IsFiniteKernel (actualLiteralStageKernel hB ha hC η n):=by
  cases n <;> simp only [actualLiteralStageKernel] <;> infer_instance

theorem actualLiteralStageKernel_support {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](n:ℕ)(w:RenewalFamily n):
    ∀ᵐz∂actualLiteralStageKernel hB ha hC η n w,z.2∈renewalScalarCarrier C:=by
  let Q:=renewalPhysicalReport renewalScalarReportCoord
  have hQ:Measurable Q:=renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable
  have hMap(A:Measure (SpaceTime 1))(h:∀ᵐz∂A,z.1∈C):
      ∀ᵐv∂Measure.map Q A,v.2∈renewalScalarCarrier C:=by
    apply (ae_map_iff hQ.aemeasurable (measurable_snd (renewalScalarCarrier_measurable hC.measurableSet))).2
    filter_upwards [h] with z hz
    change renewalScalarPoint (z.1 0)∈C
    rwa [renewalScalarPoint_coord_inverse]
  cases n with
  | zero =>
      rw [actualLiteralStageKernel,Kernel.const_apply]
      exact hMap _ (actualStaticBaseHit_support hC η)
  | succ n =>
      rw [actualLiteralStageKernel,renewalMixedHitKernel_physical_bind hB ha hC 0 renewalScalarReportCoord
        renewalScalarReportCoord_measurable η w]
      exact hMap _ (actualPhysicalHitKernel_spatial_support (renewalTailDomain_open B a w hC 0)
        hC.measurableSet (fun z hz=>renewalTailDomain_outside_C hB ha w C 0 z hz) η)

theorem actualLiteralStageKernel_closed {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](n:ℕ)(w:RenewalFamily (n+1)):
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale B a i.val
    ∀ᵐt∂(actualLiteralStageKernel hB ha hC η n (renewalForgetNewest w)).fst,
      renewalOlderAllClosed r (w,t):=by
  intro r
  cases n with
  | zero =>
      exact ae_of_all _ (fun _ j=>Fin.elim0 j)
  | succ n =>
      have h:=renewalMixedHitKernel_closed_support (n:=n) hB ha hC 0 renewalScalarReportCoord
        renewalScalarReportCoord_measurable η (renewalForgetNewest w)
      change ∀ᵐt∂(actualLiteralStageKernel hB ha hC η (n+1) (renewalForgetNewest w)).fst,
        renewalOlderAllClosed r (w,t)
      filter_upwards [h] with t ht
      intro j
      exact ht j (Nat.zero_le j.val)

/-- Actual group-restricted stage zero and positive stage are
exactly the previously verified physical kernels. -/
theorem actualLiteralStage_group_zero {B k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool):
    renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η 0) e=
      actualStaticBaseGrouped hC η (renewalLiteralGroup ρ e):=by
  ext w S hS
  rw [renewalLiteralGroupedKernel,actualLiteralStageKernel,Kernel.restrict_apply,
    Kernel.const_apply,actualStaticBaseGrouped,Kernel.const_apply]

theorem actualLiteralStage_group_succ {B k n:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    {C:Set (Spatial 1)}(hC:IsClosed C)(η:Measure (SpaceTime 1))[IsFiniteMeasure η](e:Fin k→Bool):
    renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η (n+1)) e=
      renewalMixedGroupedHitKernel (n:=n) hB ha hC 0 renewalScalarReportCoord η (renewalLiteralGroup_measurable hρ hρ1 e):=rfl

/-- Actual previous scalar source law, canonical genuine child
group densities, and projected old sample data. This covers
n=0 exactly as well as every positive n. -/
def actualLiteralOldDensity {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (v:RenewalOldInput n×(Fin k→Bool)):ℝ≥0∞:=
  renewalOlderInputDensity (fun i=>renewalListScale B a i.val)
    (renewalLiteralGroupedKernel hρ hρ1 (actualLiteralStageKernel hB ha hC η n) v.2)
    (renewalRestoreInput (v,w₀)).1

theorem actualLiteralOldDensity_measurable {B n k:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1){C:Set (Spatial 1)}(hC:IsClosed C)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase):
    Measurable (actualLiteralOldDensity (n:=n) (k:=k) hB ha hρ hρ1 hC η w₀):=by
  apply measurable_from_prod_countable_left
  intro i
  have hR:Measurable (fun z:RenewalOldInput n=>(renewalRestoreInput ((z,i),w₀)).1):=
    (renewalRestoreInput_measurable.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)).fst
  exact (renewalOlderInputDensity_measurable _ (renewalLiteralGroupedKernel hρ hρ1
    (actualLiteralStageKernel hB ha hC η n) i)).comp hR

end Caloric.Actual
