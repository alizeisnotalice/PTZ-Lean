import Caloric.ActualSelectionLiteral
import Caloric.ActualLowerRetainedDomain
import Caloric.ActualReferenceAliveLaw

/-! Exact identification of the selected exhaustion with the actual
infinite-list caloric first-hit law, restricted to the open block
before seven. This uses the genuine finite hit kernel and the same
entrance×Wiener experiment, not a conditional model. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 1200000

theorem actualSelectionLimitLaw_eq {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(w:IndependentRenewalClocks)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]:
    let Ω:=renewalInfiniteDomain B a w C
    let Z(v:SpaceTime 1×SpatialPath 1):=selectionLimitRecord B a C (w,v)
    let Q:=Prod.mk w⁻¹'selectionLimitBeforeSeven B a C
    Measure.map Z ((η.prod (wienerMeasure 1)).restrict Q)=
      (η.bind (actualPhysicalHitKernel (renewalInfiniteDomain_open B a w hC))).restrict
        {z:SpaceTime 1|timeValue z.2<7}:=by
  intro Ω Z Q
  have hΩ:=renewalInfiniteDomain_open B a w hC
  have hZ:Measurable Z:=(selectionLimitRecord_measurable hB ha hC).comp
    (measurable_const.prodMk measurable_id)
  have hQ:MeasurableSet Q:=(measurable_const.prodMk measurable_id)
    (selectionLimitBeforeSeven_measurable hB ha hC)
  let A:Set (SpaceTime 1):={z|timeValue z.2<7}
  have hA:MeasurableSet A:=(continuous_timeValue.measurable.comp measurable_snd) measurableSet_Iio
  ext E hE
  rw [Measure.map_apply hZ hE,Measure.restrict_apply (hZ hE),
     Measure.restrict_apply hE,Measure.bind_apply (hE.inter hA) (Kernel.measurable _).aemeasurable]
  rw [Measure.prod_apply ((hZ hE).inter hQ)]
  apply lintegral_congr
  intro z
  rw [actualPhysicalHitKernel_apply hΩ z (hE.inter hA)]
  congr 1
  ext p
  change (Z (z,p)∈E∧(exitTime .forward Ω z p≠⊤∧timeValue (Z (z,p)).2<7))↔
    (exitTime .forward Ω z p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈E∩A)
  have he:Z (z,p)=actualPhysicalExitRecord Ω (z,p):=rfl
  rw [he]
  exact ⟨fun h=>⟨h.2.1,h.1,h.2.2⟩,fun h=>⟨h.2.1,h.1,h.2.2⟩⟩

theorem actualSelectionRightPoleLimitLaw {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(w:IndependentRenewalClocks):
    let Ω:=renewalInfiniteDomain B a w C
    let Z(v:SpaceTime 1×SpatialPath 1):=selectionLimitRecord B a C (w,v)
    let Q:=Prod.mk w⁻¹'selectionLimitBeforeSeven B a C
    Measure.map Z (((Measure.dirac renewalRightPole).prod (wienerMeasure 1)).restrict Q)=
      (caloricMeasure (wienerMeasure 1) .forward Ω renewalRightPole).restrict
        {z:SpaceTime 1|timeValue z.2<7}:=by
  intro Ω Z Q
  rw [actualSelectionLimitLaw_eq hB ha hC w,Measure.dirac_bind (Kernel.measurable _) renewalRightPole]
  congr 1
  exact actualPhysicalHitKernel_caloric (renewalInfiniteDomain_open B a w hC) renewalRightPole

end Caloric.Actual
