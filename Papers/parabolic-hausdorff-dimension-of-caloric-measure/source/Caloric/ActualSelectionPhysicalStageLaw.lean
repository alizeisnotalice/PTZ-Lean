import Caloric.ActualSelectionInfiniteDelay
import Caloric.ActualSelectionBadBall

/-! Literal stage and limit positions on the original single Wiener
path and infinite clock sample. The finite-stage conditional law
before seven is exactly the kernel from Proposition2 restricted to
that horizon, with the spatial coordinate reconstructed by the actual
one-dimensional isometry. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1300000

def selectionStageRecord (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(n:ℕ)(v:RenewalListSample):SpaceTime 1:=
  trajectory .forward v.2.1 v.2.2 (renewalListRunTime B a C n v).toNNReal

def selectionLimitRecord (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(v:RenewalListSample):SpaceTime 1:=
  trajectory .forward v.2.1 v.2.2 (renewalInfiniteRunTime B a C v).toNNReal

lemma selectionStageRecord_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(n:ℕ):Measurable (selectionStageRecord B a C n):=by
  unfold selectionStageRecord
  exact (actual_trajectory_all_continuous .forward).measurable.comp
    (measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp (renewalListRunTime_joint_measurable hB ha hC n)))

lemma selectionLimitRecord_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C):Measurable (selectionLimitRecord B a C):=by
  unfold selectionLimitRecord
  exact (actual_trajectory_all_continuous .forward).measurable.comp
    (measurable_snd.prodMk (ENNReal.measurable_toNNReal.comp (renewalInfiniteRunTime_measurable hB ha hC)))

def selectionStageBeforeSeven (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(n:ℕ):Set RenewalListSample:=
  {v|renewalListRunTime B a C n v≠⊤∧timeValue (selectionStageRecord B a C n v).2<7}

def selectionLimitBeforeSeven (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1)):Set RenewalListSample:=
  {v|renewalInfiniteRunTime B a C v≠⊤∧timeValue (selectionLimitRecord B a C v).2<7}

lemma selectionStageBeforeSeven_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(n:ℕ):MeasurableSet (selectionStageBeforeSeven B a C n):=
  ((measurableSet_eq_fun (renewalListRunTime_joint_measurable hB ha hC n) measurable_const).compl).inter
    ((continuous_timeValue.measurable.comp (selectionStageRecord_measurable hB ha hC n).snd) measurableSet_Iio)

lemma selectionLimitBeforeSeven_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C):MeasurableSet (selectionLimitBeforeSeven B a C):=
  ((measurableSet_eq_fun (renewalInfiniteRunTime_measurable hB ha hC) measurable_const).compl).inter
    ((continuous_timeValue.measurable.comp (selectionLimitRecord_measurable hB ha hC).snd) measurableSet_Iio)

lemma selectionStageBeforeSeven_of_limit {B:ℕ}{a:ℝ≥0}{C:Set (Spatial 1)}
    (hC:IsClosed C)(n:ℕ):selectionLimitBeforeSeven B a C⊆selectionStageBeforeSeven B a C n:=by
  intro v hv
  have hT:renewalListRunTime B a C n v≤renewalInfiniteRunTime B a C v:=by
    rw [renewalInfiniteRunTime,renewalInfiniteExit_eq hC .forward]
    exact le_iSup (fun j:ℕ=>exitTime .forward (renewalListDomain B a v.1 C j) v.2.1 v.2.2) n
  have hf:=ne_top_of_le_ne_top hv.1 hT
  refine ⟨hf,?_⟩
  have hReal:=ENNReal.toReal_mono hv.1 hT
  change timeValue (trajectory .forward v.2.1 v.2.2 (renewalListRunTime B a C n v).toNNReal).2<7
  have hLimit:timeValue (trajectory .forward v.2.1 v.2.2 (renewalInfiniteRunTime B a C v).toNNReal).2<7:=hv.2
  change timeValue v.2.1.2+(renewalInfiniteRunTime B a C v).toReal<7 at hLimit
  change timeValue v.2.1.2+(renewalListRunTime B a C n v).toReal<7
  -- Both recorded times have the same entrance time; monotone elapsed duration.
  linarith

lemma selectionStageScalarRecord_eq {M:ℕ}(hM:19≤M)(n:ℕ)(v:RenewalListSample):
    let B:=2*sourceListK M
    let C:=renewalPhysicalCantor (contractRho M)
    selectionSpatialReport (renewalMixedHitRecord B 1 C 0 renewalScalarReportCoord
      (renewalFinitePrefix (n+1) v.1,v.2))=selectionStageRecord B 1 C (n+1) v:=by
  intro B C
  have hB:0<B:=by unfold B;have:=sourceListK_ge16 hM;omega
  have hDom:=renewalTailPrefix_domain_eq hB (by norm_num:0<(1:ℝ≥0)) (n:=n) v.1 C
  let τ:=renewalListRunTime B 1 C (n+1) v
  have hT:renewalTailRunTime B 1 C 0 (renewalFinitePrefix (n+1) v.1,v.2)=τ:=by
    unfold renewalTailRunTime τ renewalListRunTime
    rw [hDom]
  unfold selectionSpatialReport renewalMixedHitRecord renewalTailHitRecord selectionStageRecord renewalTailHitElapsed
  dsimp only
  rw [hT]
  apply Prod.ext
  · exact renewalScalarPoint_coord_inverse _
  · rfl

/-- Exact conditional stage measure, before the source horizon.
At no point is the finite-stage time/label law substituted for the
actual spatial position; the full scalar physical kernel is used. -/
theorem actualSelectionStageSectionLaw_eq (M:ℕ)(hM:19≤M)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](n:ℕ)(w:IndependentRenewalClocks):
    let B:=2*sourceListK M
    let C:=renewalPhysicalCantor (contractRho M)
    let Z(v:SpaceTime 1×SpatialPath 1):SpaceTime 1:=selectionStageRecord B 1 C (n+1) (w,v)
    Measure.map Z ((η.prod (wienerMeasure 1)).restrict
      (Prod.mk w⁻¹'selectionStageBeforeSeven B 1 C (n+1)))=
      actualSelectionStageMeasure M hM η (n+1) (renewalFinitePrefix (n+1) w):=by
  intro B C Z
  have hB:0<B:=by unfold B;have:=sourceListK_ge16 hM;omega
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  let P:=η.prod (wienerMeasure 1)
  let W:=Prod.mk w⁻¹'selectionStageBeforeSeven B 1 C (n+1)
  let u:=renewalFinitePrefix (n+1) w
  have hZ:Measurable Z:=(selectionStageRecord_measurable hB (by norm_num) hC (n+1)).comp
    (measurable_const.prodMk measurable_id)
  ext S hS
  rw [Measure.map_apply hZ hS,Measure.restrict_apply (hZ hS)]
  unfold actualSelectionStageMeasure literalSourceStageKernel actualLiteralStageKernel
  rw [Measure.map_apply selectionSpatialReport_measurable hS,Measure.restrict_apply (selectionSpatialReport_measurable hS)]
  let A:Set (ℝ×ℝ):=selectionSpatialReport⁻¹'S∩{v:ℝ×ℝ|v.1<7}
  have hA:MeasurableSet A:=(selectionSpatialReport_measurable hS).inter (measurable_fst measurableSet_Iio)
  change P (Z⁻¹'S∩W)=renewalMixedHitKernel hB (by norm_num:0<(1:ℝ≥0)) hC 0 renewalScalarReportCoord η u A
  unfold renewalMixedHitKernel
  rw [actualRenewalHitKernel_apply _ _ _ _ (renewalMixedHitRecord_measurable hB (by norm_num) hC 0
    renewalScalarReportCoord renewalScalarReportCoord_measurable) _ hA]
  congr 1
  ext v
  have hT:renewalTailRunTime B 1 C 0 (u,v)=renewalListRunTime B 1 C (n+1) (w,v):=by
    unfold renewalTailRunTime renewalListRunTime u
    rw [renewalTailPrefix_domain_eq hB (by norm_num)]
  have hZ' :selectionSpatialReport (renewalMixedHitRecord B 1 C 0 renewalScalarReportCoord (u,v))=Z v:=
    selectionStageScalarRecord_eq hM n (w,v)
  change (Z v∈S∧ (renewalListRunTime B 1 C (n+1) (w,v)≠⊤∧timeValue (Z v).2<7))↔
    (renewalTailRunTime B 1 C 0 (u,v)≠⊤∧
      (selectionSpatialReport (renewalMixedHitRecord B 1 C 0 renewalScalarReportCoord (u,v))∈S∧
      (renewalMixedHitRecord B 1 C 0 renewalScalarReportCoord (u,v)).1<7))
  have he:timeValue (Z v).2=(renewalMixedHitRecord B 1 C 0 renewalScalarReportCoord (u,v)).1:=by
    rw [←hZ'];rfl
  rw [hT,hZ',he]
  exact ⟨fun h=>⟨h.2.1,h.1,h.2.2⟩,fun h=>⟨h.2.1,h.1,h.2.2⟩⟩

end Caloric.Actual
