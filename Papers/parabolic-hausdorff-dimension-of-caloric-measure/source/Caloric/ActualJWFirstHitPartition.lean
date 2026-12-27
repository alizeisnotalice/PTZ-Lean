import Caloric.ActualHarmonicComponent
import Caloric.ActualCountableObstacleExit

/-! True original spatial Brownian exit comparison for a compact or
closed subset of the boundary/complement. If the original first hit
belongs to F, the same continuous path has first hit of F at exactly
the original time. This gives measure domination under arbitrary
finite color covers, not an assertion of disk replacement. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric
set_option maxHeartbeats 1200000

theorem harmonicMeasure_frontier_null_actual {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D){x:Spatial n}(hx:x∈D):
    harmonicMeasure D x (frontier D)ᶜ=0:=by
  have hΩ:=harmonicCylinder_open hD
  rw [harmonicMeasure_apply hD x isClosed_frontier.measurableSet.compl]
  apply measure_mono_null (t:={p:SpatialPath n|p 0≠0}) _ (ae_iff.mp (wiener_zero_ae (wienerLaw_actual n)))
  intro p hp hStart
  have hp0:p 0=0:=hStart
  have hFin:harmonicExitTime D x p≠⊤:=hp.2
  have hFr:=exitPoint_mem_frontier (c:=.forward) hΩ (harmonicPole_mem.mpr hx) hp0 hFin
  have hCl:closure (harmonicCylinder D)⊆Prod.fst ⁻¹' closure D:=
    closure_minimal (fun z hz=>subset_closure hz) (isClosed_closure.preimage continuous_fst)
  have hC:(harmonicExitPoint D x p)∈closure D:=
    hCl ((frontier_subset_closure) hFr)
  have hOut:=harmonic_exit_outside hD hFin
  apply hp.1
  rw [frontier,hD.interior_eq]
  exact ⟨hC,hOut⟩

theorem harmonicExit_subset_first_hit {n:ℕ}{D F:Set (Spatial n)}
    (hD:IsOpen D)(hF:IsClosed F)(hSub:F⊆Dᶜ)(x:Spatial n)(p:SpatialPath n)
    (hT:harmonicExitTime D x p≠⊤)(hHit:harmonicExitPoint D x p∈F):
    harmonicExitTime Fᶜ x p=harmonicExitTime D x p ∧
      harmonicExitPoint Fᶜ x p=harmonicExitPoint D x p:=by
  let τ:ℝ≥0:=(harmonicExitTime D x p).toNNReal
  have hDom:D⊆Fᶜ:=by intro y hy hyF;exact (hSub hyF) hy
  have hDomST:harmonicCylinder D⊆harmonicCylinder Fᶜ:=preimage_mono hDom
  have hLe:harmonicExitTime D x p≤harmonicExitTime Fᶜ x p:=
    exitTime_mono_domain (harmonicCylinder_open hD) (harmonicCylinder_open hF.isOpen_compl)
      hDomST (harmonicPole x) p
  have hOut:trajectory .forward (harmonicPole x) p τ∉harmonicCylinder Fᶜ:=by
    exact not_not.mpr hHit
  have hBack:harmonicExitTime Fᶜ x p≤harmonicExitTime D x p:=
    (exitTime_le_of_outside_at (harmonicCylinder_open hF.isOpen_compl) (harmonicPole x) p τ hOut).trans_eq
      (ENNReal.coe_toNNReal hT)
  have he:=le_antisymm hBack hLe
  refine ⟨he,?_⟩
  rw [harmonicExitPoint_formula,harmonicExitPoint_formula,he]

theorem harmonicMeasure_subset_first_hit_le {n:ℕ}{D F:Set (Spatial n)}
    (hD:IsOpen D)(hF:IsClosed F)(hSub:F⊆Dᶜ)(x:Spatial n)
    {E:Set (Spatial n)}(hE:MeasurableSet E):
    harmonicMeasure D x (E∩F)≤harmonicMeasure Fᶜ x E:=by
  rw [harmonicMeasure_apply hD x (hE.inter hF.measurableSet),
    harmonicMeasure_apply hF.isOpen_compl x hE]
  apply measure_mono
  rintro p ⟨⟨hpE,hpF⟩,hpT⟩
  obtain ⟨hT,hP⟩:=harmonicExit_subset_first_hit hD hF hSub x p hpT hpF
  refine ⟨?_,?_⟩
  · change harmonicExitPoint Fᶜ x p∈E
    rwa [hP]
  · change harmonicExitTime Fᶜ x p≠⊤
    rwa [hT]

/-- A finite compact boundary cover transfers each good part from
the true exterior of its own piece back to the original measure.
No assumption that the pieces are disjoint is necessary: overlap
only enlarges the union estimate. -/
theorem harmonicMeasure_finite_partition_loss {n:ℕ}{I:Type*}[Fintype I]
    {D:Set (Spatial n)}(hD:IsOpen D){x:Spatial n}(hx:x∈D)
    (F:I→Set (Spatial n))(hF:∀i,IsClosed (F i))(hSub:∀i,F i⊆Dᶜ)
    (hCover:frontier D⊆⋃i,F i)
    (A:I→Set (Spatial n))(hA:∀i,MeasurableSet (A i)):
    harmonicMeasure D x (⋃i,F i∩A i)ᶜ≤
      ∑i:I,harmonicMeasure (F i)ᶜ x (A i)ᶜ:=by
  let μ:=harmonicMeasure D x
  let G:=⋃i,F i∩A i
  have hFull:μ (⋃i,F i)ᶜ=0:=
    measure_mono_null (compl_subset_compl.mpr hCover) (harmonicMeasure_frontier_null_actual hD hx)
  have hAE:∀ᵐw∂μ,w∈⋃i,F i:=ae_iff.mpr hFull
  have hEq:μ Gᶜ=μ (Gᶜ∩⋃i,F i):=by
    apply measure_congr
    filter_upwards [hAE] with w hw
    simp [hw]
  have hInc:Gᶜ∩(⋃i,F i)⊆⋃i,(A i)ᶜ∩F i:=by
    rintro w ⟨hw,hU⟩
    obtain ⟨i,hi⟩:=mem_iUnion.mp hU
    refine mem_iUnion.mpr ⟨i,?_,hi⟩
    intro ha
    exact hw (mem_iUnion.mpr ⟨i,hi,ha⟩)
  change μ Gᶜ≤_
  rw [hEq]
  calc
    _≤μ (⋃i,(A i)ᶜ∩F i):=measure_mono hInc
    _≤∑'i:I,μ ((A i)ᶜ∩F i):=measure_iUnion_le _
    _=∑i:I,μ ((A i)ᶜ∩F i):=tsum_fintype _
    _≤_:=Finset.sum_le_sum fun i _=>harmonicMeasure_subset_first_hit_le hD (hF i) (hSub i) x (hA i).compl

end Caloric.Actual
