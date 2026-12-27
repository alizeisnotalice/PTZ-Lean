import Caloric.ActualJWContentCarrier
import Caloric.ActualJWFirstHitPartition

/-! Actual finite-class measure/content pooling. This generic receiver
applies equally to true exterior equilibrium measure after the analytic
weak-limit domination bridge or directly to finite spatial first-hit
laws. No replacement or flux premise is promoted to an endpoint.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Caloric.JWFrostman
set_option maxHeartbeats 1200000

section General
variable{X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]

theorem jw_content_mono (s:ℝ){E F:Set X}(h:E⊆F):
    jwHausdorffContent s E≤jwHausdorffContent s F:=by
  unfold jwHausdorffContent
  apply le_iInf
  intro U
  apply le_iInf
  intro hu
  exact iInf_le_of_le U (iInf_le _ (h.trans hu))

/-- Pool actual covers, not only content symbols. The finite index
may represent the B² translated periodic grid colors. -/
theorem jw_content_finite_union_bound {I:Type*}[Fintype I]
    {s:ℝ}(hs:0<s)(A:I→Set X)(c:I→ℝ≥0∞)
    (hC:∀i,jwHausdorffContent s (A i)<c i):
    jwHausdorffContent s (⋃i,A i)≤∑i:I,c i:=by
  classical
  choose U hCover hCost using fun i=>jw_content_choose_cover s hs (A i) (hC i)
  let T:I×ℕ→Set X:=fun p=>U p.1 p.2
  have ht:(⋃i,A i)⊆⋃p:I×ℕ,T p:=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover i hi)
    exact mem_iUnion.mpr ⟨(i,j),hj⟩
  calc
    _≤∑'p:I×ℕ,(ediam (T p))^s:=jwHausdorffContent_le_countable_cover s _ T ht
    _=∑i:I,∑'j:ℕ,(ediam (U i j))^s:=by
      rw [ENNReal.tsum_prod',tsum_fintype]
    _≤_:=Finset.sum_le_sum fun i _=>(hCost i).le

theorem jw_pool_dominated_classes {I:Type*}[Fintype I]
    (μ:Measure X)(ν:I→Measure X)(F:I→Set X)
    (hF:∀i,MeasurableSet (F i))(hFull:μ (⋃i,F i)ᶜ=0)
    (hDom:∀i,∀E:Set X,MeasurableSet E→μ (E∩F i)≤ν i E)
    (A:I→Set X)(hA:∀i,MeasurableSet (A i)){s:ℝ}(hs:0<s)
    (c e:I→ℝ≥0∞)(hC:∀i,jwHausdorffContent s (A i)<c i)
    (hE:∀i,ν i (A i)ᶜ≤e i):
    ∃ G:Set X,MeasurableSet G∧μ Gᶜ≤∑i:I,e i∧
      jwHausdorffContent s G≤∑i:I,c i:=by
  classical
  let G:=⋃i,F i∩A i
  have hGB:MeasurableSet G:=MeasurableSet.iUnion (fun i=>(hF i).inter (hA i))
  refine ⟨G,hGB,?_,?_⟩
  · have hAE:∀ᵐx∂μ,x∈⋃i,F i:=ae_iff.mpr hFull
    have he:μ Gᶜ=μ (Gᶜ∩⋃i,F i):=by
      apply measure_congr
      filter_upwards [hAE] with x hx
      simp [hx]
    have hSub:Gᶜ∩(⋃i,F i)⊆⋃i,(A i)ᶜ∩F i:=by
      rintro x ⟨hx,hxU⟩
      obtain ⟨i,hi⟩:=mem_iUnion.mp hxU
      refine mem_iUnion.mpr ⟨i,?_,hi⟩
      intro ha
      exact hx (mem_iUnion.mpr ⟨i,hi,ha⟩)
    rw [he]
    calc
      _≤μ (⋃i,(A i)ᶜ∩F i):=measure_mono hSub
      _≤∑'i:I,μ ((A i)ᶜ∩F i):=measure_iUnion_le _
      _=∑i:I,μ ((A i)ᶜ∩F i):=tsum_fintype _
      _≤_:=Finset.sum_le_sum fun i _=>(hDom i _ (hA i).compl).trans (hE i)
  · exact jw_content_finite_union_bound hs _
      c (fun i=>(jw_content_mono s (inter_subset_right:F i∩A i⊆A i)).trans_lt (hC i))

end General

/-- Actual original finite-pole version. All pieces F_i are genuinely
closed boundary/complement subsets, and their own measures are
canonical Wiener first-hit measures, not freely assigned weights.
This is a local-to-global receiver awaiting the actual local proofs. -/
theorem actual_JW_pool_closed_boundary {n:ℕ}{I:Type*}[Fintype I]
    {D:Set (Spatial n)}(hD:IsOpen D){x:Spatial n}(hx:x∈D)
    (F:I→Set (Spatial n))(hF:∀i,IsClosed (F i))(hSub:∀i,F i⊆Dᶜ)
    (hCover:frontier D⊆⋃i,F i)
    (A:I→Set (Spatial n))(hA:∀i,MeasurableSet (A i)){s:ℝ}(hs:0<s)
    (c e:I→ℝ≥0∞)(hC:∀i,jwHausdorffContent s (A i)<c i)
    (hE:∀i,harmonicMeasure (F i)ᶜ x (A i)ᶜ≤e i):
    ∃G:Set (Spatial n),MeasurableSet G∧harmonicMeasure D x Gᶜ≤∑i:I,e i∧
      jwHausdorffContent s G≤∑i:I,c i:=by
  exact jw_pool_dominated_classes (harmonicMeasure D x) (fun i=>harmonicMeasure (F i)ᶜ x)
    F (fun i=>(hF i).measurableSet) (measure_mono_null (compl_subset_compl.mpr hCover)
      (harmonicMeasure_frontier_null_actual hD hx))
    (fun i E hE=>harmonicMeasure_subset_first_hit_le hD (hF i) (hSub i) x hE)
    A hA hs c e hC hE

end Caloric.Actual
