import Caloric.ActualRenewalIsolatedJoint
import Caloric.ActualVariationJointTransport

/-! Positive joint variation comparison in literal Proposition2.
The same positive kernel acts on all adapted input powers, with
exact closed gate and full original clocks/time/count records.
Its L1 coefficient requires ONLY the actual per-location
newest-phase averaged TV from literal Lemma8, not conditional TV
uniform in future older clocks. Its strong coefficient is obtained
from both true open-gated transports. Source-only until the primary
actual kernel TV dependency and these proofs are verified. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1050000

def renewalComparisonVariationJoint {n k:ℕ}(d:ℝ≥0){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Measure (RenewalComparisonJointType n k):=
  actualRecordedKernelJoint (renewalComparisonSampleLaw n k)
    (actualVariationKernel (renewalComparisonCompactKernel d hρ hρ1 K hC x₀ w₀)
      (renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀))
    (renewalComparisonOutRecord d) renewalComparisonInRecord

theorem renewalComparisonVariation_domination {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hInd:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hNorm:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ (k+1))
    (x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)(hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hGroup:∀i x,x∈G i→(√(renewalYoungestLength B a n:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i):
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k+1) ρ d
    actualJointInputMap (renewalAggregateJointFirstRun (B:=B) a K C x₀ L) renewalOldInputRecord≤
      renewalComparisonIsolatedJoint d ρ K hC x₀ w₀+
        renewalComparisonVariationJoint d hρ (by linarith) K hC x₀ w₀:=by
  intro d L
  rw [renewalComparisonCompactJoint_eq hB ha hρ hρ3 K hInd hC hNorm x₀ w₀ G hG hGC hKS hGroup]
  exact actualRecordedVariationJoint_upper _ _ _ _ _ (renewalComparisonOutRecord_measurable d)
    renewalComparisonInRecord_measurable

theorem renewalComparisonVariation_le_open_sum {n k B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hInd:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hNorm:renewalNormalizedCarrier (renewalYoungestLength B a n) C=actualRescaledCantor ρ (k+1))
    (x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)(hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hGroup:∀i x,x∈G i→(√(renewalYoungestLength B a n:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i):
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k+1) ρ d
    renewalComparisonVariationJoint d hρ (by linarith) K hC x₀ w₀≤
      actualJointInputMap (renewalAggregateJointLiveTail (B:=B) a K C x₀ n L) renewalOldInputRecord+
        renewalComparisonIsolatedOpenJoint d ρ K hC x₀ w₀:=by
  intro d L
  rw [renewalComparisonCompactJoint_open_eq hB ha hρ hρ3 K hInd hC hNorm x₀ w₀ G hG hGC hKS hGroup]
  exact actualRecordedVariationJoint_le_open_sum _ _ _
    (renewalComparisonOpen_measurable d) (renewalComparisonKernels_closed d hρ hρ3 K hC x₀ w₀)
    _ _ (renewalComparisonOutRecord_measurable d) renewalComparisonInRecord_measurable

/-- The actual per-location phase-averaged TV bound becomes true
weighted L1 on the SAME original positive joint for every
measurable nonnegative input function, not a separate transport
selected for its exponent. -/
theorem renewalComparisonVariation_L1 {n k:ℕ}(d:ℝ≥0){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)(hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hGroup:∀i x,x∈G i→(√(d:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i)
    {b:ℝ≥0∞}
    (hTV:∀(i:Fin (k+1)→Bool) (s:RenewalReleaseState),s.2∈actualSpatialGroup ρ i→
      (∫⁻w,signedMeasureTV (actualNormalizedCompactOutput hρ (by linarith) ((i,s),w))
        (actualNormalizedIsolatedOutput ρ ((i,s),w))∂renewalClockMeasure)≤b)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hf:Measurable f):
    ((renewalComparisonVariationJoint d hρ (by linarith) K hC x₀ w₀).withDensity (f∘Prod.snd)) univ≤
      b*(∫⁻z,f z∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin (k+1)→Bool))):=by
  have hρ1:ρ<1:=by linarith
  let μ:=renewalComparisonSampleLaw n k
  let κ:=renewalComparisonCompactKernel d hρ hρ1 K hC x₀ w₀
  let η:=renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀
  let T:=actualVariationKernel κ η
  have hm:Measurable (fun v:RenewalComparisonSample n k=>T v univ):=Kernel.measurable_coe _ MeasurableSet.univ
  have he:∀v:RenewalComparisonSample n k,T v univ=signedMeasureTV (κ v) (η v):=
    actualVariationKernel_mass κ η
  change ((actualRecordedKernelJoint μ (actualVariationKernel κ η) (renewalComparisonOutRecord d)
    renewalComparisonInRecord).withDensity (f∘Prod.snd)) univ≤_
  rw [actualRecordedVariationJoint_weighted_mass μ κ η _ _ (renewalComparisonOutRecord_measurable d)
    renewalComparisonInRecord_measurable f hf]
  simp_rw [←he]
  let F:RenewalComparisonSample n k→ℝ≥0∞:=fun v=>f (renewalComparisonInRecord v)*T v univ
  have hF:Measurable F:=(hf.comp renewalComparisonInRecord_measurable).mul hm
  change (∫⁻v,F v∂μ)≤_
  unfold μ renewalComparisonSampleLaw
  rw [lintegral_prod _ hF.aemeasurable]
  have hρ1':ρ<1:=by linarith
  have hSupport:∀ᵐv∂renewalComparisonOldSampleLaw n k,
      (renewalComparisonState d K C x₀ w₀ v).2.2∈actualSpatialGroup ρ (renewalComparisonState d K C x₀ w₀ v).1:=by
    let E:Set ((Fin (k+1)→Bool)×Spatial 1):={v|v.2∈actualSpatialGroup ρ v.1}
    have hE:MeasurableSet E:=by
      rw [show E=⋃i:Fin (k+1)→Bool,{i}×ˢactualSpatialGroup ρ i by ext z;simp [E]]
      exact MeasurableSet.iUnion (fun i=>(measurableSet_singleton i).prod
        (actualSpatialGroup_compact hρ hρ1 i).isClosed.measurableSet)
    have hM:Measurable (fun v:RenewalComparisonOldSample n k=>
        ((renewalComparisonState d K C x₀ w₀ v).1,(renewalComparisonState d K C x₀ w₀ v).2.2)):=
      (renewalComparisonState_measurable d K hC x₀ w₀).fst.prodMk
        (renewalComparisonState_measurable d K hC x₀ w₀).snd.snd
    unfold renewalComparisonOldSampleLaw
    apply (Measure.ae_prod_iff_ae_ae (hM hE)).2
    exact ae_of_all _ (fun x=>renewalComparisonState_location_ae d K hC x₀ w₀ hρ hρ1 G hG hGC hKS hGroup x)
  calc
    _≤∫⁻v,b*f v.1∂renewalComparisonOldSampleLaw n k:=by
      apply lintegral_mono_ae
      filter_upwards [hSupport] with v hv
      have hm':Measurable (fun w:RenewalPhase=>T (v,w) univ):=hm.comp (measurable_const.prodMk measurable_id)
      change (∫⁻w,f v.1*T (v,w) univ∂renewalClockMeasure)≤_
      rw [lintegral_const_mul _ hm']
      simp_rw [he]
      have hBound:=hTV (renewalComparisonState d K C x₀ w₀ v).1
        (renewalComparisonState d K C x₀ w₀ v).2 hv
      exact (mul_le_mul_right hBound (f v.1)).trans_eq (mul_comm _ _)
    _=b*(∫⁻v,f v.1∂renewalComparisonOldSampleLaw n k):=
      lintegral_const_mul _ (hf.comp measurable_fst)
    _=_:=by
      unfold renewalComparisonOldSampleLaw
      have hmF:Measurable (fun v:RenewalComparisonOldSample n k=>f v.1):=hf.comp measurable_fst
      rw [lintegral_prod _ hmF.aemeasurable]
      simp only [lintegral_const,measure_univ,mul_one]

end Caloric.Actual
