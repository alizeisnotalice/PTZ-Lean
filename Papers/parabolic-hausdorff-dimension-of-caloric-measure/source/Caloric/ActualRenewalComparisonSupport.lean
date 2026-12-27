import Caloric.ActualRenewalComparisonExperiment

/-! The actual compact spatial group is respected almost everywhere
under the genuine independent old data×uniform×phase sampling law,
even though the incoming conditional position may be singular.
All labels and new clocks retained. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

theorem renewalComparisonSample_group_ae {n k:ℕ}(d:ℝ≥0)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)
    (hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hNorm:∀i x,x∈G i→(√(d:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i):
    ∀ᵐv∂renewalComparisonSampleLaw n k,
      (renewalComparisonSampleState d K C x₀ w₀ v).1.2.2∈
        actualSpatialGroup ρ (renewalComparisonSampleState d K C x₀ w₀ v).1.1:=by
  let I:=Fin (k+1)→Bool
  let E:Set (I×Spatial 1):={v|v.2∈actualSpatialGroup ρ v.1}
  have hE:MeasurableSet E:=by
    have hEq:E=⋃i:I,{i}×ˢactualSpatialGroup ρ i:=by
      ext z
      simp [E]
    rw [hEq]
    exact MeasurableSet.iUnion (fun i=>(measurableSet_singleton i).prod
      (actualSpatialGroup_compact hρ hρ1 i).isClosed.measurableSet)
  let L:RenewalComparisonOldSample n k→I×Spatial 1:=
    fun v=>((renewalComparisonState d K C x₀ w₀ v).1,(renewalComparisonState d K C x₀ w₀ v).2.2)
  have hL:Measurable L:=((renewalComparisonState_measurable d K hC x₀ w₀).fst).prodMk
    (renewalComparisonState_measurable d K hC x₀ w₀).snd.snd
  have hOld:∀ᵐv∂renewalComparisonOldSampleLaw n k,L v∈E:=by
    unfold renewalComparisonOldSampleLaw
    apply (Measure.ae_prod_iff_ae_ae (hL hE)).2
    exact ae_of_all _ (fun x=>renewalComparisonState_location_ae d K hC x₀ w₀ hρ hρ1 G hG hGC hKS hNorm x)
  have hAll:∀ᵐv∂renewalComparisonSampleLaw n k,L v.1∈E:=by
    unfold renewalComparisonSampleLaw
    apply (Measure.ae_prod_iff_ae_ae ((hL.comp measurable_fst) hE)).2
    exact hOld.mono (fun x hx=>ae_of_all _ (fun w=>hx))
  exact hAll

end Caloric.Actual
