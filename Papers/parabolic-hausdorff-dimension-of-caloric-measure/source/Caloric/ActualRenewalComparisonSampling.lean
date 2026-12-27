import Caloric.ActualRenewalOldPhaseReassembly
import Caloric.ActualNormalizedSiblingComparison

/-! Original normalized comparison input sampled from old data
alone. The newborn phase is an independent separate factor.
The actual quantile used in the prior physical run is unchanged
pointwise by replacing only the unused newborn phase. The
spatial group clamp in the normalized compact comparison changes
only a null set of uniforms, for every correctly supported
input kernel. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

abbrev RenewalComparisonOldSample (n k:ℕ):=(RenewalOldInput n×(Fin (k+1)→Bool))×ℝ

def renewalComparisonOldSampleLaw (n k:ℕ):Measure (RenewalComparisonOldSample n k):=
  ((renewalOldParameterLaw n).prod (Measure.count:Measure (Fin (k+1)→Bool))).prod renewalUnitUniform

def renewalComparisonRawScalar {n k:ℕ}
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (v:RenewalComparisonOldSample n k):ℝ:=
  renewalKernelGroupQuantile (K v.1.2) (renewalScalarCarrier C) (x₀ v.1.2)
    ((renewalRestoreInput (v.1,w₀)).1,v.2)

theorem renewalComparisonRawScalar_measurable {n k:ℕ}
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Measurable (renewalComparisonRawScalar K C x₀ w₀):=by
  let I:=Fin (k+1)→Bool
  let V:(RenewalOldInput n×ℝ)×I→ℝ:=fun z=>
    renewalComparisonRawScalar K C x₀ w₀ ((z.1.1,z.2),z.1.2)
  have hV:Measurable V:=by
    apply measurable_from_prod_countable_left
    intro i
    let Z:RenewalOldInput n×ℝ→(RenewalIncomingParam n×ℝ):=fun z=>
      ((renewalRestoreInput ((z.1,i),w₀)).1,z.2)
    have hZ:Measurable Z:=((renewalRestoreInput_measurable.comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_const)).fst).prodMk measurable_snd
    change Measurable (renewalKernelGroupQuantile (K i) (renewalScalarCarrier C) (x₀ i)∘Z)
    exact (renewalKernelGroupQuantile_measurable (K i)
      (renewalScalarCarrier_measurable hC.measurableSet) (x₀ i)).comp hZ
  let T:RenewalComparisonOldSample n k→(RenewalOldInput n×ℝ)×I:=
    fun z=>((z.1.1,z.2),z.1.2)
  exact hV.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem renewalComparisonRawScalar_independent {n k:ℕ}
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)
    (hInd:∀i,renewalNewestIndependent (fun v=>K i v))
    (C:Set (Spatial 1))(x₀:(Fin (k+1)→Bool)→ℝ)(w w':RenewalPhase)
    (v:RenewalComparisonOldSample n k):
    renewalComparisonRawScalar K C x₀ w v=renewalComparisonRawScalar K C x₀ w' v:=by
  unfold renewalComparisonRawScalar renewalKernelGroupQuantile renewalKernelQuantile
  have hK:K v.1.2 (renewalRestoreInput (v.1,w)).1=
      K v.1.2 (renewalRestoreInput (v.1,w')).1:=by
    exact renewalNewestIndependent_insert (fun z=>K v.1.2 z) (hInd v.1.2)
      v.1.1.1 w w' v.1.1.2
  rw [hK]

def renewalComparisonState {n k:ℕ}(d:ℝ≥0)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (v:RenewalComparisonOldSample n k):((Fin (k+1)→Bool)×RenewalReleaseState):=
  (v.1.2,v.1.1.2/(d:ℝ),(√(d:ℝ))⁻¹•renewalScalarPoint (renewalComparisonRawScalar K C x₀ w₀ v))

theorem renewalComparisonState_measurable {n k:ℕ}(d:ℝ≥0)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    Measurable (renewalComparisonState d K C x₀ w₀):=
  measurable_fst.snd.prodMk ((measurable_fst.fst.snd.div_const _).prodMk
    ((continuous_id.const_smul ((√(d:ℝ))⁻¹)).measurable.comp
      (renewalScalarPoint_continuous.measurable.comp (renewalComparisonRawScalar_measurable K hC x₀ w₀))))

theorem renewalComparisonState_location_ae {n k:ℕ}(d:ℝ≥0)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (G:(Fin (k+1)→Bool)→Set ℝ)(hG:∀i,MeasurableSet (G i))
    (hGC:∀i,G i⊆renewalScalarCarrier C)
    (hKS:∀i v,∀ᵐx∂K i v,x∈G i)
    (hNorm:∀i x,x∈G i→(√(d:ℝ))⁻¹•renewalScalarPoint x∈actualSpatialGroup ρ i)
    (x:RenewalOldInput n×(Fin (k+1)→Bool)):
    ∀ᵐu∂renewalUnitUniform,(renewalComparisonState d K C x₀ w₀ (x,u)).2.2∈actualSpatialGroup ρ x.2:=by
  let p:= (renewalRestoreInput (x,w₀)).1
  let Q:ℝ→ℝ:=fun u=>renewalKernelGroupQuantile (K x.2) (renewalScalarCarrier C) (x₀ x.2) (p,u)
  have hQ:Measurable Q:=(renewalKernelGroupQuantile_measurable (K x.2)
    (renewalScalarCarrier_measurable hC.measurableSet) (x₀ x.2)).comp (measurable_const.prodMk measurable_id)
  have hc:K x.2 p (renewalScalarCarrier C)ᶜ=0:=
    measure_mono_null (compl_subset_compl.mpr (hGC x.2)) (ae_iff.mp (hKS x.2 p))
  have hLaw:Measure.map Q renewalUnitUniform=K x.2 p:=
    renewalKernelGroupQuantile_law (K x.2) (renewalScalarCarrier_measurable hC.measurableSet) (x₀ x.2) p hc
  have hGood:∀ᵐy∂Measure.map Q renewalUnitUniform,y∈G x.2:=hLaw.symm ▸ hKS x.2 p
  have hq:∀ᵐu∂renewalUnitUniform,Q u∈G x.2:=
    (ae_map_iff hQ.aemeasurable (hG x.2)).mp hGood
  exact hq.mono (fun u hu=>hNorm x.2 (Q u) hu)

end Caloric.Actual
