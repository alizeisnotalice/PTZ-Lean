import Caloric.ActualRenewalActiveClockMeasure

/-! Pool the true normalized conditional location law over finite
or countable physical labels, preserving each group's support.
The data live on the precise old active clock×time×label product
required by the independently verified analytic Lemma7. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000
variable {I:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I]

def renewalNormalizedLabelInput {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:I→ℝ)
    (p:RenewalFamily m)(w₀:RenewalPhase):
    Kernel (RenewalFamily (n-m)×(ℝ×I)) (Spatial 1) where
  toFun v:=renewalNormalizedSpatialInput hm d (K v.2.2) C (x₀ v.2.2) p w₀ (v.1,v.2.1)
  measurable':=by
    let F:(RenewalFamily (n-m)×ℝ)×I→Measure (Spatial 1):=fun v=>
      renewalNormalizedSpatialInput hm d (K v.2) C (x₀ v.2) p w₀ v.1
    have hF:Measurable F:=by
      apply measurable_from_prod_countable_left
      intro i
      exact (renewalNormalizedSpatialInput hm d (K i) C (x₀ i) p w₀).measurable
    let T:RenewalFamily (n-m)×(ℝ×I)→(RenewalFamily (n-m)×ℝ)×I:=fun v=>((v.1,v.2.1),v.2.2)
    exact hF.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem renewalNormalizedLabelInput_markov {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:I→ℝ)(p:RenewalFamily m)(w₀:RenewalPhase):
    IsMarkovKernel (renewalNormalizedLabelInput hm d K C x₀ p w₀):=by
  constructor
  intro v
  letI:=renewalNormalizedSpatialInput_markov hm d (K v.2.2) hC (x₀ v.2.2) p w₀
  change IsProbabilityMeasure (renewalNormalizedSpatialInput hm d (K v.2.2) C (x₀ v.2.2) p w₀ (v.1,v.2.1))
  infer_instance

theorem renewalNormalizedLabelInput_support {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:I→ℝ)(p:RenewalFamily m)(w₀:RenewalPhase)
    (G:I→Set ℝ)(hGC:∀i,G i⊆renewalScalarCarrier C)
    (hK:∀i v,∀ᵐx∂K i v,x∈G i)
    (U:I→Set (Spatial 1))(hU:∀i,MeasurableSet (U i))
    (hGU:∀i x,x∈G i→(Real.sqrt (d:ℝ))⁻¹•renewalScalarPoint x∈U i)
    (v:RenewalFamily (n-m)×(ℝ×I)):
    ∀ᵐy∂renewalNormalizedLabelInput hm d K C x₀ p w₀ v,y∈U v.2.2:=
  renewalNormalizedSpatialInput_support hm d (K v.2.2) hC (x₀ v.2.2) p w₀
    (hGC v.2.2) (hK v.2.2) (hU v.2.2) (hGU v.2.2) (v.1,v.2.1)

def renewalNormalizedLabelWeight {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(p:RenewalFamily m)(w₀:RenewalPhase)
    (v:RenewalFamily (n-m)×(ℝ×I)):ℝ≥0∞:=
  renewalNormalizedInputWeight hm d (fun z=>f (z,v.2.2)) p w₀ (v.1,v.2.1)

theorem renewalNormalizedLabelWeight_measurable {n m:ℕ}(hm:m≤n)(d:ℝ≥0)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f)(p:RenewalFamily m)(w₀:RenewalPhase):
    Measurable (renewalNormalizedLabelWeight hm d f p w₀):=by
  let F:(RenewalFamily (n-m)×ℝ)×I→ℝ≥0∞:=fun v=>
    renewalNormalizedInputWeight hm d (fun z=>f (z,v.2)) p w₀ v.1
  have hF:Measurable F:=by
    apply measurable_from_prod_countable_left
    intro i
    exact renewalNormalizedInputWeight_measurable hm d _ (hf.comp (measurable_id.prodMk measurable_const)) p w₀
  exact hF.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

end Caloric.Actual
