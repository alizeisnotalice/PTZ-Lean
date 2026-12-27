import Caloric.ActualRestrictedListLemmaSeven
import Caloric.ActualListSourceScale

/-! Exact source dyadic normalization, including independent actual
representatives and isolated sibling groups/pairs. The measure-valued
first-hit transport is the smaller selected target, not the larger
Cantor law with some final labels discarded. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

variable {E:Type*}[Fintype E][Nonempty E][MeasurableSpace E][DiscreteMeasurableSpace E]

def sourceRestrictedListEnergyStatement {M n k:ℕ}(G:ActualRestrictedGroups k (contractRho M) E)
    (R:Measure (RestrictedListOutput n E×RestrictedListInput n E))
    (f:RestrictedListInput n E→ℝ≥0∞):Prop:=
  ∃g:RestrictedListOutput n E→ℝ≥0∞,Measurable g ∧
    Measure.map Prod.fst (R.withDensity (f∘Prod.snd))=(restrictedListOutputReference n E).withDensity g ∧
    listLqNorm (restrictedListOutputReference n E) g≤
      ENNReal.ofReal (2^100*(((contractRho M)⁻¹)^n)^4)*listLqNorm (restrictedListInputReference n E) f

theorem actual_restricted_list_source_scale_positive {M n k:ℕ}(hM:19≤M)(hk:0<k)
    (G:ActualRestrictedGroups k (contractRho M) E)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐx∂κ i,x∈G.group i.2.2)
    (R:Measure (RestrictedListOutput n E×RestrictedListInput n E))
    (hR:R≤actualRestrictedListJointTransport G (2*sourceListK M) κ)
    {f:RestrictedListInput n E→ℝ≥0∞}(hf:Measurable f):sourceRestrictedListEnergyStatement G R f:=by
  obtain ⟨hρ,hSmall,hSepρ⟩:=sourceListRho_bounds hM
  have h:=actual_restricted_list_lemma_7_positive_subkernel G (sourceListK_ge16 hM) hk hρ hSmall hSepρ κ hSupp R hR hf
  unfold sourceRestrictedListEnergyStatement
  rwa [sourceListL_exact (by omega) n] at h

/-- Full law of the actual selected compact carrier. -/
theorem actual_restricted_list_source_scale {M n k:ℕ}(hM:19≤M)(hk:0<k)
    (G:ActualRestrictedGroups k (contractRho M) E)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐx∂κ i,x∈G.group i.2.2)
    {f:RestrictedListInput n E→ℝ≥0∞}(hf:Measurable f):
    sourceRestrictedListEnergyStatement G (actualRestrictedListJointTransport G (2*sourceListK M) κ) f:=
  actual_restricted_list_source_scale_positive hM hk G κ hSupp _ le_rfl hf

/-- Literal representative variant: every selected group is replaced
by its chosen true representative before the Brownian path is run. -/
theorem actual_list_lemma_7_representatives {M n k:ℕ}(hM:19≤M)(hk:0<k)
    (labels:E↪(Fin k→Bool))(x:E→Spatial 1)
    (hx:∀e,x e∈actualSpatialGroup (contractRho M) (labels e))
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐy∂κ i,y=x i.2.2)
    {f:RestrictedListInput n E→ℝ≥0∞}(hf:Measurable f):
    let G:=ActualRestrictedGroups.representatives labels x hx
    sourceRestrictedListEnergyStatement G (actualRestrictedListJointTransport G (2*sourceListK M) κ) f:=by
  dsimp
  exact actual_restricted_list_source_scale hM hk _ κ hSupp hf

/-- Literal isolated sibling groups, using only the two children of
one original parent as the entire physical contact set. -/
theorem actual_list_lemma_7_isolated_sibling_groups {M n k:ℕ}(hM:19≤M)
    (parent:Fin k→Bool)(κ:Kernel (RestrictedListInput n Bool) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n Bool,∀ᵐx∂κ i,x∈actualSpatialGroup (contractRho M)
      (ActualRestrictedGroups.siblingEmbedding parent i.2.2))
    {f:RestrictedListInput n Bool→ℝ≥0∞}(hf:Measurable f):
    let G:=ActualRestrictedGroups.selectedFull (ρ:=contractRho M) (E:=Bool)
      (sourceListRho_bounds hM).1 (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith)
      (ActualRestrictedGroups.siblingEmbedding parent)
    sourceRestrictedListEnergyStatement G (actualRestrictedListJointTransport G (2*sourceListK M) κ) f:=by
  dsimp
  exact actual_restricted_list_source_scale hM (by omega) _ κ hSupp hf

/-- Literal isolated sibling representatives, true two-point target. -/
theorem actual_list_lemma_7_isolated_sibling_points {M n k:ℕ}(hM:19≤M)
    (parent:Fin k→Bool)(x:Bool→Spatial 1)
    (hx:∀b,x b∈actualSpatialGroup (contractRho M) (ActualRestrictedGroups.siblingEmbedding parent b))
    (κ:Kernel (RestrictedListInput n Bool) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n Bool,∀ᵐy∂κ i,y=x i.2.2)
    {f:RestrictedListInput n Bool→ℝ≥0∞}(hf:Measurable f):
    let G:=ActualRestrictedGroups.representatives (ActualRestrictedGroups.siblingEmbedding parent) x hx
    sourceRestrictedListEnergyStatement G (actualRestrictedListJointTransport G (2*sourceListK M) κ) f:=
  actual_list_lemma_7_representatives hM (by omega) _ x hx κ hSupp hf

end Caloric.Actual
