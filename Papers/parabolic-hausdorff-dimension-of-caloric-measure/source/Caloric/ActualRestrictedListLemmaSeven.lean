import Caloric.ActualRestrictedListJointRow
import Caloric.ActualListLemmaSeven

/-! Lemma 7 for arbitrary genuine selected compact groups, arbitrary
representatives and isolated sibling pairs. Same positive-submeasure
receiver with actual restricted contact and reference measures. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

variable {E:Type*}[Fintype E][Nonempty E][MeasurableSpace E][DiscreteMeasurableSpace E]

theorem actual_restricted_list_lemma_7_positive_subkernel {K n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(hK:16≤K)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐx∂κ i,x∈G.group i.2.2)
    (R:Measure (RestrictedListOutput n E×RestrictedListInput n E))(hR:R≤actualRestrictedListJointTransport G (2*K) κ)
    {f:RestrictedListInput n E→ℝ≥0∞}(hf:Measurable f):
    let L:=√(normalizedListScale (2*K) (n+1):ℝ)
    ∃g:RestrictedListOutput n E→ℝ≥0∞,Measurable g ∧
      Measure.map Prod.fst (R.withDensity (f∘Prod.snd))=(restrictedListOutputReference n E).withDensity g ∧
      listLqNorm (restrictedListOutputReference n E) g≤ENNReal.ofReal (2^100*L^4)*listLqNorm (restrictedListInputReference n E) f := by
  dsimp
  let B:=2*K
  let L:=√(normalizedListScale B (n+1):ℝ)
  let A:=restrictedJointRowMajorant (n:=n) (E:=E) B
  let C₀:=ENNReal.ofReal (2^90*L^3)
  let ν:=restrictedListOutputReference n E
  let μ:=restrictedListInputReference n E
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤(normalizedListScale B (n+1):ℝ) from normalizedListScale_ge_one (by unfold B;omega))
  have hA:Measurable A:=restrictedJointRowMajorant_measurable B
  have hAF:∀ᵐy∂ν,A y≠⊤:=ae_of_all _ (restrictedJointRowMajorant_finite B)
  have hRow:R.fst≤ν.withDensity A:=
    (Measure.map_mono hR measurable_fst).trans (actual_restricted_list_joint_row G hK hk hρ hSmall hSepρ κ hSupp)
  have hCol(h:RestrictedListInput n E→ℝ≥0∞)(hh:Measurable h):
      (∫⁻w,A w.1^(3/2-1:ℝ)*h w.2∂R)≤C₀*(∫⁻x,h x∂μ) := by
    rw [show (3/2-1:ℝ)=1/2 by norm_num]
    exact (lintegral_mono' hR le_rfl).trans (actual_restricted_list_joint_column G hK hk hρ hSmall hSepρ κ hSupp h hh)
  obtain ⟨g,hg,hEq,hen⟩:=actual_positive_transport_energy R ν μ hA hAF hRow
    (p:=3/2) (by norm_num) C₀ hCol hf
  refine ⟨g,hg,hEq,?_⟩
  unfold listLqNorm listEnergy
  apply (ENNReal.rpow_le_rpow hen (by norm_num :0≤(2/3:ℝ))).trans
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact mul_le_mul' (literal_list_norm_coefficient hL) le_rfl

/-- The full actual positive joint transport. No hidden row, column,
survival or conditional renewal premise remains in this declaration. -/
theorem actual_restricted_list_lemma_7 {K n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(hK:16≤K)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐx∂κ i,x∈G.group i.2.2)
    {f:RestrictedListInput n E→ℝ≥0∞}(hf:Measurable f):
    let L:=√(normalizedListScale (2*K) (n+1):ℝ)
    ∃g:RestrictedListOutput n E→ℝ≥0∞,Measurable g ∧
      Measure.map Prod.fst ((actualRestrictedListJointTransport G (2*K) κ).withDensity (f∘Prod.snd))=
        (restrictedListOutputReference n E).withDensity g ∧
      listLqNorm (restrictedListOutputReference n E) g≤ENNReal.ofReal (2^100*L^4)*listLqNorm (restrictedListInputReference n E) f :=
  actual_restricted_list_lemma_7_positive_subkernel G hK hk hρ hSmall hSepρ κ hSupp _ le_rfl hf

end Caloric.Actual
