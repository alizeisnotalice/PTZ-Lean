import Caloric.ActualDimensions
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecificLimits.Basic

/-! Actual countable-carrier limit receiver at the end of a
Jones–Wolff-type covering proof. It is measure-theoretic: from
summable measure loss and true countable small-diameter covers of
uniform finite Hausdorff cost, produce a full Borel carrier of
dimension at most the chosen exponent. This theorem does not assume
or establish the complex-analytic domain modifications. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric

theorem actual_JW_carrier_from_covers {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (d : ℝ≥0) (A : ℕ→Set X) (hA : ∀ k,MeasurableSet (A k))
    (hLoss : (∑' k,μ (A k)ᶜ)≠∞)
    (r : ℕ→ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (T : ℕ→ℕ→Set X) (hCover : ∀ k,A k⊆⋃ i,T k i)
    (hDiam : ∀ k i,ediam (T k i)≤r k)
    {M : ℝ≥0∞} (hM : M≠∞) (hCost : ∀ k,(∑' i,(ediam (T k i))^(d:ℝ))≤M) :
    ∃ E : Set X, MeasurableSet E ∧ μ Eᶜ=0 ∧ dimH E≤(d:ℝ≥0∞) := by
  let F (N : ℕ) := ⋂ k∈Ici N,A k
  let E := ⋃ N,F N
  have hFB (N : ℕ) : MeasurableSet (F N) := MeasurableSet.biInter (to_countable _) (fun k _=>hA k)
  have hFull : μ Eᶜ=0 := by
    have h := ae_eventually_notMem hLoss
    have h' : ∀ᵐ x∂μ,x∈E := by
      filter_upwards [h] with x hx
      obtain ⟨N,hN⟩ := eventually_atTop.1 hx
      apply mem_iUnion.mpr
      refine ⟨N,mem_iInter.mpr (fun k=>mem_iInter.mpr ?_)⟩
      intro hk
      simpa using hN k hk
    exact ae_iff.mp h'
  have hFD (N : ℕ) : dimH (F N)≤(d:ℝ≥0∞) := by
    have hCov : ∀ᶠ k in atTop,F N⊆⋃ i,T k i := by
      filter_upwards [eventually_ge_atTop N] with k hk
      intro x hx
      apply hCover k
      exact mem_iInter.mp (mem_iInter.mp hx k) hk
    have hH := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
      (ι:=fun _ : ℕ=>ℕ) (d:ℝ) (F N) r hr T
      (Eventually.of_forall hDiam) hCov
    have hL : liminf (fun k=>∑' i,(ediam (T k i))^(d:ℝ)) atTop≤M := by
      exact (liminf_le_liminf (Eventually.of_forall hCost)).trans_eq (liminf_const M)
    exact dimH_le_of_hausdorffMeasure_ne_top
      (ne_top_of_le_ne_top hM (hH.trans hL))
  exact ⟨E,MeasurableSet.iUnion hFB,hFull,dimH_countable_carrier F hFD⟩

/-- If the cover construction succeeds for each exponent approaching one,
take the countable intersection of full carriers to obtain the exact
upper dimension one. No extra compactness or support regularity is
required at this final limiting step. -/
theorem actual_JW_dim_one_from_cover_limits {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (E : ℕ→Set X) (hE : ∀ k,MeasurableSet (E k))
    (hFull : ∀ k,μ (E k)ᶜ=0)
    (hDim : ∀ k,dimH (E k)≤ENNReal.ofReal (1+1/((k:ℝ)+1))) :
    ∃ A : Set X,MeasurableSet A ∧ μ Aᶜ=0 ∧ dimH A≤1 := by
  let A := ⋂ k,E k
  refine ⟨A,MeasurableSet.iInter hE,?_,?_⟩
  · unfold A
    rw [compl_iInter,measure_iUnion_null_iff]
    exact hFull
  · have hT : Tendsto (fun k : ℕ=>ENNReal.ofReal (1+1/((k:ℝ)+1))) atTop (𝓝 1) := by
      have hR : Tendsto (fun k : ℕ=>(1:ℝ)+1/((k:ℝ)+1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
      simpa only [Function.comp_def,ENNReal.ofReal_one] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hT
      (fun k=>(dimH_mono (iInter_subset E k)).trans (hDim k))

#print axioms actual_JW_carrier_from_covers
#print axioms actual_JW_dim_one_from_cover_limits
end Caloric.Actual
