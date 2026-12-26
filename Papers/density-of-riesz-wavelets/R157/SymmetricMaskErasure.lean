import R157.ErgodicMaskBlock
namespace R157
open Set Filter MeasureTheory Function
open scoped ENNReal
noncomputable section
variable {α:Type*}[MeasurableSpace α]{μ:Measure α}[IsProbabilityMeasure μ]

/-- Symmetrizing a genuine block erasure costs at most twice its
measure. Starting with half budget therefore preserves every original
uniform orbit block and adds any measure-preserving involution. -/
theorem symmetric_ergodic_mask_block {τ σ:α→α}(hτ:Ergodic τ μ)
    (hσ:MeasurePreserving σ μ μ)(hInv:Function.Involutive σ)
    {C:Set α}(hC:MeasurableSet C){l:ℕ}(hl:0<l){ε:ℝ≥0∞}
    (hε:0<ε)(hCpos:0<μ C)(hCsmall:μ C<(ε/2)/(2*(l:ℝ≥0∞))):
    ∃q:ℕ,0<q∧∃E:Set α,MeasurableSet E∧μ E<ε∧
      (∀x,σ x∈E↔x∈E)∧
      ∀x:α,∃s:ℕ,l≤s∧s<l+q∧∀ i : ℕ, s - l + 1 ≤ i → i ≤ s → (τ^[i]) x∈E:=by
  have hp:0<ε/2:=ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨q,hq,E,hE,hM,hBlock⟩:=ergodic_mask_block hτ hC hl hp hCpos hCsmall
  let S:=E∪σ ⁻¹' E
  have hSM:MeasurableSet S:=hE.union (hσ.measurable hE)
  have hSm:μ S<ε:=by
    refine (measure_union_le E (σ ⁻¹' E)).trans_lt ?_
    rw [hσ.measure_preimage hE.nullMeasurableSet]
    refine (ENNReal.add_lt_add hM hM).trans_le ?_
    rw [←two_mul,ENNReal.mul_div_cancel (by norm_num: (2:ℝ≥0∞)≠0) (by norm_num)]
  refine ⟨q,hq,S,hSM,hSm,?_ ,?_⟩
  · intro x
    change (σ x∈E∨σ (σ x)∈E)↔(x∈E∨σ x∈E)
    rw [hInv]
    exact or_comm
  · intro x
    obtain ⟨s,hs,hqs,hAll⟩:=hBlock x
    exact ⟨s,hs,hqs,fun i hi hs=>Or.inl (hAll i hi hs)⟩
end
end R157
