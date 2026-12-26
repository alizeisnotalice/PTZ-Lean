import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
namespace R157
open Set Filter MeasureTheory Function Finset
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {α:Type*}[MeasurableSpace α] {μ:Measure α}[IsProbabilityMeasure μ]

def hitWithin (τ:α→α)(C:Set α)(q:ℕ):Set α:=⋃i<q,(τ^[i]) ⁻¹' C
lemma hitWithin_measurable {τ:α→α}(hm:Measurable τ){C:Set α}(hC:MeasurableSet C)(q:ℕ):
    MeasurableSet (hitWithin τ C q):=MeasurableSet.iUnion (fun i=>MeasurableSet.iUnion (fun hi=>(hm.iterate i) hC))
lemma hitWithin_monotone (τ:α→α)(C:Set α):Monotone (hitWithin τ C):=by
  intro i j hij
  intro x hx
  obtain ⟨k,hk0⟩:=Set.mem_iUnion.mp hx
  obtain ⟨hk,hx⟩:=Set.mem_iUnion.mp hk0
  exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨lt_of_lt_of_le hk hij,hx⟩⟩
lemma infinite_hit_conull {τ:α→α}(hτ:Ergodic τ μ){C:Set α}(hC:MeasurableSet C)(hPos:0<μ C):
    μ (⋃i:ℕ,(τ^[i]) ⁻¹' C)ᶜ=0:=by
  let U:=⋃i:ℕ,(τ^[i]) ⁻¹' C
  have hU:MeasurableSet U:=MeasurableSet.iUnion (fun i=>(hτ.measurable.iterate i) hC)
  have hSub:τ ⁻¹' U⊆U:=by
    intro x hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i+1,by simpa only [Set.mem_preimage,Function.iterate_succ,Function.comp_apply] using hi⟩
  have hAe:τ ⁻¹' U=ᵐ[μ] U:=ae_eq_of_subset_of_measure_ge hSub
    (by rw [hτ.measure_preimage hU.nullMeasurableSet])
    ((hτ.measurable hU).nullMeasurableSet) (measure_ne_top _ _)
  rcases hτ.toPreErgodic.measure_self_or_compl_eq_zero hU.nullMeasurableSet hAe with h0|h1
  · have hCU:C⊆U:=fun x hx=>Set.mem_iUnion.mpr ⟨0,hx⟩
    exact False.elim ((not_le_of_gt hPos) ((measure_mono hCU).trans_eq h0))
  · exact h1
lemma finite_hit_complement_small {τ:α→α}(hτ:Ergodic τ μ){C:Set α}(hC:MeasurableSet C)(hPos:0<μ C){ε:ℝ≥0∞}(hε:0<ε):
    ∃q:ℕ,0<q∧μ (hitWithin τ C q)ᶜ<ε:=by
  have hU:(⋃q:ℕ,hitWithin τ C q)=⋃i:ℕ,(τ^[i]) ⁻¹' C:=by
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hx
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hq
      obtain ⟨h,hh⟩:=Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨i,hh⟩
    · intro hx
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i+1,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Nat.lt_succ_self _,hi⟩⟩⟩
  have hC0:μ (⋂q:ℕ,(hitWithin τ C q)ᶜ)=0:=by
    rw [←Set.compl_iUnion,hU,infinite_hit_conull hτ hC hPos]
  have hA:Antitone (fun q:ℕ=>(hitWithin τ C q)ᶜ):=fun i j hij=>Set.compl_subset_compl.mpr (hitWithin_monotone τ C hij)
  have hT:=tendsto_measure_iInter_atTop (μ:=μ) (fun q=>(hitWithin_measurable hτ.measurable hC q).nullMeasurableSet.compl) hA ⟨0,measure_ne_top _ _⟩
  rw [hC0] at hT
  obtain ⟨q,hq⟩:=eventually_atTop.1 (hT.eventually (gt_mem_nhds hε))
  exact ⟨q+1,by omega,hq (q+1) (by omega)⟩

/-- Actual uniform orbit-erasure construction: thin positive C and
ergodicity produce a common deletion E of arbitrary small measure,
with a full block of l consecutive erased visits on every orbit. -/
theorem ergodic_mask_block {τ:α→α}(hτ:Ergodic τ μ){C:Set α}(hC:MeasurableSet C){l:ℕ}(hl:0<l)
    {ε:ℝ≥0∞}(hε:0<ε)(hCpos:0<μ C)(hCsmall:μ C<ε/(2*(l:ℝ≥0∞))):
    ∃q:ℕ,0<q∧∃E:Set α,MeasurableSet E∧μ E<ε∧
      ∀x:α,∃s:ℕ,l≤s∧s<l+q∧∀ i : ℕ, s - l + 1 ≤ i → i ≤ s → (τ^[i]) x∈E:=by
  have hBudget:0<ε/(2*(l:ℝ≥0∞)):=ENNReal.div_pos hε.ne' (by finiteness)
  obtain ⟨q,hq,hMiss⟩:=finite_hit_complement_small hτ hC hCpos hBudget
  let C':=C∪(hitWithin τ C q)ᶜ
  have hC'm:MeasurableSet C':=hC.union (hitWithin_measurable hτ.measurable hC q).compl
  have hC'bound:μ C'<ε/(l:ℝ≥0∞):=by
    refine (measure_union_le _ _).trans_lt ?_
    calc
      _< ε/(2*(l:ℝ≥0∞))+ε/(2*(l:ℝ≥0∞)):=ENNReal.add_lt_add hCsmall hMiss
      _=ε/(l:ℝ≥0∞):=by
        rw [←two_mul,←mul_div_assoc,ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  let E:=hitWithin τ C' l
  have hE:MeasurableSet E:=hitWithin_measurable hτ.measurable hC'm l
  have hEm:μ E<ε:=by
    have hEq:E=⋃i∈Finset.range l,(τ^[i]) ⁻¹' C':=by
      ext x;simp [E,hitWithin,Finset.mem_range]
    rw [hEq]
    refine (measure_biUnion_finset_le _ _).trans_lt ?_
    rw [Finset.sum_congr rfl (fun i hi=>(hτ.toMeasurePreserving.iterate i).measure_preimage hC'm.nullMeasurableSet)]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr hl.ne')) (Or.inl (ENNReal.natCast_ne_top l))).1 hC'bound
  refine ⟨q,hq,E,hE,hEm,?_⟩
  intro x
  have hHit:∀y:α,∃i<q,(τ^[i]) y∈C':=by
    intro y
    by_cases h:y∈hitWithin τ C q
    · obtain ⟨i,hi⟩:=Set.mem_iUnion.mp h
      obtain ⟨h,hi⟩:=Set.mem_iUnion.mp hi
      exact ⟨i,h,Or.inl hi⟩
    · exact ⟨0,hq,Or.inr h⟩
  obtain ⟨j,hj,hjC⟩:=hHit ((τ^[l]) x)
  let s:=l+j
  have hS:(τ^[s]) x∈C':=by
    simpa only [s,add_comm l j,Function.iterate_add_apply] using hjC
  refine ⟨s,by unfold s;omega,by unfold s;omega,?_⟩
  intro i hi1 hi2
  apply Set.mem_iUnion.mpr
  refine ⟨s-i,Set.mem_iUnion.mpr ⟨by omega,?_⟩⟩
  change (τ^[s-i]) ((τ^[i]) x)∈C'
  rw [←Function.iterate_add_apply,show s-i+i=s by omega]
  exact hS
end
end R157
