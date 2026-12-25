import Gilbert.JointLowerFinal
import Gilbert.JointLowerSparseBudget
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace GS.JointLower
/-- Actual Gilbert-Steiner stars attain the joint sharp lower asymptotic,
uniformly along every q→∞ and every a→0 through (0,1/2), with no
restriction on relative speed. All scalar and stochastic premises of the
finite receiver are proved in the imported modules. -/
theorem actual_target_realized (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,a j∈Ioo (0:ℝ) (1/2)) (ha0:Tendsto a atTop (𝓝 0))
    (c:ℝ) (hc:0<c) (hc1:c<1) :
    ∀ᶠ j in atTop,targetN (q j) c (a j)∈equalMassCounts (q j+1) (1-a j) := by
  classical
  obtain ⟨L₀,hL₀,s₀,hs₀,H⟩ := sparse_budget_eventually hc hc1
  let S (j:ℕ) := sparseSizes (targetK (q j) c (a j)) L₀ s₀
  have h := H q a hq (fun j=>(ha j).1) ha0
  apply realized_of_sparse_budget q a hq ha ha0 hc hc1 s₀ L₀ (by linarith) S
  · exact Eventually.of_forall (fun j s hs hsk h0 hL=>Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs,hsk⟩,h0,hL⟩)
  · exact h.mono fun j hx=>hx.1
  · exact h.mono fun j hx=>by simpa only [S,sparseBudget,sparseBudgetTerm,Nat.cast_mul,Nat.cast_ofNat] using hx.2
#print axioms actual_target_realized
end GS.JointLower
