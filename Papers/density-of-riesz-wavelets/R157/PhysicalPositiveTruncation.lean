import R157.PhysicalMultiMask
namespace R157
open Set Filter MeasureTheory Finset Function
open scoped Topology BigOperators lp
noncomputable section
variable {d m:ℕ}{A:Aut (d+1)}
set_option maxHeartbeats 1200000

/-- Actual finite-detail approximation of a positive-detail vector,
using its genuine Hilbert coefficient expansion. No artificial
finite-support density premise is imposed. -/
theorem positiveDetail_finite_approx (R:ReferenceMultiwavelet A m)
    (f:FreqL2 (d+1))(hf:PositiveDetail R f){ε:ℝ}(hε:0<ε):
    ∃l:ℕ,∃g:FreqL2 (d+1),FinitePositiveDetail R l g∧‖g-f‖<ε:=by
  classical
  have hSum:=R.basis.hasSum_repr f
  have hEv:∀ᶠF:Finset (MultiIndex (d+1) m) in atTop,
      ‖(∑v∈F,R.basis.repr f v•R.basis v)-f‖<ε:=by
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp hSum) ε hε
  obtain ⟨F,hF⟩:=hEv.exists
  let l:=∑v∈F,v.1.1.toNat
  let g:=∑v∈F,R.basis.repr f v•R.basis v
  refine ⟨l,g,?_ ,hF⟩
  intro v hv
  unfold g
  rw [map_sum]
  have he:(∑j∈F,R.basis.repr (R.basis.repr f j•R.basis j)) v=
      ∑j∈F,(R.basis.repr f j)*(if j=v then 1 else 0):=by
    rw [lp.coeFn_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul,R.basis.repr_self,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.single_apply]
    by_cases he:j=v
    · subst j;simp
    · simp [Pi.single_apply,he,Ne.symm he]
  rw [he]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases h:j=v
  · subst j
    rw [if_pos rfl,mul_one]
    by_cases hneg:v.1.1<0
    · exact hf v hneg
    · have hP:0≤v.1.1:=le_of_not_gt hneg
      have hTo:v.1.1.toNat≤l:=by
        unfold l
        exact Finset.single_le_sum (f:=fun w:MultiIndex (d+1) m=>w.1.1.toNat) (fun _ _=>Nat.zero_le _) hj
      exfalso
      exact hv ⟨hP,by omega⟩
  · rw [if_neg h,mul_zero]

/-- Common positive level cutoff for all finite number of generators.
The tuple squared norm may then be made small by taking individual
tolerances as ε/(m+1). -/
theorem positiveTuple_finite_approx (R:ReferenceMultiwavelet A m)
    (f:Fin m→FreqL2 (d+1))(hf:∀β,PositiveDetail R (f β)){ε:ℝ}(hε:0<ε):
    ∃l:ℕ,∃g:Fin m→FreqL2 (d+1),(∀β,FinitePositiveDetail R l (g β))∧∀β,‖g β-f β‖<ε:=by
  choose l g hD hE using fun β=>positiveDetail_finite_approx R (f β) (hf β) hε
  let L:=∑β:Fin m,l β
  refine ⟨L,g,?_ ,hE⟩
  intro β v hv
  apply hD β v
  intro H
  apply hv
  have hL:l β≤L:=by
    unfold L
    exact Finset.single_le_sum (f:=l) (fun _ _=>Nat.zero_le _) (Finset.mem_univ β)
  exact ⟨H.1,by omega⟩
end
end R157
