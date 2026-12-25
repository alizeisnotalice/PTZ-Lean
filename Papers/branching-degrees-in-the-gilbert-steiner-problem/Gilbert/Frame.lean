import Gilbert.Chi
noncomputable section
open scoped BigOperators
namespace GS.Signs
/-- Simultaneous strict upper estimates for a finite library of nonzero tests,
with one common, genuinely discrete sign matrix. -/
theorem simultaneous {ι : Type*} [DecidableEq ι] (t : Finset ι) (k q : ℕ)
    (v : ι → Fin k → ℝ) (u : ι → ℝ) (h1 : ∀ j∈t,1≤u j)
    (hpos : ∀ j∈t,0<∑ i,(v j i)^2)
    (hbudget : (∑ j∈t,Real.exp (-(q:ℝ)*(u j-1-Real.log (u j))/2))<1) :
    ∃ A : Fin q → Fin k → Bool, ∀ j∈t,
      (∑ a,(∑ i,bit (A a i)*v j i)^2)<(q:ℝ)*(∑ i,(v j i)^2)*u j := by
  classical
  let N : ℝ := ((2:ℝ)^k)^q
  have N0 : 0<N := by positivity
  let B (j : ι) := Finset.univ.filter (fun A : Fin q→Fin k→Bool =>
      (q:ℝ)*(∑ i,(v j i)^2)*u j ≤ ∑ a,(∑ i,bit (A a i)*v j i)^2)
  have cardB (j : ι) (hj:j∈t) : ((B j).card:ℝ) ≤ N*Real.exp (-(q:ℝ)*(u j-1-Real.log (u j))/2) :=
    sign_matrix_chi _ _ _ _ (h1 j hj) (hpos j hj)
  have ub : ((t.biUnion B).card:ℝ) ≤ ∑ j∈t, ((B j).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (t.biUnion B).card ≤ ∑ j∈t,(B j).card)
  have strict : ((t.biUnion B).card:ℝ)<N := by
    apply (ub.trans (Finset.sum_le_sum cardB)).trans_lt
    rw [←Finset.mul_sum]; simpa using mul_lt_mul_of_pos_left hbudget N0
  by_contra! bad
  have eq : t.biUnion B=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro A
    obtain ⟨j,hj,hA⟩ := bad A
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩⟩
  rw [eq] at strict
  simpa [N] using strict
end GS.Signs
