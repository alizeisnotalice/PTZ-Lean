import Gilbert.SplitTest
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d)

def outward (v : Space d) (j : Fin G.n) : Space d := by
  classical exact if G.tail j = v then (‖G.head j-G.tail j‖)⁻¹ • (G.head j-G.tail j)
    else if G.head j = v then -(‖G.head j-G.tail j‖)⁻¹ • (G.head j-G.tail j) else 0

def signedIn (v : Space d) (j : Fin G.n) : ℝ := by
  classical exact (if G.head j=v then G.mass j else 0) - (if G.tail j=v then G.mass j else 0)

lemma outward_unit (v : Space d) (j : Fin G.n) (hj : G.tail j=v ∨ G.head j=v) : ‖G.outward v j‖ = 1 := by
  classical
  have hn : ‖G.head j-G.tail j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (G.loopless j).symm)
  have hnn : 0 ≤ ‖G.head j-G.tail j‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rcases hj with ht|hh
  · simp only [outward,if_pos ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg hnn,inv_mul_cancel₀ hn]
  · have ht : G.tail j ≠ v := fun ht => G.loopless j (ht.trans hh.symm)
    simp only [outward,if_neg ht,if_pos hh,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg hnn,inv_mul_cancel₀ hn]

theorem pull_eq_weighted (v : Space d) (j : Fin G.n) (p : ℝ) :
    G.pull p v j = G.mass j ^ p • G.outward v j := by
  classical
  by_cases h : G.tail j = v <;> by_cases h' : G.head j=v <;>
    simp only [pull,outward,if_pos,if_neg,h,h',ite_true,ite_false,smul_smul,div_eq_mul_inv,
      mul_neg,neg_mul,smul_zero]

lemma netIn_sum (I : Finset (Fin G.n)) (v : Space d) : G.netIn I v = ∑ j ∈ I, G.signedIn v j := by
  classical
  rw [netIn, ← Finset.inter_univ I, Finset.inter_comm I, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : j ∈ I <;> simp [h,selectedIn,selectedOut,signedIn]

lemma boundary_signed (v : Space d) : G.boundary v = ∑ j, G.signedIn v j := by
  classical
  simp only [boundary,Finsupp.finset_sum_apply,Finsupp.sub_apply,Finsupp.single_apply,signedIn]

/-- Same object as the paper: b_i is signed flow and outward vectors have norm one
on incident edges. The choice of incoming minus outgoing does not affect |sum b_i|. -/
theorem split_weighted (p : ℝ) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) :
  ‖∑ j ∈ I, G.mass j^p • G.outward v j‖ ≤ |∑ j ∈ I, G.signedIn v j|^p := by
  simpa only [totalPull,G.pull_eq_weighted,G.netIn_sum] using G.split_test p opt v I

/-- Vector balance (not just its projection) at every nonterminal, for 0<p. -/
theorem balance_vector {p : ℝ} (hp : 0 < p) (opt : G.IsOptimal p) {v : Space d}
    (hv : G.boundary v = 0) : (∑ j, G.mass j^p • G.outward v j) = 0 := by
  have hl := G.split_weighted p opt v Finset.univ
  rw [← G.boundary_signed, hv, abs_zero, Real.zero_rpow hp.ne'] at hl
  exact norm_le_zero_iff.mp hl
theorem abs_signedIn_le (v : Space d) (j : Fin G.n) : |G.signedIn v j| ≤ G.mass j := by
  classical
  by_cases ht : G.tail j = v <;> by_cases hh : G.head j = v <;>
    simp [signedIn,ht,hh,abs_of_nonneg (G.positive j).le,(G.positive j).le]

theorem split_unsigned (p : ℝ) (hp : 0 ≤ p) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) :
  ‖∑ j ∈ I, G.mass j^p • G.outward v j‖ ≤ (∑ j ∈ I, G.mass j)^p := by
  apply (G.split_weighted p opt v I).trans
  apply Real.rpow_le_rpow (abs_nonneg _) _ hp
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => G.abs_signedIn_le v j))
end GS.Network
