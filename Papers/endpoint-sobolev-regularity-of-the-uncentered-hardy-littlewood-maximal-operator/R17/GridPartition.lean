import R17.TensorHats

namespace R17
open Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Actual finite tensor-product grid partition on every x when the
coordinate boxes contain its two neighboring integers. The finite family
can be chosen uniformly on any bounded support. -/
theorem tensorHat_partition_finite {d:ℕ} (s:ℝ) (F:Fin d→Finset ℤ)
    (x:X d) (h0:∀ i,⌊x i/s⌋∈F i) (h1:∀i,⌊x i/s⌋+1∈F i):
    ∑ p∈Fintype.piFinset F,tensorHat s p x=1 := by
  unfold tensorHat
  rw [←Finset.prod_univ_sum F (fun i j=>hat (x i/s-(j:ℝ)))]
  simp_rw [hat_grid_partition_finset _ _ (h0 _) (h1 _)]
  simp

/-- Every actual tensor-grid hat has support in the coordinate cell
expanded by one mesh width. -/
theorem tensorHat_support_coordinate {d:ℕ} {s:ℝ} (hs:0<s)
    {p:Fin d→ℤ} {x:X d} (hx:tensorHat s p x≠0) :
    ∀i,|x i-s*(p i:ℝ)|<s := by
  intro i
  have h : hat (x i/s-p i)≠0:=by
    exact (prod_ne_zero_iff.mp hx) i (mem_univ _)
  have ht : |x i/s-p i|<1 := by by_contra! hn;exact h (hat_eq_zero_of_one_le_abs hn)
  have hEq : x i-s*(p i:ℝ)=s*(x i/s-p i):=by field_simp <;> ring
  rw [hEq,abs_mul,abs_of_pos hs]
  simpa using mul_lt_mul_of_pos_left ht hs

/-- Exact parent-grid column sum from the true parent hats evaluated at a
fine lattice point, not a stochastic hypothesis. -/
theorem actual_interpolation_column {d:ℕ} (s:ℝ) (F:Fin d→Finset ℤ)
    (q:Fin d→ℤ) (h0:∀ i,⌊((s/2)*(q i:ℝ))/s⌋∈F i)
    (h1:∀ i,⌊((s/2)*(q i:ℝ))/s⌋+1∈F i):
    ∑ p∈Fintype.piFinset F,tensorHat s p
      (fun i=>(s/2)*(q i:ℝ))=1 := by
  apply tensorHat_partition_finite
  · exact h0
  · exact h1

end
end R17
