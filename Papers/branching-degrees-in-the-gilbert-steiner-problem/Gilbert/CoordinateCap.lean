import Gilbert.SubsetVariance
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {ι : Type*} {d : ℕ}

private theorem sum_coord (s : Finset ι) (z : ι → Space d) (a : Fin d) :
    (∑ i ∈ s,z i) a=∑ i ∈ s,z i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => simp only [Finset.sum_insert hi,PiLp.add_apply,ih]

/-- For a centered finite family, coordinate signs convert a bound on all subset
sums to a bound on the average norm. No random model or symmetry is assumed. -/
theorem coordinate_cap (s : Finset ι) (z : ι → Space d) (sumzero : ∑ i ∈ s,z i=0) {C : ℝ} (hC : 0≤C)
    (cuts : ∀ t⊆s, 4*‖∑ i ∈ t,z i‖^2 ≤ C) : (∑ i ∈ s, ‖z i‖)^2 ≤ (d:ℝ)^2 * C := by
  classical
  have cap (a : Fin d) : ∑ i ∈ s, |z i a| ≤ Real.sqrt C := by
    let t := s.filter (fun i => 0≤z i a)
    have tsum : 2*(∑ i ∈ t,z i a) = ∑ i ∈ s,|z i a| := by
      have zr := congrArg (fun x : Space d => x a) sumzero
      simp only [sum_coord,PiLp.zero_apply] at zr
      dsimp only [t]
      rw [Finset.sum_filter,Finset.mul_sum]
      have helper (r:ℝ) : 2*(if 0≤r then r else 0)=|r|+r := by
        split_ifs with h <;> simp [abs_of_nonneg,abs_of_nonpos,h,le_of_not_ge] <;> linarith
      simp only [helper,Finset.sum_add_distrib,zr,add_zero]
    rw [←tsum,←sum_coord]
    have hcoord := PiLp.norm_apply_le (∑ i ∈ t,z i) a
    rw [Real.norm_eq_abs] at hcoord
    have h := cuts t (Finset.filter_subset _ _)
    apply le_trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcoord) (by norm_num))
    exact (Real.le_sqrt (by positivity) hC).mpr (by nlinarith)
  have hnorm (x : Space d) : ‖x‖ ≤ ∑ a,|x a| := by
    rw [EuclideanSpace.norm_eq]
    apply (Real.sqrt_le_iff).mpr
    simp only [Real.norm_eq_abs]
    exact ⟨Finset.sum_nonneg (fun a _ => abs_nonneg _),Finset.sum_sq_le_sq_sum_of_nonneg (fun a _ => abs_nonneg _)⟩
  have htotal : ∑ i ∈ s,‖z i‖ ≤ (d:ℝ)*Real.sqrt C := calc
    _ ≤ ∑ i ∈ s,∑ a,|z i a| := Finset.sum_le_sum (fun i _ => hnorm (z i))
    _ = ∑ a,∑ i ∈ s,|z i a| := Finset.sum_comm
    _ ≤ ∑ _a : Fin d,Real.sqrt C := Finset.sum_le_sum (fun a _ => cap a)
    _ = _ := by simp
  have hh := mul_self_le_mul_self (Finset.sum_nonneg (fun i _ => norm_nonneg _)) htotal
  rw [←sq,←sq,mul_pow,Real.sq_sqrt hC] at hh
  exact hh
end GS
