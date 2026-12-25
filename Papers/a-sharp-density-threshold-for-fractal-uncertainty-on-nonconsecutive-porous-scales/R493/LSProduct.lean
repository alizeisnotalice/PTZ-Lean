import Mathlib
namespace R493.LS
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def indexWeight (i j:ℕ) : ℕ := if i=j then 1 else max (i-j) (j-i)

theorem indexWeight_prod (n i:ℕ) (hi:i<n) :
    ∏ j ∈ range n, indexWeight i j = i.factorial * (n-1-i).factorial := by
  conv_lhs => rw [show n = i+1+(n-1-i) by omega,prod_range_add,prod_range_succ]
  simp only [indexWeight,if_pos rfl,if_true,mul_one]
  congr 1
  · rw [←prod_range_add_one_eq_factorial]
    rw [←prod_range_reflect (fun j:ℕ=>j+1) i]
    apply prod_congr rfl
    intro j hj; rw [mem_range] at hj
    simp only [if_neg (ne_of_gt hj),Nat.sub_eq_zero_of_le hj.le,max_eq_left (Nat.zero_le _)]
    omega
  · rw [←prod_range_add_one_eq_factorial]
    apply prod_congr rfl
    intro j hj
    have h : i < i+1+j := by omega
    simp only [if_neg (ne_of_lt h),Nat.sub_eq_zero_of_le h.le,max_eq_right (Nat.zero_le _)]
    omega

theorem index_abs_prod {n:ℕ} (i:Fin n) :
    (∏ j ∈ (univ:Finset (Fin n)).erase i, |(j.val:ℝ)-(i.val:ℝ)|)
     = (i.val.factorial:ℝ)*((n-1-i.val).factorial:ℝ) := by
  have hval (j:Fin n) (hj:j≠i) : (indexWeight i.val j.val:ℝ)=|(j.val:ℝ)-(i.val:ℝ)| := by
    unfold indexWeight
    have he : i.val≠j.val := fun h=>hj (Fin.ext h.symm)
    rw [if_neg he]
    by_cases h : j.val ≤ i.val
    · rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),Nat.cast_sub h,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [Nat.sub_eq_zero_of_le h',max_eq_right (Nat.zero_le _),Nat.cast_sub h',
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]
  calc
    _ = ∏ j ∈ univ.erase i, (indexWeight i.val j.val:ℝ) := by
      apply prod_congr rfl; intro j hj; exact (hval j (mem_erase.mp hj).1).symm
    _ = ∏ j : Fin n, (indexWeight i.val j.val:ℝ) := prod_erase _ (by simp [indexWeight])
    _ = _ := by
      calc
        _ = ∏ j ∈ range n, (fun j:ℕ => (indexWeight i.val j:ℝ)) j :=
          Fin.prod_univ_eq_prod_range _ _
        _ = _ := by rw [←Nat.cast_prod,indexWeight_prod n i.val i.isLt,Nat.cast_mul]

theorem factorial_binomial_bound {n i:ℕ} (hi:i≤n) :
    (n.factorial:ℝ) ≤ 2^n*((i.factorial:ℝ)*((n-i).factorial:ℝ)) := by
  have he : (n.factorial:ℝ) = (n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  have hc : (n.choose i:ℝ)≤2^n := by
    by_cases hn : n=0
    · subst n; have hi0 : i=0 := by omega
      rw [hi0]; norm_num
    · exact_mod_cast (Nat.choose_le_two_pow n i (Nat.pos_of_ne_zero hn)).le
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)
end
end R493.LS
