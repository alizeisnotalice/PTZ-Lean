import R17.RefinementDefect

namespace R17
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 850000

variable {ι : Type*} [Fintype ι]

def rowPush (u : ι→ℝ) (P : ι→ι→ℝ) : ι→ℝ :=
  fun j => ∑ i,u i*P i j

def RowStochastic (P : ι→ι→ℝ) : Prop :=
  (∀ i j,0≤P i j) ∧ (∀ i,∑ j,P i j=1)

def rowL1 (u v : ι→ℝ) : ℝ := ∑ i,|u i-v i|

theorem rowPush_nonneg {u : ι→ℝ} {P : ι→ι→ℝ}
    (hu : ∀i,0≤u i) (hP : RowStochastic P) :
    ∀j,0≤rowPush u P j := by
  intro j
  exact sum_nonneg (fun i _ => mul_nonneg (hu i) (hP.1 i j))

theorem rowPush_mass (u : ι→ℝ) {P : ι→ι→ℝ}
    (hP : RowStochastic P) : (∑ j,rowPush u P j)=∑ i,u i := by
  unfold rowPush
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [←mul_sum,hP.2 i,mul_one]

theorem rowL1_triangle (u v w : ι→ℝ) :
    rowL1 u w≤rowL1 u v+rowL1 v w := by
  unfold rowL1
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simpa [sub_add_sub_cancel] using abs_add_le (u i-v i) (v i-w i)

/-- Actual L1 contraction for stochastic rows; no stochastic positivity
assumed of the difference vector. -/
theorem rowPush_contract (u v : ι→ℝ) {P : ι→ι→ℝ} (hP:RowStochastic P) :
    rowL1 (rowPush u P) (rowPush v P)≤rowL1 u v := by
  unfold rowL1 rowPush
  calc
    (∑ j, |(∑ i,u i*P i j)-(∑ i,v i*P i j)|)
        ≤ ∑ j,∑ i,|u i-v i| *P i j := by
      apply sum_le_sum
      intro j hj
      rw [←sum_sub_distrib]
      simp_rw [←sub_mul]
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl;intro i hi
        rw [abs_mul,abs_of_nonneg (hP.1 i j)])
    _ = ∑ i,|u i-v i| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [←mul_sum,hP.2 i,mul_one]

/-- Difference of two row arrays after averaging by a fixed nonnegative
marginal; this is the exact inequality in the path-neighborhood proof. -/
theorem rowPush_compare_rows {v : ι→ℝ} (hv : ∀i,0≤v i) (P Q : ι→ι→ℝ) :
    rowL1 (rowPush v P) (rowPush v Q) ≤
      ∑ i,v i * (∑ j,|P i j-Q i j|) := by
  unfold rowL1 rowPush
  calc
    (∑ j,|(∑ i,v i*P i j)-(∑ i,v i*Q i j)|) ≤
        ∑ j,∑ i,v i*|P i j-Q i j| := by
      apply sum_le_sum
      intro j hj
      rw [←sum_sub_distrib]
      simp_rw [←mul_sub]
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl;intro i hi
        rw [abs_mul,abs_of_nonneg (hv i)])
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl;intro i hi
      rw [mul_sum]

theorem rowPush_joint (u : ι→ℝ) {v : ι→ℝ} (hv : ∀i,0≤v i)
    {P : ι→ι→ℝ} (hP : RowStochastic P) (Q : ι→ι→ℝ) :
    rowL1 (rowPush u P) (rowPush v Q) ≤
      rowL1 u v+∑ i,v i*(∑ j,|P i j-Q i j|) := by
  exact (rowL1_triangle _ (rowPush v P) _).trans
    (add_le_add (rowPush_contract u v hP) (rowPush_compare_rows hv P Q))

def marginals (P : ℕ→ι→ι→ℝ) (u : ι→ℝ) : ℕ→ι→ℝ
  | 0 => u
  | k+1 => rowPush (marginals P u k) (P k)

theorem marginals_nonneg (P : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hu : ∀i,0≤u i) (hP : ∀n,RowStochastic (P n)) :
    ∀ k i,0 ≤ marginals P u k i := by
  intro k
  induction k with
  | zero => exact hu
  | succ k ih => exact rowPush_nonneg ih (hP k)

theorem marginals_mass (P : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hP : ∀n,RowStochastic (P n)) :
    ∀ k,(∑ i,marginals P u k i)=∑ i,u i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change (∑ i,rowPush (marginals P u k) (P k) i)=_
    rw [rowPush_mass _ (hP k),ih]

/-- Real Markov path comparison, iterating the actual rows from two
spatial points, with the comparison marginal inserted at each level. -/
theorem marginals_compare (P Q : ℕ→ι→ι→ℝ) (u : ι→ℝ)
    (hu : ∀i,0≤u i) (hP : ∀n,RowStochastic (P n)) (hQ : ∀n,RowStochastic (Q n)) :
    ∀ k,rowL1 (marginals P u k) (marginals Q u k) ≤
      ∑ l∈range k,∑ i,marginals Q u l i*(∑ j,|P l i j-Q l i j|) := by
  intro k
  induction k with
  | zero => simp [marginals,rowL1]
  | succ k ih =>
    change rowL1 (rowPush (marginals P u k) (P k)) (rowPush (marginals Q u k) (Q k))≤_
    rw [sum_range_succ]
    exact (rowPush_joint _ (marginals_nonneg Q u hu hQ k) (hP k) (Q k)).trans
      (add_le_add_right ih _)

end
end R17
