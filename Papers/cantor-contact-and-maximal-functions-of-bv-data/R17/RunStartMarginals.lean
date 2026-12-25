import R17.MarkovGradient
import R17.DirectionTransition

namespace R17
open Real Metric Set Finset MeasureTheory Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Actual finite Markov state augmented by the starting time of its
current constant-label run. Staying retains that starting time,
changing resets it to the current time index. -/
def runStartRow (r:J) (P:I→I→ℝ) (a b:J×I):ℝ :=
  if b.1=(if b.2=a.2 then a.1 else r) then P a.2 b.2 else 0

def labelProjection (u:J×I→ℝ) (i:I):ℝ:=∑j,u (j,i)

lemma runStartRow_column (r:J) (P:I→I→ℝ) (a:J×I) (i:I):
    (∑j:J,runStartRow r P a (j,i))=P a.2 i := by
  change (∑j:J,if j=(if i=a.2 then a.1 else r) then P a.2 i else 0)=P a.2 i
  rw [sum_ite_eq']; simp

lemma runStartRow_stochastic (r:J) {P:I→I→ℝ} (hP:RowStochastic P):
    RowStochastic (runStartRow r P):=by
  constructor
  · intro a b
    unfold runStartRow
    split_ifs <;> first | exact hP.1 _ _ | norm_num
  · intro a
    rw [Fintype.sum_prod_type,sum_comm]
    simp_rw [runStartRow_column]
    exact hP.2 _

/-- Grouping by current label exactly forgets the start-time state.
This is a literal finite sum equality, not a probabilistic assumption. -/
lemma runStartPush_projection (r:J) (P:I→I→ℝ) (u:J×I→ℝ) (i:I):
    labelProjection (rowPush u (runStartRow r P)) i=
      rowPush (labelProjection u) P i:=by
  unfold labelProjection rowPush
  rw [sum_comm]
  simp_rw [←mul_sum,runStartRow_column]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul]

lemma runStartRow_differentiable (r:J) {P:I→I→X d→ℝ} {x:X d}
    (hP:∀i j,DifferentiableAt ℝ (P i j) x) (a b:J×I):
    DifferentiableAt ℝ (fun y=>runStartRow r (fun i j=>P i j y) a b) x := by
  by_cases h:b.1=(if b.2=a.2 then a.1 else r)
  · simpa [runStartRow,h] using hP a.2 b.2
  · simp [runStartRow,h]

lemma runStartRow_derivative_sum (r:J) (P:I→I→X d→ℝ) (x:X d) (a:J×I):
    (∑b:J×I,‖fderiv ℝ (fun y=>runStartRow r (fun i j=>P i j y) a b) x‖)=
      ∑i,‖fderiv ℝ (P a.2 i) x‖ := by
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i hi
  have H:∀j:J,‖fderiv ℝ (fun y=>runStartRow r (fun i j=>P i j y) a (j,i)) x‖=
      if j=(if i=a.2 then a.1 else r) then ‖fderiv ℝ (P a.2 i) x‖ else 0 := by
    intro j
    by_cases h:j=(if i=a.2 then a.1 else r)
    · simp only [runStartRow,h,if_true]
    · simp [runStartRow,h,fderiv_const_apply]
  simp_rw [H]
  simp

def actualRunMarginal (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) (k:ℕ) (b:J×I) (x:X d):ℝ :=
    marginals (fun l=>runStartRow (r l) (fun i j=>P l i j x)) u k b

/-- The actual grouped-history marginal has exactly the original Markov
label marginal at each spatial point. -/
theorem actualRunMarginal_projection (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) (x:X d):
    ∀k i,labelProjection (fun b=>actualRunMarginal r P u k b x) i=
      marginals (fun l i j=>P l i j x) (labelProjection u) k i:=by
  intro k
  induction k with
  | zero => intro i;rfl
  | succ k ih =>
    intro i
    change labelProjection (rowPush (fun b=>actualRunMarginal r P u k b x) (runStartRow (r k) (fun i j=>P k i j x))) i=_
    rw [runStartPush_projection]
    unfold rowPush
    simp_rw [ih]
    rfl

/-- True source grouped-history derivative budget, with no growth in the
number of possible starting times. The augmented-state derivative cost
is exactly that of its original label row, and label marginals agree. -/
theorem actualRunMarginal_gradient (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) {x:X d} (hu:∀b,0≤u b)
    (hs:∀k,RowStochastic (fun i j=>P k i j x)) (hd:∀k i j,DifferentiableAt ℝ (P k i j) x) (N:ℕ):
    (∑b:J×I,‖fderiv ℝ (actualRunMarginal r P u N b) x‖)≤
      ∑l∈range N,∑i,marginals (fun k j j'=>P k j j' x) (labelProjection u) l i*
        ∑j,‖fderiv ℝ (P l i j) x‖ := by
  let Q:=fun (k:ℕ) (a b:J×I) (y:X d)=>runStartRow (r k) (fun i j=>P k i j y) a b
  have H:=marginals_gradient Q u hu (fun k=>runStartRow_stochastic _ (hs k))
    (fun k a b=>runStartRow_differentiable _ (hd k) a b) N
  change _≤_ at H
  refine H.trans_eq ?_
  apply sum_congr rfl
  intro l hl
  simp_rw [Q,runStartRow_derivative_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul]
  apply sum_congr rfl
  intro i hi
  change labelProjection (fun b=>actualRunMarginal r P u l b x) i * _ = _
  rw [actualRunMarginal_projection]

end
end R17
