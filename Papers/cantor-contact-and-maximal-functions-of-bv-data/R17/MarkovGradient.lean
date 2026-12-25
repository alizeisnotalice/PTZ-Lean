import R17.MarkovRows
import R17.ProductIBP

namespace R17
open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} {ι : Type*} [Fintype ι]

/-- Differentiate the TRUE finite transition at a position where every
input marginal and transition row is differentiable, then bound the l¹
sum of derivative norms without differentiating later path factors.
This is the grouped-history derivative bound of source §5 in one step. -/
theorem rowPush_gradient {m:ι→X d→ℝ} {P:ι→ι→X d→ℝ} {x:X d}
    (hm:∀i,DifferentiableAt ℝ (m i) x)
    (hP:∀i j,DifferentiableAt ℝ (P i j) x)
    (hn:∀i,0 ≤ m i x) (hs:RowStochastic (fun i j=>P i j x)) :
    (∑ j,‖fderiv ℝ (fun z=>rowPush (fun i=>m i z) (fun i j=>P i j z) j) x‖)≤
      (∑ i,‖fderiv ℝ (m i) x‖)+(∑ i,m i x*∑ j,‖fderiv ℝ (P i j) x‖) := by
  let D:ι→(X d→L[ℝ]ℝ):=fun i=>fderiv ℝ (m i) x
  let E:ι→ι→(X d→L[ℝ]ℝ):=fun i j=>fderiv ℝ (P i j) x
  have hder (j:ι) : fderiv ℝ (fun z=>rowPush (fun i=>m i z) (fun i j=>P i j z) j) x =
      ∑ i,(m i x • E i j + P i j x • D i) := by
    apply HasFDerivAt.fderiv
    unfold rowPush
    exact HasFDerivAt.sum fun i hi=>(hm i).hasFDerivAt.mul (hP i j).hasFDerivAt
  simp_rw [hder]
  calc
    _ ≤ ∑ j,∑ i,(m i x*‖E i j‖ + P i j x*‖D i‖) := by
      apply sum_le_sum
      intro j hj
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i hi
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (hn i),Real.norm_of_nonneg (hs.1 i j)]
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_add_distrib,←mul_sum,←sum_mul,hs.2,one_mul]
      simp [D,E,add_comm]

/-- Spatial transition probabilities and all finite marginals are
genuine differentiable functions at points of simultaneous differentiability.
The complete derivative cost telescope follows by induction. -/
theorem marginals_gradient (P:ℕ→ι→ι→X d→ℝ) (u:ι→ℝ) {x:X d}
    (hu:∀i,0≤u i) (hs:∀n,RowStochastic (fun i j=>P n i j x))
    (hd:∀n i j,DifferentiableAt ℝ (P n i j) x) :
    ∀ k,(∑ j,‖fderiv ℝ (fun z=>marginals (fun n i j=>P n i j z) u k j) x‖)≤
      ∑ l∈range k,∑ i,marginals (fun n i j=>P n i j x) u l i*
        ∑ j,‖fderiv ℝ (P l i j) x‖ := by
  have hdiff : ∀ k j,DifferentiableAt ℝ (fun z=>marginals (fun n i j=>P n i j z) u k j) x := by
    intro k
    induction k with
    | zero =>
      intro j
      exact differentiableAt_const _
    | succ k ih =>
      intro j
      change DifferentiableAt ℝ (fun z=>∑ i,
        marginals (fun n i j=>P n i j z) u k i*P k i j z) x
      exact DifferentiableAt.sum fun i hi=>(ih i).mul (hd k i j)
  intro k
  induction k with
  | zero => simp [marginals]
  | succ k ih =>
    have H:=rowPush_gradient
      (m:=fun i z=>marginals (fun n i j=>P n i j z) u k i)
      (P:=fun i j z=>P k i j z) (x:=x) (hdiff k) (hd k)
      (marginals_nonneg (fun n i j=>P n i j x) u hu hs k) (hs k)
    change (∑ j,‖fderiv ℝ (fun z=>rowPush
      (marginals (fun n i j=>P n i j z) u k) (fun i j=>P k i j z) j) x‖)≤_
    rw [sum_range_succ]
    exact H.trans (add_le_add_right ih _)

end
end R17
