import R339.CSWZFiniteConvolution
namespace R339.CSWZ
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 5000000

lemma weighted_fiber_factor {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→ℝ):
    ∑i∈S,w i*g (f i)=∑x∈S.image f,pushWeight S w f x*g x := by
  rw [←Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image f) (fun i hi=>Finset.mem_image_of_mem _ hi) (fun i=>w i*g (f i))]
  apply Finset.sum_congr rfl
  intro x hx
  unfold pushWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

/-- Exact transport of a weighted relation through an
arbitrary finite many-to-one map. All weights are actually
summed over fibers rather than counted by abstract labels. -/
theorem finite_relation_transport {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(R:J→J→Prop):
    (∑i∈S,∑j∈S,if R (f i) (f j) then w i*w j else 0) =
      (∑x∈S.image f,∑y∈S.image f,if R x y then pushWeight S w f x*pushWeight S w f y else 0) := by
  calc
    _=∑i∈S,w i*(∑j∈S,w j*(if R (f i) (f j) then (1:ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all
    _=∑i∈S,w i*(∑y∈S.image f,pushWeight S w f y*(if R (f i) y then (1:ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weighted_fiber_factor S w f (fun y=>if R (f i) y then (1:ℝ) else 0)]
    _=∑x∈S.image f,pushWeight S w f x*(∑y∈S.image f,pushWeight S w f y*(if R x y then (1:ℝ) else 0)) := weighted_fiber_factor S w f (fun x=>∑y∈S.image f,pushWeight S w f y*(if R x y then (1:ℝ) else 0))
    _=_ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      split <;> simp_all

lemma unit_relation_card {I:Type*}(S:Finset I)(R:I→I→Prop):
    (((S×ˢS).filter fun p=>R p.1 p.2).card:ℝ)=
      ∑i∈S,∑j∈S,if R i j then (1:ℝ) else 0 := by
  rw [show (((S×ˢS).filter fun p=>R p.1 p.2).card:ℝ)=∑_∈(S×ˢS).filter (fun p=>R p.1 p.2),(1:ℝ) by simp]
  rw [Finset.sum_filter,Finset.sum_product]

lemma weighted_relation_degree_bound {I:Type*}(S:Finset I)(w:I→ℝ)(R:I→I→Prop)(D:ℝ)
    (hSym:∀x y,R x y ↔ R y x)
    (hDegree:∀x∈S,((S.filter fun y=>R x y).card:ℝ) ≤ D):
    (∑x∈S,∑y∈S,if R x y then w x*w y else 0) ≤ D*∑x∈S,(w x)^2 := by
  have hPair:∀x y,2*(if R x y then w x*w y else 0) ≤ 
      (if R x y then (w x)^2 else 0)+(if R x y then (w y)^2 else 0) := by
    intro x y
    by_cases h:R x y
    · simp only [if_pos h]
      nlinarith [sq_nonneg (w x-w y)]
    · simp [h]
  have hFirst:(∑x∈S,∑y∈S,if R x y then (w x)^2 else 0) ≤ D*∑x∈S,(w x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hDegree x hx) (sq_nonneg _)
  have hSec:(∑x∈S,∑y∈S,if R x y then (w y)^2 else 0)=
      ∑x∈S,∑y∈S,if R x y then (w x)^2 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hSym y x]
  have HB := Finset.sum_le_sum (s := S) (fun x _=>Finset.sum_le_sum (s := S) fun y _=>hPair x y)
  simp_rw [←Finset.mul_sum,Finset.sum_add_distrib] at HB
  rw [hSec] at HB
  linarith
end
end R339.CSWZ
