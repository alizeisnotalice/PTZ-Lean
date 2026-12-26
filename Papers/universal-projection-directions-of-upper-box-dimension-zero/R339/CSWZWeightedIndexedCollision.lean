import R339.CSWZWeightedIndexedFirstMoment
import R339.CSWZIndexedABCCollision
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

theorem weighted_indexed_ABC_total_collision_upper {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(A:Finset (Param k))(T:Finset (Param m))(F:Finset I)(ω:I→ℝ)(hω:∀i∈F,0≤ω i):
    ∑g∈F,ω g*indexedFullDirectionCollisions j center A T g ≤ 
      ∑b∈T,∑b'∈T,weightedIndexedFirstMomentCollision j 3 center A F ω (b-b') := by
  unfold indexedFullDirectionCollisions
  let h := fun (g:I)(a:Param k)(b:Param m)(a':Param k)(b':Param m)=>
    if indexedDirectionSumCode j center g (a,b)=indexedDirectionSumCode j center g (a',b') then ω g else 0
  have hEq:(∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2)=
    ∑g∈F,ω g*collisionSum (A×ˢT) (indexedDirectionSumCode j center g):=by
    unfold collisionSum
    apply Finset.sum_congr rfl
    intro g hg
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro p' hp'
    by_cases H:indexedDirectionSumCode j center g p=indexedDirectionSumCode j center g p'
    · simp [h,H]
    · simp [h,H]
  rw [←hEq]
  rw [ABC_sum_reorder A T F h]
  apply Finset.sum_le_sum
  intro b hb
  apply Finset.sum_le_sum
  intro b' hb'
  unfold weightedIndexedFirstMomentCollision
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a' ha'
  unfold h
  by_cases H:indexedDirectionSumCode j center p.2 (p.1,b)=indexedDirectionSumCode j center p.2 (a',b')
  · rw [if_pos H,if_pos]
    exact_mod_cast indexed_collision_snap_difference center p.2 p.1 a' b b' H
  · rw [if_neg H]
    split
    · exact hω p.2 (Finset.mem_product.mp hp).2
    · exact le_rfl

end
end R339.CSWZ
