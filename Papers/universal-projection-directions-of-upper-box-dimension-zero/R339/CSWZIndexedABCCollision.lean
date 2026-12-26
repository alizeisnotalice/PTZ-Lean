import R339.CSWZIndexedFirstMoment
import R339.CSWZABCCollision
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma indexed_collision_snap_difference {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(g:I)(a a':Param k)(b b':Param m)
    (H:gridIndex (dyScale j) (a+slopeApply (center g) b)=
      gridIndex (dyScale j) (a'+slopeApply (center g) b')):
    dist (a+indexedOutput (dyScale j) center (b-b') g) a' ≤ 3*dyScale j := by
  let θ := center g
  let δ := dyScale j
  have hD := same_gridIndex_dist (dyScale_pos j) H
  have hD':dist (a+slopeApply θ (b-b')) a' ≤ 2*δ := by
    change dist (a+slopeApply θ b) (a'+slopeApply θ b') ≤ 2*δ at hD
    rw [dist_eq_norm, slopeApply_sub_vec, show a+(slopeApply θ b-slopeApply θ b')-a'=
      (a+slopeApply θ b)-(a'+slopeApply θ b') by abel,←dist_eq_norm]
    exact hD
  have hSnap:dist (a+indexedOutput (dyScale j) center (b-b') g) (a+slopeApply θ (b-b')) ≤ δ := by
    rw [dist_add_left]
    unfold indexedOutput θ
    rw [dist_comm]
    exact snap_dist (dyScale_pos j) _
  have H2 := dist_triangle (a+indexedOutput (dyScale j) center (b-b') g) (a+slopeApply θ (b-b')) a'
  linarith only [H2,hSnap,hD']

def indexedDirectionSumCode {I:Type*}{k m:ℕ}(j:ℕ)(center:I→Param (k*m))(g:I)(p:Param k×Param m):Lattice k := 
  gridIndex (dyScale j) (p.1+slopeApply (center g) p.2)

def indexedFullDirectionCollisions {I:Type*}{k m:ℕ}(j:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(T:Finset (Param m))(g:I):ℝ := 
  collisionSum (A×ˢT) (indexedDirectionSumCode j center g)

/-- Exact finite reordering and pointwise actual rounding
bound, linking every equal-cell original sum collision
with a one-difference first-moment collision. -/
theorem indexed_ABC_total_collision_upper {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(A:Finset (Param k))(T:Finset (Param m))(F:Finset I):
    ∑g∈F,indexedFullDirectionCollisions j center A T g ≤ 
      ∑b∈T,∑b'∈T,indexedFirstMomentCollision j 3 center A F (b-b') := by
  unfold indexedFullDirectionCollisions
  let h := fun (g:I)(a:Param k)(b:Param m)(a':Param k)(b':Param m)=>
    if indexedDirectionSumCode j center g (a,b)=indexedDirectionSumCode j center g (a',b') then (1:ℝ) else 0
  have hEq:(∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2)=
    ∑g∈F,collisionSum (A×ˢT) (indexedDirectionSumCode j center g):=by
    unfold collisionSum
    apply Finset.sum_congr rfl
    intro g hg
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
  unfold indexedFirstMomentCollision
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a' ha'
  unfold h
  by_cases H:indexedDirectionSumCode j center p.2 (p.1,b)=indexedDirectionSumCode j center p.2 (a',b')
  · rw [if_pos H,if_pos]
    exact_mod_cast indexed_collision_snap_difference center p.2 p.1 a' b b' H
  · rw [if_neg H]
    split <;> norm_num

lemma bad_indexed_direction_collision {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(g:I)(A:Finset (Param k))(T:Finset (Param m))
    (hA:A.Nonempty)(hT:T.Nonempty)(χ:ℝ)
    (G:Finset (Param k×Param m))(hG:G⊆A×ˢT)
    (hLarge:(dyScale j)^χ*(A.card:ℝ)*T.card ≤ G.card)
    (hSmall:(G.image (indexedDirectionSumCode j center g)).card  <  (dyScale j)^(-χ)*(A.card:ℝ)):
    (dyScale j)^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ indexedFullDirectionCollisions j center A T g := by
  let δ := dyScale j
  have hδ:0 < δ := dyScale_pos _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hCol:0 ≤ collisionSum G (indexedDirectionSumCode j center g) := by unfold collisionSum;positivity
  have hCS := collisionSum_card_bound G (indexedDirectionSumCode j center g)
  have hDE:(fun x y:Lattice k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Lattice k)):=Subsingleton.elim _ _
  rw [hDE] at hCS
  have hC:collisionSum G (indexedDirectionSumCode j center g) ≤ indexedFullDirectionCollisions j center A T g := collisionSum_mono hG _
  have hF:0 ≤ indexedFullDirectionCollisions j center A T g := hCol.trans hC
  have H: (δ^χ*(A.card:ℝ)*T.card)^2 ≤ δ^(-χ)*(A.card:ℝ)*indexedFullDirectionCollisions j center A T g := by
    calc
      _ ≤ (G.card:ℝ)^2 := pow_le_pow_left₀ (by positivity) hLarge 2
      _ ≤ _ := hCS
      _ ≤ δ^(-χ)*(A.card:ℝ)*collisionSum G (indexedDirectionSumCode j center g) := mul_le_mul_of_nonneg_right hSmall.le hCol
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  apply (mul_le_mul_left (mul_pos (Real.rpow_pos_of_pos hδ (-χ)) hA')).mp
  refine le_trans ?_ H
  rw [show δ^(-χ)*(A.card:ℝ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2)=
    (δ^(-χ)*δ^(3*χ))*((A.card:ℝ)^2*(T.card:ℝ)^2) by ring,←Real.rpow_add hδ]
  rw [show -χ+3*χ=2*χ by ring,←show (δ^χ)^2=δ^(2*χ) by rw [←Real.rpow_mul_natCast hδ.le];congr 1;push_cast;ring]
  ring_nf <;> exact le_rfl
end
end R339.CSWZ
