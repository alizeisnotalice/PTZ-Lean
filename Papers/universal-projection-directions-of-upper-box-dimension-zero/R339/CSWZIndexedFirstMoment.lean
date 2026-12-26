import R339.CSWZIndexedMatrixFlattening
import R339.CSWZABCFirstMoment
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def indexedFirstMomentCollision {I:Type*}{k m:ℕ}(j C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m):ℝ := 
  ∑p∈A×ˢ F,∑a∈A,if dist (p.1+indexedOutput (dyScale j) center b p.2) a ≤ (C:ℝ)*dyScale j then 1 else 0

theorem indexed_firstMoment_l2_bound {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m)
    (hA:A.Nonempty)(hF:F.Nonempty)(hAg:GridPoints (dyScale j) A)(ε:ℝ)
    (hFlat:finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
      (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
        (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))) ≤ 
      (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A)):
    indexedFirstMomentCollision j C center A F b ≤ ((2*C+3:ℕ):ℝ)^k*(dyScale j)^ε*(A.card:ℝ)*F.card := by
  let δ := dyScale j
  let S := A×ˢF
  let f := fun p:Param k×I=>p.1+indexedOutput (dyScale j) center b p.2
  let Z := A+F.image (indexedOutput (dyScale j) center b)
  let w := pushWeight S (fun _=>1) f
  let g := fun z:Param k=>((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)
  let D:ℝ := ((2*C+3:ℕ):ℝ)^k
  have hZ:GridPoints δ Z := grid_sum_closed hAg (indexedOutput_grid (dyScale j) center b F)
  have hδ:0 < δ := dyScale_pos _
  have hD:0 ≤ D := by unfold D;positivity
  have hF' :0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have hA' :0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hEq:S.image f=Z := sumMap_image_eq A F (indexedOutput (dyScale j) center b)
  have hID:indexedFirstMomentCollision j C center A F b=∑z∈Z,w z*g z := by
    unfold indexedFirstMomentCollision
    change (∑p∈S,∑a∈A,if dist (f p) a ≤ (C:ℝ)*δ then (1:ℝ) else 0)=_
    calc
      _=∑p∈S,g (f p) := by
        apply Finset.sum_congr rfl
        intro p hp
        unfold g
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      _=∑z∈S.image f,w z*g z := by
        have hDE : (fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
        have H:=weighted_fiber_factor S (fun _=>1) f g
        rw [hDE] at H
        simpa [w] using H
      _=_ := by rw [hEq]
  have hG:∑z∈Z,(g z)^2 ≤ D^2*A.card := near_degree_sq_sum hδ A Z hAg hZ C
  have hwEq:∑z∈Z,(w z)^2=
      ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
        (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
          (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))))^2 := 
          sumMap_count_energy A F hA hF (indexedOutput (dyScale j) center b)
  have hSq := pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat 2
  rw [mul_pow,←Real.rpow_mul_natCast hδ.le] at hSq
  norm_num only [Nat.cast_ofNat] at hSq
  rw [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at hSq
  have hwB:∑z∈Z,(w z)^2 ≤ δ^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2 := by
    rw [hwEq]
    refine (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)).trans_eq ?_
    field_simp [hA'.ne'] <;> ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Z w g
  have hT:(∑z∈Z,w z*g z)^2 ≤ (δ^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2)*(D^2*(A.card:ℝ)) := 
    hCS.trans (mul_le_mul hwB hG (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity))
  have he:δ^(2*ε)=(δ^ε)^2 := by rw [←Real.rpow_mul_natCast hδ.le];congr 1; push_cast;ring
  rw [he] at hT
  have hN:0 ≤ ∑z∈Z,w z*g z := Finset.sum_nonneg fun z hz=>mul_nonneg (pushWeight_nonneg S (fun _=>1) f (by simp) z) (Nat.cast_nonneg _)
  rw [hID]
  apply (sq_le_sq₀ hN (by positivity)).mp
  exact hT.trans_eq (by ring)

lemma indexed_firstMoment_trivial {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m)
    (hAg:GridPoints (dyScale j) A):
    indexedFirstMomentCollision j C center A F b ≤ ((2*C+3:ℕ):ℝ)^k*(A.card:ℝ)*F.card := by
  unfold indexedFirstMomentCollision
  calc
    _ ≤ ∑p∈A×ˢF,((2*C+3:ℕ):ℝ)^k := by
      apply Finset.sum_le_sum
      intro p hp
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      simp_rw [dist_comm (p.1+indexedOutput (dyScale j) center b p.2)]
      exact_mod_cast finite_grid_neighbor_degree (dyScale_pos j) A hAg C (p.1+indexedOutput (dyScale j) center b p.2)
    _=_ := by simp [Finset.card_product];ring
end
end R339.CSWZ
