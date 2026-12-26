import R339.CSWZWeightedIndexedFlattening
import R339.CSWZIndexedFirstMoment
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma weighted_sumMap_count {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(ω:I→ℝ)(f:I→G)(z:G):
    pushWeight (A×ˢF) (fun p=>ω p.2) (fun p=>p.1+f p.2) z=
      ∑i∈F,if z-f i∈A then ω i else 0 := by
  unfold pushWeight
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [←eq_sub_iff_add_eq]
  rw [Finset.sum_ite_eq']

lemma weighted_normalized_sumMap_conv {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(ω:I→ℝ)
    (f:I→G)(z:G):
    finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F ω f) z =
      pushWeight (A×ˢF) (fun p=>ω p.2) (fun p=>p.1+f p.2) z*(A.card:ℝ)⁻¹ := by
  rw [weighted_sumMap_count]
  have hW:=weighted_fiber_factor F ω f (fun b=>if z-b∈A then (1:ℝ) else 0)
  simp_rw [mul_ite,mul_one,mul_zero] at hW
  have hDE:(fun x y:G=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq G):=Subsingleton.elim _ _
  rw [hDE] at hW
  -- the finite fiber grouping uses literal original equality
  have H:(∑i∈F,if z-f i∈A then ω i else 0)=
    ∑b∈F.image f,if z-b∈A then pushWeight F ω f b else 0:=by
    convert hW using 1 <;> congr 1
    all_goals try { ext i; by_cases h:z-f i∈A <;> simp [h] }
  rw [H,Finset.sum_mul]
  unfold finiteConv
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h:z-b∈A
  · simp [h,uniformFiniteWeight,mul_comm]
  · simp [h]

lemma weighted_sumMap_energy {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)
    (hA:A.Nonempty)(ω:I→ℝ)(f:I→G):
    ∑z∈A+F.image f,(pushWeight (A×ˢF) (fun p=>ω p.2) (fun p=>p.1+f p.2) z)^2 =
      (A.card:ℝ)^2*(finiteL2 (A+F.image f)
        (finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F ω f)))^2 := by
  rw [finiteL2_sq]
  unfold finiteL2Square
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [weighted_normalized_sumMap_conv]
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  field_simp [hA'.ne']

def weightedIndexedFirstMomentCollision {I:Type*}{k m:ℕ}(j C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(ω:I→ℝ)(b:Param m):ℝ := 
  ∑p∈A×ˢ F,∑a∈A,if dist (p.1+indexedOutput (dyScale j) center b p.2) a ≤ (C:ℝ)*dyScale j then ω p.2 else 0

theorem weighted_indexed_firstMoment_l2_bound {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(ω:I→ℝ)(b:Param m)
    (hA:A.Nonempty)(hF:F.Nonempty)(hω:∀i∈F,0≤ω i)(hMass:∑i∈F,ω i=1)(hAg:GridPoints (dyScale j) A)(ε:ℝ)
    (hFlat:finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
      (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
        (pushWeight F ω (indexedOutput (dyScale j) center b))) ≤ 
      (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A)):
    weightedIndexedFirstMomentCollision j C center A F ω b ≤ ((2*C+3:ℕ):ℝ)^k*(dyScale j)^ε*(A.card:ℝ) := by
  let δ := dyScale j
  let S := A×ˢF
  let f := fun p:Param k×I=>p.1+indexedOutput (dyScale j) center b p.2
  let Z := A+F.image (indexedOutput (dyScale j) center b)
  let w := pushWeight S (fun p=>ω p.2) f
  let g := fun z:Param k=>((A.filter fun a=>dist z a ≤ (C:ℝ)*δ).card:ℝ)
  let D:ℝ := ((2*C+3:ℕ):ℝ)^k
  have hZ:GridPoints δ Z := grid_sum_closed hAg (indexedOutput_grid (dyScale j) center b F)
  have hδ:0 < δ := dyScale_pos _
  have hD:0 ≤ D := by unfold D;positivity
  have hF' :0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  have hA' :0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hEq:S.image f=Z := sumMap_image_eq A F (indexedOutput (dyScale j) center b)
  have hID:weightedIndexedFirstMomentCollision j C center A F ω b=∑z∈Z,w z*g z := by
    unfold weightedIndexedFirstMomentCollision
    change (∑p∈S,∑a∈A,if dist (f p) a ≤ (C:ℝ)*δ then ω p.2 else 0)=_
    calc
      _=∑p∈S,ω p.2*g (f p) := by
        apply Finset.sum_congr rfl
        intro p hp
        unfold g
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul];ring
      _=∑z∈S.image f,w z*g z := by
        have hDE : (fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
        have H:=weighted_fiber_factor S (fun p=>ω p.2) f g
        rw [hDE] at H
        simpa [w] using H
      _=_ := by rw [hEq]
  have hG:∑z∈Z,(g z)^2 ≤ D^2*A.card := near_degree_sq_sum hδ A Z hAg hZ C
  have hwEq:∑z∈Z,(w z)^2=
      (A.card:ℝ)^2*(finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
        (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
          (pushWeight F ω (indexedOutput (dyScale j) center b))))^2 := 
          weighted_sumMap_energy A F hA ω (indexedOutput (dyScale j) center b)
  have hSq := pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat 2
  rw [mul_pow,←Real.rpow_mul_natCast hδ.le] at hSq
  norm_num only [Nat.cast_ofNat] at hSq
  rw [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at hSq
  have hwB:∑z∈Z,(w z)^2 ≤ δ^(2*ε)*(A.card:ℝ) := by
    rw [hwEq]
    refine (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)).trans_eq ?_
    field_simp [hA'.ne'] <;> ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Z w g
  have hT:(∑z∈Z,w z*g z)^2 ≤ (δ^(2*ε)*(A.card:ℝ))*(D^2*(A.card:ℝ)) := 
    hCS.trans (mul_le_mul hwB hG (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity))
  have he:δ^(2*ε)=(δ^ε)^2 := by rw [←Real.rpow_mul_natCast hδ.le];congr 1; push_cast;ring
  rw [he] at hT
  have hN:0 ≤ ∑z∈Z,w z*g z := Finset.sum_nonneg fun z hz=>mul_nonneg (pushWeight_nonneg S (fun p=>ω p.2) f (fun p hp=>hω p.2 (Finset.mem_product.mp hp).2) z) (Nat.cast_nonneg _)
  rw [hID]
  apply (sq_le_sq₀ hN (by positivity)).mp
  exact hT.trans_eq (by ring)

lemma weighted_indexed_firstMoment_trivial {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(ω:I→ℝ)(b:Param m)
    (hω:∀i∈F,0 ≤ ω i)(hMass:∑i∈F,ω i=1)(hAg:GridPoints (dyScale j) A):
    weightedIndexedFirstMomentCollision j C center A F ω b ≤ ((2*C+3:ℕ):ℝ)^k*(A.card:ℝ) := by
  unfold weightedIndexedFirstMomentCollision
  calc
    _ ≤ ∑p∈A×ˢF,ω p.2*((2*C+3:ℕ):ℝ)^k := by
      apply Finset.sum_le_sum
      intro p hp
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      simp_rw [dist_comm (p.1+indexedOutput (dyScale j) center b p.2)]
      have H:((A.filter fun a=>dist a (p.1+indexedOutput (dyScale j) center b p.2) ≤ (C:ℝ)*dyScale j).card:ℝ)≤((2*C+3:ℕ):ℝ)^k:=by
        exact_mod_cast finite_grid_neighbor_degree (dyScale_pos j) A hAg C (p.1+indexedOutput (dyScale j) center b p.2)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left H (hω p.2 (Finset.mem_product.mp hp).2)
    _=_ := by
      rw [Finset.sum_product]
      simp only [Prod.snd]
      calc
        _=∑_a∈A,(∑i∈F,ω i)*((2*C+3:ℕ):ℝ)^k:=by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_mul]
        _=_:=by simp [hMass];ring
end
end R339.CSWZ
