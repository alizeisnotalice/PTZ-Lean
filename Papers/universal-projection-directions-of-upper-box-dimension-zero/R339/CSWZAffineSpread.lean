import R339.CSWZCentralFlattening
import R339.CSWZAffineFiniteConvolution
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Metric Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma scalarDot_smul {d:ℕ}(v x:Param d)(a:ℝ):
    scalarDot v (a•x)=a*scalarDot v x := by
  unfold scalarDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change v i*(a*x i)=a*(v i*x i)
  ring

/-- Affine pullback of an actual singular scale under a
positive isotropic coordinate dilation; exact integer
dyadic scale transport will be used below. -/
theorem affine_singular_pullback {d:ℕ}(P:Finset (Param d)){a:ℝ}(ha:0 < a)(t x:Param d)
    (r β:ℝ)(hr:0 < r)
    (H:actualSingular ((P.image (affineGridMap a t)):Set (Param d)) (affineGridMap a t x) (a*r) β):
    actualSingular (P:Set (Param d)) x r β := by
  obtain ⟨v,c,hv,h⟩ := H
  refine ⟨v,(c-scalarDot v t)/a,hv,?_⟩
  intro y hy hD
  have hy':affineGridMap a t y∈P.image (affineGridMap a t) := Finset.mem_image.mpr ⟨y,hy,rfl⟩
  have hDist:dist (affineGridMap a t y) (affineGridMap a t x) < a*r/((d:ℝ)+1) := by
    rw [affineGridMap_dist ha]
    simpa [mul_div_assoc] using mul_lt_mul_of_pos_left hD ha
  have hTube := h _ hy' hDist
  rw [affineGridMap,scalarDot_translate,scalarDot_smul] at hTube
  have hEq:a*(scalarDot v y-(c-scalarDot v t)/a)=a*scalarDot v y+scalarDot v t-c := by field_simp [ha.ne'] <;> ring
  rw [←hEq,abs_mul,abs_of_pos ha] at hTube
  apply (mul_le_mul_left ha).mp
  calc
    _ ≤ β*(a*r) := hTube
    _=_ := by ring

theorem affine_singular_count {d j k:ℕ}(P:Finset (Param d))(t x:Param d)(β:ℝ):
    (singularScales ((P.image (affineGridMap (dyScale k) t)):Set (Param d))
      (affineGridMap (dyScale k) t x) (j+k) β).card  ≤ 
      (singularScales (P:Set (Param d)) x j β).card+k := by
  let S := singularScales ((P.image (affineGridMap (dyScale k) t)):Set (Param d))
      (affineGridMap (dyScale k) t x) (j+k) β
  let U := S.filter fun i=>k ≤ i
  let V := S.filter fun i=>¬(k ≤ i)
  have hUV:U.card+V.card=S.card := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun i=>k ≤ i)
  have hVc:V.card ≤ k := by
    rw [←Finset.card_range k]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hInj:Set.InjOn (fun i:ℕ=>i-k) (U:Set ℕ) := by
    intro i hi l hl he
    have hi':k ≤ i := (Finset.mem_filter.mp hi).2
    have hl':k ≤ l := (Finset.mem_filter.mp hl).2
    change i-k=l-k at he
    omega
  have hSub:U.image (fun i=>i-k)⊆singularScales (P:Set (Param d)) x j β := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    have hL:k ≤ l := (Finset.mem_filter.mp hl).2
    obtain ⟨hl',hS⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hl).1
    have hj:l-k < j+1 := by have H := Finset.mem_range.mp hl';omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hj,?_⟩
    have he:dyScale l=dyScale k*dyScale (l-k) := by rw [←dyScale_add_nat,Nat.add_sub_of_le hL]
    rw [he] at hS
    exact affine_singular_pullback P (dyScale_pos _) t x (dyScale (l-k)) β (dyScale_pos _) hS
  have hUc := Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn hInj] at hUc
  change S.card ≤ _
  omega

theorem affine_pointSpread {d j k:ℕ}(P:Finset (Param d))(u:Param d→ℝ)(t:Param d)(β C:ℝ)
    (hβ:0 ≤ β)(hC:0 ≤ C)(H:pointSpread P u j β C):
    pointSpread (P.image (affineGridMap (dyScale k) t)) (affineWeight (dyScale k) t u)
      (j+k) β (C*(2:ℝ)^(β*(k:ℝ)))  :=  by
  intro Q hQ ℓ hSing
  let f := affineGridMap (dyScale k) t
  let Q0 := P.filter fun x=>f x∈Q
  have hEq:Q0.image f=Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hQ hy)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have hS0:∀x∈Q0,ℓ-k ≤ (singularScales (Q0:Set (Param d)) x j β).card := by
    intro x hx
    have hS := hSing (f x) (Finset.mem_filter.mp hx).2
    have hCount := affine_singular_count (j := j) (k := k) Q0 t x β
    rw [show Q0.image (affineGridMap (dyScale k) t)=Q from hEq] at hCount
    change ℓ ≤ (singularScales (Q:Set (Param d)) (affineGridMap (dyScale k) t x) (j+k) β).card at hS
    omega
  have hM := H Q0 (Finset.filter_subset _ _) (ℓ-k) hS0
  rw [←hEq,affine_weight_sum (dyScale_pos _) t Q0 u]
  refine hM.trans ?_
  rw [mul_assoc,←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  apply mul_le_mul_of_nonneg_left ?_ hC
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hZ:((ℓ:ℝ)-(k:ℝ)) ≤ ((ℓ-k:ℕ):ℝ) := by
    by_cases h:k ≤ ℓ
    · rw [Nat.cast_sub h]
    · have H:(ℓ:ℝ) ≤ k := by exact_mod_cast le_of_not_ge h
      linarith [Nat.cast_nonneg (α := ℝ) (ℓ-k)]
  nlinarith [mul_le_mul_of_nonneg_left hZ hβ]
end
end R339.CSWZ
