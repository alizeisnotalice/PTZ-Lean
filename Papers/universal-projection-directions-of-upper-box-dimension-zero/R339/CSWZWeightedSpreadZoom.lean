import R339.CSWZActualWeightedABC
import R339.CSWZSignedABCUniform
import R339.CSWZAffineSpread
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma euclideanDist_affineGridMap {d:ℕ}{a:ℝ}(ha:0  <  a)(c x y:Param d):
    euclideanDist (affineGridMap a c x) (affineGridMap a c y)=a*euclideanDist x y:=by
  unfold euclideanDist affineGridMap
  have H:(∑i:Fin d,((a • x+c) i-(a • y+c) i)^2)=a^2*(∑i:Fin d,(x i-y i)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [H,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

lemma indexedCellUnion_image {I:Type*}{d:ℕ}(cells:I→Set (Param d))(T:Finset I)(f:Param d→Param d):
    indexedCellUnion (fun i=> f '' cells i) T=f '' indexedCellUnion cells T:=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hx⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hi,y,hy,rfl⟩:=Set.mem_iUnion.mp hx
    exact ⟨y,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hy⟩⟩,rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩:=hx
    obtain ⟨i,hy⟩:=Set.mem_iUnion.mp hy
    obtain ⟨hi,hy⟩:=Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,⟨y,hy,rfl⟩⟩⟩

/-- Rank-one model hyperplanes, not arbitrary hyperplanes, are exactly
preserved by actual dilation and translation. -/
theorem literal_affine_pullback {k m:ℕ}{a:ℝ}(ha:0  <  a)(S:Set (Param (k*m)))(c x:Param (k*m))(r γ:ℝ)(hr:0  <  r)
    (H:LiteralSingular (affineGridMap a c '' S) (affineGridMap a c x) (a*r) γ):
    LiteralSingular S x r γ:=by
  obtain ⟨u,v,w,hu,hv,hH⟩:=H
  let n:=modelNormal u v
  refine ⟨u,v,(w-scalarDot n c)/a,hu,hv,?_⟩
  intro y hy hD
  have hD':euclideanDist (affineGridMap a c y) (affineGridMap a c x) < a*r:=by
    rw [euclideanDist_affineGridMap ha]
    exact mul_lt_mul_of_pos_left hD ha
  obtain ⟨p,hp,hP⟩:=hH _ ⟨y,hy,rfl⟩ hD'
  let z:Param (k*m):=a⁻¹ • (p-c)
  have hZ:affineGridMap a c z=p:=by
    unfold affineGridMap z
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp [ha.ne']  <;>  ring
  refine ⟨z,?_,?_⟩
  · rw [←hZ,affineGridMap,scalarDot_translate,scalarDot_smul] at hp
    change a*scalarDot n z+scalarDot n c=w at hp
    change scalarDot n z=_
    apply (eq_div_iff ha.ne').mpr
    linarith only [hp]
  · rw [←hZ,euclideanDist_affineGridMap ha] at hP
    apply (mul_lt_mul_left ha).mp
    exact hP.trans_eq (by ring)

/-- Expansion by a positive dyadic inverse preserves every retained
singular scale, shifted to the original finer grid. -/
lemma literal_zoom_count {k m j n:ℕ}(S:Set (Param (k*m)))(c x:Param (k*m))(γ:ℝ)(hn:n ≤ j):
    (literalSingularScales (affineGridMap (dyScale n)⁻¹ c '' S) (affineGridMap (dyScale n)⁻¹ c x) (j-n) γ).card ≤ 
      (literalSingularScales S x j γ).card:=by
  let f:=affineGridMap (dyScale n)⁻¹ c
  let U:=literalSingularScales (f '' S) (f x) (j-n) γ
  have hInj:Function.Injective (fun i:ℕ=> n+i):=fun _ _ h=> Nat.add_left_cancel h
  have hSub:U.image (fun i=> n+i)⊆literalSingularScales S x j γ:=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),?_⟩
    have hR:(dyScale n)⁻¹ *dyScale (n+i)=dyScale i:=by
      rw [dyScale_mul]
      field_simp [(dyScale_pos n).ne']
    rw [←hR] at hS
    exact literal_affine_pullback (inv_pos.mpr (dyScale_pos n)) S c x (dyScale (n+i)) γ (dyScale_pos _) hS
  exact (Finset.card_image_of_injective U hInj).symm.le.trans (Finset.card_le_card hSub)

theorem weighted_indexed_zoom {I:Type*}{k m j n:ℕ}(cells:I→Set (Param (k*m)))(F:Finset I)(ω:I→ℝ)(γ C:ℝ)
    (c:Param (k*m))(hn:n ≤ j)(H:WeightedIndexedLiteralSpread j cells F ω γ C):
    WeightedIndexedLiteralSpread (j-n) (fun i=> affineGridMap (dyScale n)⁻¹ c '' cells i) F ω γ C:=by
  intro T hT ℓ hSing
  apply H T hT ℓ
  intro x hx
  have hM:=hSing (affineGridMap (dyScale n)⁻¹ c x)
    (by rw [indexedCellUnion_image];exact ⟨x,hx,rfl⟩)
  rw [indexedCellUnion_image] at hM
  exact hM.trans (literal_zoom_count _ c x γ hn)

lemma weighted_indexed_coarsen {I:Type*}{k m j n:ℕ}(cells:I→Set (Param (k*m)))(F:Finset I)(ω:I→ℝ)(γ C:ℝ)
    (hn:n ≤ j)(H:WeightedIndexedLiteralSpread j cells F ω γ C):
    WeightedIndexedLiteralSpread n cells F ω γ C:=by
  intro T hT ℓ hSing
  apply H T hT ℓ
  intro x hx
  refine (hSing x hx).trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),hS⟩

theorem weighted_indexed_restrict {I:Type*}{k m j:ℕ}(cells:I→Set (Param (k*m)))(F T:Finset I)(ω:I→ℝ)(γ C:ℝ)
    (hT:T⊆F)(hM:0 < ∑i∈T,ω i)(H:WeightedIndexedLiteralSpread j cells F ω γ C):
    WeightedIndexedLiteralSpread j cells T (fun i=> ω i/(∑g∈T,ω g)) γ (C/(∑g∈T,ω g)):=by
  intro U hU ℓ hS
  rw [←Finset.sum_div]
  calc
    _ ≤ (C*(2:ℝ)^(-γ*(ℓ:ℝ)))/(∑g∈T,ω g):=div_le_div_of_nonneg_right (H U (hU.trans hT) ℓ hS) hM.le
    _=_:=by ring

lemma weighted_indexed_gamma_mono {I:Type*}{k m j:ℕ}{cells:I→Set (Param (k*m))}{F:Finset I}{ω:I→ℝ}{γ γ' C:ℝ}
    (hγ:γ ≤ γ')(hC:0 ≤ C)(H:WeightedIndexedLiteralSpread j cells F ω γ' C):WeightedIndexedLiteralSpread j cells F ω γ C:=by
  intro T hT ℓ hS
  refine (H T hT ℓ (fun x hx=> (hS x hx).trans (Finset.card_le_card (literalSingularScales_mono _ _ hγ)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hγ) (Nat.cast_nonneg (α:=ℝ) ℓ)]

end
end R339.CSWZ
