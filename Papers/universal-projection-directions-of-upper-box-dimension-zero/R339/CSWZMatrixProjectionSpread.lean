import R339.CSWZMatrixSpreadScales
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def uniformFiniteWeight {I:Type*}(S:Finset I):I→ℝ := fun _=>(S.card:ℝ)⁻¹
lemma uniformFiniteWeight_nonneg {I:Type*}(S:Finset I)(i:I):0 ≤ uniformFiniteWeight S i := by unfold uniformFiniteWeight;positivity
lemma uniformFiniteWeight_sum {I:Type*}(S:Finset I)(hS:S.Nonempty):∑i∈S,uniformFiniteWeight S i=1 := by
  simp [uniformFiniteWeight, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hS.card_pos.ne':(S.card:ℝ)≠0)]

lemma pushWeight_subset_sum {I J:Type*}(F:Finset I)(w:I→ℝ)(f:I→J)(Q:Finset J):
    ∑y∈Q,pushWeight F w f y=∑x∈F.filter (fun i=>f i∈Q),w x := by
  let S := F.filter fun x=>f x∈Q
  have H : (∑y∈Q,∑x∈S.filter (fun i=>f i=y),w x)=∑x∈S,w x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx=>(Finset.mem_filter.mp hx).2) w
  refine Eq.trans ?_ H
  apply Finset.sum_congr rfl
  intro y hy
  unfold pushWeight
  have he:F.filter (fun x=>f x=y)=S.filter (fun x=>f x=y) := by
    ext x
    simp only [Finset.mem_filter,S]
    constructor
    · intro hx;exact ⟨⟨hx.1,hx.2.symm ▸ hy⟩,hx.2⟩
    · intro hx;exact ⟨hx.1.1,hx.2⟩
  rw [he]

lemma direction_mass_formula {k m B N:ℕ}(F:Finset (Fin (k*m)→ℕ))(b:Param m)(Q:Finset (Param k)):
    ∑y∈Q,pushWeight F (uniformFiniteWeight F) (directionOutput B N b) y=
      ((F.filter (fun g=>directionOutput B N b g∈Q)).card:ℝ)/F.card := by
  rw [pushWeight_subset_sum]
  simp [uniformFiniteWeight,div_eq_mul_inv,nsmul_eq_mul]
  left
  congr 1
  ext x
  simp

/-- Every true output singular scale, except explicit
dyadic top and bottom losses, pulls back to a genuine
rank-one model singular scale at every point of the entire
retained direction cells, not merely their corners. -/
theorem output_singular_scales_pullback {k m B N M C K q:ℕ}
    (β γ:ℝ)(hβ:0 < β)(hγ:0 < γ)(hKC:M+C ≤ K)
    (b:Param m)(hb:b≠0)(F:Finset (Fin (k*m)→ℕ))(Q:Finset (Param k))
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ B*N→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*baseScale B N+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*baseScale B N < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (ℓ:ℕ)(hQ:∀z∈Q,ℓ ≤ (singularScales (Q:Set (Param k)) z (B*N) β).card):
    ∀θ∈cellUnion (2^B) N (F.filter fun g=>directionOutput B N b g∈Q),
      ℓ-(q+K) ≤ (literalSingularScales
       (cellUnion (2^B) N (F.filter fun g=>directionOutput B N b g∈Q)) θ (B*N) γ).card := by
  let T := F.filter fun g=>directionOutput B N b g∈Q
  intro θ hθ
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hθ
  obtain ⟨hgT,hgCell⟩ := Set.mem_iUnion.mp hg
  have hgF:g∈F := (Finset.mem_filter.mp hgT).1
  have hgQ:directionOutput B N b g∈Q := (Finset.mem_filter.mp hgT).2
  let S := singularScales (Q:Set (Param k)) (directionOutput B N b g) (B*N) β
  let G := S.filter fun i=>q ≤ i∧i+K ≤ B*N
  have hSrange:S⊆Finset.range (B*N+1) := Finset.filter_subset _ _
  have hSm := singular_index_trim S (B*N) q K hSrange
  change S.card ≤ G.card+q+K at hSm
  have hN:ℓ ≤ S.card := hQ _ hgQ
  let f := fun i:ℕ=>i-q+M+C
  have hInj:Set.InjOn f (G:Set ℕ) := by
    intro i hi j hj he
    have hI:q ≤ i := (Finset.mem_filter.mp hi).2.1
    have hJ:q ≤ j := (Finset.mem_filter.mp hj).2.1
    change i-q+M+C=j-q+M+C at he
    omega
  have hAll:G.image f⊆literalSingularScales (cellUnion (2^B) N T) θ (B*N) γ := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hlS,hql,hlK⟩ := Finset.mem_filter.mp hl
    have hIdx:f l < B*N+1 := by unfold f;omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hIdx,?_⟩
    have hH:actualSingular (Q:Set (Param k)) (directionOutput B N b g) (dyScale l) β := (Finset.mem_filter.mp hlS).2
    have hS' := hScale l hql hlK
    exact direction_singular_pullback b hb F Q θ g hgF hgQ hgCell (dyScale l) (dyScale (f l)) β γ
      (dyScale_pos _) (dyScale_pos _) hγ hS'.1 hS'.2 hH
  have H := Finset.card_le_card hAll
  rw [Finset.card_image_of_injOn hInj] at H
  change ℓ-(q+K) ≤ (literalSingularScales (cellUnion (2^B) N T) θ (B*N) γ).card
  omega

/-- True weighted pointSpread of the snapped directional
projection of uniform cell mass, from source literal
rank-one model spread. The loss is exactly a controlled
q+K shift in the number of singular dyadic scales. -/
theorem actual_matrix_projection_spread {k m B N M C K q:ℕ}
    (β γ C0:ℝ)(hβ:0 < β)(hγ:0 < γ)(hβγ:β ≤ γ)(hC0:0 ≤ C0)(hKC:M+C ≤ K)
    (b:Param m)(hb:b≠0)(F:Finset (Fin (k*m)→ℕ))(hF:F.Nonempty)
    (hSpread:LiteralSpread B N F γ C0)
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ B*N→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*baseScale B N+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*baseScale B N < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1))):
    pointSpread (F.image (directionOutput B N b)) (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))
      (B*N) β (C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))) := by
  intro Q hQ ℓ hSing
  let T := F.filter fun g=>directionOutput B N b g∈Q
  have hL := output_singular_scales_pullback β γ hβ hγ hKC b hb F Q hScale ℓ hSing
  have hM := hSpread T (Finset.filter_subset _ _) (ℓ-(q+K)) hL
  rw [direction_mass_formula]
  change (T.card:ℝ)/F.card ≤ _
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  refine (div_le_iff₀ hF').mpr ?_
  refine hM.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc,←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ hC0
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hNat:((ℓ:ℝ)-((q+K:ℕ):ℝ)) ≤ ((ℓ-(q+K):ℕ):ℝ) := by
    by_cases h:q+K ≤ ℓ
    · rw [Nat.cast_sub h]
    · have H:(ℓ:ℝ) ≤ ((q+K:ℕ):ℝ) := by exact_mod_cast le_of_not_ge h
      linarith [Nat.cast_nonneg (α := ℝ) (ℓ-(q+K))]
  have hBeta := mul_le_mul_of_nonneg_right hβγ (Nat.cast_nonneg (α := ℝ) ℓ)
  nlinarith only [mul_le_mul_of_nonneg_left hNat hγ.le,hBeta]
end
end R339.CSWZ
