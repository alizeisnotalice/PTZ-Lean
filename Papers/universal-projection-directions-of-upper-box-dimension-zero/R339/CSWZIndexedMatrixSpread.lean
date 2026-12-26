import R339.CSWZIndexedMatrixGeometry
import R339.CSWZMatrixProjectionSpread
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma indexed_mass_formula {I:Type*}{k m:ℕ}(δ:ℝ)(center:I→Param (k*m))(F:Finset I)(b:Param m)(Q:Finset (Param k)):
    ∑y∈Q,pushWeight F (uniformFiniteWeight F) (indexedOutput δ center b) y=
      ((F.filter (fun g=>indexedOutput δ center b g∈Q)).card:ℝ)/F.card := by
  rw [pushWeight_subset_sum]
  simp [uniformFiniteWeight,div_eq_mul_inv,nsmul_eq_mul]
  left
  congr 1
  ext x
  simp

theorem indexed_output_singular_pullback {I:Type*}{k m J M C K q:ℕ}
    (β γ:ℝ)(hβ:0 < β)(hγ:0 < γ)(hKC:M+C ≤ K)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale J)
    (b:Param m)(hb:b≠0)(Q:Finset (Param k))
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ J→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*dyScale J+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*dyScale J < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (ℓ:ℕ)(hQ:∀z∈Q,ℓ ≤ (singularScales (Q:Set (Param k)) z J β).card):
    ∀θ∈indexedCellUnion cells (F.filter fun g=>indexedOutput (dyScale J) center b g∈Q),
      ℓ-(q+K) ≤ (literalSingularScales
       (indexedCellUnion cells (F.filter fun g=>indexedOutput (dyScale J) center b g∈Q)) θ J γ).card := by
  let T := F.filter fun g=>indexedOutput (dyScale J) center b g∈Q
  intro θ hθ
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hθ
  obtain ⟨hgT,hgCell⟩ := Set.mem_iUnion.mp hg
  have hgF:g∈F := (Finset.mem_filter.mp hgT).1
  have hgQ:indexedOutput (dyScale J) center b g∈Q := (Finset.mem_filter.mp hgT).2
  let S := singularScales (Q:Set (Param k)) (indexedOutput (dyScale J) center b g) J β
  let G := S.filter fun i=>q ≤ i∧i+K ≤ J
  have hSrange:S⊆Finset.range (J+1) := Finset.filter_subset _ _
  have hSm := singular_index_trim S J q K hSrange
  change S.card ≤ G.card+q+K at hSm
  have hN:ℓ ≤ S.card := hQ _ hgQ
  let f := fun i:ℕ=>i-q+M+C
  have hInj:Set.InjOn f (G:Set ℕ) := by
    intro i hi j hj he
    have hI:q ≤ i := (Finset.mem_filter.mp hi).2.1
    have hJ:q ≤ j := (Finset.mem_filter.mp hj).2.1
    change i-q+M+C=j-q+M+C at he
    omega
  have hAll:G.image f⊆literalSingularScales (indexedCellUnion cells T) θ J γ := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hlS,hql,hlK⟩ := Finset.mem_filter.mp hl
    have hIdx:f l < J+1 := by unfold f;omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hIdx,?_⟩
    have hH:actualSingular (Q:Set (Param k)) (indexedOutput (dyScale J) center b g) (dyScale l) β := (Finset.mem_filter.mp hlS).2
    have hS' := hScale l hql hlK
    exact indexed_singular_pullback (dyScale_pos _) center cells F hCell b hb Q θ g hgF hgCell
      (dyScale l) (dyScale (f l)) β γ (dyScale_pos _) (dyScale_pos _) hγ hS'.1 hS'.2 hH
  have H := Finset.card_le_card hAll
  rw [Finset.card_image_of_injOn hInj] at H
  change ℓ-(q+K) ≤ (literalSingularScales (indexedCellUnion cells T) θ J γ).card
  omega

theorem actual_indexed_matrix_spread {I:Type*}{k m J M C K q:ℕ}
    (β γ C0:ℝ)(hβ:0 < β)(hγ:0 < γ)(hβγ:β ≤ γ)(hC0:0 ≤ C0)(hKC:M+C ≤ K)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(hF:F.Nonempty)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale J)
    (b:Param m)(hb:b≠0)
    (hSpread:IndexedLiteralSpread J cells F γ C0)
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ J→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*dyScale J+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*dyScale J < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1))):
    pointSpread (F.image (indexedOutput (dyScale J) center b))
      (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale J) center b))
      J β (C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))) := by
  intro Q hQ ℓ hSing
  let T := F.filter fun g=>indexedOutput (dyScale J) center b g∈Q
  have hL := indexed_output_singular_pullback β γ hβ hγ hKC center cells F hCell b hb Q hScale ℓ hSing
  have hM := hSpread T (Finset.filter_subset _ _) (ℓ-(q+K)) hL
  rw [indexed_mass_formula]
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
