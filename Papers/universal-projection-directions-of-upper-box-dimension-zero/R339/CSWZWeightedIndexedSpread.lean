import R339.CSWZIndexedMatrixSpread
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def WeightedIndexedLiteralSpread {I:Type*}{k m:ℕ}(j:ℕ)(cells:I→Set (Param (k*m)))(F:Finset I)(w:I→ℝ)(γ C:ℝ):Prop:=
  ∀T⊆F,∀ℓ:ℕ,(∀θ∈indexedCellUnion cells T,ℓ ≤ (literalSingularScales (indexedCellUnion cells T) θ j γ).card)→
    (∑i∈T,w i) ≤ C*(2:ℝ)^(-γ*(ℓ:ℝ))

theorem actual_weighted_indexed_matrix_spread {I:Type*}{k m J M C K q:ℕ}
    (β γ C0:ℝ)(hβ:0 < β)(hγ:0 < γ)(hβγ:β ≤ γ)(hC0:0 ≤ C0)(hKC:M+C ≤ K)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(w:I→ℝ)(hW:∀i∈F,0 ≤ w i)(hMass:∑i∈F,w i=1)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale J)
    (b:Param m)(hb:b≠0)
    (hSpread:WeightedIndexedLiteralSpread J cells F w γ C0)
    (hScale:∀i:ℕ,q ≤ i→i+K ≤ J→
      let r := dyScale i
      let s := dyScale (i-q+M+C)
      2*(normalL1 b+1)*dyScale J+normalL1 b*s ≤ r/((k:ℝ)+1)∧
      β*r+(normalL1 b+1)*dyScale J < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1))):
    pointSpread (F.image (indexedOutput (dyScale J) center b))
      (pushWeight F w (indexedOutput (dyScale J) center b))
      J β (C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))) := by
  intro Q hQ ℓ hSing
  let T := F.filter fun g=>indexedOutput (dyScale J) center b g∈Q
  have hL := indexed_output_singular_pullback β γ hβ hγ hKC center cells F hCell b hb Q hScale ℓ hSing
  have hM := hSpread T (Finset.filter_subset _ _) (ℓ-(q+K)) hL
  rw [pushWeight_subset_sum]
  have hB:C0*(2:ℝ)^(-γ*((ℓ-(q+K):ℕ):ℝ)) ≤ C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))*(2:ℝ)^(-β*(ℓ:ℝ)):=by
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
  have hT':(∑i∈T,w i) ≤ C0*(2:ℝ)^(γ*((q+K:ℕ):ℝ))*(2:ℝ)^(-β*(ℓ:ℝ)):=hM.trans hB
  convert hT' using 1
  unfold T
  congr 1
  ext x
  simp
end
end R339.CSWZ
