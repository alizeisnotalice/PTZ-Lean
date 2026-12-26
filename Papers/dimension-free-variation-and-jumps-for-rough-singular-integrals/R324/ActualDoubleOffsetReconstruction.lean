import R324.ActualOffsetExhaustionSymbol
import R324.ActualFourierPointwiseLimit
import R324.ActualLongSummedOffsetLp
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma actual_shiftedOffset_symbol_eq (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(ξ:Plane):
    ∑h∈centeredOffsets n,localizedTailSymbol K S (h-1) l ξ=
    ∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ*
      ((heatPhi ((j+1)-(n:ℤ)) ξ-heatPhi ((j+1)+(n:ℤ)+1) ξ):ℂ):=by
  unfold localizedTailSymbol localizedAnnularSymbol
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum,←Complex.ofReal_sum]
  simp_rw [show ∀h:ℤ,j-(h-1)=j+1-h by intro h;ring]
  rw [centeredOffsets_telescopes,Complex.ofReal_sub]

lemma actual_shiftedOffset_symbol_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ)(ξ:Plane):
    Tendsto (fun n:ℕ=>∑h∈centeredOffsets n,localizedTailSymbol K S (h-1) l ξ) atTop
      (𝓝 (∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)):=by
  simp_rw [actual_shiftedOffset_symbol_eq]
  apply tendsto_finset_sum
  intro j hj
  by_cases hξ:ξ=0
  · subst ξ
    have hz:=annularSymbol_at_zero hmK hK hZero ((2:ℝ)^j)
    simp [hz]
  · have ht: Tendsto (fun n:ℕ=>heatPhi ((j+1)-(n:ℤ)) ξ-heatPhi ((j+1)+(n:ℤ)+1) ξ) atTop (𝓝 1):=by
      simpa using (heatPhi_left_tendsto (j+1) ξ).sub (heatPhi_right_tendsto (j+1) hξ)
    have hh:=Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa using hh.const_mul (actualAnnularSymbol K ((2:ℝ)^j) ξ)
def shiftedOffsetTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑h∈centeredOffsets n,localizedTailOperator K S (h-1) l f x
lemma FourierFunctionClass.shiftedOffsetTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (shiftedOffsetTail K S l n f):=
  FourierFunctionClass.sum _ _ (fun h _=>hf.localizedTail hmK hK S (h-1) l)
lemma actual_shiftedOffset_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (shiftedOffsetTail K S l n f) ξ=
    (∑h∈centeredOffsets n,localizedTailSymbol K S (h-1) l ξ)*𝓕 f ξ:=by
  unfold shiftedOffsetTail
  rw [actual_fourier_sum _ _ (fun h _=>(hf.localizedTail hmK hK S (h-1) l).integrable)]
  simp_rw [actual_localizedTail_fourier hmK hK S _ l hf ξ]
  rw [Finset.sum_mul]

/-- Pointwise (not merely a.e.) actual finite tails recovered from all
Gaussian frequency offsets. Only the genuine mean-zero kernel assumed. -/
theorem actual_shiftedOffset_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>shiftedOffsetTail K S l n f x) atTop (𝓝 (annularTail K S l f x)):=by
  let B:ℝ:=(S.card:ℝ)*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)
  have hB:0≤B:=by unfold B;positivity
  apply actual_fourier_dominated_pointwise_limit _ _
    (fun n=>hf.shiftedOffsetTail hmK hK S l n) (hf.annularTail hmK hK S l)
    (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [actual_shiftedOffset_fourier hmK hK S l n hf ξ,norm_mul,actual_shiftedOffset_symbol_eq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have h1:∀j:ℤ,‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*
        (heatPhi ((j+1)-(n:ℤ)) ξ-heatPhi ((j+1)+(n:ℤ)+1) ξ)≤∫p,‖annulusWeight K p‖ ∂annulusParamMeasure:=by
      intro j
      calc
        _≤‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*1:=mul_le_mul_of_nonneg_left (centeredOffsets_prefactor_le_one (j+1) n ξ) (norm_nonneg _)
        _≤_:=by rw [mul_one];exact shiftMultiplier_bound _ ξ
    refine (Finset.sum_le_sum (g:=fun _=>∫p,‖annulusWeight K p‖ ∂annulusParamMeasure) (fun j _=>?_)).trans ?_
    · rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centeredOffsets_prefactor_nonneg (j+1) n ξ)]
      exact h1 j
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (integral_nonneg fun _=>norm_nonneg _)
  · intro ξ
    unfold annularTail
    simp_rw [actual_shiftedOffset_fourier hmK hK S l _ hf ξ,dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ]
    exact (actual_shiftedOffset_symbol_tendsto hmK hK hZero S l ξ).mul_const (𝓕 f ξ)

lemma actual_doubleOffset_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>∑h∈centeredOffsets n,doubleLocalizedTail K S h l f x) atTop
      (𝓝 (3*annularTail K S l f x)):=by
  have hB:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,hf.bounded.choose,
      le_trans (norm_nonneg (f 0)) (hf.bounded.choose_spec 0),hf.bounded.choose_spec⟩
  simp_rw [doubleLocalizedTail_original_eq hmK hK S _ l hB,Finset.sum_sub_distrib,←Finset.mul_sum]
  change Tendsto (fun n=>4*summedOffsetTail K S l n f x-shiftedOffsetTail K S l n f x) _ _
  have h:=((actual_summedOffset_tendsto hmK hK hZero S l hf x).const_mul (4:ℂ)).sub
    (actual_shiftedOffset_tendsto hmK hK hZero S l hf x)
  convert h using 1
  ring
end
end R324
