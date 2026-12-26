import R324.ActualOffsetExhaustionSymbol
import R324.ActualFourierPointwiseLimit
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def summedOffsetTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(n:ℕ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑h∈centeredOffsets n,localizedTailOperator K S h l f x
def annularTail (K:Circle→ℂ)(S:Finset ℤ)(l:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  dyadicAnnuliSum (S.filter (fun j=>l ≤ j)) K f

lemma FourierFunctionClass.summedOffsetTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (summedOffsetTail K S l n f):=
  FourierFunctionClass.sum _ _ (fun h _=>hf.localizedTail hmK hK S h l)
lemma FourierFunctionClass.annularTail {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (annularTail K S l f):=
  FourierFunctionClass.sum _ _ (fun j _=>hf.annulus hmK hK j)
lemma actual_summedOffset_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (summedOffsetTail K S l n f) ξ=
    (∑h∈centeredOffsets n,localizedTailSymbol K S h l ξ)*𝓕 f ξ:=by
  unfold summedOffsetTail
  rw [actual_fourier_sum _ _ (fun h _=>(hf.localizedTail hmK hK S h l).integrable)]
  simp_rw [actual_localizedTail_fourier hmK hK S _ l hf ξ]
  rw [Finset.sum_mul]

/-- Pointwise (not merely a.e.) actual finite tails recovered from all
Gaussian frequency offsets. Only the genuine mean-zero kernel assumed. -/
theorem actual_summedOffset_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>summedOffsetTail K S l n f x) atTop (𝓝 (annularTail K S l f x)):=by
  let B:ℝ:=(S.card:ℝ)*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)
  have hB:0≤B:=by unfold B;positivity
  apply actual_fourier_dominated_pointwise_limit _ _
    (fun n=>hf.summedOffsetTail hmK hK S l n) (hf.annularTail hmK hK S l)
    (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [actual_summedOffset_fourier hmK hK S l n hf ξ,norm_mul,actual_summedOffset_symbol_eq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have h1:∀j:ℤ,‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*
        (heatPhi (j-(n:ℤ)) ξ-heatPhi (j+(n:ℤ)+1) ξ)≤∫p,‖annulusWeight K p‖ ∂annulusParamMeasure:=by
      intro j
      calc
        _≤‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖*1:=mul_le_mul_of_nonneg_left (centeredOffsets_prefactor_le_one j n ξ) (norm_nonneg _)
        _≤_:=by rw [mul_one];exact shiftMultiplier_bound _ ξ
    refine (Finset.sum_le_sum (g:=fun _=>∫p,‖annulusWeight K p‖ ∂annulusParamMeasure) (fun j _=>?_)).trans ?_
    · rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centeredOffsets_prefactor_nonneg j n ξ)]
      exact h1 j
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (integral_nonneg fun _=>norm_nonneg _)
  · intro ξ
    unfold annularTail
    simp_rw [actual_summedOffset_fourier hmK hK S l _ hf ξ,dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ]
    exact (actual_summedOffset_symbol_tendsto hmK hK hZero S l ξ).mul_const (𝓕 f ξ)
end
end R324
