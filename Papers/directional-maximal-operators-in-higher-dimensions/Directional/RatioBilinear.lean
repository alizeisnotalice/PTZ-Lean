import Directional.ComplexVectorDual
import Directional.PositiveFactorization
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000
variable {V I:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][FiniteDimensional ℝ V]
  [MeasureSpace V][BorelSpace V][IsFiniteMeasureOnCompacts (volume:Measure V)][Fintype I]

def complexVecSq (f:I→V→ℂ)(x:V):ℝ≥0∞:=∑i,ENNReal.ofReal (‖f i x‖^2)
lemma complexVecSq_measurable {f:I→V→ℂ}(hf:∀i,Measurable (f i)):Measurable (complexVecSq f):=
  Finset.univ.measurable_sum (fun i _=>((hf i).norm.pow_const 2).ennreal_ofReal)
lemma complexVecSq_eq (f:I→V→ℂ)(x:V):complexVecSq f x=
  genericVectorSq (fun i x=>ENNReal.ofReal ‖f i x‖) x:=by
  simp [complexVecSq,genericVectorSq,ENNReal.ofReal_pow (norm_nonneg _)]
theorem complex_vector_pair_holder (f g:I→V→ℂ)(hf:∀i,Measurable (f i))(hg:∀i,Measurable (g i))
    {p:ℝ}(hp:1<p):
    ENNReal.ofReal ‖∫x,∑i,g i x*conj (f i x)‖ ≤
      (∫⁻x,(complexVecSq f x)^(p/2))^(1/p)*
      (∫⁻x,(complexVecSq g x)^(p/(p-1)/2))^(1/(p/(p-1))):=by
  let q:=p/(p-1)
  have hq:1<q:= (lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  have hp0:0<p:=by linarith
  have hq0:0<q:=by linarith
  have hPoint:∀x:V,ENNReal.ofReal ‖(∑i,g i x*conj (f i x))‖≤
      (complexVecSq f x)^(1/2:ℝ)*(complexVecSq g x)^(1/2:ℝ):=by
    intro x
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    simp_rw [norm_mul,norm_conj,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _),complexVecSq_eq]
    rw [mul_comm]
    exact genericVectorSq_cauchy (fun i x=>ENNReal.ofReal ‖g i x‖) (fun i x=>ENNReal.ofReal ‖f i x‖) x
  rw [ofReal_norm_eq_enorm]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hPt:∀x:V,‖(∑i,g i x*conj (f i x))‖ₑ≤
      ((complexVecSq f x)^(p/2))^(1/p)*((complexVecSq g x)^(q/2))^(1/q):=by
    intro x
    rw [←ofReal_norm_eq_enorm,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show p/2*(1/p)=1/2 by field_simp [hp0.ne'] <;> ring,show q/2*(1/q)=1/2 by field_simp [hq0.ne'] <;> ring]
    exact hPoint x
  refine (lintegral_mono hPt).trans ?_
  exact measurableHolder_product volume ((complexVecSq_measurable hf).pow_const _) ((complexVecSq_measurable hg).pow_const _)
    (by positivity:0<1/p) (by positivity:0<1/q)
    (by unfold q;field_simp [hp0.ne',show p-1≠0 by linarith] <;> ring)
end
end Directional
