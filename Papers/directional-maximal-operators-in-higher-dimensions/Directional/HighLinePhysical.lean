import Directional.ActualDirectionalSequence
import Directional.HighLineInclusion
import Directional.RatioActSquare
import Directional.LinePointMajorants
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000
variable {n:ℕ}

lemma highLine_freq_integrable (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){g:DSpace n→ℂ}(hg:Integrable g):
    Integrable (fun ξ=>highLineSymbol r u hu ξ*g ξ):=by
  apply hg.bdd_mul
  · exact (((actualSchwartzFourier lineMajorant).continuous.comp (by fun_prop:Continuous (fun ξ:DSpace n=>r.val*⟪u,ξ⟫))).measurable.sub
      (lowLineSymbol_smooth.continuous.measurable.comp (diagonalShift_measurable _))).aestronglyMeasurable
  · exact ⟨2*(∫s:ℝ,‖lineMajorant s‖),fun ξ=>(norm_sub_le _ _).trans
      ((add_le_add (smoothLineSymbol_bound r u ξ) (lowLineSymbol_bound r u hu ξ)).trans_eq (by ring))⟩

/-- Literal high-frequency inclusion-exclusion identity on the
physical functions, applying kernels directly to inverse transforms. -/
theorem highLine_physical_inclusion (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i)
    (l:CoordinatePair (n+1)→ℤ)
    (hl:∀s,(2:ℝ)^(l s)<u s.val.2/u s.val.1 ∧ u s.val.2/u s.val.1≤(2:ℝ)^(l s+1))
    {f:DSpace n→ℂ}(hf:Continuous f)(hfi:Integrable f)(hF:Integrable (𝓕 f))(x:DSpace n):
    highLine r u hu f x=∑Γ∈allNonemptyPairs n,inclusionSign Γ*highLine r u hu (ratioAct Γ (fun s=>l s) f) x:=by
  have hmF:Measurable (𝓕 f):=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfi).measurable
  nth_rw 1 [←hf.fourier_inversion hfi hF]
  rw [highLine_inverse r u hu hmF hF]
  have hE:∀Γ:Finset (CoordinatePair (n+1)),highLine r u hu (ratioAct Γ (fun s=>l s) f) x=
      𝓕⁻ (fun ξ=>highLineSymbol r u hu ξ*(ratioProduct (Nat.succ_pos n) Γ (fun s=>l s) ξ*𝓕 f ξ)) x:=by
    intro Γ
    exact highLine_inverse r u hu ((ratioProduct_measurable _ _ _).mul hmF)
      (ratioAct_freq_integrable Γ _ hfi hF) x
  simp_rw [hE,Real.fourierIntegralInv_eq',smul_eq_mul,←integral_const_mul]
  rw [←integral_finset_sum]
  · apply integral_congr_ae
    filter_upwards with ξ
    nth_rw 1 [highLineSymbol_inclusion r u hu ξ l hl]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun Γ _=>by ring)
  · intro Γ hΓ
    apply Integrable.const_mul
    have hi:=highLine_freq_integrable r u hu (ratioAct_freq_integrable Γ (fun s=>l s) hfi hF)
    exact hi.bdd_mul (by fun_prop:Continuous (fun ξ:DSpace n=>cexp (↑(2*π*⟪ξ,x⟫)*I))).aestronglyMeasurable
      ⟨1,fun ξ=>by rw [Complex.norm_exp];simp⟩

def directionalPointC (n:ℕ):ℝ≥0∞:=1+smoothLinePointC+lowLinePointC n
lemma directionalPointC_finite (n:ℕ):directionalPointC n≠⊤:=
  ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,smoothLinePointC_finite⟩,lowLinePointC_finite n⟩
lemma highLine_point_upper (r:PosRadius)(u:DSpace n)(hu:∀i,0<u i){f:DSpace n→ℂ}(hf:Measurable f)(x:DSpace n):
    ENNReal.ofReal ‖highLine r u hu f x‖≤directionalPointC n*augmentedLine {u} (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  unfold highLine
  refine (ENNReal.ofReal_le_ofReal (norm_sub_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine (add_le_add (smoothLine_point_upper r u hf x) (lowLine_point_upper r u hu hf x)).trans ?_
  unfold augmentedLine
  rw [mul_add]
  exact add_le_add (mul_le_mul_right' (by unfold directionalPointC;exact (le_add_left le_rfl).trans le_self_add) _)
    (mul_le_mul_right' (by unfold directionalPointC;exact le_add_left le_rfl) _)

end
end Directional
