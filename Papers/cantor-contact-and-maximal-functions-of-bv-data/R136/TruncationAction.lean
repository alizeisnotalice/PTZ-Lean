import R136.TruncationApproximation
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_deriv_kernel_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x v:BVSpace d):
    ENNReal.ofReal |fderiv ℝ (mollification u n) x v|  ≤  ENNReal.ofReal ‖v‖*smoothKernel G n x:=by
  have H:=mollification_directional_bound hu G n x v (subset_univ _)
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hφ:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (φ.contDiff_normed (μ:=volume) (n:=0)).continuous.comp (by fun_prop)
  have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun y:BVSpace d=>φ.normed volume (x-y)) G.mass :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (Eventually.of_forall hB)
  have hE:ENNReal.ofReal (∫ y,φ.normed volume (x-y) ∂G.mass)=smoothKernel G n x:=
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by rw [ENNReal.ofReal_mul (norm_nonneg _),hE])

lemma softMin_mollification_fderiv {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (l δ:ℝ) (x v:BVSpace d):
    fderiv ℝ (fun x=>softMin l δ (mollification u n x)) x v=
      clipSlope l δ (mollification u n x)*fderiv ℝ (mollification u n) x v :=by
  have H:HasFDerivAt (softMin l δ ∘ mollification u n)
    (clipSlope l δ (mollification u n x) • fderiv ℝ (mollification u n) x) x:=
    (softMin_hasDerivAt l δ (mollification u n x)).comp_hasFDerivAt x
      (((mollification_contDiff hu n).differentiable (by norm_num) x).hasFDerivAt)
  change fderiv ℝ (softMin l δ ∘ mollification u n) x v=_
  rw [H.fderiv]
  rfl

lemma softMin_mollification_action_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (l δ:ℝ) (n:ℕ) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    ENNReal.ofReal |∫ x,softMin l δ (mollification u n x)*fderiv ℝ φ x v|  ≤ 
      ENNReal.ofReal ‖v‖*(∫⁻ y,truncKernel u φ l δ n y ∂G.mass) :=by
  let f:=fun x=>softMin l δ (mollification u n x)
  have hf:ContDiff ℝ 1 f:=(softMin_contDiff l δ).comp ((mollification_contDiff hu n).of_le (by norm_num))
  change ENNReal.ofReal |∫ x,f x*fderiv ℝ φ x v|  ≤  _
  rw [smooth_test_ibp hf hφ hK v,abs_neg,←Real.norm_eq_abs]
  have hI:Integrable (fun x=>fderiv ℝ f x v*φ x) volume:=
    continuous_mul_compact_integrable ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) hφ.continuous hK
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  have hp(x:BVSpace d):ENNReal.ofReal ‖fderiv ℝ f x v*φ x‖  ≤ 
      ENNReal.ofReal ‖v‖*(ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *smoothKernel G n x) :=by
    rw [norm_mul,Real.norm_eq_abs,(show fderiv ℝ f x v=clipSlope l δ (mollification u n x)*fderiv ℝ (mollification u n) x v from
      softMin_mollification_fderiv hu n l δ x v),abs_mul,abs_of_nonneg (clipSlope_nonneg _ _ _),Real.norm_eq_abs,
      ENNReal.ofReal_mul (mul_nonneg (clipSlope_nonneg _ _ _) (abs_nonneg _)),ENNReal.ofReal_mul (clipSlope_nonneg _ _ _)]
    calc
      _ ≤ ENNReal.ofReal (clipSlope l δ (mollification u n x))*(ENNReal.ofReal ‖v‖*smoothKernel G n x)*ENNReal.ofReal |φ x|:=
        mul_le_mul_right' (mul_le_mul_left' (mollification_deriv_kernel_bound hu G n x v) _) _
      _=_:=by ac_rfl
  refine (lintegral_mono hp).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  unfold smoothKernel truncKernel
  simp_rw [←lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne]
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply lintegral_lintegral_swap
  exact (((((clipSlope_continuous l δ).comp (mollification_contDiff hu n).continuous).measurable.comp measurable_fst).ennreal_ofReal.mul
      ((hφ.continuous.measurable.comp measurable_fst).abs.ennreal_ofReal)).mul
      ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)).aemeasurable

end
end R136
