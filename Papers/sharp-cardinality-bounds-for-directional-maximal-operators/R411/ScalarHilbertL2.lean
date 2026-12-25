import R411.KatzGlobal
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def scalarLineEmbedding : ℝ→ₗᵢ[ℝ] DVec 1 where
  toFun := katzSlopeVec
  map_add' a b := by apply (EuclideanSpace.equiv (Fin 1) ℝ).injective; funext i; rfl
  map_smul' a b := by apply (EuclideanSpace.equiv (Fin 1) ℝ).injective; funext i; rfl
  norm_map' a := by change ‖katzSlopeVec a‖=‖a‖; rw [katzSlopeNorm,katzSlopeVec_apply,Real.norm_eq_abs]

def scalarLineEquiv : ℝ ≃ₗᵢ[ℝ] DVec 1 :=
  LinearIsometryEquiv.ofSurjective scalarLineEmbedding (fun x=>⟨x 0,katzSlopeVec_eq x⟩)

lemma scalarLineEquiv_measure : MeasurePreserving scalarLineEquiv volume volume :=
  scalarLineEquiv.measurePreserving

lemma scalarLineEquiv_apply (x : ℝ) : scalarLineEquiv x=katzSlopeVec x := rfl

lemma scalarHilbertStar_pullback (f : ℝ→ℂ) (x : ℝ) :
    actualHilbertMaxTrunc (scalarLineEquiv 1) (f ∘ scalarLineEquiv.symm) (scalarLineEquiv x)=scalarHilbertStar f x := by
  unfold actualHilbertMaxTrunc scalarHilbertStar
  congr 1
  funext r
  rw [actualHilbertTrunc_eq_conv]
  congr 1
  unfold actualLineConv
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  change f (scalarLineEquiv.symm (scalarLineEquiv x-t•scalarLineEquiv 1))=f (x-t)
  rw [← map_smul,← map_sub,LinearIsometryEquiv.symm_apply_apply]
  simp [smul_eq_mul]

theorem scalarHilbertStar_square_bound {f : ℝ→ℂ} (hf : Measurable f) (hL : MemLp f 2 volume) :
    (∫⁻ x,(scalarHilbertStar f x)^2)≤163840*(∫⁻ x,‖f x‖ₑ^2) := by
  let F := f ∘ scalarLineEquiv.symm
  have hF : Measurable F := hf.comp scalarLineEquiv.symm.continuous.measurable
  have hFL : MemLp F 2 volume := hL.comp_measurePreserving scalarLineEquiv.symm.measurePreserving
  have hv : scalarLineEquiv 1≠0 := by simp
  have H := actualHilbertMaxTrunc_measurable_L2_square_bound (scalarLineEquiv 1) hv hF hFL
  have hmeas : AEMeasurable (fun x=>actualHilbertMaxTrunc (scalarLineEquiv 1) F x^2) volume :=
    (actualHilbertMaxTrunc_aemeasurable_all_p _ hv hF (by norm_num : 1≤(2:ℝ)) le_rfl
      (by rw [actualInputLp_two_eLpNorm]; exact hFL.eLpNorm_lt_top)).pow_const 2
  rw [← scalarLineEquiv_measure.lintegral_comp_emb scalarLineEquiv.toMeasurableEquiv.measurableEmbedding,
      ← scalarLineEquiv_measure.lintegral_comp_emb scalarLineEquiv.toMeasurableEquiv.measurableEmbedding (f:=fun x=>‖F x‖ₑ^2)] at H
  simpa only [F,Function.comp_apply,scalarHilbertStar_pullback,LinearIsometryEquiv.symm_apply_apply] using H

/-- True physical truncated convolution in the original integration
variable y, rather than displacement t. -/
lemma scalarTail_change (f : ℝ→ℂ) (x r : ℝ) :
    (∫ t : ℝ,sharpTailKernel r t*f (x-t))=∫ y : ℝ,sharpTailKernel r (x-y)*f y := by
  rw [← integral_sub_left_eq_self (fun t : ℝ=>sharpTailKernel r t*f (x-t)) volume x]
  congr 1
  funext y
  rw [sub_sub_cancel]

lemma sharpTail_norm_le_inv (r : ℝ) (hr : 0<r) (t : ℝ) :
    ‖sharpTailKernel r t‖≤r⁻¹ :=
  (sharpTailKernel_uniform_bound r hr t).trans (inv_anti₀ hr (by nlinarith [Real.pi_gt_three]))


lemma scalarTail_integrable (r : ℝ) (hr : 0<r) (x : ℝ) {f : ℝ→ℂ} (hf : Integrable f) (hfm : Measurable f) :
    Integrable (fun y=>sharpTailKernel r (x-y)*f y) := by
  apply (hf.norm.const_mul r⁻¹).mono'
  · exact ((sharpTailKernel_measurable r).comp (by fun_prop : Measurable (fun y : ℝ=>x-y))).aestronglyMeasurable.mul hfm.aestronglyMeasurable
  · filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (sharpTail_norm_le_inv r hr _) (norm_nonneg _)

end
end R411
