import R17.HistoryAssemblyPointwise

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

lemma lipschitz_compact_derivative_norm_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f):
    Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
  exact integrable_of_compact_support_bounded
    (measurable_fderiv ℝ f).norm.aestronglyMeasurable
    (hS.fderiv (𝕜:=ℝ)).norm K.coe_nonneg
    (fun x=>by simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_fderiv_le_of_lipschitz ℝ hf (x₀:=x))

lemma lipschitz_compact_gradient_norm_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f):
    Integrable (fun x=>‖gradient f x‖) volume:=by
  simp_rw [gradient_norm_eq]
  exact lipschitz_compact_derivative_norm_integrable hf hS

lemma lipschitz_compact_direction_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) (w:X d):
    Integrable (fun x=>fderiv ℝ f x w) volume:=
  integrable_of_compact_support_bounded (measurable_fderiv_apply_const ℝ f w).aestronglyMeasurable
    (hS.fderiv_apply (𝕜:=ℝ) w) (mul_nonneg K.coe_nonneg (norm_nonneg _))
    (directional_derivative_norm_bound hf w)

lemma lipschitz_compact_cone_error_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) (w:X d) (γ:ℝ):
    Integrable (fun x=>reverseConeError w (gradient f x) γ) volume:=by
  have hm:Measurable (gradient f):=
    (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  have hmE:Measurable (fun x=>reverseConeError w (gradient f x) γ):=by
    unfold reverseConeError
    exact Measurable.ite (measurableSet_le ((continuous_const.inner continuous_id).measurable.comp hm)
      (measurable_const.mul hm.norm)) hm.norm measurable_const
  apply (lipschitz_compact_gradient_norm_integrable hf hS).mono' hmE.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  unfold reverseConeError
  split_ifs <;> simp

/-- Genuine IBP with actual compact Lipschitz scalar increment and
actual bounded Lipschitz probability weight. A nonnegative integrable
oscillation envelope contributes its literal product with the operator
norm of the derivative of the weight. -/
theorem lipschitz_increment_IBP_bound {b Z v:X d→ℝ} {Kb KZ:ℝ≥0}
    (hb:LipschitzWith Kb b) (hZ:LipschitzWith KZ Z) (hbB:∀x,‖b x‖ ≤ (1:ℝ))
    (hS:HasCompactSupport Z) (hv:Integrable v volume) (hv0:∀x,0 ≤ v x)
    (hZv:∀x,|Z x| ≤ v x) {n:X d} (hn:‖n‖=1):
    Integrable (fun x=>b x*fderiv ℝ Z x n) volume ∧
    Integrable (fun x=>v x*‖fderiv ℝ b x‖) volume ∧
    (∫x,b x*fderiv ℝ Z x n ∂volume) ≤ ∫x,v x*‖fderiv ℝ b x‖ ∂volume:=by
  obtain ⟨M,hM⟩:=hS.exists_bound_of_continuous hZ.continuous
  let M':ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  have hM':∀x,‖Z x‖ ≤ M':=fun x=>(hM x).trans (le_max_left _ _)
  have hI1:Integrable (fun x=>b x*fderiv ℝ Z x n) volume:=
    (lipschitz_compact_direction_integrable hZ hS n).bdd_mul hb.continuous.aestronglyMeasurable ⟨1,hbB⟩
  have hI2:Integrable (fun x=>v x*‖fderiv ℝ b x‖) volume:=by
    have H:=hv.bdd_mul (measurable_fderiv ℝ b).norm.aestronglyMeasurable
      ⟨(Kb:ℝ),fun x=>by simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_fderiv_le_of_lipschitz ℝ hb (x₀:=x)⟩
    simpa only [mul_comm] using H
  refine ⟨hI1,hI2,?_⟩
  rw [lipschitz_product_IBP (F:=1) (G:=M') hb hZ (fun x=>by simpa using hbB x) hM' hS n,←integral_neg]
  have hI3:Integrable (fun x=>-(Z x*fderiv ℝ b x n)) volume:=by
    have hI:Integrable Z volume:=hZ.continuous.integrable_of_hasCompactSupport hS
    have H:=hI.bdd_mul (measurable_fderiv_apply_const ℝ b n).aestronglyMeasurable
      ⟨(Kb:ℝ)*‖n‖,directional_derivative_norm_bound hb n⟩
    simpa only [mul_comm] using H.neg
  apply integral_mono hI3 hI2
  intro x
  have H:|fderiv ℝ b x n| ≤ ‖fderiv ℝ b x‖:=by
    rw [←Real.norm_eq_abs]
    simpa [hn] using (fderiv ℝ b x).le_opNorm n
  calc
    _ ≤ |Z x*fderiv ℝ b x n|:=neg_le_abs _
    _=|Z x| * |fderiv ℝ b x n|:=abs_mul _ _
    _ ≤ _:=mul_le_mul (hZv x) H (abs_nonneg _) (hv0 x)

end
end R17
