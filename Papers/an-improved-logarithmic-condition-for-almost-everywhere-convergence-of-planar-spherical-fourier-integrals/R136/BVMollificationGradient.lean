import R136.BVZeroDistribution
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 900000

lemma mollification_gradient_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {D:Set (BVSpace d)} (G:PolarGradient D u) (n:ℕ) (x v:BVSpace d)
    (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    fderiv ℝ (mollification u n) x v =
      ∫ y,(shrinkingBump d n).normed volume (x-y)*@inner ℝ _ _ (G.polar y) v ∂G.mass := by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) g:=φ.contDiff_normed (μ:=volume)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have H:=hgs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hg1 x
  change fderiv ℝ (u ⋆[lsmul ℝ ℝ,volume] g) x v=_
  rw [H.fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hu (hgs.fderiv ℝ) (hg1.continuous_fderiv (by norm_num)) x v]
  let ψ:BVSpace d→ℝ:=fun y=>g (x-y)
  have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=hg.comp (by fun_prop)
  have hψs:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset
    isClosed_closure (shifted_bump_support φ x)
  have hd(y:BVSpace d):fderiv ℝ ψ y v= -(fderiv ℝ g (x-y) v) := by
    have H:=((hg1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
    change fderiv ℝ (g ∘ fun z=>x-z) y v=-(fderiv ℝ g (x-y) v)
    rw [H.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.neg_apply,zero_sub,map_neg]
  have HI:=G.ibp ψ hψ hψs ((shifted_bump_support φ x).trans hsub) v
  simp_rw [hd,mul_neg,integral_neg,neg_neg] at HI
  exact HI

lemma mollification_directional_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {D:Set (BVSpace d)} (G:PolarGradient D u) (n:ℕ) (x v:BVSpace d)
    (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    |fderiv ℝ (mollification u n) x v|≤‖v‖*(∫ y,(shrinkingBump d n).normed volume (x-y) ∂G.mass) := by
  rw [mollification_gradient_eq hu G n x v hsub,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hC:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (φ.contDiff_normed (μ:=volume) (n:=0)).continuous.comp (by fun_prop)
  have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hC
  have hI:Integrable (fun y:BVSpace d=>φ.normed volume (x-y)) G.mass := by
    apply (integrable_const B).mono' hC.aestronglyMeasurable
    exact Eventually.of_forall hB
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hI.const_mul ‖v‖)
  filter_upwards [G.polar_unit] with y hy
  change ‖φ.normed volume (x-y)*@inner ℝ _ _ (G.polar y) v‖≤‖v‖*φ.normed volume (x-y)
  rw [norm_mul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) _),mul_comm ‖v‖]
  apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed (μ:=volume) _)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (G.polar y) v).trans_eq (by rw [hy,one_mul])

end
end R136
