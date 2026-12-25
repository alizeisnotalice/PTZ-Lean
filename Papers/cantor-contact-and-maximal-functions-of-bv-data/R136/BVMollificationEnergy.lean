import R136.TruncationAction
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1400000

lemma mollification_norm_fderiv_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x:BVSpace d):
    ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖≤smoothKernel G n x:=by
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hI:Integrable (fun y=>φ.normed volume (x-y)) G.mass:=by
    have hC:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=φ.continuous_normed.comp (by fun_prop)
    have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
      (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
    obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hC
    exact (integrable_const B).mono' hC.aestronglyMeasurable (Eventually.of_forall hB)
  have H:‖fderiv ℝ (mollification u n) x‖ ≤ ∫ y,φ.normed volume (x-y) ∂G.mass:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _=>φ.nonneg_normed (μ:=volume) _))
    intro v
    rw [Real.norm_eq_abs,mul_comm]
    exact mollification_directional_bound hu G n x v (subset_univ _)
  apply (ENNReal.ofReal_le_ofReal H).trans_eq
  exact ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))

lemma smoothKernel_global_mass {d:ℕ} {u:BVSpace d→ℝ}
    (G:PolarGradient univ u) (n:ℕ):(∫⁻ x,smoothKernel G n x)=G.mass univ:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  unfold smoothKernel
  rw [lintegral_lintegral_swap]
  · simp_rw [normedBump_shift_integral,lintegral_const,one_mul]
  · exact ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal).aemeasurable

theorem mollification_total_energy {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ x,ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖)≤G.mass univ:=
  (lintegral_mono (mollification_norm_fderiv_bound hu G n)).trans_eq (smoothKernel_global_mass G n)

end
end R136
