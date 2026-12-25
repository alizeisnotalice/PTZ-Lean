import R136.ActualApertureSufficiency
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- The actual absolutely continuous polar-gradient measure gives an
actual integrable weak gradient, with its exact total L1 norm. -/
theorem actualW11_of_ac_polar {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (hAC:G.mass≪volume):
    ActualW11LocalGlobalGradient u ∧
      ∃ F:BVSpace d→BVSpace d,Integrable F volume ∧
      (∫ x,‖F x‖)=(G.mass univ).toReal ∧
      ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
        ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let f:=G.mass.rnDeriv volume
  have hM:volume.withDensity f=G.mass:=Measure.withDensity_rnDeriv_eq G.mass volume hAC
  have hf:Measurable f:=Measure.measurable_rnDeriv _ _
  have hft:∀ᵐ x ∂volume,f x≠⊤:=Measure.rnDeriv_lt_top _ _ |>.mono fun _ hx=>hx.ne
  let F:=fun x=> (f x).toReal • G.polar x
  have hFm:Measurable F:=hf.ennreal_toReal.smul G.polar_measurable
  have hNorm:∀ᵐ x ∂volume,‖F x‖=(f x).toReal:=by
    have hU:∀ᵐ x ∂volume.withDensity f,‖G.polar x‖=1:=by rw [hM];exact G.polar_unit
    have H:∀ᵐ x ∂volume,f x≠0→‖G.polar x‖=1:=(ae_withDensity_iff hf).mp hU
    filter_upwards [H] with x hx
    by_cases hz:f x=0
    · simp [F,hz]
    · simp [F,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,hx hz]
  have hfInt: (∫⁻ x,f x ∂volume)<⊤:=by have H:=withDensity_apply (μ:=(volume:Measure (BVSpace d))) f MeasurableSet.univ;rw [Measure.restrict_univ,hM] at H;rw [←H];exact G.finite
  have hF:Integrable F volume:=by
    refine ⟨hFm.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    have H:∀ᵐ x ∂volume,‖F x‖ₑ=f x:=by
      filter_upwards [hNorm,hft] with x hx hxt
      rw [←ofReal_norm_eq_enorm,hx,ENNReal.ofReal_toReal hxt]
    exact (lintegral_congr_ae H).trans_lt hfInt
  have hFI:(∫ x,‖F x‖)=(G.mass univ).toReal:=by
    have H:∀ᵐ x ∂volume,ENNReal.ofReal ‖F x‖=f x:=by
      filter_upwards [hNorm,hft] with x hx hxt
      rw [hx,ENNReal.ofReal_toReal hxt]
    have HH:=ofReal_integral_eq_lintegral_ofReal hF.norm (Eventually.of_forall fun _=>norm_nonneg _)
    have HM:=withDensity_apply (μ:=(volume:Measure (BVSpace d))) f MeasurableSet.univ
    rw [Measure.restrict_univ,hM] at HM
    rw [lintegral_congr_ae H,←HM] at HH
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] using congrArg ENNReal.toReal HH
  have hIBP(φ:BVSpace d→ℝ)(hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)(hK:HasCompactSupport φ)
      (v:BVSpace d):-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v:=by
    rw [G.ibp φ hφ hK (subset_univ _) v,←hM,integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable (hft.mono fun _ h=>lt_top_iff_ne_top.mpr h)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    unfold F
    change (f x).toReal • (φ x * @inner ℝ _ _ (G.polar x) v)=φ x * @inner ℝ _ _ ((f x).toReal • G.polar x) v
    rw [real_inner_smul_left,smul_eq_mul];ring
  exact ⟨⟨hu,F,hF,hIBP⟩,F,hF,hFI,hIBP⟩

end
end R136
