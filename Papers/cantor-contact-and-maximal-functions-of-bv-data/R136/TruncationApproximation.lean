import R136.TruncationKernel
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1300000

lemma lipOne_abs_sub {F:ℝ→ℝ} (hF:LipschitzWith 1 F) (s t:ℝ):
    |F s-F t| ≤ |s-t|:=by
  simpa [Real.dist_eq] using hF.dist_le_mul s t

lemma lipOne_localIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {F:ℝ→ℝ} (hF:LipschitzWith 1 F):LocallyIntegrable (fun x=>F (u x)) volume:=by
  have hn:LocallyIntegrable (fun x=>|u x|) volume:=fun x=>by simpa [Real.norm_eq_abs] using (hu x).norm
  have H:LocallyIntegrable (fun x=>|u x|+|F 0|) volume:=hn.add (locallyIntegrable_const _)
  apply H.mono (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  calc
    _=|(F (u x)-F 0)+F 0|:=by ring_nf
    _ ≤ |F (u x)-F 0|+|F 0|:=abs_add_le _ _
    _ ≤ _:=by simpa using add_le_add_right (lipOne_abs_sub hF (u x) 0) |F 0|

lemma lipOne_mollification_error_integrable {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {F:ℝ→ℝ}
    (hF:LipschitzWith 1 F) (n:ℕ):Integrable (fun x=>F (mollification u n x)-F (u x)) volume :=by
  refine ⟨((hF.continuous.comp (mollification_contDiff hu n).continuous).aestronglyMeasurable.sub
    (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)),?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [←ofReal_norm_eq_enorm,Real.norm_eq_abs]
  exact ((lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (lipOne_abs_sub hF _ _)).trans
    (bv_mollification_L1_error hu G n)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.finite)

theorem lipOne_mollification_test_tendsto {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {F:ℝ→ℝ} (hF:LipschitzWith 1 F)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,F (mollification u n x)*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,F (u x)*fderiv ℝ φ x v)) :=by
  apply local_test_continuous_L1 (lipOne_localIntegrable hu hF)
    (fun n=>(hF.continuous.comp (mollification_contDiff hu n).continuous).locallyIntegrable)
    (lipOne_mollification_error_integrable hu G hF) _ φ hφ hK v
  have heq(n:ℕ): (∫ x,‖F (mollification u n x)-F (u x)‖) =
      (∫⁻ x,ENNReal.ofReal |F (mollification u n x)-F (u x)|).toReal :=by
    rw [integral_norm_eq_lintegral_enorm (lipOne_mollification_error_integrable hu G hF n).aestronglyMeasurable]
    simp [←ofReal_norm_eq_enorm,Real.norm_eq_abs]
  change Tendsto (fun n=>∫ x,‖F (mollification u n x)-F (u x)‖) atTop (𝓝 0)
  simp_rw [heq]
  have H:Tendsto (fun n=>∫⁻ x,ENNReal.ofReal |F (mollification u n x)-F (u x)|) atTop (𝓝 0) :=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun n=>ENNReal.ofReal (shrinkingBump d n).rOut*G.mass univ) _ (fun _=>zero_le _) _
    · have H:ContinuousAt (fun a:ℝ≥0∞=>a*G.mass univ) 0:=(ENNReal.continuous_mul_const G.finite.ne).continuousAt
      have H0:Tendsto (fun n=>ENNReal.ofReal (shrinkingBump d n).rOut) atTop (𝓝 0):=by
        simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (shrinkingBump_radius_tends d)
      simpa only [zero_mul] using H.tendsto.comp H0
    · intro n
      exact (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (lipOne_abs_sub hF _ _)).trans (bv_mollification_L1_error hu G n)
  simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H

end
end R136
