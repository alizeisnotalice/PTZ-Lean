import R136.ActualTruncation
import R136.BVGradientRepresentation
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

def absTestKernel {d:ℕ} (φ:BVSpace d→ℝ) (n:ℕ) (y:BVSpace d):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal |φ x| *ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))

lemma absTestKernel_bound {d:ℕ} (φ:BVSpace d→ℝ) {B:ℝ} (hb:∀ x,|φ x|≤B) (n:ℕ) (y:BVSpace d):
    absTestKernel φ n y≤ENNReal.ofReal B:=by
  unfold absTestKernel
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal B*ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)):=
      lintegral_mono (fun x=>mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hb x)) _)
    _=_:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normedBump_shift_integral,mul_one]

lemma absTestKernel_eq_mollification {d:ℕ} (φ:BVSpace d→ℝ) (hφ:Continuous φ) (n:ℕ) (y:BVSpace d):
    absTestKernel φ n y=ENNReal.ofReal (mollification (fun x=>|φ x|) n y):=by
  let b:=shrinkingBump d n
  let k:=b.normed volume
  have hK:HasCompactSupport k:=b.hasCompactSupport_normed (μ:=volume)
  have hk:Continuous k:=b.continuous_normed
  have hI:Integrable (fun x=>|φ x| *k (y-x)) volume:=
    hK.convolutionExists_right (lsmul ℝ ℝ) hφ.abs.locallyIntegrable hk y
  change (∫⁻ x,ENNReal.ofReal |φ x| *ENNReal.ofReal (k (x-y)))=
    ENNReal.ofReal (∫ x,|φ x| *k (y-x))
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun x=>mul_nonneg (abs_nonneg _) (b.nonneg_normed _)))]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (abs_nonneg _),show k (x-y)=k (y-x) from by
    rw [show x-y= -(y-x) by abel];exact b.normed_neg _]

lemma absTestKernel_tends {d:ℕ} (φ:BVSpace d→ℝ) (hφ:Continuous φ) (y:BVSpace d):
    Tendsto (fun n=>absTestKernel φ n y) atTop (𝓝 (ENNReal.ofReal |φ y|)):=by
  simp_rw [absTestKernel_eq_mollification φ hφ]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  have H:=ContDiffBump.convolution_tendsto_right_of_continuous (μ:=volume) (φ:=shrinkingBump d)
    (shrinkingBump_radius_tends d) hφ.abs y
  convert H using 1
  funext n
  unfold mollification
  rw [←convolution_flip]
  congr 1
  ext a b
  simp [lsmul_apply,mul_comm]

lemma truncKernel_le_absTestKernel {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ) (n:ℕ) (y:BVSpace d):
    truncKernel u φ l δ n y ≤ absTestKernel φ n y:=by
  apply lintegral_mono
  intro x
  calc
    _ ≤ ENNReal.ofReal 1*ENNReal.ofReal |φ x| *ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)):=
      mul_le_mul_right' (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (clipSlope_le_one _ _ _)) _) _
    _=_:=by simp

/-- The actual hard minimum has distribution bounded by integration of the
absolute test against input variation, rather than merely the sup norm. -/
theorem hardMin_weighted_action {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (l:ℝ)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (v:BVSpace d):
    |∫ x,min (u x) l*fderiv ℝ φ x v| ≤ ‖v‖*(∫ x,|φ x| ∂G.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hB':∀ x,|φ x|≤B:=fun x=>by simpa only [Real.norm_eq_abs] using hB x
  have hInt:Integrable (fun x=>|φ x|) G.mass:=
    (integrable_const B).mono' hφ.continuous.abs.aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (abs_nonneg _)];exact hB' x)
  have Hker:Tendsto (fun n=>∫⁻ x,absTestKernel φ n x ∂G.mass) atTop (𝓝 (∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass)):=by
    apply tendsto_lintegral_of_dominated_convergence (fun _=>ENNReal.ofReal B)
    · intro n
      rw [show absTestKernel φ n=(fun x=>ENNReal.ofReal (mollification (fun x=>|φ x|) n x)) from funext (absTestKernel_eq_mollification φ hφ.continuous n)]
      exact (mollification_contDiff hφ.continuous.abs.locallyIntegrable n).continuous.measurable.ennreal_ofReal
    · intro n
      exact Eventually.of_forall (absTestKernel_bound φ hB' n)
    · rw [lintegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
    · exact Eventually.of_forall (absTestKernel_tends φ hφ.continuous)
  have hKmul:Tendsto (fun n=>ENNReal.ofReal ‖v‖*(∫⁻ x,absTestKernel φ n x ∂G.mass)) atTop (𝓝
      (ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass))):=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp Hker
  have hSoft(δ:ℝ):ENNReal.ofReal |∫ x,softMin l δ (u x)*fderiv ℝ φ x v|≤
      ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass):=by
    apply le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (lipOne_mollification_test_tendsto hu G (softMin_lipschitz l δ) φ hφ hK v).abs) hKmul
    intro n
    exact (softMin_mollification_action_bound hu G l δ n φ (hφ.of_le (by norm_num)) hK v).trans
      (mul_le_mul_left' (lintegral_mono (truncKernel_le_absTestKernel u φ l δ n)) _)
  have hHard:ENNReal.ofReal |∫ x,min (u x) l*fderiv ℝ φ x v|≤ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass):=
    le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (softMin_test_tendsto_hardMin hu l φ (hφ.of_le (by norm_num)) hK v).abs) tendsto_const_nhds
      (fun n=>hSoft (1/((n:ℝ)+1)))
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _=>abs_nonneg _)),
    ←ENNReal.ofReal_mul (norm_nonneg _)] at hHard
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (integral_nonneg (fun _=>abs_nonneg _)))).mp hHard

end
end R136
