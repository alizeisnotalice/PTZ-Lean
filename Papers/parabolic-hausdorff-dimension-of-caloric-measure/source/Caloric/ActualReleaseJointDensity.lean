import Caloric.ActualReleaseAttempt
import Caloric.ActualPairRayScalar

/-! Actual release density jointly measurable in Gaussian mean x,
positive residual length h, and output duration t. At h=0 the
Lebesgue formula is the zero extension; only positive h is used
for a release. The exact Gaussian law verifies this formula. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def releasePDF (x:ℝ) (h:ℝ≥0) (z:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (releaseGaussian (h:ℝ) (z-x))

theorem releasePDF_measurable :
    Measurable (fun w:ℝ×(ℝ≥0×ℝ)=>releasePDF w.1 w.2.1 w.2.2) := by
  unfold releasePDF releaseGaussian
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

theorem releasePDF_gaussian {h:ℝ≥0} (hh:0<h) (x z:ℝ) :
    releasePDF x h z=gaussianPDF x (2*h) z := by
  unfold releasePDF
  rw [releaseGaussian_actual_pdf hh,gaussianPDF_def]
  congr 1
  simp [gaussianPDFReal_def]

def releaseRightDensityLeb (a b x:ℝ) (h:ℝ≥0) (t:ℝ) : ℝ≥0∞ :=
  ∫⁻ z,releasePDF x h z*staticPairRightDensity a b (lineSpaceTime z) t

def releaseLeftDensityLeb (a b x:ℝ) (h:ℝ≥0) (t:ℝ) : ℝ≥0∞ :=
  ∫⁻ z,releasePDF x h z*staticPairLeftDensity a b (lineSpaceTime z) t

theorem releaseRightDensityLeb_measurable (a b:ℝ) :
    Measurable (fun w:ℝ×(ℝ≥0×ℝ)=>releaseRightDensityLeb a b w.1 w.2.1 w.2.2) := by
  let M (w:(ℝ×(ℝ≥0×ℝ))×ℝ) := (w.1.1,w.1.2.1,w.2)
  let N (w:(ℝ×(ℝ≥0×ℝ))×ℝ) := (lineSpaceTime w.2,w.1.2.2)
  have hM : Measurable M := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hN : Measurable N := (lineSpaceTime_measurable.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_fst))
  unfold releaseRightDensityLeb
  have hF : Measurable (fun w:(ℝ×(ℝ≥0×ℝ))×ℝ=>releasePDF w.1.1 w.1.2.1 w.2*staticPairRightDensity a b (lineSpaceTime w.2) w.1.2.2) :=
    (releasePDF_measurable.comp hM).mul ((staticPairRightDensity_measurable a b).comp hN)
  exact hF.lintegral_prod_right'

theorem releaseLeftDensityLeb_measurable (a b:ℝ) :
    Measurable (fun w:ℝ×(ℝ≥0×ℝ)=>releaseLeftDensityLeb a b w.1 w.2.1 w.2.2) := by
  let M (w:(ℝ×(ℝ≥0×ℝ))×ℝ) := (w.1.1,w.1.2.1,w.2)
  let N (w:(ℝ×(ℝ≥0×ℝ))×ℝ) := (lineSpaceTime w.2,w.1.2.2)
  have hM : Measurable M := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hN : Measurable N := (lineSpaceTime_measurable.comp measurable_snd).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_fst))
  unfold releaseLeftDensityLeb
  have hF : Measurable (fun w:(ℝ×(ℝ≥0×ℝ))×ℝ=>releasePDF w.1.1 w.1.2.1 w.2*staticPairLeftDensity a b (lineSpaceTime w.2) w.1.2.2) :=
    (releasePDF_measurable.comp hM).mul ((staticPairLeftDensity_measurable a b).comp hN)
  exact hF.lintegral_prod_right'

theorem releaseRightDensityLeb_exact (a b x t:ℝ) {h:ℝ≥0} (hh:0<h) :
    releaseRightDensityLeb a b x h t=releaseRightDensity a b x h t := by
  unfold releaseRightDensity releaseRightDensityLeb
  rw [gaussianReal_of_var_ne_zero x (v:=2*h) (by positivity)]
  have hM' : Measurable (fun z:ℝ=>staticPairRightDensity a b (lineSpaceTime z) t) :=
    (staticPairRightDensity_measurable a b).comp (lineSpaceTime_measurable.prodMk measurable_const)
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hM']
  apply lintegral_congr
  intro z
  rw [releasePDF_gaussian hh]
  rfl

theorem releaseLeftDensityLeb_exact (a b x t:ℝ) {h:ℝ≥0} (hh:0<h) :
    releaseLeftDensityLeb a b x h t=releaseLeftDensity a b x h t := by
  unfold releaseLeftDensity releaseLeftDensityLeb
  rw [gaussianReal_of_var_ne_zero x (v:=2*h) (by positivity)]
  have hM' : Measurable (fun z:ℝ=>staticPairLeftDensity a b (lineSpaceTime z) t) :=
    (staticPairLeftDensity_measurable a b).comp (lineSpaceTime_measurable.prodMk measurable_const)
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hM']
  apply lintegral_congr
  intro z
  rw [releasePDF_gaussian hh]
  rfl

theorem actual_releaseRightDensityLeb_law {a b x:ℝ} (hab:a<b) {h:ℝ≥0} (hh:0<h) :
    volume.withDensity (releaseRightDensityLeb a b x h)=actualReleaseAttemptLaw a b b x h := by
  have he : releaseRightDensityLeb a b x h=releaseRightDensity a b x h :=
    funext (fun t=>releaseRightDensityLeb_exact a b x t hh)
  rw [he,actual_release_right_density hab hh]

theorem actual_releaseLeftDensityLeb_law {a b x:ℝ} (hab:a<b) {h:ℝ≥0} (hh:0<h) :
    volume.withDensity (releaseLeftDensityLeb a b x h)=actualReleaseAttemptLaw a b a x h := by
  have he : releaseLeftDensityLeb a b x h=releaseLeftDensity a b x h :=
    funext (fun t=>releaseLeftDensityLeb_exact a b x t hh)
  rw [he,actual_release_left_density hab hh]

end Caloric.Actual
