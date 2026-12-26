import AcuteSets.GaussianLayercake
import AcuteSets.InteriorMinorant

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local irreducible] outBand outGain
set_option maxHeartbeats 500000

/-- Exchange of the actual radius and Gaussian integrations in I_out,
using a common positive-part clipping representation. -/
theorem outGain_gaussian_swap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    {t h b : ℝ} (ht : 0<t) (hb : 0≤b) : outGain μ t h b=
    ∫⁻ z,(∫⁻ r,ENNReal.ofReal (min (b*r) (max (t*z-h) 0)) ∂μ) ∂gaussianReal 0 1 := by
  let F := fun p : ℝ×ℝ=>ENNReal.ofReal (min (b*p.1) (max (t*p.2-h) 0))
  have hm : Measurable F := by unfold F; exact (show Continuous (fun p : ℝ×ℝ=>min (b*p.1) (max (t*p.2-h) 0)) from by fun_prop).measurable.ennreal_ofReal
  rw [outGain]
  calc
    _ = ∫⁻ r,(∫⁻ z,ENNReal.ofReal (min (b*r) (max (t*z-h) 0)) ∂gaussianReal 0 1) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμ] with r hr
      exact outBand_gaussian ht (mul_nonneg hb hr)
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

def exponentialComparison (t h b z : ℝ) : ℝ := b*(1-Real.exp (-(max (t*z-h) 0/b)))

theorem exponentialComparison_nonneg {t h b : ℝ} (hb : 0<b) (z : ℝ) : 0≤exponentialComparison t h b z := by
  unfold exponentialComparison
  exact mul_nonneg hb.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (le_max_right _ _) hb.le))))

theorem exponentialComparison_le {t h b : ℝ} (hb : 0≤b) (z : ℝ) : exponentialComparison t h b z≤b := by
  unfold exponentialComparison
  exact mul_le_of_le_one_right hb (by linarith [Real.exp_pos (-(max (t*z-h) 0/b))])

theorem exponentialComparison_integrable {t h b : ℝ} (hb : 0<b) :
    Integrable (exponentialComparison t h b) (gaussianReal 0 1) := by
  have hm : Continuous (exponentialComparison t h b) := by unfold exponentialComparison;fun_prop
  apply (integrable_const b).mono' hm.aestronglyMeasurable
  exact ae_of_all _ (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (exponentialComparison_nonneg hb z)];exact exponentialComparison_le hb.le z)

/-- The genuine radius stop-loss inequality bounds I_out below by
an explicit expectation in the standard scalar Gaussian law. -/
theorem exterior_stoploss_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    (hstop : ∀ v,0≤v→1-Real.exp (-v)≤∫ r,min r v ∂μ)
    {t h b : ℝ} (ht : 0<t) (hh : 0≤h) (hb : 0<b) :
    (∫ z,exponentialComparison t h b z ∂gaussianReal 0 1)≤outGainReal μ t h b := by
  have hfin : outGain μ t h b≠∞ := ne_top_of_le_ne_top (Qe_scaled_finite ht hh) (outGain_le_tail μ t h b)
  have he : ENNReal.ofReal (∫ z,exponentialComparison t h b z ∂gaussianReal 0 1)≤outGain μ t h b := by
    rw [ofReal_integral_eq_lintegral_ofReal (exponentialComparison_integrable hb) (ae_of_all _ (exponentialComparison_nonneg hb)),outGain_gaussian_swap μ hμ ht hb.le]
    apply lintegral_mono
    intro z
    let v:=max (t*z-h) 0/b
    have hv : 0≤v := div_nonneg (le_max_right _ _) hb.le
    have hi := radius_min_integrable μ hμ hv
    have hI := hi.const_mul b
    have hnon : 0≤ᵐ[μ] (fun r=>b*min r v) := hμ.mono (fun _ hr=>mul_nonneg hb.le (le_min hr hv))
    have heq (r : ℝ) : min (b*r) (max (t*z-h) 0)=b*min r v := by
      rw [mul_min_of_nonneg r v hb.le]
      dsimp only [v]
      rw [mul_div_cancel₀ _ hb.ne']
    simp_rw [heq]
    rw [←ofReal_integral_eq_lintegral_ofReal hI hnon,integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hstop v hv) hb.le)
  have h := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_ofReal (integral_nonneg (exponentialComparison_nonneg hb)),outGainReal_eq μ hμ ht hh hb.le] at h
  exact h

end AcuteSets
