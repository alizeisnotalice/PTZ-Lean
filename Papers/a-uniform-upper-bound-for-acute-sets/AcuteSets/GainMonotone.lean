import AcuteSets.InteriorMinorant

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped ENNReal
attribute [local irreducible] outBand inBand outGain inGain apertureBeta
set_option maxHeartbeats 400000

theorem outGainReal_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    {t h b c : ℝ} (ht : 0<t) (hh : 0≤h) (hb : 0≤b) (hbc : b≤c) : outGainReal μ t h b≤outGainReal μ t h c := by
  rw [←outGainReal_eq μ hμ ht hh hb,←outGainReal_eq μ hμ ht hh (hb.trans hbc)]
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top (Qe_scaled_finite ht hh) (outGain_le_tail μ t h c))
  rw [outGain,outGain]
  apply lintegral_mono_ae
  filter_upwards [hμ] with r hr
  rw [outBand,outBand]
  exact lintegral_mono_set (Ioo_subset_Ioo_right (add_le_add_left (mul_le_mul_of_nonneg_right hbc hr) h))

theorem inGainReal_mono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t h b c : ℝ} (ht : 0<t) (hh : 0≤h) (hb : 0≤b) (hbc : b≤c) : inGainReal μ t h b≤ inGainReal μ t h c := by
  rw [←inGainReal_eq μ ht hh hb,←inGainReal_eq μ ht hh (hb.trans hbc)]
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top (Qe_scaled_finite ht le_rfl) (inGain_le_tail μ t h c))
  rw [inGain,inGain]
  apply lintegral_mono
  intro r
  rw [inBand,inBand]
  exact lintegral_mono_set (Ioo_subset_Ioo_left (sub_le_sub_left (min_le_min_left _ (mul_le_mul_of_nonneg_right hbc (le_max_right _ _))) h))

def gainIntegrand (μ : Measure ℝ) (f : ℝ) : ℝ := outGainReal μ paperT paperH (apertureBeta f)+inGainReal μ paperT paperH (apertureBeta f)

theorem gainIntegrand_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r) (f : ℝ) :
    gainIntegrand μ f=(outGain μ paperT paperH (apertureBeta f)).toReal+(inGain μ paperT paperH (apertureBeta f)).toReal := by
  unfold gainIntegrand
  rw [outGainReal_eq μ hμ (by norm_num [paperT]) (by norm_num [paperH]) (apertureBeta_nonneg f),inGainReal_eq μ (by norm_num [paperT]) (by norm_num [paperH]) (apertureBeta_nonneg f)]

theorem gainIntegrand_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r) (f : ℝ) : 0≤gainIntegrand μ f := by
  rw [gainIntegrand_eq μ hμ];positivity

theorem gainIntegrand_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r) : Measurable (gainIntegrand μ) := by
  have ho : Measurable (fun f=>outGain μ paperT paperH (apertureBeta f)) := (outGain_measurable μ paperT paperH).comp apertureBeta_measurable
  have hi : Measurable (fun f=>inGain μ paperT paperH (apertureBeta f)) := (inGain_measurable μ paperT paperH).comp apertureBeta_measurable
  have he : gainIntegrand μ=(fun f=>(outGain μ paperT paperH (apertureBeta f)).toReal+(inGain μ paperT paperH (apertureBeta f)).toReal) := funext (gainIntegrand_eq μ hμ)
  rw [he]
  exact ho.ennreal_toReal.add hi.ennreal_toReal

theorem gainIntegrand_interval_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    {a b : ℝ} (hab : a≤b) : IntervalIntegrable (gainIntegrand μ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hm := gainIntegrand_measurable μ hμ
  have hfo : tailBandE paperT paperH≠∞ := Qe_scaled_finite (by norm_num [paperT]) (by norm_num [paperH])
  have hfi : tailBandE paperT 0≠∞ := Qe_scaled_finite (by norm_num [paperT]) le_rfl
  apply Measure.integrableOn_of_bounded isCompact_Icc.measure_ne_top hm.aestronglyMeasurable (M:=(tailBandE paperT paperH).toReal+(tailBandE paperT 0).toReal)
  exact ae_of_all _ (fun f=>by rw [Real.norm_eq_abs,abs_of_nonneg (gainIntegrand_nonneg μ hμ f),gainIntegrand_eq μ hμ];exact add_le_add (ENNReal.toReal_mono hfo (outGain_le_tail μ paperT paperH _)) (ENNReal.toReal_mono hfi (inGain_le_tail μ paperT paperH _)))

end AcuteSets
