import AcuteSets.HeatLowerCore

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped ENNReal

/-- A measurable bounded Gaussian tail has the literal interval integral
as its nonnegative Lebesgue integral, including a zero-length interval. -/
theorem normalQ_interval_eq (t h a : ℝ) (ha : 0≤a) (e : ℝ) :
    (∫⁻ x in Ioo (0:ℝ) a,Qe t (h+e*x)).toReal = ∫ x in (0:ℝ)..a,normalQ ((h+e*x)/t) := by
  have hm : Measurable (fun x : ℝ=>Qe t (h+e*x)) := (Qe_measurable t).comp (by fun_prop)
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo 0 a),Qe t (h+e*x)<∞ := ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)
  rw [←integral_toReal hm.aemeasurable hfin,intervalIntegral.integral_of_le ha,←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=(volume:Measure ℝ)))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>ENNReal.toReal_ofReal (normalQ_nonneg _))

theorem outBand_literal (t h b r : ℝ) (hb : 0≤b) (hr : 0≤r) :
    (outBand t h b r).toReal=∫ η in (0:ℝ)..b*r,normalQ ((h+η)/t) := by
  have hp := measurePreserving_add_left (volume : Measure ℝ) h
  have hpre : (fun x : ℝ=>h+x) ⁻¹' Ioo h (h+b*r)=Ioo 0 (b*r) := by
    ext x;change (h<h+x ∧ h+x<h+b*r)↔(0<x ∧ x<b*r);constructor <;> intro hx <;> constructor <;> linarith [hx.1,hx.2]
  unfold outBand
  rw [←hp.setLIntegral_comp_preimage (s:=Ioo h (h+b*r)) measurableSet_Ioo (Qe_measurable t),hpre]
  simpa only [one_mul] using normalQ_interval_eq t h (b*r) (mul_nonneg hb hr) 1

theorem inBand_literal (t h b r : ℝ) (hh : 0≤h) (hb : 0≤b) :
    (inBand t h b r).toReal=∫ η in (0:ℝ)..min h (b*max (r-h) 0),normalQ ((h-η)/t) := by
  let a:=min h (b*max (r-h) 0)
  have ha : 0≤a := le_min hh (mul_nonneg hb (le_max_right _ _))
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hadd := measurePreserving_add_right (volume : Measure ℝ) h
  have hp : MeasurePreserving (fun x : ℝ=>h-x) volume volume := by
    have he : (fun x : ℝ=>h-x)=(fun x=>x+h) ∘ Neg.neg := by funext x;change h-x= -x+h;ring
    rw [he];exact hadd.comp hneg
  have hpre : (fun x : ℝ=>h-x) ⁻¹' Ioo (h-a) h=Ioo 0 a := by
    ext x;change (h-a<h-x ∧ h-x<h)↔(0<x ∧ x<a);constructor <;> intro hx <;> constructor <;> linarith [hx.1,hx.2]
  change (∫⁻ u in Ioo (h-a) h,Qe t u).toReal=_
  rw [←hp.setLIntegral_comp_preimage (s:=Ioo (h-a) h) measurableSet_Ioo (Qe_measurable t),hpre]
  simpa only [neg_one_mul,←sub_eq_add_neg] using normalQ_interval_eq t h a ha (-1)

def tailBandE (t h : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi h,Qe t s

theorem outBand_le_tail (t h b r : ℝ) : outBand t h b r≤tailBandE t h :=
  lintegral_mono' (Measure.restrict_mono (fun _ hx=>hx.1) le_rfl) le_rfl

theorem inBand_le_tail (t h b r : ℝ) : inBand t h b r≤tailBandE t 0 := by
  apply lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
  intro u hu
  exact (sub_nonneg.mpr (min_le_left _ _)).trans_lt hu.1

theorem outGain_le_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (t h b : ℝ) : outGain μ t h b≤tailBandE t h := by
  refine (lintegral_mono (fun r=>outBand_le_tail t h b r)).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

theorem inGain_le_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (t h b : ℝ) : inGain μ t h b≤tailBandE t 0 := by
  refine (lintegral_mono (fun r=>inBand_le_tail t h b r)).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

attribute [local irreducible] outBand inBand outGain inGain
set_option maxHeartbeats 350000

/-- Literal real expectations of the original η-integrals. -/
def outGainReal (μ : Measure ℝ) (t h b : ℝ) : ℝ := ∫ r,(∫ η in (0:ℝ)..b*r,normalQ ((h+η)/t)) ∂μ

def inGainReal (μ : Measure ℝ) (t h b : ℝ) : ℝ := ∫ r,(∫ η in (0:ℝ)..min h (b*max (r-h) 0),normalQ ((h-η)/t)) ∂μ

theorem outGainReal_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    {t h b : ℝ} (ht : 0<t) (hh : 0≤h) (hb : 0≤b) :
    (outGain μ t h b).toReal=outGainReal μ t h b := by
  have hm : Measurable (fun r=>outBand t h b r) := by
    change Measurable ((fun p : ℝ×ℝ=>outBand t h p.1 p.2) ∘ (fun r=>(b,r)))
    exact (outBand_measurable t h).comp (measurable_const.prodMk measurable_id)
  have hfin : ∀ᵐ r ∂μ,outBand t h b r<∞ := ae_of_all _ (fun r=>(outBand_le_tail t h b r).trans_lt (Qe_scaled_finite ht hh).lt_top)
  rw [outGain,←integral_toReal hm.aemeasurable hfin,outGainReal]
  apply integral_congr_ae
  filter_upwards [hμ] with r hr
  exact outBand_literal t h b r hb hr

theorem inGainReal_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t h b : ℝ} (ht : 0<t) (hh : 0≤h) (hb : 0≤b) :
    (inGain μ t h b).toReal=inGainReal μ t h b := by
  have hm : Measurable (fun r=>inBand t h b r) := by
    change Measurable ((fun p : ℝ×ℝ=>inBand t h p.1 p.2) ∘ (fun r=>(b,r)))
    exact (inBand_measurable t h).comp (measurable_const.prodMk measurable_id)
  have hfin : ∀ᵐ r ∂μ,inBand t h b r<∞ := ae_of_all _ (fun r=>(inBand_le_tail t h b r).trans_lt (Qe_scaled_finite ht le_rfl).lt_top)
  rw [inGain,←integral_toReal hm.aemeasurable hfin,inGainReal]
  apply integral_congr_ae
  exact ae_of_all _ (fun r=>inBand_literal t h b r hh hb)

end AcuteSets
