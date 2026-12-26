import R324.ActualAngularCorrelation
import R324.ActualPairRadialSquare
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 2400000

def phaseEnergy (K:Circle→ℂ)(s:ℝ)(w:ℂ):ℝ:=
  ∫t in Ioc (1:ℝ) 2,t⁻¹*‖projectedPhaseAverage K s w t‖^2

lemma phaseEnergy_nonneg (K:Circle→ℂ)(s:ℝ)(w:ℂ):0≤phaseEnergy K s w:=by
  unfold phaseEnergy
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans ht.1).le) (sq_nonneg _)

/-- Exact square energy bounds, with positive probability interval, using
actual mean cancellation rather than a surrogate pointwise frequency model. -/
lemma phaseEnergy_bound {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    phaseEnergy K s w≤(∫z,‖K z‖ ∂circleProb)^2:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  let a:=∫z,‖K z‖ ∂circleProb
  have hP:Measurable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2):=
    measurable_id.inv.mul (((projectedPhaseAverage_measurable hK s w).norm).pow_const _)
  have hPoint:∀ᵐt∂η,0≤t⁻¹*‖projectedPhaseAverage K s w t‖^2 ∧
      t⁻¹*‖projectedPhaseAverage K s w t‖^2≤a^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT:0<t:=zero_lt_one.trans ht.1
    refine ⟨by positivity,?_⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (projectedPhaseAverage_bound s w t) 2)
  have hI:Integrable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2) η:=
    (integrable_const (a^2)).mono' hP.aestronglyMeasurable (hPoint.mono fun t ht=>by rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2)
  exact (integral_mono_ae hI (integrable_const _) (hPoint.mono fun _ ht=>ht.2)).trans_eq (by simp [a])

lemma phaseEnergy_low {K:Circle→ℂ}(hK:Integrable K circleProb)(hZero:∫z,K z ∂circleProb=0)
    (s:ℝ)(w:ℂ)(hw:‖w‖=1):
    phaseEnergy K s w≤(2*abs s*(∫z,‖K z‖ ∂circleProb))^2:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  let a:=∫z,‖K z‖ ∂circleProb
  have ha:0≤a:=integral_nonneg fun _=>norm_nonneg _
  have hP:Measurable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2):=
    measurable_id.inv.mul (((projectedPhaseAverage_measurable hK s w).norm).pow_const _)
  have hPoint:∀ᵐt∂η,0≤t⁻¹*‖projectedPhaseAverage K s w t‖^2 ∧
      t⁻¹*‖projectedPhaseAverage K s w t‖^2≤(2*abs s*a)^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT:0<t:=zero_lt_one.trans ht.1
    refine ⟨by positivity,?_⟩
    apply (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hh:=projectedPhaseAverage_cancel hK hZero s t w hw
    rw [abs_of_pos hT] at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg s)) ha])
  have hI:Integrable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2) η:=
    (integrable_const ((2*abs s*a)^2)).mono' hP.aestronglyMeasurable (hPoint.mono fun t ht=>by rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2)
  exact (integral_mono_ae hI (integrable_const _) (hPoint.mono fun _ ht=>ht.2)).trans_eq (by simp [a])

theorem phaseEnergy_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {s:ℝ}(hs:1≤s)(w:ℂ)(hw:‖w‖=1):
    ENNReal.ofReal (phaseEnergy K s w)≤
      (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)*(ENNReal.ofReal (12*s^(-1/4:ℝ)))^(1/2:ℝ):=by
  let μ:=circleProb.prod circleProb
  let F:Circle×Circle→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖K p.1‖*ENNReal.ofReal ‖K p.2‖
  let G:Circle×Circle→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖pairRadial s w p‖
  let B:ℝ≥0∞:=∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb
  have hF:Measurable F:=((hmK.norm.ennreal_ofReal.comp measurable_fst).mul (hmK.norm.ennreal_ofReal.comp measurable_snd))
  have hG:Measurable G:=(pairRadial_measurable s w).norm.ennreal_ofReal
  have h1:ENNReal.ofReal (phaseEnergy K s w)≤∫⁻p,F p*G p ∂μ:=by
    unfold phaseEnergy
    rw [actual_angular_radial_correlation K hmK hK s w]
    refine (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans ?_
    rw [ofReal_norm_eq_enorm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun p=>?_)
    rw [←ofReal_norm_eq_enorm,norm_mul,norm_mul,Complex.norm_conj,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  have hHolder:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hF.aemeasurable hG.aemeasurable
  have hF2:∀p,F p^(2:ℝ)=ENNReal.ofReal (‖K p.1‖^2)*ENNReal.ofReal (‖K p.2‖^2):=by
    intro p
    unfold F
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  have hG2:∀p,G p^(2:ℝ)=ENNReal.ofReal (‖pairRadial s w p‖^2):=by
    intro p
    unfold G
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  have hB:(∫⁻p,F p^(2:ℝ) ∂μ)=B^2:=by
    simp_rw [hF2]
    let b:Circle→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖K z‖^2)
    have hbm:Measurable b:=hmK.norm.pow_const 2 |>.ennreal_ofReal
    have hbm2:Measurable (fun p:Circle×Circle=>b p.1*b p.2):=
      (hbm.comp measurable_fst).mul (hbm.comp measurable_snd)
    change (∫⁻p,b p.1*b p.2 ∂circleProb.prod circleProb)=_
    rw [lintegral_prod _ hbm2.aemeasurable]
    simp_rw [lintegral_const_mul _ hbm]
    change (∫⁻x,b x*B ∂circleProb)=B^2
    rw [lintegral_mul_const _ hbm,pow_two]
  have hBE:(B^2)^(1/2:ℝ)=B:=by
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  rw [hB,hBE] at hHolder
  simp_rw [hG2] at hHolder
  exact h1.trans (hHolder.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow (actual_pair_radial_square hs w hw) (by norm_num:0≤(1/2:ℝ))) _))
end
end R324
