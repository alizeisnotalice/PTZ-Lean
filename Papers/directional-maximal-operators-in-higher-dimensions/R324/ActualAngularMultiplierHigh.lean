import R324.ActualAngularMultiplierDecay
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1800000

theorem actual_angularAnnulusMultiplier_high {K:Circle→ℂ}(hmK:Measurable K)
    {s:ℝ}(hs:1≤s)(w:ℂ)(hw:‖w‖=1):
    ENNReal.ofReal ‖angularAnnulusMultiplier K s w‖≤
      (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)^(1/2:ℝ)*
        (ENNReal.ofReal (10*s^(-2/3:ℝ)))^(1/2:ℝ):=by
  let F:Circle→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖K z‖
  let G:Circle→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖radialOscillation (s*((z:ℂ)*w).re)‖
  have hF:Measurable F:=hmK.norm.ennreal_ofReal
  have hG:Measurable G:=(radialOscillation_measurable.comp (measurable_const.mul (angularProjection_measurable w))).norm.ennreal_ofReal
  have hH:(2:ℝ).HolderConjugate 2:=Real.HolderConjugate.two_two
  have hHolder:=ENNReal.lintegral_mul_le_Lp_mul_Lq circleProb hH hF.aemeasurable hG.aemeasurable
  have hM:(∫⁻z,F z*G z ∂circleProb)≤(∫⁻z,(F z)^(2:ℝ) ∂circleProb)^(1/2:ℝ)*
      (∫⁻z,(G z)^(2:ℝ) ∂circleProb)^(1/2:ℝ):=hHolder
  have hF2:∀z,F z^(2:ℝ)=ENNReal.ofReal (‖K z‖^2):=by
    intro z
    unfold F
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  have hG2:∀z,G z^(2:ℝ)=ENNReal.ofReal (‖radialOscillation (s*((z:ℂ)*w).re)‖^2):=by
    intro z
    unfold G
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  simp_rw [hF2,hG2] at hM
  have hK:ENNReal.ofReal ‖angularAnnulusMultiplier K s w‖≤∫⁻z,F z*G z ∂circleProb:=by
    rw [ofReal_norm_eq_enorm,angularAnnulusMultiplier]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z=>?_ )
    rw [←ofReal_norm_eq_enorm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  have hS:=ENNReal.rpow_le_rpow (actual_angular_radial_square hs w hw) (by norm_num:0≤(1/2:ℝ))
  exact hK.trans (hM.trans (mul_le_mul_left' hS _))
end
end R324
