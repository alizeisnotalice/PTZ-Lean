import R248.ActualHardyColumn
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Real positive Schur receiver and true L² weighted Cauchy inequality
for the exterior Gaussian interval estimate. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem hardyColumn_lintegral_le {z:ℝ} (hz:0<z):
    ∫⁻ p:ℝ×ℝ,ENNReal.ofReal (hardyColumn z p.1 p.2) ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))≤48:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  have hpos:∀ᵐ p:ℝ×ℝ ∂(μ.prod μ),0≤hardyColumn z p.1 p.2:=by
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi)),
      ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae (ae_restrict_mem measurableSet_Ioi))] with p h1 h2
    exact hardyColumn_nonneg (le_of_lt h1) (le_of_lt h2)
  rw [←ofReal_integral_eq_lintegral_ofReal (hardyColumn_prod_integrable hz) hpos,integral_prod _ (hardyColumn_prod_integrable hz)]
  exact (ENNReal.ofReal_le_ofReal (hardyColumn_integral_le hz)).trans (by norm_num)

theorem hardyColumn_joint_measurable:Measurable (fun z:ℝ×(ℝ×ℝ)=>hardyColumn z.1 z.2.1 z.2.2):=by
  unfold hardyColumn inverseGammaClock
  fun_prop

theorem hardyColumn_receiver {g:ℝ→ℝ} (hg:Measurable g):
    ∫⁻ p:ℝ×ℝ, (∫⁻ z in Ioi 0, ENNReal.ofReal (hardyColumn z p.1 p.2)*ENNReal.ofReal (g z)^2)
      ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))
      ≤48*∫⁻ z in Ioi 0,ENNReal.ofReal (g z)^2:=by
  let μ:Measure ℝ:=volume.restrict (Ioi 0)
  let ν:=μ.prod μ
  let h:ℝ→ℝ×ℝ→ℝ≥0∞:=fun z p=>ENNReal.ofReal (hardyColumn z p.1 p.2)*ENNReal.ofReal (g z)^2
  have hm:Measurable (Function.uncurry h):=
    (hardyColumn_joint_measurable.ennreal_ofReal).mul (((hg.comp measurable_fst).ennreal_ofReal).pow_const (2:ℕ))
  change ∫⁻ p:ℝ×ℝ, (∫⁻ z,h z p ∂μ) ∂ν≤_
  rw [←lintegral_lintegral_swap hm.aemeasurable]
  calc
    _≤∫⁻ z,48*ENNReal.ofReal (g z)^2 ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      dsimp [h]
      rw [lintegral_mul_const _ ((hardyColumn_measurable z).ennreal_ofReal)]
      exact mul_le_mul_right' (hardyColumn_lintegral_le hz) _
    _=_:=lintegral_const_mul _ (hg.ennreal_ofReal.pow_const (2:ℕ))

def weightedCSLeft (c z:ℝ):ℝ:=Real.sqrt (heatClock c z)
def weightedCSRight (c:ℝ) (g:ℝ→ℝ) (z:ℝ):ℝ:=
  Real.sqrt (Real.exp (-c*z)*Real.sqrt z)*g z

theorem weightedCSLeft_sq {c z:ℝ} (hz:0<z):
    weightedCSLeft c z^2=heatClock c z:=by
  unfold weightedCSLeft
  exact Real.sq_sqrt (heatClock_nonneg hz.le)

theorem weightedCSRight_sq {c z:ℝ} (hz:0<z) (g:ℝ→ℝ):
    weightedCSRight c g z^2=Real.exp (-c*z)*Real.sqrt z*(g z)^2:=by
  unfold weightedCSRight
  rw [mul_pow,Real.sq_sqrt (by positivity)]

theorem weightedCS_prod {c z:ℝ} (hz:0<z) (g:ℝ→ℝ):
    weightedCSLeft c z*weightedCSRight c g z=Real.exp (-c*z)*g z:=by
  unfold weightedCSLeft weightedCSRight heatClock
  have H:0<z^(-(1:ℝ)/2):=Real.rpow_pos_of_pos hz _
  rw [←mul_assoc,←Real.sqrt_mul (mul_nonneg H.le (Real.exp_nonneg _))]
  have he:z^(-(1:ℝ)/2)*Real.exp (-(c*z))*(Real.exp (-c*z)*Real.sqrt z)=Real.exp (-c*z)^2:=by
    rw [Real.sqrt_eq_rpow,show -(1:ℝ)/2= -(1/2:ℝ) by ring,Real.rpow_neg hz.le]
    rw [show -c*z= -(c*z) by ring]
    have hn:(z^(1/2:ℝ))≠0:=(Real.rpow_pos_of_pos hz _).ne'
    field_simp [hn]
    ring
  rw [he,Real.sqrt_sq (Real.exp_nonneg _)]

theorem weightedCSLeft_memLp {c:ℝ} (hc:0<c):MemLp (weightedCSLeft c) 2 (volume.restrict (Ioi 0)):=by
  have hm:Measurable (weightedCSLeft c):=by unfold weightedCSLeft heatClock;fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply (heatClock_integrable hc).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.norm_eq_abs,sq_abs,weightedCSLeft_sq hz]

theorem weightedCSRight_memLp {c:ℝ} (hc:0<c) {g:ℝ→ℝ}
    (hg:Measurable g) (hg2:IntegrableOn (fun z=>g z^2) (Ioi 0)):
    MemLp (weightedCSRight c g) 2 (volume.restrict (Ioi 0)):=by
  have hm:Measurable (weightedCSRight c g):=by unfold weightedCSRight;fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have H:∀ z:ℝ,0<z→Real.exp (-c*z)*Real.sqrt z≤1+1/c:=by
    intro z hz
    have h1:Real.sqrt z≤1+z:=by nlinarith [Real.sq_sqrt hz.le,Real.sqrt_nonneg z,sq_nonneg (Real.sqrt z-1)]
    have h2:Real.exp (-c*z)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hz.le)
    have h3:z*Real.exp (-c*z)≤1/c:=by
      rw [show -c*z= -(c*z) by ring,Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      rw [one_div_mul_eq_div]
      apply (le_div_iff₀ hc).mpr
      linarith [Real.add_one_le_exp (c*z)]
    calc
      _≤Real.exp (-c*z)*(1+z):=mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _≤_:=by linarith [h2,h3]
  apply (hg2.const_mul (1+1/c)).mono' (hm.aestronglyMeasurable.norm.pow 2)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  change ‖‖weightedCSRight c g z‖^2‖≤_
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs,sq_abs,weightedCSRight_sq hz]
  exact mul_le_mul_of_nonneg_right (H z hz) (sq_nonneg _)

theorem actual_weighted_Cauchy {c:ℝ} (hc:0<c) {g:ℝ→ℝ} (hg:Measurable g)
    (hg0:∀ z,0≤g z) (hg2:IntegrableOn (fun z=>g z^2) (Ioi 0)):
    (∫ z in Ioi 0,Real.exp (-c*z)*g z)^2≤
      (Real.sqrt Real.pi/Real.sqrt c)*(∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2):=by
  have hL:=weightedCSLeft_memLp hc
  have hR:=weightedCSRight_memLp hc hg hg2
  have hLC:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] weightedCSLeft c:=Eventually.of_forall fun _=>Real.sqrt_nonneg _
  have hRC:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] weightedCSRight c g:=Eventually.of_forall fun z=>mul_nonneg (Real.sqrt_nonneg _) (hg0 _)
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (p:=2) (q:=2)
    (by norm_num [Real.holderConjugate_iff]) hLC hRC
    (by simpa using hL) (by simpa using hR)
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
  have Hleft:(∫ z in Ioi 0,weightedCSLeft c z*weightedCSRight c g z)=
      ∫ z in Ioi 0,Real.exp (-c*z)*g z:=setIntegral_congr_fun measurableSet_Ioi (fun z hz=>weightedCS_prod hz g)
  rw [Hleft] at H
  have H1:(∫ z in Ioi 0,weightedCSLeft c z^(2:ℝ))=Real.sqrt Real.pi/Real.sqrt c:=by
    simp_rw [Real.rpow_two]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz=>weightedCSLeft_sq (c:=c) hz),heatClock_total hc]
  have H2:(∫ z in Ioi 0,weightedCSRight c g z^(2:ℝ))=
      ∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2:=by
    simp_rw [Real.rpow_two]
    exact setIntegral_congr_fun measurableSet_Ioi (fun z hz=>weightedCSRight_sq hz g)
  rw [H1,H2] at H
  have h0:0≤∫ z in Ioi 0,Real.exp (-c*z)*g z:=integral_nonneg fun z=>mul_nonneg (Real.exp_nonneg _) (hg0 _)
  have h20:0≤∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2:=integral_nonneg fun z=>by positivity
  calc
    _≤(Real.sqrt (Real.sqrt Real.pi/Real.sqrt c)*Real.sqrt (∫ z in Ioi 0,Real.exp (-c*z)*Real.sqrt z*g z^2))^2:=
      pow_le_pow_left₀ h0 H _
    _=_:=by rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt h20]

end
end R248.Actual
