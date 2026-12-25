import R248.ActualWeightedOne

/-! Real normalized posterior curvature energy budget, fully derived from
the actual Hardy estimate and actual global integration by parts. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem intervalGrad_weighted_integrable {t:ℝ} (ht:0<t) {q:ℝ→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,|q y|≤M):
    Integrable (fun x=>(intervalHeatGradReal t q x)^2/intervalW t x):=by
  have hW:Continuous (intervalW t):=continuous_iff_continuousAt.mpr fun x=>(intervalW_hasDerivAt ht x).continuousAt
  have hg:Measurable (intervalHeatGradReal t q):=by
    rw [←show deriv (intervalHeatReal t q)=intervalHeatGradReal t q from funext fun x=>
      (intervalHeatReal_hasDerivAt ht hq hM hbd x).deriv]
    exact measurable_deriv _
  let c:=M/(2*t)
  have hc:0≤c:=by dsimp [c];positivity
  apply ((intervalW_poly_integrable ht).const_mul (c^2)).mono'
    ((hg.pow_const (2:ℕ)).div hW.measurable).aestronglyMeasurable
  filter_upwards with x
  have hw:=intervalW_pos ht x
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hw.le)]
  have hR:=intervalHeatGradReal_abs_le ht hq hM hbd x
  have hb:|intervalHeatGradReal t q x|≤ intervalW t x*(c*(1+|x|)):=by
    exact hR.trans_eq (by dsimp [c];ring)
  have hS:(intervalHeatGradReal t q x)^2≤(intervalW t x*(c*(1+|x|)))^2:=by
    rw [←sq_abs (intervalHeatGradReal t q x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc
    _≤(intervalW t x*(c*(1+|x|)))^2/intervalW t x:=div_le_div_of_nonneg_right hS hw.le
    _=_:=by field_simp [hw.ne'];ring

theorem normalized_interval_curvature_budget {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M)
    (hbd:∀ y,|q y|≤M):
    ∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x:ℝ,ENNReal.ofReal (intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2)≤
      ((ENNReal.ofReal (nearWeightConstant⁻¹)*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2)/2)*
        intervalInputEnergy (fun y=>(q y:ℂ)):=by
  let Q:ℝ→ℂ:=fun y=>q y
  have hQ:Measurable Q:=Complex.measurable_ofReal.comp hq
  have hQb:∀ y,‖Q y‖≤M:=fun y=>by simpa [Q,Complex.norm_real,Real.norm_eq_abs] using hbd y
  have H:=true_interval_hardy hQ hM hQb
  calc
    _≤∫⁻ t in Ioc (0:ℝ) 1,(1/2:ℝ≥0∞)*∫⁻ x:ℝ,intervalHardyDensity Q t x:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have Ht:=intervalPosterior_curvature_energy ht.1 hq hM hbd
      have HD:Integrable (fun x=>intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2):=by
        apply (Ht.1.const_mul (1/2)).congr
        exact Eventually.of_forall fun x=>by dsimp only;rw [intervalW_eq_density];ring
      have Hn:0≤ᵐ[(volume:Measure ℝ)] (fun x=>intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2):=
        Eventually.of_forall fun x=>mul_nonneg (mul_nonneg (intervalDensity_pos ht.1 x).le (posteriorCurvature_nonneg ht.1 x)) (sq_nonneg _)
      have hWn:0≤ᵐ[(volume:Measure ℝ)] (fun x=>(intervalHeatGradReal t q x)^2/intervalW t x):=
        Eventually.of_forall fun x=>div_nonneg (sq_nonneg _) (intervalW_pos ht.1 x).le
      rw [←ofReal_integral_eq_lintegral_ofReal HD Hn]
      have hId:(fun x=>intervalHardyDensity Q t x)=(fun x=>ENNReal.ofReal ((intervalHeatGradReal t q x)^2/intervalW t x)):=by
        funext x
        unfold intervalHardyDensity Q
        rw [intervalHeatGradReal_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [hId,←ofReal_integral_eq_lintegral_ofReal (intervalGrad_weighted_integrable ht.1 hq hM hbd) hWn]
      rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2:ℝ) by rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num,←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hEq:(∫ x,intervalDensity t x*posteriorCurvature t x*(intervalPosterior t q x)^2)=
          (1/2)*(∫ x,intervalW t x*posteriorCurvature t x*(intervalPosterior t q x)^2):=by
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by dsimp only;rw [intervalW_eq_density];ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left Ht.2 (by norm_num)
    _=(1/2:ℝ≥0∞)*∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x:ℝ,intervalHardyDensity Q t x:=by
      apply lintegral_const_mul
      exact (intervalHardyDensity_measurable hQ).lintegral_prod_right' (ν:=volume)
    _≤_:=by
      apply (mul_le_mul_left' H (1/2:ℝ≥0∞)).trans
      change (1/2:ℝ≥0∞)*((ENNReal.ofReal nearWeightConstant⁻¹*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2)*intervalInputEnergy Q)≤_
      rw [show intervalInputEnergy (fun y=>(q y:ℂ))=intervalInputEnergy Q from rfl]
      simp only [div_eq_mul_inv]
      ring_nf
      exact le_rfl

end
end R248.Actual
