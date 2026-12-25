import R248.ActualIntervalDerivatives

/-! Polynomial Gaussian envelope for the true one-dimensional posterior
and its derivatives, allowing actual global integration by parts. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem postVariance_nonneg (t x:ℝ):0≤postVariance t x:=by
  let m:=postMean t x
  have hp:=postMoment_zero_pos t x
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  have h1:IntegrableOn (fun y=>y*rawGaussian t x y) intervalI:=by simpa using moment_integrable t 1 x
  have h2:=moment_integrable t 2 x
  have he:(∫ y in intervalI,(y-m)^2*rawGaussian t x y)=
    postMoment t 2 x-2*m*postMoment t 1 x+m^2*postMoment t 0 x:=by
    unfold postMoment
    simp only [pow_zero,pow_one,one_mul]
    have hA:IntegrableOn (fun y=>y^2*rawGaussian t x y-2*m*(y*rawGaussian t x y)) intervalI:=h2.sub (h1.const_mul (2*m))
    rw [←integral_const_mul,←integral_const_mul,←integral_sub h2 (h1.const_mul (2*m)),←integral_add hA (h0.const_mul (m^2))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by ring
  have hn:0≤∫ y in intervalI,(y-m)^2*rawGaussian t x y:=integral_nonneg fun y=>mul_nonneg (sq_nonneg _) (rawGaussian_pos t x y).le
  rw [he] at hn
  have hm:m*postMoment t 0 x=postMoment t 1 x:=by dsimp [m,postMean];field_simp [hp.ne']
  have H:0≤postMoment t 2 x-m^2*postMoment t 0 x:=by
    nlinarith [congrArg (fun z=>2*m*z) hm]
  unfold postVariance
  apply (div_nonneg H hp.le).trans_eq
  dsimp [m]
  field_simp [hp.ne']
  ring

theorem posteriorCurvature_le {t:ℝ} (ht:0<t) (x:ℝ):posteriorCurvature t x≤1/(2*t):=by
  unfold posteriorCurvature
  exact sub_le_self _ (div_nonneg (postVariance_nonneg t x) (by positivity))

theorem intervalScore_abs_le {t:ℝ} (ht:0<t) (x:ℝ):
    |intervalScore t x|≤(1+|x|)/(2*t):=by
  unfold intervalScore
  rw [abs_div,abs_of_pos (show 0<2*t by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm:|postMean t x|≤1:=abs_le.mpr (postMean_bounds t x)
  exact (abs_sub _ _).trans (add_le_add_right hm _)

theorem intervalPosterior_abs_le {t:ℝ} (ht:0<t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤M) (hbd:∀ y,|q y|≤M) (x:ℝ):|intervalPosterior t q x|≤M:=by
  unfold intervalPosterior intervalHeatReal intervalW
  have hP:=intervalPref_pos ht
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  rw [abs_div,abs_mul,abs_of_pos hP,abs_of_pos (mul_pos hP (postMoment_zero_pos t x))]
  apply (div_le_iff₀ (mul_pos hP (postMoment_zero_pos t x))).mpr
  calc
    _≤ intervalPref t*(∫ y in intervalI,M*rawGaussian t x y):=by
      apply mul_le_mul_of_nonneg_left _ hP.le
      rw [←Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (h0.const_mul M)
      filter_upwards with y
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rawGaussian_pos t x y),mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd y) (rawGaussian_pos t x y).le
    _=_:=by
      rw [integral_const_mul]
      unfold postMoment
      simp only [pow_zero,one_mul]
      ring

theorem intervalHeatGradReal_abs_le {t:ℝ} (ht:0<t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤M) (hbd:∀ y,|q y|≤M) (x:ℝ):
    |intervalHeatGradReal t q x|≤ intervalW t x*(M*(1+|x|)/(2*t)):=by
  unfold intervalHeatGradReal intervalW
  have hP:=intervalPref_pos ht
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  rw [abs_mul,abs_of_pos hP]
  calc
    _≤ intervalPref t*(∫ y in intervalI,(M*(1+|x|)/(2*t))*rawGaussian t x y):=by
      apply mul_le_mul_of_nonneg_left _ hP.le
      rw [←Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (h0.const_mul _)
      filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_of_pos (show 0<2*t by positivity),abs_of_pos (rawGaussian_pos t x y)]
      have hy1:|y|≤1:=abs_le.mpr hy
      have H:|y-x|/(2*t)≤(1+|x|)/(2*t):=div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add_right hy1 _)) (by positivity)
      calc
        _≤((1+|x|)/(2*t)*rawGaussian t x y)*M:=
          mul_le_mul (mul_le_mul_of_nonneg_right H (rawGaussian_pos t x y).le) (hbd y) (abs_nonneg _) (mul_nonneg (div_nonneg (by positivity) (by positivity)) (rawGaussian_pos t x y).le)
        _=_:=by ring
    _=_:=by rw [integral_const_mul];unfold postMoment;simp only [pow_zero,one_mul];ring

theorem intervalPosteriorDeriv_abs_le {t:ℝ} (ht:0<t) {q:ℝ→ℝ} (hq:Measurable q) {M:ℝ}
    (hM:0≤M) (hbd:∀ y,|q y|≤M) (x:ℝ):
    |intervalPosteriorDeriv t q x|≤M*(1+|x|)/t:=by
  have hw:=intervalW_pos ht x
  unfold intervalPosteriorDeriv
  calc
    _≤|intervalHeatGradReal t q x/intervalW t x|+|intervalScore t x*intervalPosterior t q x|:=abs_sub _ _
    _≤ M*(1+|x|)/(2*t)+(1+|x|)/(2*t)*M:=by
      rw [abs_div,abs_of_pos hw,abs_mul]
      apply add_le_add
      · apply (div_le_iff₀ hw).mpr
        exact (intervalHeatGradReal_abs_le ht hq hM hbd x).trans_eq (by ring)
      · exact mul_le_mul (intervalScore_abs_le ht x) (intervalPosterior_abs_le ht hq hM hbd x)
          (abs_nonneg _) (by positivity)
    _=_:=by ring

theorem intervalW_gaussian_bound {t:ℝ} (ht:0<t) (x:ℝ):
    intervalW t x≤(2*intervalPref t*Real.exp (1/(4*t)))*Real.exp (-x^2/(8*t)):=by
  have hP:=intervalPref_pos ht
  have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
  have hPt:∀ y∈intervalI,rawGaussian t x y≤Real.exp (1/(4*t))*Real.exp (-x^2/(8*t)):=by
    intro y hy
    have hy1:|y|≤1:=abs_le.mpr hy
    have hy2:y^2≤1:=by rw [←sq_abs y];simpa using pow_le_pow_left₀ (abs_nonneg y) hy1 2
    unfold rawGaussian
    rw [←Real.exp_add,show 1/(4*t)+(-x^2/(8*t))=(1-x^2/2)/(4*t) by ring]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (x-2*y)]
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_on h0
    (integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact enorm_ne_top)) measurableSet_Icc hPt) hP.le)
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,intervalI,volume_Icc,
    show (1:ℝ)-(-1)=2 by norm_num,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  linarith

set_option maxHeartbeats 1200000 in
theorem intervalW_poly_integrable {t:ℝ} (ht:0<t):
    Integrable (fun x:ℝ=>intervalW t x*(1+|x|)^2):=by
  let B:=2*intervalPref t*Real.exp (1/(4*t))
  let c:=1/(8*t)
  have hc:0<c:=by dsimp [c];positivity
  have h0:Integrable (fun x:ℝ=>Real.exp (-c*x^2)):=integrable_exp_neg_mul_sq hc
  have h2:Integrable (fun x:ℝ=>x^2*Real.exp (-c*x^2)):=by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hc (s:=2) (by norm_num)
  have hW:Continuous (intervalW t):=continuous_iff_continuousAt.mpr fun x=>(intervalW_hasDerivAt ht x).continuousAt
  have hB:0≤B:=by dsimp [B];have :=intervalPref_pos ht;positivity
  have hS:Continuous (fun x:ℝ=>(1+|x|)^2):=(continuous_const.add continuous_abs).pow 2
  have hI:Integrable (fun x:ℝ=>2*B*(Real.exp (-c*x^2)+x^2*Real.exp (-c*x^2))):=(h0.add h2).const_mul (2*B)
  have hm:AEStronglyMeasurable (fun x:ℝ=>intervalW t x*(1+|x|)^2):=(hW.mul hS).aestronglyMeasurable
  apply hI.mono' hm
  filter_upwards with x
  change ‖intervalW t x*(1+|x|)^2‖≤_
  rw [Real.norm_of_nonneg (mul_nonneg (intervalW_pos ht x).le (sq_nonneg _))]
  have hP:(1+|x|)^2≤2*(1+x^2):=by nlinarith [sq_nonneg (|x|-1),sq_abs x]
  have hWb:=intervalW_gaussian_bound ht x
  rw [show -x^2/(8*t)= -c*x^2 by dsimp [c];ring] at hWb
  change intervalW t x≤B*Real.exp (-c*x^2) at hWb
  calc
    _≤(B*Real.exp (-c*x^2))*(2*(1+x^2)):=
      mul_le_mul hWb hP (sq_nonneg _) (by positivity)
    _=_:=by ring

end
end R248.Actual
