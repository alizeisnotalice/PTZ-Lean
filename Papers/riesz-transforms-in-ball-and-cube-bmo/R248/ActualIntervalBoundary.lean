import R248.ActualIntervalPosterior
import R248.ActualHardyColumn

/-! Actual normalized one-dimensional interval heat data and exterior
pointwise estimates of the manuscript. The derivative estimate is for
any measurable bounded complex q on the actual interval. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Metric Complex
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 350000

def intervalPref (t:ℝ):ℝ:=1/Real.sqrt (4*Real.pi*t)
def intervalW (t x:ℝ):ℝ:=intervalPref t*postMoment t 0 x
def intervalHeat (t:ℝ) (q:ℝ→ℂ) (x:ℝ):ℂ:=
  (intervalPref t:ℂ)*∫ y in intervalI,(rawGaussian t x y:ℂ)*q y
def intervalHeatGrad (t:ℝ) (q:ℝ→ℂ) (x:ℝ):ℂ:=
  (intervalPref t:ℂ)*∫ y in intervalI,(((y-x)/(2*t)*rawGaussian t x y:ℝ):ℂ)*q y

theorem intervalPref_pos {t:ℝ} (ht:0<t):0 < intervalPref t:=by unfold intervalPref;positivity
theorem intervalW_pos {t:ℝ} (ht:0<t) (x:ℝ):0 < intervalW t x:=
  mul_pos (intervalPref_pos ht) (postMoment_zero_pos t x)
theorem intervalW_eq_density (t x:ℝ):intervalW t x=2*intervalDensity t x:=by
  unfold intervalW intervalDensity intervalPref
  ring

theorem intervalPref_sqrt {t:ℝ} (ht:0<t):
    intervalPref t=1/(2*Real.sqrt Real.pi*Real.sqrt t):=by
  unfold intervalPref
  rw [Real.sqrt_mul (by positivity : 0≤4*Real.pi),Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),
    show Real.sqrt 4=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

theorem interval_flip_integral (h:ℝ→ℂ):
    ∫ y in intervalI,h y=∫ z in Icc (0:ℝ) 2,h (1-z):=by
  have H:=integral_sub_left_eq_self (intervalI.indicator h) volume (1:ℝ)
  rw [integral_indicator (show MeasurableSet intervalI from measurableSet_Icc)] at H
  rw [←integral_indicator (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 2))]
  rw [←H]
  apply integral_congr_ae
  filter_upwards with z
  have he:1-z∈intervalI↔z∈Icc (0:ℝ) 2:=by
    change (-1:ℝ)≤1-z ∧ 1-z≤1 ↔ 0≤z∧z≤2
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases h:z∈Icc (0:ℝ) 2
  · simp [h,he.mpr h]
  · simp [h,show 1-z∉intervalI from fun hz=>h (he.mp hz)]

theorem interval_flip_integral_real (h:ℝ→ℝ):
    ∫ y in intervalI,h y=∫ z in Icc (0:ℝ) 2,h (1-z):=by
  have H:=interval_flip_integral (fun y=>(h y:ℂ))
  rw [integral_complex_ofReal,integral_complex_ofReal] at H
  exact Complex.ofReal_injective H

theorem exteriorWeight_formula (t a:ℝ):
    intervalW t (1+a)=intervalPref t*∫ z in Icc (0:ℝ) 2,Real.exp (-(a+z)^2/(4*t)):=by
  unfold intervalW postMoment
  simp only [pow_zero,one_mul]
  rw [interval_flip_integral_real]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change Real.exp (-(1+a-(1-z))^2/(4*t))=_
  rw [show 1+a-(1-z)=a+z by ring]

def boundaryWeightConstant:ℝ:=Real.exp (-3/4)/(2*Real.sqrt Real.pi)

theorem boundaryWeightConstant_pos:0<boundaryWeightConstant:=by unfold boundaryWeightConstant;positivity

theorem exteriorWeight_lower {t a:ℝ} (ht:0<t) (ht1:t≤1) (ha:Real.sqrt t≤a):
    boundaryWeightConstant*(Real.sqrt t/a)*Real.exp (-a^2/(4*t))≤ intervalW t (1+a):=by
  have ha0:0<a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have hta:0<t/a:=by positivity
  have htsq:Real.sqrt t^2=t:=Real.sq_sqrt ht.le
  have htt:t/a≤Real.sqrt t:=by
    apply (div_le_iff₀ ha0).mpr
    nlinarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg t)]
  have htl:t/a≤1:=htt.trans (by simpa using Real.sqrt_le_sqrt ht1)
  let C:=Real.exp (-a^2/(4*t)-3/4)
  have hInt:IntegrableOn (fun z:ℝ=>Real.exp (-(a+z)^2/(4*t))) (Icc 0 2):=
    (show Continuous (fun z:ℝ=>Real.exp (-(a+z)^2/(4*t))) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have hge:∀ z∈Icc (0:ℝ) (t/a), C≤Real.exp (-(a+z)^2/(4*t)):=by
    intro z hz
    have hz0:0≤z:=hz.1
    have haz:a*z≤t:=by
      have H: z*a≤t:=(le_div_iff₀ ha0).mp hz.2
      linarith
    have hzsq:z^2≤t:=by
      calc
        _≤Real.sqrt t^2:=pow_le_pow_left₀ hz0 (hz.2.trans htt) _
        _=t:=htsq
    unfold C
    apply Real.exp_le_exp.mpr
    rw [show -a^2/(4*t)-3/4=(-a^2-3*t)/(4*t) by field_simp [ht.ne'];ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hsub:Icc (0:ℝ) (t/a)⊆Icc 0 2:=fun z hz=>⟨hz.1,by linarith [hz.2]⟩
  have hlow:∫ z in Icc (0:ℝ) 2,Real.exp (-(a+z)^2/(4*t))≥(t/a)*C:=by
    calc
      (t/a)*C=(∫ _ in Icc (0:ℝ) (t/a),C):=by
        rw [integral_const,Measure.real,Measure.restrict_apply_univ,volume_Icc,sub_zero,
          ENNReal.toReal_ofReal hta.le,smul_eq_mul]
      _≤∫ z in Icc (0:ℝ) (t/a),Real.exp (-(a+z)^2/(4*t)):=by
        apply setIntegral_mono_on _ (hInt.mono_set hsub) measurableSet_Icc hge
        exact integrableOn_const isCompact_Icc.measure_lt_top.ne (by exact enorm_ne_top)
      _≤_:=setIntegral_mono_set hInt (Eventually.of_forall fun _=>(Real.exp_pos _).le) (Eventually.of_forall hsub)
  rw [exteriorWeight_formula]
  apply le_trans _ (mul_le_mul_of_nonneg_left hlow (intervalPref_pos ht).le)
  unfold boundaryWeightConstant C
  rw [intervalPref_sqrt ht,Real.exp_sub]
  have hs:0<Real.sqrt t:=Real.sqrt_pos.mpr ht
  have hp:0<Real.sqrt Real.pi:=Real.sqrt_pos.mpr Real.pi_pos
  apply le_of_eq
  rw [show (-3/4:ℝ)=-(3/4) by ring,Real.exp_neg]
  field_simp [ha0.ne',hs.ne',hp.ne',Real.exp_ne_zero]
  linear_combination (2*Real.sqrt Real.pi*a*Real.exp (3/4)*Real.exp (-a^2/(4*t)))*htsq

def shiftedInput (q:ℝ→ℂ):ℝ→ℂ:=(Icc (0:ℝ) 2).indicator (fun z=>q (1-z))

theorem exteriorDerivative_formula (t a:ℝ) (q:ℝ→ℂ):
    intervalHeatGrad t q (1+a)=
      (intervalPref t:ℂ)*∫ z in Icc (0:ℝ) 2, ((-(a+z)/(2*t)*Real.exp (-(a+z)^2/(4*t)):ℝ):ℂ)*q (1-z):=by
  unfold intervalHeatGrad
  rw [interval_flip_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold rawGaussian
  rw [show 1-z-(1+a)= -(a+z) by ring,show 1+a-(1-z)=a+z by ring]

theorem exteriorDerivative_point_kernel {t a z:ℝ} (ht:0<t) (ha:Real.sqrt t≤a) (hz:0≤z):
    (a+z)*Real.exp (-(a+z)^2/(4*t))≤4*a*Real.exp (-a^2/(4*t))*Real.exp (-a*z/(4*t)):=by
  have ha0:0<a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have ha2:t≤a^2:=by nlinarith [Real.sq_sqrt ht.le,pow_le_pow_left₀ (Real.sqrt_nonneg t) ha 2]
  have hu:0≤a*z/t:=by positivity
  have h1:a+z≤a*(1+a*z/t):=by
    have h:t*z≤a^2*z:=mul_le_mul_of_nonneg_right ha2 hz
    rw [show a*(1+a*z/t)=(a*t+a^2*z)/t by field_simp [ht.ne'];ring]
    apply (le_div_iff₀ ht).mpr
    nlinarith
  have h2:1+a*z/t≤4*Real.exp (a*z/(4*t)):=by
    have H:=Real.add_one_le_exp (a*z/(4*t))
    rw [show a*z/t=4*(a*z/(4*t)) by ring]
    linarith
  have he:-(a+z)^2/(4*t)≤ -a^2/(4*t)-a*z/(2*t):=by
    rw [show -a^2/(4*t)-a*z/(2*t)=(-a^2-2*a*z)/(4*t) by field_simp [ht.ne'];ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg z]
  calc
    _≤(a*(1+a*z/t))*Real.exp (-a^2/(4*t)-a*z/(2*t)):=
      mul_le_mul h1 (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
    _≤(a*(4*Real.exp (a*z/(4*t))))*Real.exp (-a^2/(4*t)-a*z/(2*t)):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 ha0.le) (Real.exp_nonneg _)
    _=_:=by
      calc
        _=4*a*(Real.exp (a*z/(4*t))*Real.exp (-a^2/(4*t)-a*z/(2*t))):=by ring
        _=4*a*Real.exp (-a^2/(4*t)-a*z/(4*t)):=by rw [←Real.exp_add];congr 2;ring
        _=_:=by rw [show -a^2/(4*t)-a*z/(4*t)= -a^2/(4*t)+(-a*z/(4*t)) by ring,Real.exp_add];ring

theorem exteriorDerivative_upper {t a:ℝ} (ht:0<t) (ha:Real.sqrt t≤a)
    {q:ℝ→ℂ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hbd:∀ y,‖q y‖≤M):
    ‖intervalHeatGrad t q (1+a)‖≤
      (2*intervalPref t*a/t)*Real.exp (-a^2/(4*t))*
        ∫ z in Icc (0:ℝ) 2,Real.exp (-a*z/(4*t))*‖q (1-z)‖:=by
  have ha0:0<a:=(Real.sqrt_pos.mpr ht).trans_le ha
  have hI:IntegrableOn (fun z:ℝ=>Real.exp (-a*z/(4*t))*‖q (1-z)‖) (Icc 0 2):=by
    letI:IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 2):Measure ℝ):=⟨by rw [Measure.restrict_apply_univ,volume_Icc];exact ENNReal.ofReal_lt_top⟩
    apply (integrable_const M).mono'
      ((Real.continuous_exp.measurable.comp (by fun_prop)).mul ((hq.comp (measurable_const.sub measurable_id)).norm)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have H:0≤z:=hz.1
    change ‖Real.exp (-a*z/(4*t))*‖q (1-z)‖‖≤M
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    have he:Real.exp (-a*z/(4*t))≤1:=Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0.le) H) (by positivity))
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hbd _ )
  rw [exteriorDerivative_formula,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (intervalPref_pos ht)]
  have hInt:=hI.const_mul (2*a/t*Real.exp (-a^2/(4*t)))
  have H:‖∫ z in Icc (0:ℝ) 2, ((-(a+z)/(2*t)*Real.exp (-(a+z)^2/(4*t)):ℝ):ℂ)*q (1-z)‖≤
      ∫ z in Icc (0:ℝ) 2,(2*a/t*Real.exp (-a^2/(4*t)))*(Real.exp (-a*z/(4*t))*‖q (1-z)‖):=by
    apply norm_integral_le_of_norm_le hInt
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,abs_neg,
      abs_of_nonneg (by linarith [hz.1] :0≤a+z),abs_of_pos (show 0<2*t by positivity),abs_of_pos (Real.exp_pos _)]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have H:=exteriorDerivative_point_kernel ht ha hz.1
    have H':(a+z)*Real.exp (-(a+z)^2/(4*t))/(2*t)≤4*a*Real.exp (-a^2/(4*t))*Real.exp (-a*z/(4*t))/(2*t):=
      div_le_div_of_nonneg_right H (by positivity)
    convert H' using 1 <;> ring
  rw [integral_const_mul] at H
  calc
    _≤ intervalPref t*(2*a/t*Real.exp (-a^2/(4*t))*(∫ z in Icc (0:ℝ) 2,Real.exp (-a*z/(4*t))*‖q (1-z)‖)):=
      mul_le_mul_of_nonneg_left H (intervalPref_pos ht).le
    _=_:=by ring

end
end R248.Actual
