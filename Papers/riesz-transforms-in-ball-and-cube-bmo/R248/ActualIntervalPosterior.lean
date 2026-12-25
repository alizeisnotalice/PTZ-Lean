import R248.HeatCube
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! True one-dimensional Gaussian posterior over the interval [-1,1]:
actual moments, derivatives of its normalizing density and mean, variance
and nonnegative curvature from the exact boundary integration formula. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2500000

def intervalI:Set ℝ:=Icc (-1) 1
def rawGaussian (t x y:ℝ):ℝ:=Real.exp (-(x-y)^2/(4*t))
def postMoment (t:ℝ) (k:ℕ) (x:ℝ):ℝ:=∫ y in intervalI,y^k*rawGaussian t x y
def postMean (t x:ℝ):ℝ:=postMoment t 1 x/postMoment t 0 x
def postVariance (t x:ℝ):ℝ:=postMoment t 2 x/postMoment t 0 x-(postMean t x)^2
def intervalDensity (t x:ℝ):ℝ:=(1/(2*Real.sqrt (4*Real.pi*t)))*postMoment t 0 x
def posteriorCurvature (t x:ℝ):ℝ:=1/(2*t)-postVariance t x/(4*t^2)

theorem rawGaussian_pos (t x y:ℝ):0<rawGaussian t x y:=Real.exp_pos _

theorem rawGaussian_le_one {t:ℝ} (ht:0<t) (x y:ℝ):rawGaussian t x y≤1:=by
  unfold rawGaussian
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem rawGaussian_hasDerivAt_x {t x y:ℝ} (ht:0<t):
    HasDerivAt (fun x=>rawGaussian t x y) ((y-x)/(2*t)*rawGaussian t x y) x:=by
  have H:=((((hasDerivAt_id x).sub_const y).pow 2).neg.div_const (4*t)).exp
  convert H using 1 <;> try rfl
  simp only [rawGaussian,id_eq]
  ring

theorem rawGaussian_hasDerivAt_y {t x y:ℝ} (ht:0<t):
    HasDerivAt (rawGaussian t x) ((x-y)/(2*t)*rawGaussian t x y) y:=by
  have H:=((((hasDerivAt_const y x).sub (hasDerivAt_id y)).pow 2).neg.div_const (4*t)).exp
  convert H using 1 <;> try rfl
  simp only [rawGaussian,id_eq]
  ring

theorem moment_integrable (t:ℝ) (k:ℕ) (x:ℝ):IntegrableOn (fun y=>y^k*rawGaussian t x y) intervalI:=by
  unfold rawGaussian intervalI
  exact (show Continuous (fun y:ℝ=>y^k*Real.exp (-(x-y)^2/(4*t))) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem postMoment_zero_pos (t x:ℝ):0<postMoment t 0 x:=by
  unfold postMoment
  simp only [pow_zero,one_mul]
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hfi:=by simpa using moment_integrable t 0 x)]
  · have he:Function.support (rawGaussian t x)∩intervalI=intervalI:=by
      ext y;simp [Function.support,rawGaussian_pos t x y |>.ne']
    rw [he,intervalI,volume_Icc]
    norm_num
  · exact Eventually.of_forall fun y=>(rawGaussian_pos t x y).le

theorem intervalDensity_pos {t:ℝ} (ht:0<t) (x:ℝ):0 < intervalDensity t x:=by
  unfold intervalDensity
  have h:=postMoment_zero_pos t x
  positivity

theorem postMoment_hasDerivAt {t:ℝ} (ht:0<t) (k:ℕ) (x:ℝ):
    HasDerivAt (postMoment t k) ((postMoment t (k+1) x-x*postMoment t k x)/(2*t)) x:=by
  let F:ℝ→ℝ→ℝ:=fun x y=>y^k*rawGaussian t x y
  let F':ℝ→ℝ→ℝ:=fun x y=>y^k*((y-x)/(2*t)*rawGaussian t x y)
  let μ:Measure ℝ:=volume.restrict intervalI
  let C:ℝ:=(2+|x|)/(2*t)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ,intervalI];rw [Measure.restrict_apply_univ,volume_Icc];norm_num⟩
  have hm:∀ x,AEStronglyMeasurable (F x) μ:=fun x=> (moment_integrable t k x).aestronglyMeasurable
  have hF'M:Continuous (F' x):=by unfold F' rawGaussian;fun_prop
  have hbound:∀ᵐ y ∂μ,∀ z∈ball x 1,‖F' z y‖≤C:=by
    filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
    intro z hz
    have hy1:|y|≤1:=abs_le.mpr hy
    have hz1:|z-x|<1:=by simpa [mem_ball,Real.dist_eq] using hz
    have hz2:|z|≤|x|+1:=by
      have H:=abs_add (z-x) x
      rw [sub_add_cancel] at H
      linarith
    have hyz:|y-z|≤2+|x|:=by
      have H:=abs_sub y z
      linarith
    unfold F' C
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_mul,abs_div,
      abs_of_pos (show 0<2*t by positivity),abs_of_pos (rawGaussian_pos t z y)]
    have hpow:|y|^k≤1:=by simpa using pow_le_pow_left₀ (abs_nonneg y) hy1 k
    calc
      _≤1*((2+|x|)/(2*t)*1):=by
        apply mul_le_mul hpow _ (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (rawGaussian_pos t z y).le) (by norm_num)
        apply mul_le_mul (div_le_div_of_nonneg_right hyz (by positivity)) (rawGaussian_le_one ht z y) (rawGaussian_pos t z y).le (by positivity)
      _=_:=by ring
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (μ:=μ)
    (x₀:=x) (bound:=fun _=>C) (ε:=1) (by norm_num)
    (Eventually.of_forall hm) (moment_integrable t k x) hF'M.aestronglyMeasurable hbound (integrable_const C)
    (Eventually.of_forall fun y z hz=>(rawGaussian_hasDerivAt_x (x:=z) (y:=y) ht).const_mul (y^k))
  convert H.2 using 1
  have hi1:=moment_integrable t (k+1) x
  have hi2:IntegrableOn (fun y=>x*(y^k*rawGaussian t x y)) intervalI:=(moment_integrable t k x).const_mul x
  unfold postMoment
  rw [←integral_const_mul x,←integral_sub hi1 hi2,←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun y=>by dsimp [F'];rw [pow_succ];ring

theorem postMean_bounds (t x:ℝ):-1≤postMean t x ∧ postMean t x≤1:=by
  have hp:=postMoment_zero_pos t x
  unfold postMean
  constructor
  · apply (le_div_iff₀ hp).mpr
    unfold postMoment
    rw [←integral_const_mul]
    apply integral_mono_ae ((moment_integrable t 0 x).const_mul (-1)) (moment_integrable t 1 x)
    filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
    simp only [pow_zero,one_mul,pow_one]
    exact mul_le_mul_of_nonneg_right hy.1 (rawGaussian_pos t x y).le
  · apply (div_le_iff₀ hp).mpr
    unfold postMoment
    rw [one_mul]
    apply integral_mono_ae (moment_integrable t 1 x) (moment_integrable t 0 x)
    filter_upwards [ae_restrict_mem (show MeasurableSet intervalI from measurableSet_Icc)] with y hy
    simp only [pow_zero,pow_one]
    exact mul_le_mul_of_nonneg_right hy.2 (rawGaussian_pos t x y).le

theorem postVariance_boundary_identity {t:ℝ} (ht:0<t) (x:ℝ):
    postVariance t x=2*t*(1-((1-postMean t x)*rawGaussian t x 1+
      (1+postMean t x)*rawGaussian t x (-1))/postMoment t 0 x):=by
  let m:=postMean t x
  let B:ℝ→ℝ:=fun y=>(y-m)*rawGaussian t x y
  let B':ℝ→ℝ:=fun y=>rawGaussian t x y+(y-m)*((x-y)/(2*t)*rawGaussian t x y)
  have hdiff:∀ y,HasDerivAt B (B' y) y:=by
    intro y
    convert ((hasDerivAt_id y).sub_const m).mul (rawGaussian_hasDerivAt_y (x:=x) (y:=y) ht) using 1
    dsimp [B'];ring
  have hcont:Continuous B':=by unfold B' rawGaussian;fun_prop
  have H:∫ y in (-1:ℝ)..1,B' y = B 1-B (-1):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy=>hdiff y) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_Icc_eq_integral_Ioc] at H
  have H1:∫ y in intervalI,B' y =
      postMoment t 0 x+((x+m)*postMoment t 1 x-postMoment t 2 x-x*m*postMoment t 0 x)/(2*t):=by
    unfold postMoment
    simp only [pow_zero,one_mul,pow_one]
    have h0:IntegrableOn (rawGaussian t x) intervalI:=by simpa using moment_integrable t 0 x
    have h1:IntegrableOn (fun y=>y*rawGaussian t x y) intervalI:=by simpa using moment_integrable t 1 x
    have h2:=moment_integrable t 2 x
    have hA:IntegrableOn (fun y:ℝ=>(x+m)*(y*rawGaussian t x y)-y^2*rawGaussian t x y) intervalI:=
      (h1.const_mul (x+m)).sub h2
    have hB:IntegrableOn (fun y:ℝ=>(x+m)*(y*rawGaussian t x y)-y^2*rawGaussian t x y-x*m*rawGaussian t x y) intervalI:=
      hA.sub (h0.const_mul (x*m))
    rw [←integral_const_mul,←integral_const_mul,←integral_sub (h1.const_mul (x+m)) h2,
      ←integral_sub hA (h0.const_mul (x*m)),←integral_div,
      ←integral_add h0 (hB.div_const (2*t))]
    apply integral_congr_ae
    exact Eventually.of_forall fun y=>by dsimp [B'];ring
  change (∫ y in intervalI,B' y)=_ at H
  rw [H1] at H
  dsimp [B] at H
  have hp:=postMoment_zero_pos t x
  have hm:m=postMoment t 1 x/postMoment t 0 x:=rfl
  unfold postVariance
  change postMoment t 2 x/postMoment t 0 x-m^2=_
  field_simp [hp.ne',ht.ne'] at H ⊢
  field_simp [hp.ne'] at hm
  linear_combination -H - (x+m)*hm

theorem postVariance_le {t:ℝ} (ht:0<t) (x:ℝ):postVariance t x≤2*t:=by
  rw [postVariance_boundary_identity ht x]
  have hm:=postMean_bounds t x
  have h1:0≤(1-postMean t x)*rawGaussian t x 1:=mul_nonneg (by linarith [hm.2]) (rawGaussian_pos t x 1).le
  have h2:0≤(1+postMean t x)*rawGaussian t x (-1):=mul_nonneg (by linarith [hm.1]) (rawGaussian_pos t x (-1)).le
  have h3:0≤((1-postMean t x)*rawGaussian t x 1+(1+postMean t x)*rawGaussian t x (-1))/postMoment t 0 x:=
    div_nonneg (add_nonneg h1 h2) (postMoment_zero_pos t x).le
  nlinarith

theorem posteriorCurvature_nonneg {t:ℝ} (ht:0<t) (x:ℝ):0≤posteriorCurvature t x:=
  R248.HeatCube.kappa_nonneg_of_var_le ht (postVariance_le ht x)

theorem postMean_hasDerivAt {t:ℝ} (ht:0<t) (x:ℝ):
    HasDerivAt (postMean t) (postVariance t x/(2*t)) x:=by
  have hp:=postMoment_zero_pos t x
  have H:HasDerivAt (postMean t)
      (((postMoment t 2 x-x*postMoment t 1 x)/(2*t)*postMoment t 0 x-
        postMoment t 1 x*((postMoment t 1 x-x*postMoment t 0 x)/(2*t)))/(postMoment t 0 x)^2) x:=
    (postMoment_hasDerivAt ht 1 x).div (postMoment_hasDerivAt ht 0 x) hp.ne'
  convert H using 1
  unfold postVariance postMean
  field_simp [hp.ne',ht.ne']
  ring

theorem interval_logDensity_hasDerivAt {t:ℝ} (ht:0<t) (x:ℝ):
    HasDerivAt (fun x=>Real.log (intervalDensity t x)) ((postMean t x-x)/(2*t)) x:=by
  have hp:=postMoment_zero_pos t x
  have hD:= (postMoment_hasDerivAt ht 0 x).const_mul (1/(2*Real.sqrt (4*Real.pi*t)))
  have hLog:=hD.log (intervalDensity_pos ht x).ne'
  convert hLog using 1
  unfold postMean
  field_simp [hp.ne',ht.ne',ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0<4*Real.pi*t))]
  ring

theorem posteriorCurvature_eq_neg_logDensity_deriv2 {t:ℝ} (ht:0<t) (x:ℝ):
    posteriorCurvature t x= -deriv (deriv (fun x=>Real.log (intervalDensity t x))) x:=by
  have H:(deriv (fun x=>Real.log (intervalDensity t x)))=fun x=>(postMean t x-x)/(2*t):=
    funext fun x=>(interval_logDensity_hasDerivAt ht x).deriv
  rw [H]
  have HH:=((postMean_hasDerivAt ht x).sub (hasDerivAt_id x)).div_const (2*t)
  simp only [id_eq] at HH
  rw [HH.deriv]
  unfold posteriorCurvature
  field_simp [ht.ne']
  ring

end
end R248.Actual
