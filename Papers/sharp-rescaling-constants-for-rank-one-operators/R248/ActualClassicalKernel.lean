import R248.ActualTruncatedKernel

/-! Exact positive-time integral of the true heat derivative off the
origin, yielding the manuscript's classical Riesz normalization. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def inverseGammaClock (a r t:ℝ):ℝ:=t^(-a-1)*Real.exp (-r/t)

theorem inverseGamma_change (a r:ℝ) {t:ℝ} (ht:0<t):
    t^((-1:ℝ)-1) • ((t^(-1:ℝ))^(a-1)*Real.exp (-(r*t^(-1:ℝ))))=
      inverseGammaClock a r t:=by
  unfold inverseGammaClock
  rw [smul_eq_mul,←mul_assoc,←Real.rpow_mul ht.le,←Real.rpow_add ht,
    show (-1:ℝ)-1+(-1)*(a-1)=-a-1 by ring,Real.rpow_neg_one]
  congr 1
  congr 1
  ring

theorem inverseGamma_integrable {a r:ℝ} (ha:0<a) (hr:0<r):
    IntegrableOn (inverseGammaClock a r) (Ioi 0):=by
  have H:=(integrableOn_Ioi_comp_rpow_iff' (fun t=>t^(a-1)*Real.exp (-(r*t))) (p:= -1) (by norm_num)).mpr
    (gamma_scaled_integrable ha hr)
  exact (integrableOn_congr_fun (fun t ht=>inverseGamma_change a r ht) measurableSet_Ioi).mp H

theorem inverseGamma_integral {a r:ℝ} (ha:0<a) (hr:0<r):
    ∫ t in Ioi 0,inverseGammaClock a r t=(1/r)^a*Real.Gamma a:=by
  rw [←Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr,
    ←integral_comp_rpow_Ioi (fun t=>t^(a-1)*Real.exp (-(r*t))) (p:= -1) (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [abs_neg,abs_one,one_mul]
  exact (inverseGamma_change a r ht).symm

def classicalKernel {d:ℕ} (j:Fin d) (x:Space d):ℂ:=
  ((Real.Gamma (((d:ℝ)+1)/2) / Real.pi^(((d:ℝ)+1)/2)) * x j / ‖x‖^(d+1):ℝ)

def spatialFactor {d:ℕ} (j:Fin d) (x:Space d):ℝ:=
  x j/(2*Real.sqrt Real.pi)*(4*Real.pi)^(-(d:ℝ)/2)

theorem timeKernel_inverseGamma {d:ℕ} (j:Fin d) (x:Space d) {t:ℝ} (ht:0<t):
    timeKernel j t x=((spatialFactor j x*inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4) t:ℝ):ℂ):=by
  unfold timeKernel timeWeight gradHeatComplex gradHeatReal heatReal spatialFactor inverseGammaClock
  rw [←Complex.ofReal_mul]
  rw [Complex.ofReal_inj]
  have hp:0<4*Real.pi:=by positivity
  rw [Real.mul_rpow hp.le ht.le]
  have he: -‖x‖^2/(4*t)= -(‖x‖^2/4)/t:=by ring
  rw [he]
  have hpow:t^(-(((d:ℝ)+1)/2)-1)= t^(-(1:ℝ)/2)*t^(-(d:ℝ)/2)*t⁻¹:=by
    rw [←Real.rpow_neg_one,←Real.rpow_add ht,←Real.rpow_add ht]
    congr 1
    ring
  rw [hpow]
  ring

theorem spatialFactor_gamma_identity {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    spatialFactor j x * ((1/(‖x‖^2/4))^(((d:ℝ)+1)/2)*Real.Gamma (((d:ℝ)+1)/2))=
      (Real.Gamma (((d:ℝ)+1)/2)/Real.pi^(((d:ℝ)+1)/2))*x j/‖x‖^(d+1):=by
  let a:ℝ:=((d:ℝ)+1)/2
  let b:ℝ:=(d:ℝ)/2
  have ha:a=b+1/2:=by dsimp [a,b];ring
  have hn:0<‖x‖:=norm_pos_iff.mpr hx
  have hp:0<Real.pi:=Real.pi_pos
  have hfour:0<(4:ℝ):=by norm_num
  have hpow:(‖x‖^2)^a=‖x‖^(d+1):=by
    rw [←Real.rpow_natCast_mul hn.le,←Real.rpow_natCast]
    congr 1
    dsimp [a]
    push_cast
    ring
  have hA:(1/(‖x‖^2/4))^a=(4:ℝ)^a/‖x‖^(d+1):=by
    rw [show 1/(‖x‖^2/4)=4/‖x‖^2 by ring,Real.div_rpow (by norm_num) (sq_nonneg _),hpow]
  have hB:(4:ℝ)^a=2*(4:ℝ)^b:=by
    rw [ha,Real.rpow_add (by norm_num),←Real.sqrt_eq_rpow]
    have hs : Real.sqrt 4=2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    ring
  have hC:Real.pi^a=Real.sqrt Real.pi*Real.pi^b:=by
    rw [ha,Real.rpow_add hp,←Real.sqrt_eq_rpow,mul_comm]
  change spatialFactor j x*((1/(‖x‖^2/4))^a*Real.Gamma a)=(Real.Gamma a/Real.pi^a)*x j/‖x‖^(d+1)
  rw [hA,hB,hC]
  unfold spatialFactor
  rw [show -(d:ℝ)/2 = -b by dsimp [b];ring]
  rw [Real.rpow_neg (by positivity),Real.mul_rpow hfour.le hp.le]
  field_simp [ne_of_gt hn,ne_of_gt (Real.sqrt_pos.mpr hp),ne_of_gt (Real.rpow_pos_of_pos hp b),ne_of_gt (Real.rpow_pos_of_pos hfour b)]
  ring

theorem timeKernel_integrable_positive {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    IntegrableOn (fun t=>timeKernel j t x) (Ioi 0):=by
  have hI:IntegrableOn (inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4)) (Ioi 0):=
    inverseGamma_integrable (by positivity) (by have :=norm_pos_iff.mpr hx;positivity)
  apply ((hI.const_mul (spatialFactor j x)).ofReal).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (timeKernel_inverseGamma j x ht).symm

theorem timeKernel_integral_classical {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    ∫ t in Ioi 0,timeKernel j t x=classicalKernel j x:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht=>timeKernel_inverseGamma j x ht),integral_complex_ofReal,
    integral_const_mul,inverseGamma_integral (by positivity) (by have :=norm_pos_iff.mpr hx;positivity),
    spatialFactor_gamma_identity j x hx]
  rfl

theorem truncatedKernel_tendsto_classical {d:ℕ} (j:Fin d) (x:Space d) (hx:x≠0):
    Tendsto (fun (n:ℕ)=>truncatedKernel j (1/((n:ℝ)+1)) ((n:ℝ)+1) x) atTop (𝓝 (classicalKernel j x)):=by
  have H:=tendsto_setIntegral_of_monotone (s:=clockWindow) (μ:=volume) (f:=fun t=>timeKernel j t x)
    (fun _=>measurableSet_Icc) clockWindow_mono (by rw [clockWindow_iUnion];exact timeKernel_integrable_positive j x hx)
  rw [clockWindow_iUnion,timeKernel_integral_classical j x hx] at H
  exact H

theorem truncatedKernel_norm_le_classical {d:ℕ} (j:Fin d) {a b:ℝ} (ha:0<a) (x:Space d) (hx:x≠0):
    ‖truncatedKernel j a b x‖≤‖classicalKernel j x‖:=by
  have htpos:∀ t∈Icc a b,0<t:=fun t ht=>lt_of_lt_of_le ha ht.1
  have hI:IntegrableOn (inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4)) (Ioi 0):=
    inverseGamma_integrable (by positivity) (by have :=norm_pos_iff.mpr hx;positivity)
  have hN:∀ {t:ℝ},0<t→0 ≤ inverseGammaClock (((d:ℝ)+1)/2) (‖x‖^2/4) t:=by
    intro t ht;unfold inverseGammaClock;positivity
  rw [truncatedKernel,setIntegral_congr_fun measurableSet_Icc (fun t ht=>timeKernel_inverseGamma j x (htpos t ht)),
    integral_complex_ofReal,integral_const_mul,Complex.norm_real,norm_mul,
    ←timeKernel_integral_classical j x hx,setIntegral_congr_fun measurableSet_Ioi (fun t ht=>timeKernel_inverseGamma j x ht),
    integral_complex_ofReal,integral_const_mul,Complex.norm_real,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hN (htpos t ht)),
    abs_of_nonneg (by apply integral_nonneg_of_ae;filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact hN ht)]
  exact setIntegral_mono_set hI (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact hN ht)
    (Eventually.of_forall htpos)

end
end R248.Actual
