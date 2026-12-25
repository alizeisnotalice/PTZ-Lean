import R356.ActualTimeFactor
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2500000

def harmonicMultiplier {d:ℕ} (k:ℕ) (f:Space d→ℝ) (x:Space d):ℂ:=
  (-Complex.I)^k*(f x/‖x‖^k:ℝ)

def multiplierTimeReal {d:ℕ} (k:ℕ) (w:Space d) (n:ℕ):ℝ:=
  Real.pi^k/Real.Gamma ((k:ℝ)/2)*
    (∫ t in timeCut n,t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t))

lemma timeWeight_algebra (d k:ℕ) (hk:0<k) {t:ℝ} (ht:0<t):
    (timeWeight d k t:ℂ)*((Real.pi/t)^((d:ℝ)/2):ℝ)*(-Complex.I*Real.pi/(t:ℂ))^k=
    (-Complex.I)^k*(((Real.pi^k/Real.Gamma ((k:ℝ)/2))*t^(-(k:ℝ)/2-1):ℝ):ℂ) :=by
  have hp:0<Real.pi:=Real.pi_pos
  have htC:(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  rw [show -Complex.I*Real.pi/(t:ℂ)=(-Complex.I)*((Real.pi/t:ℝ):ℂ) by push_cast;ring,mul_pow]
  rw [←mul_assoc]
  have he:timeWeight d k t*(Real.pi/t)^((d:ℝ)/2)*(Real.pi/t)^k=
      Real.pi^k/Real.Gamma ((k:ℝ)/2)*t^(-(k:ℝ)/2-1):=by
    unfold timeWeight
    rw [Real.div_rpow hp.le ht.le,div_pow,←Real.rpow_natCast t k]
    have hA:t^(((d:ℝ)+(k:ℝ))/2-1)/(t^((d:ℝ)/2)*t^(k:ℝ))=
        t^(-(k:ℝ)/2-1):=by
      rw [←Real.rpow_add ht,←Real.rpow_sub ht]
      congr 1;ring
    have hpD:Real.pi^((d:ℝ)/2)≠0:=(Real.rpow_pos_of_pos hp _).ne'
    have htD:t^((d:ℝ)/2)≠0:=(Real.rpow_pos_of_pos ht _).ne'
    have htK:t^(k:ℝ)≠0:=(Real.rpow_pos_of_pos ht _).ne'
    calc
      _=Real.pi^k/Real.Gamma ((k:ℝ)/2)*(t^(((d:ℝ)+(k:ℝ))/2-1)/(t^((d:ℝ)/2)*t^(k:ℝ))):=by
        field_simp [hpD,htD,htK,(Real.Gamma_pos_of_pos (by positivity : 0<(k:ℝ)/2)).ne']
        ring
      _=_:=by rw [hA]
  calc
    _=(-Complex.I)^k*((timeWeight d k t*(Real.pi/t)^((d:ℝ)/2)*(Real.pi/t)^k:ℝ):ℂ):=by
      push_cast;ring
    _=_:=by rw [he]

theorem timeKernel_fourier_factor {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f) (n:ℕ)
    (w:Space d):
    𝓕 (timeKernel k f n) w=(-Complex.I)^k*(f w:ℂ)*(multiplierTimeReal k w n:ℂ):=by
  rw [timeKernel_fourier_integral hd hf n]
  have hFn:(∫ t in timeCut n,(timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w)=
      ∫ t in timeCut n,((-Complex.I)^k*(f w:ℂ))*
      (((Real.pi^k/Real.Gamma ((k:ℝ)/2))*t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t):ℝ):ℂ):=by
    apply setIntegral_congr_fun (timeCut_measurable n)
    intro t ht
    have ht':0<t:=timeCut_subset n ht
    change (timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w=_
    unfold timeGaussian
    rw [harmonic_gaussian_fourier hd hf ht']
    have h:=timeWeight_algebra d k hk ht'
    rw [←mul_assoc,←mul_assoc,←mul_assoc,h]
    push_cast
    ring
  rw [hFn,integral_const_mul,integral_complex_ofReal,multiplierTimeReal,←integral_const_mul]
  congr 1
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  exact Eventually.of_forall (fun _=>by ring)

lemma multiplier_full {d k:ℕ} (hk:0<k) {w:Space d} (hw:w≠0):
    Real.pi^k/Real.Gamma ((k:ℝ)/2)*
      (∫ t in Ioi (0:ℝ),t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t))=
      (‖w‖^k)⁻¹:=by
  have hR:0<‖w‖:=norm_pos_iff.mpr hw
  have hP:=Real.pi_pos
  rw [show (fun t:ℝ=>t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t))=
      (fun t=>t^(-((k:ℝ)/2)-1)*Real.exp (-(Real.pi^2*‖w‖^2)/t)) by funext t;ring_nf,
    reciprocal_gamma_integral (a:=(k:ℝ)/2) (q:=Real.pi^2*‖w‖^2) (by positivity) (by positivity)]
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast Real.pi 2,←Real.rpow_natCast ‖w‖ 2,
    ←Real.rpow_mul hP.le,←Real.rpow_mul hR.le]
  push_cast
  rw [show (2:ℝ)*(-((k:ℝ)/2))=-(k:ℝ) by ring,
    Real.rpow_neg hP.le,Real.rpow_neg hR.le,Real.rpow_natCast,Real.rpow_natCast]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0<(k:ℝ)/2)).ne',hP.ne',hR.ne']

/-- Actual convergence of the Fourier transforms of the genuine time cutoffs
to the standard higher Riesz multiplier on every nonzero frequency. -/
theorem timeKernel_fourier_tendsto {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (w:Space d):
    Tendsto (fun n=>𝓕 (timeKernel k f n) w) atTop (𝓝 (harmonicMultiplier k f w)):=by
  simp_rw [timeKernel_fourier_factor hd hk hf]
  by_cases hw:w=0
  · subst w
    simp only [harmonic_zero_at_origin hk hf.1,Complex.ofReal_zero,mul_zero]
    simpa [harmonicMultiplier,harmonic_zero_at_origin hk hf.1] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0))
  have hR:0<‖w‖:=norm_pos_iff.mpr hw
  have hI:IntegrableOn (fun t:ℝ=>t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t)) (Ioi 0):=by
    convert reciprocal_gamma_integrable (a:=(k:ℝ)/2) (q:=Real.pi^2*‖w‖^2) (by positivity) (by positivity) using 1
    funext t;ring_nf
  have hT: Tendsto (multiplierTimeReal k w) atTop (𝓝 ((‖w‖^k)⁻¹)):=by
    unfold multiplierTimeReal
    rw [←multiplier_full hk hw]
    exact (timeCut_tendsto_integral hI).const_mul _
  have hC:=Complex.continuous_ofReal.continuousAt.tendsto.comp hT
  have hL:=hC.const_mul ((-Complex.I)^k*(f w:ℂ))
  unfold harmonicMultiplier
  convert hL using 1
  push_cast
  ring

theorem timeKernel_fourier_norm_le {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (n:ℕ) (w:Space d):‖𝓕 (timeKernel k f n) w‖≤‖harmonicMultiplier k f w‖:=by
  rw [timeKernel_fourier_factor hd hk hf]
  by_cases hw:w=0
  · subst w
    simp [harmonicMultiplier,harmonic_zero_at_origin hk hf.1]
  have hR:0<‖w‖:=norm_pos_iff.mpr hw
  have hI:IntegrableOn (fun t:ℝ=>t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t)) (Ioi 0):=by
    convert reciprocal_gamma_integrable (a:=(k:ℝ)/2) (q:=Real.pi^2*‖w‖^2) (by positivity) (by positivity) using 1
    funext t;ring_nf
  have hN:∀ t∈Ioi (0:ℝ),0≤t^(-(k:ℝ)/2-1)*Real.exp (-Real.pi^2*‖w‖^2/t):=by
    intro t ht;exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have hCut:0 ≤ multiplierTimeReal k w n:=by
    unfold multiplierTimeReal
    exact mul_nonneg (by positivity) (setIntegral_nonneg (timeCut_measurable n) (fun t ht=>hN t (timeCut_subset n ht)))
  have hLe:multiplierTimeReal k w n ≤ (‖w‖^k)⁻¹:=by
    unfold multiplierTimeReal
    rw [←multiplier_full hk hw]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hI (ae_restrict_of_forall_mem measurableSet_Ioi hN)
      (Eventually.of_forall (timeCut_subset n))) (by positivity)
  unfold harmonicMultiplier
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_nonneg hCut,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),div_eq_mul_inv]
  rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left hLe (abs_nonneg _)

end
end R356.Actual
