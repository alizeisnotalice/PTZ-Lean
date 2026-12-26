import R356.ActualTimeKernel
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2400000

def kernelScalar {d:ℕ} (k:ℕ) (f:Space d→ℝ) (x:Space d):ℂ:=
  (R356.kernelConst d k*f x/‖x‖^(d+k):ℝ)

def timeReal {d:ℕ} (k:ℕ) (f:Space d→ℝ) (n:ℕ) (x:Space d):ℝ:=
  (f x)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))*
    (∫ t in timeCut n,t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t))

lemma timeKernel_real {d:ℕ} (k:ℕ) (f:Space d→ℝ) (n:ℕ) (x:Space d):
    timeKernel k f n x=(timeReal k f n x:ℂ):=by
  unfold timeKernel timeReal
  rw [←integral_const_mul]
  have he:(fun t:ℝ=>timeCore k f t x)=fun t=>((f x/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))*
      (t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t)) :ℝ):ℂ):=by
    funext t
    unfold timeCore timeWeight timeGaussian
    push_cast
    rw [show -(t:ℂ)*(‖x‖:ℂ)^2= -((‖x‖:ℂ)^2)*(t:ℂ) by ring]
    ring
  rw [he,integral_complex_ofReal]

lemma harmonic_zero_at_origin {d k:ℕ} (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f):f 0=0:=by
  have H:=hf.scale 2 (by norm_num) 0
  rw [smul_zero] at H
  have h:1<(2:ℝ)^k:=one_lt_pow₀ (by norm_num) hk.ne'
  nlinarith

lemma timeKernel_full_eq {d k:ℕ} (hd:0<d) (hk:0<k) (f:Space d→ℝ) {x:Space d} (hx:x≠0):
    ((f x)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2)) *
      (∫ t in Ioi (0:ℝ),t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t)):ℝ)=
      R356.kernelConst d k*f x/‖x‖^(d+k):=by
  have hR:0<‖x‖:=norm_pos_iff.mpr hx
  rw [gamma_kernel_integral (a:=((d:ℝ)+k)/2) (q:=‖x‖^2) (by positivity) (by positivity)]
  unfold R356.kernelConst
  rw [←Real.rpow_natCast,←Real.rpow_mul hR.le]
  push_cast
  rw [show (2:ℝ)*(-(((d:ℝ)+k)/2))= -((d:ℝ)+k) by ring,
    Real.rpow_neg hR.le,←Nat.cast_add,Real.rpow_natCast]
  push_cast
  ring

theorem timeKernel_tendsto {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f) (x:Space d):
    Tendsto (fun n=>timeKernel k f n x) atTop (𝓝 (kernelScalar k f x)):=by
  by_cases hx:x=0
  · subst x
    simp_rw [timeKernel_real,timeReal,harmonic_zero_at_origin hk hf,zero_div,zero_mul,Complex.ofReal_zero]
    simpa [kernelScalar,harmonic_zero_at_origin hk hf] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0))
  · simp_rw [timeKernel_real,timeReal]
    have h:=timeCut_tendsto_integral (gamma_kernel_integrable (a:=((d:ℝ)+k)/2) (q:=‖x‖^2) (by positivity) (pow_pos (norm_pos_iff.mpr hx) 2))
    have hT:=h.const_mul (f x/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2)))
    rw [timeKernel_full_eq hd hk f hx] at hT
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hT

theorem timeKernel_norm_le {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f)
    (n:ℕ) (x:Space d):‖timeKernel k f n x‖≤‖kernelScalar k f x‖:=by
  rw [timeKernel_real,Complex.norm_real,Real.norm_eq_abs]
  by_cases hx:x=0
  · subst x
    simp [timeReal,kernelScalar,harmonic_zero_at_origin hk hf]
  have hR:0<‖x‖:=norm_pos_iff.mpr hx
  have hI:=gamma_kernel_integrable (a:=((d:ℝ)+k)/2) (q:=‖x‖^2) (by positivity) (by positivity)
  have hN:∀ t∈Ioi (0:ℝ),0≤t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t):=by
    intro t ht;exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have hCut:0≤∫ t in timeCut n,t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t):=
    setIntegral_nonneg (timeCut_measurable n) (fun t ht=>hN t (timeCut_subset n ht))
  have hFull:0≤∫ t in Ioi (0:ℝ),t^(((d:ℝ)+k)/2-1)*Real.exp (-‖x‖^2*t):=
    setIntegral_nonneg measurableSet_Ioi hN
  have hLe:=setIntegral_mono_set hI (ae_restrict_of_forall_mem measurableSet_Ioi hN)
    (Eventually.of_forall (timeCut_subset n))
  rw [kernelScalar,Complex.norm_real,Real.norm_eq_abs,←timeKernel_full_eq hd hk f hx,timeReal,abs_mul,abs_mul,
    abs_of_nonneg hCut,abs_of_nonneg hFull]
  exact mul_le_mul_of_nonneg_left hLe (abs_nonneg _)

end
end R356.Actual
