import R366.ActualDensityRegimes
namespace R366
open Set Filter Complex MeasureTheory Metric
open scoped Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

def momentEnvelope (n:ℕ)(t:ℝ):ℝ:=|t|^n*Real.exp (-Real.pi*t^2/2)
lemma momentEnvelope_nonneg (n:ℕ)(t:ℝ):0 ≤ momentEnvelope n t:=by unfold momentEnvelope;positivity
lemma momentEnvelope_memLp (n:ℕ):MemLp (momentEnvelope n) 2 volume:=by
  apply (memLp_two_iff_integrable_sq_norm (by unfold momentEnvelope;fun_prop)).mpr
  have hi:=integrable_rpow_mul_exp_neg_mul_sq Real.pi_pos (s:=2*(n:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) n] : -1<2*(n:ℝ))
  have he:(fun t:ℝ=>‖momentEnvelope n t‖^2)=fun t=>|t|^(2*(n:ℝ))*Real.exp (-Real.pi*t^2):=by
    funext t
    rw [Real.norm_of_nonneg (momentEnvelope_nonneg n t)]
    unfold momentEnvelope
    rw [mul_pow,←pow_mul,←Real.exp_nat_mul,←Real.rpow_natCast]
    congr 1
    · congr 1;push_cast;ring
    · congr 1;push_cast;ring
  rw [he]
  convert hi using 1
  funext t
  rw [show (2*(n:ℝ))=((2*n:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast,Real.rpow_natCast,pow_mul,pow_mul,sq_abs]

def momentKernel (n:ℕ)(z:ℂ)(t:ℝ):ℂ:=(t:ℂ)^n*cexp (-Real.pi*(t:ℂ)^2+2*Real.pi*(t:ℂ)*z)
lemma momentKernel_cont (n:ℕ)(z:ℂ):Continuous (momentKernel n z):=by unfold momentKernel;fun_prop
lemma momentKernel_norm_bound (n:ℕ){z:ℂ}{R:ℝ}(hR:‖z‖≤R)(t:ℝ):
    ‖momentKernel n z t‖≤Real.exp (2*Real.pi*R^2)*momentEnvelope n t:=by
  unfold momentKernel momentEnvelope
  rw [norm_mul,norm_pow,Complex.norm_real,Complex.norm_exp]
  rw [mul_left_comm]
  rw [←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
  apply Real.exp_le_exp.mpr
  have hR0:0≤R:=(norm_nonneg _).trans hR
  have hz:|z.re|≤R:=(Complex.abs_re_le_norm z).trans hR
  have Ht:t*z.re≤ |t| * R:=by calc
    _ ≤ |t*z.re| :=le_abs_self _
    _ = |t| * |z.re| :=abs_mul _ _
    _≤_:=mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have hs:2*R* |t|≤ t^2/2+2*R^2:=by nlinarith [sq_nonneg (|t| -2*R),sq_abs t]
  simp [mul_re,mul_im,add_re,←Complex.ofReal_pow]
  nlinarith [mul_le_mul_of_nonneg_left Ht Real.pi_pos.le,mul_le_mul_of_nonneg_left hs Real.pi_pos.le]

lemma momentKernel_memLp (n:ℕ)(z:ℂ):MemLp (momentKernel n z) 2 volume:=by
  have H:MemLp (fun t:ℝ=>Real.exp (2*Real.pi*‖z‖^2)*momentEnvelope n t) 2 volume:=(momentEnvelope_memLp n).const_mul _
  exact H.mono' (momentKernel_cont n z).aestronglyMeasurable (Eventually.of_forall (momentKernel_norm_bound n le_rfl))

def gaussianMoment (f:SignalL2)(n:ℕ)(z:ℂ):ℂ:=∫ t:ℝ,momentKernel n z t*f t
lemma gaussianMoment_integrable (f:SignalL2)(n:ℕ)(z:ℂ):
    Integrable (fun t:ℝ=>momentKernel n z t*f t):=
  (momentKernel_memLp n z).integrable_mul (Lp.memLp f)

lemma gaussianMoment_bound_integrable (f:SignalL2)(n:ℕ)(R:ℝ):
    Integrable (fun t:ℝ=>(2*Real.pi*Real.exp (2*Real.pi*R^2))*(momentEnvelope (n+1) t*‖f t‖)):=by
  exact ((momentEnvelope_memLp (n+1)).integrable_mul (Lp.memLp f).norm).const_mul _

/-- Actual differentiation under the integral for all L² signals and
all Gaussian polynomial moments. -/
theorem gaussianMoment_deriv (f:SignalL2)(n:ℕ)(z:ℂ):
    HasDerivAt (gaussianMoment f n) (2*Real.pi*gaussianMoment f (n+1) z) z:=by
  let R:=‖z‖+1
  let F(w:ℂ)(t:ℝ):ℂ:=momentKernel n w t*f t
  let D(w:ℂ)(t:ℝ):ℂ:=2*Real.pi*momentKernel (n+1) w t*f t
  let B(t:ℝ):ℝ:=(2*Real.pi*Real.exp (2*Real.pi*R^2))*(momentEnvelope (n+1) t*‖f t‖)
  have hFm:∀ᶠ w in 𝓝 z,AEStronglyMeasurable (F w) volume:=
    Eventually.of_forall (fun w=>(gaussianMoment_integrable f n w).aestronglyMeasurable)
  have hDm:AEStronglyMeasurable (D z) volume:=by
    have H:Integrable (fun t:ℝ=>(2*Real.pi:ℂ)*(momentKernel (n+1) z t*f t)):=(gaussianMoment_integrable f (n+1) z).const_mul _
    simpa [D,mul_assoc] using H.aestronglyMeasurable
  have hBound:∀ᵐ t:ℝ ∂volume, ∀w∈ball z 1,‖D w t‖≤B t:=by
    apply Eventually.of_forall
    intro t w hw
    have hwN:‖w‖≤R:=by
      have h:=norm_add_le (w-z) z
      rw [sub_add_cancel] at h
      have hdist:‖w-z‖<1:=by simpa [mem_ball,dist_eq_norm] using hw
      dsimp[R];linarith
    have H:=momentKernel_norm_bound (n+1) hwN t
    unfold D B
    rw [norm_mul,norm_mul,show ‖(2*Real.pi:ℂ)‖=2*Real.pi by rw[←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_of_nonneg];positivity]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by positivity)) (norm_nonneg _)).trans_eq (by ring)
  have hD:∀ᵐ t:ℝ ∂volume,∀w∈ball z 1,HasDerivAt (fun u=>F u t) (D w t) w:=by
    apply Eventually.of_forall
    intro t w hw
    have H:HasDerivAt (fun u:ℂ=>-Real.pi*(t:ℂ)^2+2*Real.pi*(t:ℂ)*u) (2*Real.pi*(t:ℂ)) w:=by
      simpa using ((hasDerivAt_id w).const_mul (2*Real.pi*(t:ℂ))).const_add (-Real.pi*(t:ℂ)^2)
    have hd:=((H.cexp.const_mul ((t:ℂ)^n)).mul_const (f t))
    convert hd using 1
    · dsimp[D,momentKernel]
      rw [pow_succ]
      ring
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε_pos:=zero_lt_one) hFm
    (gaussianMoment_integrable f n z) hDm hBound (gaussianMoment_bound_integrable f n R) hD
  have hEq:(∫ t:ℝ,D z t)=2*Real.pi*gaussianMoment f (n+1) z:=by
    unfold gaussianMoment
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t=>by dsimp[D];ring)
  rw [hEq] at H
  exact H.2

lemma gaussianMoment_entire (f:SignalL2)(n:ℕ):Differentiable ℂ (gaussianMoment f n):=
  fun z=>(gaussianMoment_deriv f n z).differentiableAt

end
end R366
