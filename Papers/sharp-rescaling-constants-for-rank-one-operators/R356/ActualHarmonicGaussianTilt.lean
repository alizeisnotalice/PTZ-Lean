import R356.ActualRadialIntegration
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def tiltedIntegrand {d:ℕ} (f:Space d→ℝ) (t:ℝ) (w:Space d) (z:ℂ) (x:Space d):ℂ:=
  (f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2+z*(⟪w,x⟫_ℝ:ℂ))

def tiltedGaussian {d:ℕ} (f:Space d→ℝ) (t:ℝ) (w:Space d) (z:ℂ):ℂ:=
  ∫ x,tiltedIntegrand f t w z x

lemma tilted_exp_bound {d:ℕ} {t R:ℝ} (ht:0<t) (hR:0≤R) (w x:Space d) {z:ℂ} (hz:‖z‖≤R):
    ‖Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2+z*(⟪w,x⟫_ℝ:ℂ))‖≤
      Real.exp ((R*‖w‖)^2/(2*t))*Real.exp (-(t/2)*‖x‖^2):=by
  rw [Complex.norm_exp,←Real.exp_add,Real.exp_le_exp]
  have hi:|⟪w,x⟫_ℝ|≤‖w‖*‖x‖:=abs_real_inner_le_norm _ _
  have hzr:|z.re|≤‖z‖:=Complex.abs_re_le_norm z
  have hp:z.re*⟪w,x⟫_ℝ≤R*‖w‖*‖x‖:=calc
    _≤|z.re*⟪w,x⟫_ℝ|:=le_abs_self _
    _=|z.re| * |⟪w,x⟫_ℝ|:=abs_mul _ _
    _≤R*(‖w‖*‖x‖):=mul_le_mul (hzr.trans hz) hi (abs_nonneg _) hR
    _=_:=by ring
  have hYoung:R*‖w‖*‖x‖≤(R*‖w‖)^2/(2*t)+(t/2)*‖x‖^2:=by
    have hE:R*‖w‖*‖x‖-(t/2)*‖x‖^2≤(R*‖w‖)^2/(2*t):=by
      apply (le_div_iff₀ (show 0<2*t by positivity)).mpr
      nlinarith [sq_nonneg (R*‖w‖-t*‖x‖)]
    linarith
  rw [show -(t:ℂ)*(‖x‖:ℂ)^2=(((-t)*‖x‖^2:ℝ):ℂ) by push_cast;ring,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linarith

lemma tilted_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f)
    {t:ℝ} (ht:0<t) (w:Space d) (z:ℂ):
    Integrable (tiltedIntegrand f t w z):=by
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  have hI:Integrable (fun x:Space d=>
      C*Real.exp ((‖z‖*‖w‖)^2/(2*t))*(‖x‖^k*Real.exp (-(t/2)*‖x‖^2))):=
    (gaussian_radial_integrable hd k (by positivity)).const_mul _
  apply hI.mono'
  · unfold tiltedIntegrand
    have hF:=Complex.continuous_ofReal.comp hf.smooth.continuous
    exact (hF.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    unfold tiltedIntegrand
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _≤(C*‖x‖^k)*(Real.exp ((‖z‖*‖w‖)^2/(2*t))*Real.exp (-(t/2)*‖x‖^2)):=
        mul_le_mul (hB x) (tilted_exp_bound ht (norm_nonneg z) w x le_rfl) (norm_nonneg _) (by positivity)
      _=_:=by ring

theorem tilted_differentiable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f)
    {t:ℝ} (ht:0<t) (w:Space d):Differentiable ℂ (tiltedGaussian f t w):=by
  intro z
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  let R:=‖z‖+1
  let G:=fun z':ℂ=>fun x:Space d=>tiltedIntegrand f t w z' x*(⟪w,x⟫_ℝ:ℂ)
  let B:=fun x:Space d=>C*‖w‖*Real.exp ((R*‖w‖)^2/(2*t))*(‖x‖^(k+1)*Real.exp (-(t/2)*‖x‖^2))
  have hBInt:Integrable B:=(gaussian_radial_integrable hd (k+1) (by positivity)).const_mul _
  have hM (z':ℂ):Continuous (tiltedIntegrand f t w z'):=by
    unfold tiltedIntegrand
    exact (Complex.continuous_ofReal.comp hf.smooth.continuous).mul (by fun_prop)
  have hG (z':ℂ):Continuous (G z'):= (hM z').mul (by fun_prop)
  have hD (x:Space d) (z':ℂ):HasDerivAt (fun z''=>tiltedIntegrand f t w z'' x) (G z' x) z':=by
    unfold G tiltedIntegrand
    have h:HasDerivAt (fun q:ℂ=> -(t:ℂ)*(‖x‖:ℂ)^2+q*(⟪w,x⟫_ℝ:ℂ)) (⟪w,x⟫_ℝ:ℂ) z':=by
      simpa using ((hasDerivAt_id z').mul_const (⟪w,x⟫_ℝ:ℂ)).const_add (-(t:ℂ)*(‖x‖:ℂ)^2)
    convert (h.cexp.const_mul (f x:ℂ)) using 1
    ring
  have hBd (x:Space d) (z':ℂ) (hz':z'∈ball z 1):‖G z' x‖≤B x:=by
    have hzR:‖z'‖≤R:=by
      have h' := norm_add_le (z'-z) z
      have h'' : ‖z'-z‖<1:=by simpa [mem_ball,dist_eq_norm] using hz'
      unfold R
      simp at h'
      linarith
    unfold G tiltedIntegrand B
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _≤(C*‖x‖^k)*(Real.exp ((R*‖w‖)^2/(2*t))*Real.exp (-(t/2)*‖x‖^2))*(‖w‖*‖x‖):=
        mul_le_mul (mul_le_mul (hB x) (tilted_exp_bound ht (by unfold R;positivity) w x hzR) (norm_nonneg _) (by positivity))
          (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _=_:=by rw [pow_succ];ring
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=tiltedIntegrand f t w) (F':=G) (x₀:=z) (bound:=B) (ε:=1) zero_lt_one
    (Eventually.of_forall (fun z'=>(hM z').aestronglyMeasurable)) (tilted_integrable hd hf ht w z)
    (hG z).aestronglyMeasurable (Eventually.of_forall hBd) hBInt
    (Eventually.of_forall (fun x z' _=>hD x z'))
  exact H.2.differentiableAt

end
end R356.Actual
