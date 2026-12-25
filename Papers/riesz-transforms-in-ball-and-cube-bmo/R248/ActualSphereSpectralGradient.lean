import R248.ActualSpherePotentialCurve
import R248.ActualSphereTauDifferential
namespace R248.Actual
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

lemma sphereHom_fderiv_scale {d l:ℕ} {f:Space d→ℝ} (hf:SphereHom l f) {r:ℝ} (hr:0<r)
    (x q:Space d):fderiv ℝ f (r • x) q=r^l/r*fderiv ℝ f x q :=by
  have hDiff (y:Space d):DifferentiableAt ℝ f y:=hf.smooth.differentiable (by simp) y
  have he:(fun y:Space d=>f (r • y))=(fun y:Space d=>r^l*f y):=funext (hf.scale r hr)
  have hL:=((hDiff (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).fderiv
  change fderiv ℝ (fun y:Space d=>f (r • y)) x = _ at hL
  rw [he,((hDiff x).hasFDerivAt.const_mul (r^l)).fderiv] at hL
  have h:=congrArg (fun L:Space d→L[ℝ]ℝ=>L q) hL
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul] at h
  apply mul_left_cancel₀ hr.ne' 
  rw [←h]
  field_simp [hr.ne']

lemma sphereNormLine_hasDeriv {d:ℕ} {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d) (q:Space d):
    HasDerivAt (fun t:ℝ=>‖ρ • v.1+t • q‖) ⟪v.1,q⟫_ℝ 0 :=by
  have hX:HasDerivAt (fun t:ℝ=>ρ • v.1+t • q) q 0:=by
    simpa using (hasDerivAt_const (0:ℝ) (ρ • v.1)).add ((hasDerivAt_id (0:ℝ)).smul_const q)
  have h0:‖ρ • v.1+(0:ℝ) • q‖=ρ:=by simp [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm v]
  have H:=hX.norm_sq.sqrt (by rw [h0];exact pow_ne_zero 2 hρ.ne')
  convert H using 1
  · funext t
    rw [Real.sqrt_sq (norm_nonneg _)]
  · rw [h0,Real.sqrt_sq hρ.le,zero_smul,add_zero,real_inner_smul_left]
    field_simp [hρ.ne']
    ring

lemma sphereBallPotential_harmonic_arbitrary {d l:ℕ} (hd:3≤d) {f:Space d→ℝ} (hf:SphereHarmonic l f)
    {x:Space d} (hx:0<‖x‖) (hx1:‖x‖<1):
    sphereBallPotential (fun u=>f u.1) x=sphereTau d l ‖x‖*f x/‖x‖^l :=by
  let r:=‖x‖
  let v:UnitSphere d:=⟨r⁻¹ • x,by simp [UnitSphere,r,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']⟩
  have he:r • v.1=x:=by change r • (r⁻¹ • x)=x;rw [smul_smul,mul_inv_cancel₀ hx.ne',one_smul]
  conv_lhs=>rw [←he,sphereBallPotential_pole,spherePotential_harmonic_multiplier hd hx hx1 hf]
  have hh:=hf.1.scale r hx v.1
  rw [he] at hh
  change sphereTau d l r*f v.1=sphereTau d l r*f x/r^l
  rw [hh]
  field_simp [pow_ne_zero l hx.ne']
  ring

lemma sphereHarmonic_affine_deriv {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f)
    {ρ:ℝ} (hρ:0<ρ) (v:UnitSphere d) (q:Space d):
    HasDerivAt (fun t:ℝ=>f (ρ • v.1+t • q))
      (ρ^l/ρ*⟪sphereGradient f v.1,q⟫_ℝ) 0 :=by
  have hX:HasDerivAt (fun t:ℝ=>ρ • v.1+t • q) q 0:=by
    simpa using (hasDerivAt_const (0:ℝ) (ρ • v.1)).add ((hasDerivAt_id (0:ℝ)).smul_const q)
  have hfD:DifferentiableAt ℝ f (ρ • v.1+(0:ℝ) • q):=hf.1.smooth.differentiable (by simp) _
  have h:=hfD.hasFDerivAt.comp_hasDerivAt 0 hX
  rw [zero_smul,add_zero,sphereHom_fderiv_scale hf.1 hρ,sphere_fderiv_inner] at h
  exact h

lemma spherePower_degree_deriv_scale (l:ℕ) {r:ℝ} (hr:0<r):
    (l:ℝ)*r^(l-1)= (l:ℝ)*r^l/r :=by
  cases l with
  | zero=>simp
  | succ l=>
    rw [Nat.succ_sub_one,pow_succ]
    field_simp [hr.ne']
    ring

/-- Genuine spectral derivative identity. Radial and tangent coefficients are
computed from true beta multipliers and actual Euclidean differentiation,
with no assumed basis action. -/
theorem sphereDerivativeKernel_harmonic {d l:ℕ} (hd:3≤d) {f:Space d→ℝ} (hf:SphereHarmonic l f)
    {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (v:UnitSphere d) (q:Space d):
    (∫ u:UnitSphere d,f u.1*⟪q,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d) =
      sphereTauDr d l ρ*f v.1*⟪q,v.1⟫_ℝ+
        sphereTau d l ρ/ρ*⟪q,sphereTangentGradient f v⟫_ℝ :=by
  let r (t:ℝ):ℝ:=‖ρ • v.1+t • q‖
  let X (t:ℝ):Space d:=ρ • v.1+t • q
  have hL:=sphereBallPotential_line_hasDeriv (by omega) hρ.le hρ1
    (hf.1.smooth.continuous.comp continuous_subtype_val) v q
  have hr0:r 0=ρ:=by simp [r,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,sphere_unit_norm]
  have hrc:Continuous r:=by unfold r;fun_prop
  have he:(fun t:ℝ=>sphereBallPotential (fun u=>f u.1) (X t))=ᶠ[𝓝 (0:ℝ)]
      (fun t=>sphereTau d l (r t)*f (X t)/(r t)^l) :=by
    have ha:∀ᶠ t in 𝓝 (0:ℝ),0<r t:=
      (hrc.continuousAt.tendsto.eventually (Ioi_mem_nhds (by rwa [hr0])))
    have hb:∀ᶠ t in 𝓝 (0:ℝ),r t<1:=
      (hrc.continuousAt.tendsto.eventually (Iio_mem_nhds (by rwa [hr0])))
    filter_upwards [ha,hb] with t ht ht1
    exact sphereBallPotential_harmonic_arbitrary hd hf ht ht1
  have hr:=sphereNormLine_hasDeriv hρ v q
  have hr' : HasDerivAt r ⟪v.1,q⟫_ℝ 0:=hr
  have hTau : HasDerivAt (sphereTau d l) (sphereTauDr d l ρ) (r 0):=by rw [hr0];exact sphereTau_hasDeriv (by omega) l hρ hρ1
  have hT:=hTau.comp 0 hr'
  have hF:=sphereHarmonic_affine_deriv hf hρ v q
  have h1:HasDerivAt (fun t=>sphereTau d l (r t)*f (X t))
      (sphereTauDr d l ρ*⟪v.1,q⟫_ℝ *f (X 0)+sphereTau d l (r 0)*(ρ^l/ρ*⟪sphereGradient f v.1,q⟫_ℝ)) 0:=
    hT.mul hF
  have h2:HasDerivAt (fun t=>r t^l) ((l:ℝ)*(r 0)^(l-1)*⟪v.1,q⟫_ℝ) 0:=HasDerivAt.pow l hr'
  have hR:=h1.div h2 (by rw [hr0]; exact pow_ne_zero _ hρ.ne')
  have hEq:=hL.unique (hR.congr_of_eventuallyEq he)
  rw [hr0,show X 0=ρ • v.1 by simp [X],hf.1.scale ρ hρ,spherePower_degree_deriv_scale l hρ] at hEq
  simp only [Function.comp_apply] at hEq
  rw [hEq]
  unfold sphereTangentGradient
  rw [inner_sub_right,real_inner_smul_right,sphereHom_Euler hf.1,real_inner_comm v.1 q,
    real_inner_comm (sphereGradient f v.1) q]
  field_simp [hρ.ne',pow_ne_zero l hρ.ne']
  ring

#print axioms sphereDerivativeKernel_harmonic
end
end R248.Actual
