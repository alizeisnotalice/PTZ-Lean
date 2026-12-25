import R210.RadialPolar
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

lemma radial_inverse_formula (u:ℝ→ℂ)(hu:Measurable u)(hI:Integrable (fun x:Plane=>u ‖x‖))(x:Plane):
    𝓕⁻ (fun y:Plane=>u ‖y‖) x=(bk:ℂ)*(∫s in Ioi (0:ℝ),(s:ℂ)*u s*bessel0 (s*‖x‖)):=by
  let β:=Complex.arg (Complex.orthonormalBasisOneI.repr.symm x)
  let f:=fun y:Plane=>Complex.exp ((↑(bk*inner ℝ y x):ℂ)*Complex.I)*u ‖y‖
  let g:=fun p:ℝ×ℝ=>(p.1:ℂ)*u p.1*angularExp (p.1*‖x‖) (p.2-β)
  let D:=Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hD:MeasurableSet D:=measurableSet_Ioi.prod measurableSet_Ioo
  have hg:Measurable g:=by unfold g angularExp;fun_prop
  have hEq:EqOn (fun p:ℝ×ℝ=>p.1 • f (polarPlane p.1 p.2)) g D:=by
    intro p hp
    have hP:0<p.1:=hp.1
    change p.1 • f (polarPlane p.1 p.2)=g p
    unfold f g angularExp
    rw [polarPlane_norm,abs_of_pos hP,polarPlane_inner,Complex.real_smul]
    change (↑p.1:ℂ)*(Complex.exp (↑(bk*(p.1*‖x‖*Real.cos (p.2-β)))*Complex.I)*u p.1)=_
    rw [show bk*(p.1*‖x‖*Real.cos (p.2-β))=bk*(p.1*‖x‖)*Real.cos (p.2-β) by ring]
    ring
  have hgi:IntegrableOn g D volume:=by
    refine ⟨hg.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he:∀ᵐp:ℝ×ℝ∂volume,p∈D→ENNReal.ofReal ‖g p‖=
      ENNReal.ofReal p.1*ENNReal.ofReal ‖u ‖polarPlane p.1 p.2‖‖:=Eventually.of_forall (fun p hp=>by
      have hP:0<p.1:=hp.1
      unfold g angularExp
      rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I, mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hP,
        polarPlane_norm,abs_of_pos hP,ENNReal.ofReal_mul hP.le])
    rw [setLIntegral_congr_fun hD he]
    unfold D
    rw [plane_lintegral_polar (fun z:Plane=>ENNReal.ofReal ‖u ‖z‖‖)]
    exact (hasFiniteIntegral_iff_norm _).mp hI.hasFiniteIntegral
  have hInv:𝓕⁻ (fun y:Plane=>u ‖y‖) x=∫y,f y:=by
    rw [Real.fourierIntegralInv_eq']
    rfl
  rw [hInv,←plane_integral_polar f]
  change (∫p in D,p.1 • f (polarPlane p.1 p.2))=_
  rw [setIntegral_congr_fun hD hEq]
  change (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,g p ∂((volume:Measure ℝ).prod volume))=_
  rw [setIntegral_prod g hgi]
  have he(s:ℝ):(∫θ in Ioo (-Real.pi) Real.pi,g (s,θ))=(bk:ℂ)*((s:ℂ)*u s*bessel0 (s*‖x‖)):=by
    change (∫θ in Ioo (-Real.pi) Real.pi,(s:ℂ)*u s*angularExp (s*‖x‖) (θ-β))=_
    rw [integral_const_mul,angular_shift_integral,Complex.ofReal_mul]
    ring
  simp_rw [he,integral_const_mul]

lemma radial_forward_formula (u:ℝ→ℂ)(hu:Measurable u)(hI:Integrable (fun x:Plane=>u ‖x‖))(x:Plane):
    𝓕 (fun y:Plane=>u ‖y‖) x=(bk:ℂ)*(∫s in Ioi (0:ℝ),(s:ℂ)*u s*bessel0 (s*‖x‖)):=by
  rw [←neg_neg x,←Real.fourierIntegralInv_eq_fourierIntegral_neg,radial_inverse_formula u hu hI,norm_neg]
  simp

/-- Actual finite-radius radial disc kernel from the proved angular
ODE and the Wronskian, with no abstract Hankel-operator assumption. -/
theorem radial_disk_Wronskian {r s:ℝ}(hr:0<r)(hs:0<s)(hrs:r<s):
    bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t)=
      bk*(s*bessel1 s*bessel0 r-r*bessel1 r*bessel0 s)/(s^2-r^2):=by
  let u:=fun t:ℝ=>bessel0 (r*t)
  let v:=fun t:ℝ=>bessel0 (s*t)
  let up:=fun t:ℝ=> -bk*r*bessel1 (r*t)
  let vp:=fun t:ℝ=> -bk*s*bessel1 (s*t)
  let W:=fun t:ℝ=>t*(up t*v t-u t*vp t)
  have hD:∀t∈Ioo (0:ℝ) 1,HasDerivAt W (bk^2*(s^2-r^2)*(u t*v t*t)) t:=by
    intro t ht
    have ht0:0<t:=ht.1
    have hu:HasDerivAt u (up t) t:=by
      have H:=(bessel0_deriv (r*t)).comp t ((hasDerivAt_id t).const_mul r)
      convert H using 1 <;> simp only [u,up,Function.comp_def,id_eq,mul_one] <;> ring
    have hv:HasDerivAt v (vp t) t:=by
      have H:=(bessel0_deriv (s*t)).comp t ((hasDerivAt_id t).const_mul s)
      convert H using 1 <;> simp only [v,vp,Function.comp_def,id_eq,mul_one] <;> ring
    have hup:HasDerivAt up (-(bk*r)^2*u t-up t/t) t:=by
      have H:=((bessel1_deriv_ode (mul_pos hr ht0)).comp t ((hasDerivAt_id t).const_mul r)).const_mul (-bk*r)
      convert H using 1
      unfold u up
      field_simp [hr.ne',ht0.ne']
      ring
    have hvp:HasDerivAt vp (-(bk*s)^2*v t-vp t/t) t:=by
      have H:=((bessel1_deriv_ode (mul_pos hs ht0)).comp t ((hasDerivAt_id t).const_mul s)).const_mul (-bk*s)
      convert H using 1
      unfold v vp
      field_simp [hs.ne',ht0.ne']
      ring
    convert (hasDerivAt_id t).mul ((hup.mul hv).sub (hu.mul hvp)) using 1
    simp only [id_eq,one_mul]
    field_simp [ht0.ne']
    ring
  have huC:Continuous u:=bessel0_continuous.comp (continuous_const.mul continuous_id)
  have hvC:Continuous v:=bessel0_continuous.comp (continuous_const.mul continuous_id)
  have hupC:Continuous up:=continuous_const.mul (bessel1_continuous.comp (continuous_const.mul continuous_id))
  have hvpC:Continuous vp:=continuous_const.mul (bessel1_continuous.comp (continuous_const.mul continuous_id))
  have hW:Continuous W:=continuous_id.mul ((hupC.mul hvC).sub (huC.mul hvpC))
  have hI:IntervalIntegrable (fun t=>bk^2*(s^2-r^2)*(u t*v t*t)) volume 0 1:=
    (continuous_const.mul ((huC.mul hvC).mul continuous_id)).intervalIntegrable _ _
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num:0≤(1:ℝ)) hW.continuousOn hD hI
  rw [intervalIntegral.integral_const_mul] at H
  have h0:W 0=0:=by simp [W]
  have h1:W 1=bk*(s*bessel1 s*bessel0 r-r*bessel1 r*bessel0 s):=by unfold W u v up vp;simp;ring
  rw [h0,h1,sub_zero] at H
  apply (eq_div_iff (by nlinarith [mul_pos (show 0<s-r by linarith) (show 0<s+r by positivity)]:s^2-r^2≠0)).mpr
  change bk^2*(∫t in (0:ℝ)..1,u t*v t*t)*(s^2-r^2)=_
  rw [mul_right_comm]
  exact H
end
end R210.Actual
