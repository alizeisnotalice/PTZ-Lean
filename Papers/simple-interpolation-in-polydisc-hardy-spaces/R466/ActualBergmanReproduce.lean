import R466.ActualBergmanSubmean
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

def oneBergmanConj (z w:ℂ):ℂ:=(1-z*(starRingEnd ℂ) w)⁻¹^2

theorem disk_den_ne (z w:ℂ) (hz:‖z‖<1) (hw:‖w‖≤1):1-z*(starRingEnd ℂ) w≠0:=by
  intro h
  have H:=congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,Complex.norm_conj] at H
  nlinarith [norm_nonneg z,norm_nonneg w]

theorem oneBergmanConj_continuousOn (z:ℂ) (hz:‖z‖<1) :
    ContinuousOn (oneBergmanConj z) (closedBall 0 1):=by
  unfold oneBergmanConj
  apply ContinuousOn.pow
  apply ContinuousOn.inv₀
  · exact (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).continuousOn
  · intro w hw
    exact disk_den_ne z w hz (by simpa [dist_zero_right] using hw)

theorem circle_radius_norm (r:ℝ) (hr:0≤r) (ξ:Torus1):
    ‖(↑r:ℂ)*circlePoint ξ‖=r:=by
  rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem torus_circleIntegral (F:ℂ→ℂ) (r:ℝ):
    (∮ z:ℂ in C(0,r),F z)=(2*↑Real.pi*I) * (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*F ((↑r:ℂ)*circlePoint ξ)):=by
  let G:ℝ→ℂ:=fun t=>circleMap 0 r t*F (circleMap 0 r t)
  have hG:(∮ z:ℂ in C(0,r),F z)=I*(∫ t in (0:ℝ)..2*Real.pi,G t):=by
    rw [circleIntegral,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [deriv_circleMap,smul_eq_mul,G]
    ring
  rw [hG]
  have htorus:(∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*F ((↑r:ℂ)*circlePoint ξ))=
      (∫ t in (0:ℝ)..1,G (2*Real.pi*t)):=by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    have He:=AddCircle.integral_preimage 1 (E:=ℂ) 0 (fun ξ:Torus1=>((↑r:ℂ)*circlePoint ξ)*F ((↑r:ℂ)*circlePoint ξ))
    simp only [zero_add,radial_circlePoint_coe] at He
    exact He.symm
  rw [htorus,intervalIntegral.integral_comp_mul_left G (by positivity : (2*Real.pi)≠0),mul_zero,mul_one,Complex.real_smul]
  push_cast
  have hpi':(2*↑Real.pi:ℂ)≠0:=by exact_mod_cast (show 2*Real.pi≠0 by positivity)
  field_simp
  ring

theorem torus_inv_square_zero (r:ℝ) (a:ℂ):
    (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*(((↑r:ℂ)*circlePoint ξ-a)⁻¹)^2)=0:=by
  have H:=circleIntegral.integral_sub_zpow_of_ne (n:=(-2:ℤ)) (by decide) (0:ℂ) a r
  rw [torus_circleIntegral] at H
  have H':(2*↑Real.pi*I:ℂ)≠0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have H0: (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*(((↑r:ℂ)*circlePoint ξ-a)^(-2:ℤ)))=0:=(mul_eq_zero.mp H).resolve_left H'
  convert H0 using 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [show (-2:ℤ)=-(2:ℤ) by norm_num,zpow_neg]
  change _=↑r*circlePoint ξ*(((↑r*circlePoint ξ-a)^ (2:ℕ))⁻¹)
  rw [inv_pow]

/-- Cauchy derivative receiver at arbitrary interior point, via the genuinely
holomorphic removable difference quotient and the exact zero contour integral. -/
theorem torus_cauchy_derivative (F:ℂ→ℂ) (r:ℝ) (hr:0<r) (a:ℂ) (ha:‖a‖<r)
    (hF:DifferentiableOn ℂ F (closedBall 0 r)):
    (∫ ξ:Torus1,((↑r:ℂ)*circlePoint ξ)*(((↑r:ℂ)*circlePoint ξ-a)⁻¹)^2*F ((↑r:ℂ)*circlePoint ξ))=deriv F a:=by
  let w:=fun ξ:Torus1=>(↑r:ℂ)*circlePoint ξ
  have hw:Continuous w:=continuous_const.mul circlePoint_continuous
  have hwa:∀ ξ,w ξ≠a:=fun ξ h=>by
    have hnorm:=congrArg norm h
    rw [circle_radius_norm r hr.le] at hnorm
    linarith
  have hFa:DifferentiableOn ℂ (dslope F a) (closedBall 0 r):=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem (by simpa [dist_zero_right] using ha))).mpr hF
  have H:=actual_cauchy_torus (dslope F a) r hr a ha hFa
  rw [dslope_same] at H
  have hK:Continuous (fun ξ=>w ξ*(w ξ-a)⁻¹^2):=
    hw.mul (((hw.sub continuous_const).inv₀ (fun ξ=>sub_ne_zero.mpr (hwa ξ))).pow 2)
  have hFw:Continuous (fun ξ=>F (w ξ)):=hF.continuousOn.comp_continuous hw (fun ξ=>by
    change dist (w ξ) 0≤r
    rw [dist_zero_right]
    change ‖(↑r:ℂ)*circlePoint ξ‖≤r
    rw [circle_radius_norm r hr.le])
  have hEq:(∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹*(dslope F a) (w ξ))=
      (∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹^2*F (w ξ))-(∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹^2*F a):=by
    rw [←integral_sub (continuous_torus_integrable _ (hK.mul hFw)) (continuous_torus_integrable _ (hK.mul continuous_const))]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [dslope_of_ne _ (hwa ξ),slope_def_field]
    ring
  change (∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹*(dslope F a) (w ξ))=deriv F a at H
  rw [hEq,integral_mul_const,show (∫ ξ:Torus1,w ξ*(w ξ-a)⁻¹^2)=0 from torus_inv_square_zero r a,zero_mul,sub_zero] at H
  exact H

theorem bergman_angular_derivative (f:ℂ→ℂ) (r:ℝ) (hr:0<r) (hr1:r≤1)
    (z:ℂ) (hz:‖z‖<1) (hf:DifferentiableOn ℂ f (closedBall 0 r)):
    (∫ ξ:Torus1,oneBergmanConj z ((↑r:ℂ)*circlePoint ξ)*f ((↑r:ℂ)*circlePoint ξ)) =
      deriv (fun w:ℂ=>w*f w) ((↑(r^2):ℂ)*z):=by
  let a:ℂ:=(↑(r^2):ℂ)*z
  have ha:‖a‖<r:=by
    unfold a
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
    nlinarith [norm_nonneg z,mul_lt_mul_of_pos_left hz (sq_pos_of_pos hr)]
  have H:=torus_cauchy_derivative (fun w=>w*f w) r hr a ha (differentiableOn_id.mul hf)
  rw [←H]
  apply integral_congr_ae
  filter_upwards with ξ
  let w:ℂ:=(↑r:ℂ)*circlePoint ξ
  have hw:‖w‖=r:=circle_radius_norm r hr.le ξ
  have hw0:w≠0:=norm_ne_zero_iff.mp (by rw [hw]; exact hr.ne')
  have hadd:w*(starRingEnd ℂ) w=(↑(r^2):ℂ):=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
  have hn:w-a≠0:=by intro h; have H:=congrArg norm (sub_eq_zero.mp h); rw [hw] at H;linarith
  have hden:1-z*(starRingEnd ℂ) w≠0:=disk_den_ne z w hz (hw.trans_le hr1)
  have he: w*(1-z*(starRingEnd ℂ) w)=w-a:=by
    dsimp [a]
    calc
      _=w-z*(w*(starRingEnd ℂ) w):=by ring
      _=_:=by rw [hadd];ring
  change oneBergmanConj z w*f w=w*(w-a)⁻¹^2*(w*f w)
  unfold oneBergmanConj
  field_simp [hden,hn]
  rw [←he]
  ring

/-- True interior closed-disk Bergman reproducing formula with exact mass R². -/
theorem actual_bergman_radius (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (hR1:R<1)
    (z:ℂ) (hz:‖z‖<1) (hf:DifferentiableOn ℂ f (ball 0 1)):
    (∫ w in closedBall 0 R,oneBergmanConj z w*f w ∂areaMeasure) =
      (↑(R^2):ℂ)*f ((↑(R^2):ℂ)*z) := by
  have hfc:ContinuousOn f (closedBall 0 R):=hf.continuousOn.mono (fun w hw=>by
    exact lt_of_le_of_lt hw hR1)
  have hkc:ContinuousOn (oneBergmanConj z) (closedBall 0 R):=
    (oneBergmanConj_continuousOn z hz).mono (closedBall_subset_closedBall hR1.le)
  rw [disk_polar_integral _ R hR (hkc.mul hfc)]
  let G:ℂ→ℂ:=fun w=>w*f w
  let H:ℝ→ℂ:=fun t=>(↑(t^2):ℂ)*f ((↑(t^2):ℂ)*z)
  let D:ℝ→ℂ:=fun t=>(↑(2*t):ℂ)*deriv G ((↑(t^2):ℂ)*z)
  have hD:∀ t∈Icc (0:ℝ) R,HasDerivAt H (D t) t:=by
    intro t ht
    have ha:‖(↑(t^2):ℂ)*z‖<1:=by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
      nlinarith [norm_nonneg z,ht.1,ht.2]
    have hfa := hf.differentiableAt (isOpen_ball.mem_nhds (show (↑(t^2):ℂ)*z∈ball 0 1 by simpa [dist_zero_right] using ha))
    have hG : HasDerivAt f (deriv f ((↑t:ℂ)^2*z)) ((↑t:ℂ)^2*z) := by exact_mod_cast hfa.hasDerivAt
    have htD := ((hasDerivAt_id (↑t:ℂ)).pow 2)
    have hs := htD.mul_const z
    have hcomp := hG.comp (↑t:ℂ) hs
    have hfinal := (htD.mul hcomp).comp_ofReal
    have hGderiv : deriv G ((↑(t^2):ℂ)*z)= f ((↑(t^2):ℂ)*z)+(↑(t^2):ℂ)*z*deriv f ((↑(t^2):ℂ)*z):=by
      have hh := (hasDerivAt_id ((↑(t^2):ℂ)*z)).mul hfa.hasDerivAt
      simpa [G] using hh.deriv
    convert hfinal using 1
    · funext y
      simp [H]
    · dsimp [D]
      rw [hGderiv]
      simp only [id_eq,Function.comp_apply,show (2-1:ℕ)=1 by norm_num, pow_one,mul_one]
      push_cast
      ring
  have hDc:ContinuousOn D (Icc 0 R):=by
    have hGdiff : DifferentiableOn ℂ G (ball 0 1):=differentiableOn_id.mul hf
    have hderiv : ContinuousOn (deriv G) (ball 0 1):=(hGdiff.deriv isOpen_ball).continuousOn
    apply ContinuousOn.mul (by fun_prop)
    apply hderiv.comp (by fun_prop)
    intro t ht
    change dist ((↑(t^2):ℂ)*z) 0<1
    rw [dist_zero_right]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    nlinarith [norm_nonneg z,ht.1,ht.2]
  have hInt:IntervalIntegrable D volume 0 R:= (show ContinuousOn D (uIcc 0 R) by rwa [uIcc_of_le hR.le]).intervalIntegrable
  have hFund:=intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le hR.le]; exact hD) hInt
  rw [intervalIntegral.integral_of_le hR.le,←restrict_Ioo_eq_restrict_Ioc] at hFund
  have heq:(∫ r in Ioo (0:ℝ) R,(2*r) • ∫ ξ:Torus1,oneBergmanConj z ((↑r:ℂ)*circlePoint ξ)*f ((↑r:ℂ)*circlePoint ξ))=
      (∫ r in Ioo (0:ℝ) R,D r):=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have hfr : DifferentiableOn ℂ f (closedBall 0 r):=hf.mono (fun w hw=>lt_of_le_of_lt hw (lt_trans hr.2 hR1))
    dsimp only
    rw [bergman_angular_derivative f r hr.1 (hr.2.trans hR1).le z hz hfr]
    rfl
  rw [heq,hFund]
  simp [H]
end
end R466
