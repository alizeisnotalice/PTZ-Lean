import R210.ActualDiskError
import R210.RadialBesselODE
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2300000

def polarPlane (s θ:ℝ):Plane:=Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm (s,θ))
lemma polarPlane_coord0 (s θ:ℝ):polarPlane s θ 0=s*Real.cos θ:=by simp [polarPlane,Complex.polarCoord_symm_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
lemma polarPlane_coord1 (s θ:ℝ):polarPlane s θ 1=s*Real.sin θ:=by simp [polarPlane,Complex.polarCoord_symm_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
lemma polarPlane_norm (s θ:ℝ):‖polarPlane s θ‖=|s|:=by
  unfold polarPlane
  rw [LinearIsometryEquiv.norm_map,Complex.norm_polarCoord_symm]
lemma polarPlane_cont:Continuous (fun p:ℝ×ℝ=>polarPlane p.1 p.2):=by
  have he:(fun p:ℝ×ℝ=>polarPlane p.1 p.2)=fun p=>Complex.orthonormalBasisOneI.repr
    ((p.1:ℂ)*(Real.cos p.2+Real.sin p.2*Complex.I)):=by
    funext p
    simp [polarPlane,Complex.polarCoord_symm_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  rw [he]
  fun_prop

lemma plane_integral_polar {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (f:Plane→E):
    (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,p.1 • f (polarPlane p.1 p.2))=∫x,f x:=by
  rw [←Complex.polarCoord_target,←(Complex.orthonormalBasisOneI.repr.measurePreserving.integral_comp
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding f),←Complex.integral_comp_polarCoord_symm]
  rfl

lemma plane_lintegral_polar (f:Plane→ℝ≥0∞):
    (∫⁻p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,ENNReal.ofReal p.1*f (polarPlane p.1 p.2))=∫⁻x,f x:=by
  rw [←Complex.polarCoord_target,←(Complex.orthonormalBasisOneI.repr.measurePreserving.lintegral_comp_emb
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding f),←Complex.lintegral_comp_polarCoord_symm]
  rfl

lemma radial_lintegral (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻x:Plane,f ‖x‖)=ENNReal.ofReal bk*(∫⁻s in Ioi (0:ℝ),ENNReal.ofReal s*f s):=by
  rw [←plane_lintegral_polar]
  have hM:MeasurableSet (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi):=measurableSet_Ioi.prod measurableSet_Ioo
  have hEq:∀ᵐp:ℝ×ℝ∂volume,p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi→
      ENNReal.ofReal p.1*f ‖polarPlane p.1 p.2‖=ENNReal.ofReal p.1*f p.1:=
    Eventually.of_forall fun p hp=>by rw [polarPlane_norm,abs_of_pos (show 0<p.1 from hp.1)]
  rw [setLIntegral_congr_fun hM hEq]
  change (∫⁻p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,ENNReal.ofReal p.1*f p.1 ∂((volume:Measure ℝ).prod volume))=_
  rw [←Measure.prod_restrict,lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_neg_eq_add]
  rw [show Real.pi+Real.pi=bk by unfold bk;ring]
  rw [lintegral_mul_const _ (by fun_prop),mul_comm]

lemma radial_integral (f:ℝ→ℝ):
    (∫x:Plane,f ‖x‖)=bk*(∫s in Ioi (0:ℝ),s*f s):=by
  rw [←plane_integral_polar]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp=>by
    change p.1*f ‖polarPlane p.1 p.2‖=(p.1*f p.1)*1
    rw [polarPlane_norm,abs_of_pos (show 0<p.1 from hp.1),mul_one]:
    EqOn (fun p:ℝ×ℝ=>p.1 • f ‖polarPlane p.1 p.2‖) (fun p=> (p.1*f p.1)*(1:ℝ)) _)]
  change (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,(p.1*f p.1)*(1:ℝ) ∂((volume:Measure ℝ).prod volume))=_
  rw [show (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,(p.1*f p.1)*(1:ℝ) ∂((volume:Measure ℝ).prod volume))=(∫s in Ioi (0:ℝ),s*f s)*(∫_θ in Ioo (-Real.pi) Real.pi,(1:ℝ)) from setIntegral_prod_mul (fun s:ℝ=>s*f s) (fun _:ℝ=>1) _ _]
  simp only [setIntegral_const,Measure.real_def,smul_eq_mul,mul_one,Real.volume_Ioo,sub_neg_eq_add]
  rw [show Real.pi+Real.pi=bk by unfold bk;ring,ENNReal.toReal_ofReal bk_pos.le,mul_comm]

lemma polarPlane_inner (s θ:ℝ)(x:Plane):
    inner ℝ (polarPlane s θ) x=s*‖x‖*Real.cos (θ-Complex.arg (Complex.orthonormalBasisOneI.repr.symm x)):=by
  let z:=Complex.orthonormalBasisOneI.repr.symm x
  have hZ:Complex.orthonormalBasisOneI.repr z=x:=LinearIsometryEquiv.apply_symm_apply _ _
  have hNorm:‖z‖=‖x‖:=LinearIsometryEquiv.norm_map _ _
  have hre:z.re=x 0:=by
    have H:=congrArg (fun y:Plane=>y 0) hZ
    exact H
  have him:z.im=x 1:=by
    have H:=congrArg (fun y:Plane=>y 1) hZ
    exact H
  have h0:x 0=‖x‖*Real.cos (Complex.arg z):=by rw [←hNorm,Complex.norm_mul_cos_arg,hre]
  have h1:x 1=‖x‖*Real.sin (Complex.arg z):=by rw [←hNorm,Complex.norm_mul_sin_arg,him]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,Fin.sum_univ_two]
  simp only [star_trivial,Real.cos_sub]
  change x 0*polarPlane s θ 0+x 1*polarPlane s θ 1=s*‖x‖*(Real.cos θ*Real.cos z.arg+Real.sin θ*Real.sin z.arg)
  rw [polarPlane_coord0,polarPlane_coord1]
  conv_lhs => rw [h0,h1]
  ring

def angularExp (s θ:ℝ):ℂ:=Complex.exp ((↑(bk*s*Real.cos θ):ℂ)*Complex.I)
lemma angularExp_periodic (s:ℝ):Function.Periodic (angularExp s) bk:=by
  intro θ
  simp [angularExp,bk,Real.cos_add_two_pi]
lemma angularExp_cont (s:ℝ):Continuous (angularExp s):=by unfold angularExp;fun_prop
lemma angular_sin_zero (s:ℝ):(∫θ in -Real.pi..Real.pi,Real.sin (bk*s*Real.cos θ))=0:=by
  let f:=fun θ:ℝ=>Real.sin (bk*s*Real.cos θ)
  have hp:Function.Periodic f bk:=by intro θ; simp [f,bk,Real.cos_add_two_pi]
  have H:=hp.intervalIntegral_add_eq (-Real.pi+Real.pi) (-Real.pi)
  have H1:(∫θ in -Real.pi..Real.pi,f (θ+Real.pi))=∫θ in -Real.pi..Real.pi,f θ:=by
    rw [intervalIntegral.integral_comp_add_right]
    rw [show -Real.pi+Real.pi+bk=Real.pi+Real.pi by unfold bk;ring,show -Real.pi+bk=Real.pi by unfold bk;ring] at H
    exact H
  have hneg:∀θ:ℝ,f (θ+Real.pi)= -f θ:=by intro θ;simp [f,Real.cos_add_pi,mul_neg]
  simp_rw [hneg,intervalIntegral.integral_neg] at H1
  change (∫θ in -Real.pi..Real.pi,f θ)=0
  linarith
lemma angular_integral (s:ℝ):
    (∫θ in -Real.pi..Real.pi,angularExp s θ)=↑(bk*bessel0 s):=by
  have hC:(∫θ in -Real.pi..Real.pi,angularExp s θ)=
      ↑(∫θ in -Real.pi..Real.pi,Real.cos (bk*s*Real.cos θ))+
      ↑(∫θ in -Real.pi..Real.pi,Real.sin (bk*s*Real.cos θ))*Complex.I:=by
    simp_rw [angularExp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal]
  rw [hC,angular_sin_zero,Complex.ofReal_zero,zero_mul,add_zero]
  congr 1
  unfold bessel0
  field_simp [bk_pos.ne']
lemma bessel0_even (s:ℝ):bessel0 (-s)=bessel0 s:=by
  unfold bessel0
  simp only [mul_neg,neg_mul,Real.cos_neg]
lemma angular_shift_integral (s β:ℝ):
    (∫θ in Ioo (-Real.pi) Real.pi,angularExp s (θ-β))=↑(bk*bessel0 s):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos]:-Real.pi≤Real.pi)]
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right]
  have H:=(angularExp_periodic s).intervalIntegral_add_eq (-Real.pi-β) (-Real.pi)
  have he:(-Real.pi-β)+bk=Real.pi-β:=by unfold bk;ring
  have he':-Real.pi+bk=Real.pi:=by unfold bk;ring
  rw [he,he'] at H
  simpa [sub_eq_add_neg] using H.trans (angular_integral s)

end
end R210.Actual
