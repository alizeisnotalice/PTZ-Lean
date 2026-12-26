import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
namespace R157
open Set Filter Complex
open scoped ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 1000000

def wirtingerZ (F:ℂ→ℂ)(z:ℂ):ℂ:=
  ((fderiv ℝ F z) 1-I*(fderiv ℝ F z) I)/2
def wirtingerBar (F:ℂ→ℂ)(z:ℂ):ℂ:=
  ((fderiv ℝ F z) 1+I*(fderiv ℝ F z) I)/2

/-- Actual real differential in its two complex components. -/
theorem actual_wirtinger_differential (F:ℂ→ℂ)(z w:ℂ):
    (fderiv ℝ F z) w=wirtingerZ F z*w+wirtingerBar F z*conj w:=by
  let D:=fderiv ℝ F z
  have hw:w=w.re•(1:ℂ)+w.im•I:=by
    apply Complex.ext <;> simp
  have hD:D w=w.re•D 1+w.im•D I:=by
    conv_lhs=>rw [hw]
    rw [map_add,map_smul,map_smul]
  change D w=(D 1-I*D I)/2*w+(D 1+I*D I)/2*conj w
  rw [hD]
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem holomorphic_wirtingerZ {F:ℂ→ℂ}{z:ℂ}(h:DifferentiableAt ℂ F z):
    wirtingerZ F z=deriv F z:=by
  unfold wirtingerZ
  rw [h.fderiv_restrictScalars (𝕜:=ℝ)]
  change ((fderiv ℂ F z) 1-I*(fderiv ℂ F z) I)/2=deriv F z
  simp only [fderiv_eq_smul_deriv,smul_eq_mul,one_mul]
  rw [←mul_assoc,Complex.I_mul_I]
  ring

theorem holomorphic_wirtingerBar {F:ℂ→ℂ}{z:ℂ}(h:DifferentiableAt ℂ F z):
    wirtingerBar F z=0:=by
  unfold wirtingerBar
  rw [h.fderiv_restrictScalars (𝕜:=ℝ)]
  change ((fderiv ℂ F z) 1+I*(fderiv ℂ F z) I)/2=0
  simp only [fderiv_eq_smul_deriv,smul_eq_mul,one_mul]
  rw [←mul_assoc,Complex.I_mul_I]
  ring

lemma wirtingerZ_mul {F G:ℂ→ℂ}{z:ℂ}
    (hF:DifferentiableAt ℝ F z)(hG:DifferentiableAt ℝ G z):
    wirtingerZ (fun w=>F w*G w) z=wirtingerZ F z*G z+F z*wirtingerZ G z:=by
  unfold wirtingerZ
  rw [fderiv_fun_mul hF hG]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

lemma wirtingerBar_mul {F G:ℂ→ℂ}{z:ℂ}
    (hF:DifferentiableAt ℝ F z)(hG:DifferentiableAt ℝ G z):
    wirtingerBar (fun w=>F w*G w) z=wirtingerBar F z*G z+F z*wirtingerBar G z:=by
  unfold wirtingerBar
  rw [fderiv_fun_mul hF hG]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

lemma wirtingerZ_conj {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z):
    wirtingerZ (fun w=>conj (F w)) z=conj (wirtingerBar F z):=by
  have hD:=((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hF.hasFDerivAt)).fderiv
  unfold wirtingerZ wirtingerBar
  rw [show fderiv ℝ (fun w=>conj (F w)) z=
    Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F z) from hD]
  simp [map_add,map_mul,map_div,Complex.conj_I,sub_eq_add_neg,show conj (2:ℂ)=2 from map_ofNat (starRingEnd ℂ) 2]
lemma wirtingerBar_conj {F:ℂ→ℂ}{z:ℂ}(hF:DifferentiableAt ℝ F z):
    wirtingerBar (fun w=>conj (F w)) z=conj (wirtingerZ F z):=by
  have hD:=((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hF.hasFDerivAt)).fderiv
  unfold wirtingerZ wirtingerBar
  rw [show fderiv ℝ (fun w=>conj (F w)) z=
    Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F z) from hD]
  simp [map_sub,map_mul,map_div,Complex.conj_I,sub_eq_add_neg,show conj (2:ℂ)=2 from map_ofNat (starRingEnd ℂ) 2]

def coronaUnitCircle (θ:ℝ):ℂ:=Complex.exp ((θ:ℂ)*I)
lemma coronaUnitCircle_norm (θ:ℝ):‖coronaUnitCircle θ‖=1:=by
  simp [coronaUnitCircle,Complex.norm_exp]
lemma coronaUnitCircle_hasDerivAt (θ:ℝ):
    HasDerivAt coronaUnitCircle (I*coronaUnitCircle θ) θ:=by
  have hO:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 θ:=by
    change HasDerivAt (Complex.ofRealCLM:ℝ→ℂ) 1 θ
    exact (Complex.ofRealCLM.hasFDerivAt (x:=θ)).hasDerivAt
  have hL:=hO.mul_const I
  have hE:=((Complex.hasDerivAt_exp ((θ:ℂ)*I)).hasFDerivAt.restrictScalars ℝ)
  have HH:=hE.comp_hasDerivAt θ hL
  convert HH using 1
  · rfl
  · simp [coronaUnitCircle,smul_eq_mul,mul_comm]

lemma coronaPolar_radial_deriv {F:ℂ→ℂ}{r θ:ℝ}
    (hF:DifferentiableAt ℝ F ((r:ℂ)*coronaUnitCircle θ)):
    HasDerivAt (fun t:ℝ=>F ((t:ℂ)*coronaUnitCircle θ))
      (wirtingerZ F ((r:ℂ)*coronaUnitCircle θ)*coronaUnitCircle θ+
       wirtingerBar F ((r:ℂ)*coronaUnitCircle θ)*conj (coronaUnitCircle θ)) r:=by
  have hR:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by
    change HasDerivAt (Complex.ofRealCLM:ℝ→ℂ) 1 r
    exact (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
  have hL:=hR.mul_const (coronaUnitCircle θ)
  have h:=hF.hasFDerivAt.comp_hasDerivAt r hL
  simpa only [Function.comp_def,one_mul,actual_wirtinger_differential] using h

lemma coronaPolar_angular_deriv {F:ℂ→ℂ}{r θ:ℝ}
    (hF:DifferentiableAt ℝ F ((r:ℂ)*coronaUnitCircle θ)):
    HasDerivAt (fun t:ℝ=>F ((r:ℂ)*coronaUnitCircle t))
      (I*(r:ℂ)*(wirtingerZ F ((r:ℂ)*coronaUnitCircle θ)*coronaUnitCircle θ-
        wirtingerBar F ((r:ℂ)*coronaUnitCircle θ)*conj (coronaUnitCircle θ))) θ:=by
  have hL:HasDerivAt (fun t:ℝ=>(r:ℂ)*coronaUnitCircle t)
      ((r:ℂ)*(I*coronaUnitCircle θ)) θ:=
    (coronaUnitCircle_hasDerivAt θ).const_mul _
  have h:=hF.hasFDerivAt.comp_hasDerivAt θ hL
  convert h using 1
  · rfl
  · rw [actual_wirtinger_differential,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
end
end R157
