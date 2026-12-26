import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 2200000

def oscPhase (a t:ℝ):ℂ:=cexp ((a:ℂ)*(t:ℂ)*I)
lemma oscPhase_norm (a t:ℝ):‖oscPhase a t‖=1:=by unfold oscPhase;rw [Complex.norm_exp];simp
lemma oscPhase_continuous (a:ℝ):Continuous (oscPhase a):=by unfold oscPhase;fun_prop
lemma oscPhase_deriv (a t:ℝ):HasDerivAt (oscPhase a) ((a:ℂ)*I*oscPhase a t) t:=by
  have h:HasDerivAt (fun z:ℂ=>cexp ((a:ℂ)*z*I)) (cexp ((a:ℂ)*(t:ℂ)*I)*((a:ℂ)*I)) (t:ℂ):=by
    exact ((hasDerivAt_id (t:ℂ)).const_mul (a:ℂ) |>.mul_const I |>.cexp).congr_deriv (by simp)
  convert h.comp_ofReal using 1 <;> simp [oscPhase,mul_comm]

lemma oscPhase_sub_one_le (a t:ℝ):‖oscPhase a t-1‖≤|a| * |t|:=by
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=oscPhase a) (f' := fun x:ℝ=>(a:ℂ)*I*oscPhase a x) (a := 0) (b := t)
    (fun x _=>oscPhase_deriv a x) ((continuous_const.mul (oscPhase_continuous a)).intervalIntegrable _ _)
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b := t)
    (f:=fun t=>(a:ℂ)*I*oscPhase a t) (C := |a|) (fun x _=>by rw [norm_mul,norm_mul,oscPhase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,mul_one])
  rw [h] at hh
  simpa [oscPhase] using hh

def radialOscillation (a:ℝ):ℂ:=∫t in (1:ℝ)..2,(t:ℂ)⁻¹*oscPhase a t

lemma radialOscillation_uniform (a:ℝ):‖radialOscillation a‖≤1:=by
  unfold radialOscillation
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=2)
    (C:=1) (f:=fun t:ℝ=>(t:ℂ)⁻¹*oscPhase a t) (fun x hx=>by
      change x∈uIoc (1:ℝ) 2 at hx
      rw [uIoc_of_le (by norm_num: (1:ℝ)≤2)] at hx
      rw [norm_mul,norm_inv,oscPhase_norm,Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by linarith [hx.1])]
      exact inv_le_one_of_one_le₀ hx.1.le)
  simpa [show (2:ℝ)-1=1 by norm_num] using h

lemma radialOscillation_decay (a:ℝ):|a| * ‖radialOscillation a‖≤3:=by
  let b:ℂ:=(a:ℂ)*I
  let f:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*oscPhase a t
  let g:ℝ→ℂ:=fun t=>((t:ℂ)^2)⁻¹*oscPhase a t
  have hb:∀t∈uIcc (1:ℝ) 2,HasDerivAt f (b*f t-g t) t:=by
    intro t ht
    rw [uIcc_of_le (by norm_num:(1:ℝ)≤2)] at ht
    have hpos:0<t:=zero_lt_one.trans_le ht.1
    have hInv:HasDerivAt (fun t:ℝ=>(t:ℂ)⁻¹) (-((t:ℂ)^2)⁻¹) t:=by
      convert ((hasDerivAt_id (t:ℂ)).inv (by change (t:ℂ)≠0;exact_mod_cast hpos.ne')).comp_ofReal using 1
      simp [div_eq_mul_inv]
    convert hInv.mul (oscPhase_deriv a t) using 1
    unfold f g b
    ring
  have h1:ContinuousOn f (Icc (1:ℝ) 2):=by
    apply ContinuousOn.mul _ (oscPhase_continuous a).continuousOn
    exact Complex.continuous_ofReal.continuousOn.inv₀ fun t ht=>by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
  have h2:ContinuousOn g (Icc (1:ℝ) 2):=by
    apply ContinuousOn.mul _ (oscPhase_continuous a).continuousOn
    exact (Complex.continuous_ofReal.continuousOn.pow 2).inv₀ fun t ht=>pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans_le ht.1).ne')
  have hfi:=h1.intervalIntegrable_of_Icc (μ:=volume) (by norm_num)
  have hgi:=h2.intervalIntegrable_of_Icc (μ:=volume) (by norm_num)
  have hId:=intervalIntegral.integral_eq_sub_of_hasDerivAt hb ((hfi.const_mul b).sub hgi)
  rw [intervalIntegral.integral_sub (hfi.const_mul b) hgi,intervalIntegral.integral_const_mul] at hId
  change b*radialOscillation a- (∫t in (1:ℝ)..2,g t)=f 2-f 1 at hId
  have hNorm:‖b*radialOscillation a‖=|a| * ‖radialOscillation a‖:=by
    unfold b
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
  have hI:‖∫t in (1:ℝ)..2,g t‖≤1:=by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b := 2) (C := 1) (f := g) (fun t ht=>by
      change t∈uIoc (1:ℝ) 2 at ht
      rw [uIoc_of_le (by norm_num:(1:ℝ)≤2)] at ht
      unfold g
      rw [norm_mul,norm_inv,norm_pow,oscPhase_norm,Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by linarith [ht.1])]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ ht.1.le))
    simpa [show (2:ℝ)-1=1 by norm_num] using h
  have hF:∀t:ℝ,1≤t→‖f t‖≤1:=by
    intro t ht
    unfold f
    rw [norm_mul,norm_inv,oscPhase_norm,Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ ht
  rw [←hNorm,show b*radialOscillation a=f 2-f 1+(∫t in (1:ℝ)..2,g t) from by linear_combination hId]
  exact (norm_add_le _ _).trans ((add_le_add_right (norm_sub_le _ _) _).trans (by linarith [hF 1 le_rfl,hF 2 (by norm_num),hI]))
end
end R324
