import R324.ActualAnnularTailAtomLp
import R324.ActualShortAngularScale
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
lemma longAngularScale_annularL2 {K:Circle→ℂ}(hmK:Measurable K){c:ℝ}(hc:0≤c):
    annularL2 (angularScale c K)=ENNReal.ofReal c*annularL2 K:=by
  unfold annularL2 angularScale
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg c)]
  rw [lintegral_const_mul _ (hmK.norm.pow_const (2:ℕ)).ennreal_ofReal,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num:0≤(1/2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul hc,
    show (2:ℕ)*(1/2:ℝ)=1 by norm_num,Real.rpow_one]
  ring
lemma longAngularScale_annulus (K:Circle→ℂ)(c R:ℝ)(f:Plane→ℂ)(x:Plane):
    actualAnnulusAt (angularScale c K) R f x=(c:ℂ)*actualAnnulusAt K R f x:=by
  unfold actualAnnulusAt shiftConvolution annulusWeight angularScale
  simp_rw [mul_assoc]
  exact integral_const_mul _ _
lemma longAngularScale_tail (K:Circle→ℂ)(c:ℝ)(S:Finset ℤ)(l:ℤ)(f:Plane→ℂ)(x:Plane):
    annularTail (angularScale c K) S l f x=c•annularTail K S l f x:=by
  unfold annularTail dyadicAnnuliSum
  have he:∀j:ℤ,dyadicAnnulusOperator (angularScale c K) j f x=(c:ℂ)*dyadicAnnulusOperator K j f x:=
    fun j=>longAngularScale_annulus K c ((2:ℝ)^j) f x
  simp_rw [he,←Finset.mul_sum,Complex.real_smul]
lemma actual_longAtom_scaled_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      (ENNReal.ofReal A*longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let Q:=angularScale A⁻¹ K
  have hmQ:=angularScale_measurable hmK A⁻¹
  have hA':annularL1 Q≤1:=by
    unfold Q
    rw [shortAngularScale_annularL1 hK (inv_nonneg.mpr hA.le)]
    exact (mul_le_mul_left' hLA _).trans_eq (by rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),inv_mul_cancel₀ hA.ne',ENNReal.ofReal_one])
  have hAtom':annularL2 Q≤(2:ℝ≥0∞)^m:=by
    unfold Q
    rw [longAngularScale_annularL2 hmK (inv_nonneg.mpr hA.le)]
    refine (mul_le_mul_left' hAtom _).trans_eq ?_
    rw [mul_left_comm,←ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),inv_mul_cancel₀ hA.ne',ENNReal.ofReal_one,mul_one]
  have h:=actual_longAtom_bounded_Lp hmQ (angularScale_integrable hK _) (angularScale_zero hZero _) m hA' hAtom'
    kind S l hl hf hp hq (lam:=lam/A) (by positivity)
  have hKQ:K=angularScale A Q:=by
    funext z
    unfold Q angularScale
    rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hA.ne',Complex.ofReal_one,one_mul]
  have he:∀x,pathNorm kind q lam (fun i=>annularTail K S (l i) f x)=
      ENNReal.ofReal A*pathNorm kind q (lam/A) (fun i=>annularTail Q S (l i) f x):=by
    intro x
    conv_lhs=>rw [show lam=A*(lam/A) by field_simp,hKQ]
    simp_rw [longAngularScale_tail]
    exact pathNorm_scale kind q (lam/A) _ hA hq
  simp_rw [he,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)]
  have hm:Measurable (fun x=>pathNorm kind q (lam/A) (fun i=>annularTail Q S (l i) f x)):=
    pathNorm_measurable _ _ _ _ (fun i=>annularTail_measurable_actual hmQ (angularScale_integrable hK _) _ _ hf.1)
  rw [lintegral_const_mul _ (hm.pow_const p)]
  exact (mul_le_mul_left' h _).trans_eq (by rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p)];ring)
end
end R324
