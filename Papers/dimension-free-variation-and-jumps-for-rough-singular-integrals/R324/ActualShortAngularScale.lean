import R324.ActualShortAbsoluteAllLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def angularScale (c:ℝ)(K:Circle→ℂ)(z:Circle):ℂ:=(c:ℂ)*K z
lemma angularScale_measurable {K:Circle→ℂ}(hmK:Measurable K)(c:ℝ):Measurable (angularScale c K):=measurable_const.mul hmK
lemma angularScale_integrable {K:Circle→ℂ}(hK:Integrable K circleProb)(c:ℝ):Integrable (angularScale c K) circleProb:=hK.const_mul _
lemma angularScale_zero {K:Circle→ℂ}(hZero:∫z,K z ∂circleProb=0)(c:ℝ):∫z,angularScale c K z ∂circleProb=0:=by
  unfold angularScale
  rw [integral_const_mul,hZero,mul_zero]
lemma shortAngularScale_annularL1 {K:Circle→ℂ}(hK:Integrable K circleProb){c:ℝ}(hc:0≤c):
    annularL1 (angularScale c K)=ENNReal.ofReal c*annularL1 K:=by
  unfold annularL1 angularScale
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [integral_const_mul,ENNReal.ofReal_mul hc]
lemma shortAngularScale_energyL1 {K:Circle→ℂ}(hK:Integrable K circleProb){c:ℝ}(hc:0≤c):
    circularEnergyL1 (angularScale c K)=ENNReal.ofReal (c^2)*circularEnergyL1 K:=by
  unfold circularEnergyL1
  rw [shortAngularScale_annularL1 hK hc,mul_pow,ENNReal.ofReal_pow hc]
  ring
lemma shortAngularScale_energyL2 {K:Circle→ℂ}(hmK:Measurable K){c:ℝ}(hc:0≤c):
    circularEnergyL2 (angularScale c K)=ENNReal.ofReal (c^2)*circularEnergyL2 K:=by
  unfold circularEnergyL2 angularScale
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,ENNReal.ofReal_mul (sq_nonneg c)]
  rw [lintegral_const_mul _ (hmK.norm.pow_const (2:ℕ)).ennreal_ofReal]
  ring
lemma shortAngularScale_circular (K:Circle→ℂ)(c R:ℝ)(f:Plane→ℂ)(x:Plane):
    circularConvolution (angularScale c K) R f x=(c:ℂ)*circularConvolution K R f x:=by
  unfold circularConvolution shiftConvolution angularScale
  simp_rw [mul_assoc]
  exact integral_const_mul _ _
lemma shortAngularScale_amplitude {K:Circle→ℂ}(hmK:Measurable K){f:Plane→ℂ}(hmf:Measurable f){c:ℝ}(hc:0≤c)(R:ℝ)(x:Plane):
    shortAbsAmplitude (angularScale c K) R f x=ENNReal.ofReal c*shortAbsAmplitude K R f x:=by
  unfold shortAbsAmplitude
  simp_rw [shortAngularScale_circular,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,ENNReal.ofReal_mul hc]
  have hMe:Measurable (fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  exact lintegral_const_mul _ hMe
lemma shortAngularScale_root {K:Circle→ℂ}(hmK:Measurable K){f:ℤ→Plane→ℂ}(hmf:∀j,Measurable (f j)){c:ℝ}(hc:0≤c)(S:Finset ℤ)(x:Plane):
    shortVectorRoot (angularScale c K) S f x=ENNReal.ofReal c*shortVectorRoot K S f x:=by
  unfold shortVectorRoot
  simp_rw [shortAngularScale_amplitude hmK (hmf _) hc,mul_pow]
  rw [←Finset.mul_sum,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num

theorem actual_short_absolute_atom_root {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){a:ℝ}(ha:0<a)(hA:circularEnergyL1 K≤ENNReal.ofReal (a^2))
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal (a^2))(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    positiveMoment volume p (shortVectorRoot K S (fun _=>f))≤
      ENNReal.ofReal a*shortAbsoluteNormC m p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
  let Q:=angularScale a⁻¹ K
  have hmQ:=angularScale_measurable hmK a⁻¹
  have hA' : circularEnergyL1 Q≤1:=by
    unfold Q
    rw [shortAngularScale_energyL1 hK (inv_nonneg.mpr ha.le)]
    refine (mul_le_mul_left' hA _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←mul_pow,inv_mul_cancel₀ ha.ne',one_pow,ENNReal.ofReal_one]
  have hAtom':circularEnergyL2 Q≤(2:ℝ≥0∞)^m:=by
    unfold Q
    rw [shortAngularScale_energyL2 hmK (inv_nonneg.mpr ha.le)]
    refine (mul_le_mul_left' hAtom _).trans_eq ?_
    rw [mul_left_comm,←ENNReal.ofReal_mul (sq_nonneg _),←mul_pow,inv_mul_cancel₀ ha.ne',one_pow,ENNReal.ofReal_one,mul_one]
  have h:=actual_short_absolute_bounded_Lp hmQ (angularScale_integrable hK _) (angularScale_zero hZero _) m hA' hAtom' S hmf hM hp
  have hP:positiveMoment volume p (shortVectorRoot Q S (fun _=>f))≤
      shortAbsoluteNormC m p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))^(1/p):=by
    unfold positiveMoment shortVectorRoot
    rw [if_pos hp.le]
    simp_rw [←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
    refine (ENNReal.rpow_le_rpow h (by positivity:0≤1/p)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  have hKQ:K=angularScale a Q:=by
    funext z
    unfold Q angularScale
    rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_mul]
  have he:shortVectorRoot K S (fun _=>f)=fun x=>ENNReal.ofReal a*shortVectorRoot Q S (fun _=>f) x:=by
    conv_lhs=>rw [hKQ]
    funext x
    exact shortAngularScale_root hmQ (fun _=>hmf) ha.le S x
  rw [he,positiveMoment_mul_const volume (by linarith:0<p) _ (shortVectorRoot_measurable hmQ S (fun _=>hmf)),min_eq_left hp.le,ENNReal.rpow_one]
  exact (mul_le_mul_left' hP _).trans_eq (by ring)
end
end R324
