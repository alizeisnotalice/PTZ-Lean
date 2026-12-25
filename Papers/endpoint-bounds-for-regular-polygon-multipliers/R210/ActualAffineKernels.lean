import R210.ActualMixedSquareInterpolation
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def pullSchwartz (A:Plane≃ₗ[ℝ]Plane) (s:𝓢(Plane,ℂ)):𝓢(Plane,ℂ):=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv s

lemma pullSchwartz_apply (A:Plane≃ₗ[ℝ]Plane) (s:𝓢(Plane,ℂ)) (ξ:Plane):
    pullSchwartz A s ξ=s (A ξ):=rfl

lemma det_adjoint_real (B:Plane→ₗ[ℝ]Plane):
    LinearMap.det (LinearMap.adjoint B)=LinearMap.det B:=by
  let e:=EuclideanSpace.basisFun (Fin 2) ℝ
  rw [←LinearMap.det_toMatrix e.toBasis,←LinearMap.det_toMatrix e.toBasis,LinearMap.toMatrix_adjoint e e,Matrix.det_conjTranspose]
  rfl

lemma det_equiv_ne (A:Plane≃ₗ[ℝ]Plane):LinearMap.det A.toLinearMap≠0:=by rw [←LinearEquiv.coe_det];exact Units.ne_zero (LinearEquiv.det A)

lemma det_equiv_symm (A:Plane≃ₗ[ℝ]Plane):
    LinearMap.det A.symm.toLinearMap=(LinearMap.det A.toLinearMap)⁻¹:=LinearEquiv.det_coe_symm A

def jacobian (A:Plane≃ₗ[ℝ]Plane):ℝ:=|(LinearMap.det A.toLinearMap)⁻¹|
lemma jacobian_pos (A:Plane≃ₗ[ℝ]Plane):0<jacobian A:=abs_pos.mpr (inv_ne_zero (det_equiv_ne A))

/-- Exact genuine Fourier kernel covariance under arbitrary invertible real
frequency-linear normalization, with the actual Haar Jacobian. -/
theorem actual_linear_kernel (A:Plane≃ₗ[ℝ]Plane) (s:𝓢(Plane,ℂ)) (x:Plane):
    (spectrumOfSchwartz (pullSchwartz A s)).inverse x =
      (jacobian A:ℂ)*(spectrumOfSchwartz s).inverse (LinearMap.adjoint A.symm.toLinearMap x):=by
  unfold Spectrum.inverse
  simp_rw [Real.fourierIntegralInv_eq',smul_eq_mul]
  let F0:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ (LinearMap.adjoint A.symm.toLinearMap x))*Complex.I)*s ξ
  have hF:Measurable F0:=by unfold F0;exact (by fun_prop:Measurable (fun ξ:Plane=>Complex.exp (↑(2*Real.pi*inner ℝ ξ (LinearMap.adjoint A.symm.toLinearMap x))*Complex.I))).mul s.continuous.measurable
  have HA:=integral_map A.toLinearMap.continuous_of_finiteDimensional.measurable.aemeasurable
    (hF.aestronglyMeasurable : AEStronglyMeasurable F0 (Measure.map A.toLinearMap (volume:Measure Plane)))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_equiv_ne A),integral_smul_measure] at HA
  change ENNReal.toReal (ENNReal.ofReal (jacobian A)) • (∫ ξ,F0 ξ)=_ at HA
  rw [ENNReal.toReal_ofReal (jacobian_pos A).le,Complex.real_smul] at HA
  calc
    _=∫ ξ,F0 (A ξ):=by
      apply integral_congr_ae
      filter_upwards with ξ
      change Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)*pullSchwartz A s ξ=_
      rw [pullSchwartz_apply]
      unfold F0
      rw [LinearMap.adjoint_inner_right]
      change _=Complex.exp (↑(2*Real.pi*inner ℝ (A.symm (A ξ)) x)*Complex.I)*s (A ξ)
      rw [LinearEquiv.symm_apply_apply]
    _=_:=HA.symm

/-- L¹ of a linear combination of the kernels is exactly invariant under
a common invertible frequency normalization. This allows the fine
packets to use a common slope, without losing a scale-dependent factor. -/
theorem actual_linear_kernel_L1 {ι:Type*} [Fintype ι] (A:Plane≃ₗ[ℝ]Plane)
    (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ):
    (∫ x,‖∑ j,c j*(spectrumOfSchwartz (pullSchwartz A (s j))).inverse x‖)=
      ∫ x,‖∑ j,c j*(spectrumOfSchwartz (s j)).inverse x‖:=by
  let B:=LinearMap.adjoint A.symm.toLinearMap
  let J:=jacobian A
  have hJ:0<J:=jacobian_pos A
  let G:Plane→ℝ:=fun x=>‖∑ j,c j*(spectrumOfSchwartz (s j)).inverse x‖
  have hG:Measurable G:=((continuous_finset_sum _ (fun j _=>continuous_const.mul (spectrumOfSchwartz (s j)).inverse_continuous)).norm).measurable
  have hDet:LinearMap.det B=(LinearMap.det A.toLinearMap)⁻¹:=by
    unfold B;rw [det_adjoint_real,det_equiv_symm]
  have hDet':LinearMap.det B≠0:=by rw [hDet];exact inv_ne_zero (det_equiv_ne A)
  have H:=integral_map B.continuous_of_finiteDimensional.measurable.aemeasurable
    (hG.aestronglyMeasurable:AEStronglyMeasurable G (Measure.map B (volume:Measure Plane)))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hDet',integral_smul_measure,hDet,inv_inv] at H
  have hAbs:|LinearMap.det A.toLinearMap|=J⁻¹:=by unfold J jacobian;rw [abs_inv,inv_inv]
  rw [hAbs,ENNReal.toReal_ofReal (inv_nonneg.mpr hJ.le),smul_eq_mul] at H
  calc
    _=∫ x,J*G (B x):=by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [actual_linear_kernel]
      change ‖∑ j,c j*((J:ℂ)*(spectrumOfSchwartz (s j)).inverse (B x))‖=J*G (B x)
      simp_rw [show ∀ a z:ℂ,a*((J:ℂ)*z)=(J:ℂ)*(a*z) by intro a z;ring,←mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hJ.le]
      rfl
    _=J*(∫ x,G (B x)):=integral_const_mul _ _
    _=J*(J⁻¹*(∫ x,G x)):=by rw [←H]
    _=_:=by rw [←mul_assoc,mul_inv_cancel₀ hJ.ne',one_mul]

end
end R210.Actual
