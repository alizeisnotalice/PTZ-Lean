import Caloric.ActualJWCauchyTransform
import Caloric.ActualJWUnitDiscGreen

/-! The genuine outer-circle analytic asymptotics in JW Lemma 3.1
(CTV §7.3, formula (31)).  For a probability on a compact set of radius
R, the scaled Cauchy transform differs from 1 by ≤2R/S and its
scaled derivative differs from -1 by ≤10R/S.  In particular the
logarithm of the gradient and its radial derivative are controlled
without an assumed Laurent expansion. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jwCauchy_scaled_kernel_error (z a:ℂ){R:ℝ}
    (hR:0≤R)(ha:‖a‖≤R)(hS:0<‖z‖)(hBig:2*R≤‖z‖):
    ‖z*jwCauchyKernel z a-1‖≤2*R/‖z‖:=by
  have hD:‖z‖/2≤‖z-a‖:=by
    have hh:‖z‖≤‖z-a‖+‖a‖:=calc
      _=‖z-a+a‖:=by rw [sub_add_cancel]
      _≤_:=norm_add_le _ _
    linarith
  have hp:0<‖z-a‖:=(half_pos hS).trans_le hD
  have hne:z-a≠0:=norm_pos_iff.mp hp
  rw [jwCauchyKernel,show z*(z-a)⁻¹-1=a/(z-a) by field_simp [hne];ring,norm_div]
  calc
    _≤R/‖z-a‖:=div_le_div_of_nonneg_right ha hp.le
    _≤R/(‖z‖/2):=div_le_div_of_nonneg_left hR (half_pos hS) hD
    _=_:=by ring

theorem jwCauchy_scaled_deriv_error (z a:ℂ){R:ℝ}
    (hR:0≤R)(ha:‖a‖≤R)(hS:0<‖z‖)(hBig:2*R≤‖z‖):
    ‖z^2*jwCauchyKernelDeriv z a+1‖≤10*R/‖z‖:=by
  let S:=‖z‖
  have hS0:0<S:=hS
  have hD:S/2≤‖z-a‖:=by
    have hh:‖z‖≤‖z-a‖+‖a‖:=calc
      _=‖z-a+a‖:=by rw [sub_add_cancel]
      _≤_:=norm_add_le _ _
    linarith
  have hp:0<‖z-a‖:=(half_pos hS0).trans_le hD
  have hne:z-a≠0:=norm_pos_iff.mp hp
  have hFact:z^2*jwCauchyKernelDeriv z a+1=(a*(a-2*z))/(z-a)^2:=by
    unfold jwCauchyKernelDeriv
    field_simp [hne]
    <;> ring
  have hA:‖a-2*z‖≤(5/2)*S:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    change ‖a‖+2*S≤_
    linarith
  rw [hFact,norm_div,norm_mul,norm_pow]
  calc
    _≤(R*((5/2)*S))/‖z-a‖^2:=
      div_le_div_of_nonneg_right (mul_le_mul ha hA (norm_nonneg _) hR) (sq_nonneg _)
    _≤(R*((5/2)*S))/(S/2)^2:=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (half_pos hS0))
        ((sq_le_sq₀ (half_pos hS0).le (norm_nonneg _)).mpr hD)
    _=10*R/‖z‖:=by change _=10*R/S;field_simp [hS0.ne'];ring

theorem jwLog_scaled_kernel_error (z a:ℂ){R:ℝ}
    (hR:0≤R)(ha:‖a‖≤R)(hS:0<‖z‖)(hBig:2*R≤‖z‖):
    |jwExteriorLog z a-Real.log ‖z‖|≤2*R/‖z‖:=by
  have hz0:z≠0:=norm_pos_iff.mp hS
  have hh:‖a/z‖≤1/2:=by rw [norm_div];apply (div_le_iff₀ hS).2;linarith
  have hn:1-a/z≠0:=by
    intro he
    have he':a/z=1:=(sub_eq_zero.mp he).symm
    rw [he',norm_one] at hh
    norm_num at hh
  have he:z-a=z*(1-a/z):=by field_simp [hz0] <;> ring
  unfold jwExteriorLog
  rw [he,norm_mul,Real.log_mul hS.ne' (norm_ne_zero_iff.mpr hn),add_sub_cancel_left]
  refine (jw_log_one_sub_small (a/z) hh).trans ?_
  rw [norm_div]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha hS.le) (by norm_num)).trans_eq (by ring)

private theorem jwCompactProb_restrict (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hMass:μ K=1):IsProbabilityMeasure (μ.restrict K):=
  ⟨by rw [Measure.restrict_apply_univ,hMass]⟩

/-- Probability normalization is the actual mass of the compact
carrier; there is no formal scaling of a surrogate density. -/
theorem jwCauchy_scaled_error (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){z:ℂ}{R:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R)(hS:0<‖z‖)(hBig:2*R≤‖z‖):
    ‖z*jwCauchy μ K z-1‖≤2*R/‖z‖:=by
  let ν:=μ.restrict K
  letI:IsProbabilityMeasure ν:=jwCompactProb_restrict μ hMass
  have hδ:0<‖z‖/2:=half_pos hS
  have hSep:∀a∈K,‖z‖/2≤‖z-a‖:=by
    intro a ha
    have hh:‖z‖≤‖z-a‖+‖a‖:=calc
      _=‖z-a+a‖:=by rw [sub_add_cancel]
      _≤_:=norm_add_le _ _
    linarith [hRad a ha]
  have hi:Integrable (jwCauchyKernel z) ν:=jwCauchyKernel_integrableOn μ hK hδ hSep
  have hEq:(∫ a,z*jwCauchyKernel z a-1∂ν)=z*jwCauchy μ K z-1:=by
    rw [integral_sub (hi.const_mul z) (integrable_const _),integral_const_mul,integral_const]
    simp [jwCauchy,ν,Measure.real]
  rw [←hEq]
  have hB:∀ᵐa∂ν,‖z*jwCauchyKernel z a-1‖≤2*R/‖z‖:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    exact jwCauchy_scaled_kernel_error z a hR (hRad a ha) hS hBig
  simpa [Measure.real,measure_univ] using norm_integral_le_of_norm_le_const (μ:=ν) hB

theorem jwCauchy_deriv_scaled_error (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){z:ℂ}{R:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R)(hS:0<‖z‖)(hBig:2*R≤‖z‖):
    ‖z^2*jwCauchyDeriv μ K z+1‖≤10*R/‖z‖:=by
  let ν:=μ.restrict K
  letI:IsProbabilityMeasure ν:=jwCompactProb_restrict μ hMass
  have hδ:0<‖z‖/2:=half_pos hS
  have hSep:∀a∈K,‖z‖/2≤‖z-a‖:=by
    intro a ha
    have hh:‖z‖≤‖z-a‖+‖a‖:=calc
      _=‖z-a+a‖:=by rw [sub_add_cancel]
      _≤_:=norm_add_le _ _
    linarith [hRad a ha]
  have hi:Integrable (jwCauchyKernelDeriv z) ν:=jwCauchyKernelDeriv_integrableOn μ hK hδ hSep
  have hEq:(∫ a,z^2*jwCauchyKernelDeriv z a+1∂ν)=z^2*jwCauchyDeriv μ K z+1:=by
    rw [integral_add (hi.const_mul (z^2)) (integrable_const _),integral_const_mul,integral_const]
    simp [jwCauchyDeriv,ν,Measure.real]
  rw [←hEq]
  have hB:∀ᵐa∂ν,‖z^2*jwCauchyKernelDeriv z a+1‖≤10*R/‖z‖:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    exact jwCauchy_scaled_deriv_error z a hR (hRad a ha) hS hBig
  simpa [Measure.real,measure_univ] using norm_integral_le_of_norm_le_const (μ:=ν) hB

theorem jwExteriorPotential_infinity_error (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){z:ℂ}{R:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R)(hS:0<‖z‖)(hBig:2*R≤‖z‖):
    |jwExteriorPotential μ K z-Real.log ‖z‖|≤2*R/‖z‖:=by
  let ν:=μ.restrict K
  letI:IsProbabilityMeasure ν:=jwCompactProb_restrict μ hMass
  have hzK:z∉K:=by
    intro hz
    linarith [hRad z hz]
  have hi:Integrable (jwExteriorLog z) ν:=jwExteriorLog_integrableOn μ hK hzK
  have hEq:(∫ a,jwExteriorLog z a-Real.log ‖z‖∂ν)=
      jwExteriorPotential μ K z-Real.log ‖z‖:=by
    rw [integral_sub hi (integrable_const _),integral_const]
    simp [jwExteriorPotential,ν,Measure.real]
  rw [←hEq]
  have hB:∀ᵐa∂ν,‖jwExteriorLog z a-Real.log ‖z‖‖≤2*R/‖z‖:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    simpa only [Real.norm_eq_abs] using jwLog_scaled_kernel_error z a hR (hRad a ha) hS hBig
  simpa [Real.norm_eq_abs,Measure.real,measure_univ] using norm_integral_le_of_norm_le_const (μ:=ν) hB

/-- Algebraic receiver for the actual log derivative at infinity.
The first and second Cauchy estimates have been proved above. -/
theorem jwCauchy_logderiv_error {z C C':ℂ}{ε:ℝ}(hε0:0≤ε)(hε:ε≤1/4)
    (hC:‖z*C-1‖≤2*ε)(hD:‖z^2*C'+1‖≤10*ε):
    z≠0 ∧ C≠0 ∧ ‖z*C'/C+1‖≤24*ε:=by
  have hN:1/2≤‖z*C‖:=by
    have hT:‖(1:ℂ)‖≤‖1-z*C‖+‖z*C‖:=calc
      _=‖1-z*C+z*C‖:=by rw [sub_add_cancel]
      _≤_:=norm_add_le _ _
    rw [norm_one,norm_sub_rev] at hT
    linarith
  have hn:‖z*C‖≠0:=by linarith
  have hn':z*C≠0:=norm_ne_zero_iff.mp hn
  have hz:z≠0:=fun h=>hn' (by simp [h])
  have hCn:C≠0:=fun h=>hn' (by simp [h])
  refine ⟨hz,hCn,?_⟩
  have he:z*C'/C+1=((z^2*C'+1)+(z*C-1))/(z*C):=by
    field_simp [hz,hCn,hn'] <;> ring
  rw [he,norm_div]
  calc
    _≤(‖z^2*C'+1‖+‖z*C-1‖)/‖z*C‖:=
      div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
    _≤(12*ε)/‖z*C‖:=div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
    _≤(12*ε)/(1/2):=div_le_div_of_nonneg_left (by positivity) (by norm_num) hN
    _=_:=by ring

end Caloric.Actual
