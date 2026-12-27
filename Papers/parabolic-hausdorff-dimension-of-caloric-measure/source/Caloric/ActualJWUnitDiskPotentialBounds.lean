import Caloric.ActualJWUnitDiskPotential

/-! Actual analytic absorption-charge estimates for the unit disk
with a small removed compact. A real equilibrium (finite energy)
is used, not a radial model for the removed compact. The exact
error at a midpoint sample is 6τ, and the boundary correction
on the compact is at most 2τ². -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jw_unitCorrection_abs_bound (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0){τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hB:∀a∈K,‖a‖≤τ){z:ℂ}(hz:‖z‖≤1):
    |jwUnitLogCorrection μ K z|≤2*τ*‖z‖:=by
  let ν:=μ.restrict K
  have hν:ν=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  rw [jwUnitLogCorrection,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫a,2*τ*‖z‖∂ν:=by
      apply integral_mono_ae (jw_unitCorrection_integrable μ hK hτ hτU hB hz).norm (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      have h:‖conj a*z‖≤τ*‖z‖:=by
        rw [norm_mul,Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hB a ha) (norm_nonneg z)
      have hHalf:‖conj a*z‖≤1/2:=h.trans
        ((mul_le_mul_of_nonneg_left hz hτ).trans (by linarith))
      rw [Real.norm_eq_abs]
      exact (jw_log_one_sub_small _ hHalf).trans (by linarith)
    _=_:=by rw [hν,integral_const];simp

theorem jw_unitPotential_midpoint_error (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0){τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)
    (hB:∀a∈K,‖a‖≤τ){z:ℂ}(hz:‖z‖=1/2):
    |jwUnitPotential μ K z-Real.log 2|≤6*τ:=by
  have hzK:z∉K:=fun h=>by linarith [hB z h]
  have hzU:‖z‖≤1:=by linarith
  let ν:=μ.restrict K
  have hν:ν=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)
  have hI:Integrable (fun a=>jwUnitDiscGreen z a) ν:=
    (jw_unitCorrection_integrable μ hK hτ hτU hB hzU).sub
      (jwExteriorLog_integrableOn μ hK hzK)
  have hConst:(∫a:ℂ, Real.log 2 ∂ν)=Real.log 2:=by rw [hν,integral_const];simp
  rw [jw_unitPotential_eq_greenIntegral μ hK hτ hτU hB hzU hzK,←hConst,←integral_sub hI (integrable_const _),
    ←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫a,6*τ∂ν:=by
      apply integral_mono_ae (hI.sub (integrable_const _)).norm (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
      have h:=jwUnitDiscGreen_smallPole_error (r:=(1/2:ℝ)) (by norm_num)
        hz.ge hzU (show ‖a‖≤(1/2:ℝ)/2 by linarith [hB a ha])
      rw [hz,one_div,Real.log_inv,←sub_eq_add_neg] at h
      norm_num at h
      rw [Real.norm_eq_abs]
      exact h.trans (by linarith [hB a ha])
    _=_:=by rw [hν,integral_const];simp

theorem jw_unitPotential_nonnegative_bounded (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    {z:ℂ}(hz:‖z‖<1)(hzK:z∉K):
    0≤jwUnitPotential μ K z ∧
      jwUnitPotential μ K z≤(jwLogEnergy μ).toReal+2*τ:=by
  constructor
  · rw [jw_unitPotential_eq_greenIntegral μ hK hτ hτU hB hz.le hzK]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=μ) hK.measurableSet] with a ha
    exact (jwUnitDiscGreen_positive hz (by linarith [hB a ha])
      (fun he=>hzK (he.symm ▸ ha))).le
  · have hGL:=jw_equilibrium_green_nonnegative hK μ hμ hMin hFin z hzK
    have hCorrection: jwUnitLogCorrection μ K z≤2*τ:=by
      refine (le_abs_self _).trans ((jw_unitCorrection_abs_bound μ hK hμ hτ hτU hB hz.le).trans ?_)
      nlinarith
    unfold jwUnitPotential
    linarith

theorem jw_unitPotential_limit_on_goodK (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    {x:ℂ}(hx:x∈K)(hEq:jwLogPotential μ x=jwLogEnergy μ):
    Tendsto (jwUnitPotential μ K) (𝓝[Kᶜ] x)
      (𝓝 ((jwLogEnergy μ).toReal+jwUnitLogCorrection μ K x)):=by
  have hDiam:∀a∈K,‖x-a‖≤1:=by
    intro a ha
    linarith [norm_sub_le x a,hB x hx,hB a ha]
  have hL:=jw_equilibrium_green_boundary_limit hK μ hμ hMin hFin hEq hDiam
  have hc:ContinuousAt (jwUnitLogCorrection μ K) x:=
    (jw_unitCorrection_harmonicAt μ hK hτ hτU hB (by linarith [hB x hx])).1.continuousAt
  have hct:Tendsto (jwUnitLogCorrection μ K) (𝓝[Kᶜ] x) (𝓝 (jwUnitLogCorrection μ K x)):=hc.tendsto.mono_left nhdsWithin_le_nhds
  have h:=((hct.const_add (jwLogEnergy μ).toReal).sub hL)
  have he:(fun z=>(jwLogEnergy μ).toReal+jwUnitLogCorrection μ K z-
      (jwExteriorPotential μ K z+(jwLogEnergy μ).toReal))=jwUnitPotential μ K:=by
    funext z;unfold jwUnitPotential;ring
  rw [he,sub_zero] at h
  exact h

theorem jw_unitPotential_goodK_range (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hμ:μ Kᶜ=0)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hB:∀a∈K,‖a‖≤τ)
    {x:ℂ}(hx:x∈K):
    |jwUnitLogCorrection μ K x|≤2*τ^2:=by
  have h:=jw_unitCorrection_abs_bound μ hK hμ hτ hτU hB
    (z:=x) (by linarith [hB x hx])
  refine h.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (hB x hx) (show 0≤2*τ by positivity)]

end Caloric.Actual
