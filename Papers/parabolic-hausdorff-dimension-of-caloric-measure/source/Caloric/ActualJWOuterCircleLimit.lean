import Caloric.ActualJWOuterFlux
import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Actual circle integration of the scaled exterior normal flux.
This closes the infinity boundary contribution (31) separately
from the finite-domain Green identity and critical levels. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jwExteriorPotential_measurable (μ:Measure ℂ)[IsFiniteMeasure μ](K:Set ℂ):Measurable (jwExteriorPotential μ K):=by
  have h:Measurable (fun p : ℂ × ℂ =>jwExteriorLog p.1 p.2):=
    Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ.restrict K)).measurable

theorem jwCauchy_measurable (μ:Measure ℂ)[IsFiniteMeasure μ](K:Set ℂ):Measurable (jwCauchy μ K):=by
  have h:Measurable (fun p : ℂ × ℂ =>jwCauchyKernel p.1 p.2):=
    (measurable_fst.sub measurable_snd).inv
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ.restrict K)).measurable

theorem jwCauchyDeriv_measurable (μ:Measure ℂ)[IsFiniteMeasure μ](K:Set ℂ):Measurable (jwCauchyDeriv μ K):=by
  have h:Measurable (fun p : ℂ × ℂ =>jwCauchyKernelDeriv p.1 p.2):=
    ((measurable_fst.sub measurable_snd).pow_const 2).inv.neg
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=μ.restrict K)).measurable

def jwOuterFluxAlgebraic (μ:Measure ℂ)(K:Set ℂ)(γ:ℝ)(z:ℂ):ℝ:=
  (z*jwCauchy μ K z).re * Real.log ‖jwCauchy μ K z‖ -
  (jwExteriorPotential μ K z+γ)*(z*jwCauchyDeriv μ K z/jwCauchy μ K z).re

theorem jwOuterFluxAlgebraic_measurable (μ:Measure ℂ)[IsFiniteMeasure μ](K:Set ℂ)(γ:ℝ):
    Measurable (jwOuterFluxAlgebraic μ K γ):=by
  have hC:=jwCauchy_measurable μ K
  have hC':=jwCauchyDeriv_measurable μ K
  exact ((Complex.continuous_re.measurable.comp (measurable_id.mul hC)).mul
      (Real.measurable_log.comp hC.norm)).sub
    (((jwExteriorPotential_measurable μ K).add_const γ).mul
      (Complex.continuous_re.measurable.comp ((measurable_id.mul hC').div hC)))

theorem jwOuterFluxDensity_eq_algebraic (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){γ:ℝ}{z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖)(hne:jwCauchy μ K z≠0):
    jwOuterFluxDensity μ K γ z=jwOuterFluxAlgebraic μ K γ z:=by
  rw [jwOuterFluxDensity,jwOuterFluxAlgebraic,
    (jwExteriorPotential_hasFDerivAt μ hK hδ hSep).fderiv,
    jwExteriorPotentialDerivative_cauchy μ hK hδ hSep,
    jwCauchy_logNorm_radial_derivative μ hK hδ hSep hne]

theorem jwOuterFluxDensity_far_eq_algebraic (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){z:ℂ}{R γ:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R)(hS:0<‖z‖)(hBig:4*R≤‖z‖):
    jwOuterFluxDensity μ K γ z=jwOuterFluxAlgebraic μ K γ z:=by
  let ε:=R/‖z‖
  have hε0:0≤ε:=div_nonneg hR hS.le
  have hε:ε≤1/4:=by apply (div_le_iff₀ hS).2;linarith
  have hBig':2*R≤‖z‖:=by linarith
  have hC:‖z*jwCauchy μ K z-1‖≤2*ε:=
    (jwCauchy_scaled_error μ hK hMass hR hRad hS hBig').trans_eq (by unfold ε;ring)
  have hD:‖z^2*jwCauchyDeriv μ K z+1‖≤10*ε:=
    (jwCauchy_deriv_scaled_error μ hK hMass hR hRad hS hBig').trans_eq (by unfold ε;ring)
  obtain ⟨_,hCNe,_⟩:=jwCauchy_logderiv_error hε0 hε hC hD
  have hSep:∀a∈K,‖z‖/2≤‖z-a‖:=by
    intro a ha
    have hh:‖z‖≤‖z-a‖+‖a‖:=calc
      _=‖z-a+a‖:=by rw [sub_add_cancel]
      _≤_:=norm_add_le _ _
    linarith [hRad a ha]
  exact jwOuterFluxDensity_eq_algebraic μ hK (half_pos hS) hSep hCNe

/-- Actual circle average, with the correct arc-length multiplier
already built into jwOuterFluxDensity. -/
theorem jwOuterFluxCircle_error (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){R γ S:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R)(hS:0<S)(hBig:4*R≤S):
    |Real.circleAverage (jwOuterFluxDensity μ K γ) 0 S-γ|≤
      (R/S)*(26*|Real.log S|+24*|γ|+34):=by
  let F:=jwOuterFluxAlgebraic μ K γ
  let B:ℝ:=(R/S)*(26*|Real.log S|+24*|γ|+34)
  have hNorm (z:ℂ)(hz:z∈sphere (0:ℂ) |S|):‖z‖=S:=by
    have h:=mem_sphere.mp hz
    rwa [dist_zero_right,abs_of_pos hS] at h
  have hEq:EqOn (jwOuterFluxDensity μ K γ) F (sphere (0:ℂ) |S|):=by
    intro z hz
    exact jwOuterFluxDensity_far_eq_algebraic μ hK hMass hR hRad
      (by rw [hNorm z hz];exact hS) (by rw [hNorm z hz];exact hBig)
  have hError (z:ℂ)(hz:z∈sphere (0:ℂ) |S|):|F z-γ|≤B:=by
    have h:=jwOuterFluxDensity_error (γ:=γ) μ hK hMass hR hRad
      (by rw [hNorm z hz];exact hS) (by rw [hNorm z hz];exact hBig)
    rw [hEq hz,hNorm z hz] at h
    exact h
  have hMeas:Measurable F:=jwOuterFluxAlgebraic_measurable μ K γ
  have hI:CircleIntegrable F 0 S:=by
    rw [CircleIntegrable,intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt two_pi_pos)]
    letI:IsFiniteMeasure ((volume:Measure ℝ).restrict (Ioc 0 (2*π))):=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
    apply Integrable.of_bound (hMeas.comp (continuous_circleMap 0 S).measurable).aestronglyMeasurable (B+|γ|)
    exact ae_of_all _ fun θ=>by
      have h:=hError (circleMap 0 S θ) (circleMap_mem_sphere' 0 S θ)
      change ‖F (circleMap 0 S θ)‖≤B+|γ|
      rw [Real.norm_eq_abs]
      have hTri:=abs_add_le (F (circleMap 0 S θ)-γ) γ
      rw [sub_add_cancel] at hTri
      linarith
  have hUp:Real.circleAverage F 0 S≤γ+B:=
    Real.circleAverage_mono_on_of_le_circle hI (fun z hz=>by
      have h:= (abs_le.mp (hError z hz)).2
      linarith)
  have hLo:γ-B≤Real.circleAverage F 0 S:=by
    rw [←Real.circleAverage_const (γ-B) 0 S]
    have hConst:CircleIntegrable (fun _=>γ-B) 0 S:=by
      unfold CircleIntegrable;exact intervalIntegrable_const
    apply Real.circleAverage_mono hConst hI
    intro z hz
    have hL: -B≤F z-γ:=(abs_le.mp (hError z hz)).1
    linarith
  rw [Real.circleAverage_congr_sphere hEq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem jwOuterFluxCircle_tendsto (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){R γ:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R):
    Tendsto (fun S:ℝ=>Real.circleAverage (jwOuterFluxDensity μ K γ) 0 S) atTop (𝓝 γ):=by
  have hLog:Tendsto (fun S:ℝ=>Real.log S/S) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hInv:Tendsto (fun S:ℝ=>S⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have hErr:Tendsto (fun S:ℝ=>(R/S)*(26*|Real.log S|+24*|γ|+34)) atTop (𝓝 0):=by
    have hSum:Tendsto (fun S:ℝ=> (26*R)*(Real.log S/S)+(R*(24*|γ|+34))*S⁻¹)
        atTop (𝓝 0):=by simpa using (hLog.const_mul (26*R)).add (hInv.const_mul (R*(24*|γ|+34)))
    apply hSum.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with S hS
    rw [abs_of_nonneg (Real.log_nonneg hS)]
    ring
  have hBd:∀ᶠ S:ℝ in atTop,‖Real.circleAverage (jwOuterFluxDensity μ K γ) 0 S-γ‖≤
      (R/S)*(26*|Real.log S|+24*|γ|+34):=by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*R)] with S hS hBig
    simpa only [Real.norm_eq_abs] using jwOuterFluxCircle_error μ hK hMass hR hRad (by linarith) hBig
  have hZero:Tendsto (fun S:ℝ=>Real.circleAverage (jwOuterFluxDensity μ K γ) 0 S-γ) atTop (𝓝 0):=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) hBd hErr)
  simpa using hZero.add_const γ

end Caloric.Actual
