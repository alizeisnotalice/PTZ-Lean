import Caloric.ActualJWInfinityFlux
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! Literal scaled outer normal-flux expression in JW Lemma 3.1.
At radius S=|z|, applying the genuine real differential in direction
z multiplies its outward normal derivative by S, exactly the arc
length factor for a circle.  This module proves a uniform error
bound for that actual expression; it does not assume the finite
level-set Green identity or count its critical points. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex
set_option maxHeartbeats 1800000

theorem jwCauchy_logNorm_radial_derivative (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖)(hne:jwCauchy μ K z≠0):
    fderiv ℝ (fun w=>Real.log ‖jwCauchy μ K w‖) z z=
      (z*jwCauchyDeriv μ K z/jwCauchy μ K z).re:=by
  have hc:HasDerivAt (jwCauchy μ K) (jwCauchyDeriv μ K z) z:=
    jwCauchy_hasDerivAt μ hK hδ hSep
  have hr:=hc.hasFDerivAt.restrictScalars ℝ
  have hlog:HasFDerivAt (fun w:ℂ=>jwExteriorLog w 0)
      (jwLogDifferential (jwCauchy μ K z) 0) (jwCauchy μ K z):=
    jwExteriorLog_hasFDerivAt hne
  have hComp:=hlog.comp z hr
  have hFn:(fun w=>jwExteriorLog (jwCauchy μ K w) 0)=
      (fun w=>Real.log ‖jwCauchy μ K w‖):=by funext w;simp [jwExteriorLog]
  rw [←hFn]
  change (fderiv ℝ ((fun w=>jwExteriorLog w 0)∘jwCauchy μ K) z) z=_
  rw [hComp.fderiv]
  change jwLogDifferential (jwCauchy μ K z) 0 (z*jwCauchyDeriv μ K z)=_
  rw [jwLogDifferential_complex_apply,jwCauchyKernel,sub_zero,div_eq_mul_inv]

def jwOuterFluxDensity (μ:Measure ℂ)(K:Set ℂ)(γ:ℝ)(z:ℂ):ℝ:=
  (fderiv ℝ (jwExteriorPotential μ K) z) z * Real.log ‖jwCauchy μ K z‖ -
  (jwExteriorPotential μ K z+γ)*
    (fderiv ℝ (fun w=>Real.log ‖jwCauchy μ K w‖) z) z

private theorem jw_abs_sub_le (x y:ℝ):|x-y|≤|x|+|y|:=by
  simpa only [Real.norm_eq_abs] using norm_sub_le x y

/-- Pure arithmetic reduction of the cancellation of the two
logarithmic leading terms.  The five hypotheses are discharged by
the actual compact probability estimates, not by numerical data. -/
theorem jw_outer_flux_scalar_bound {ε A b e g L γ:ℝ}
    (hε0:0≤ε)(hε:ε≤1/4)(hA:|A-1|≤2*ε)(hb:|b|≤24*ε)
    (he:|e|≤4*ε)(hg:|g|≤2*ε):
    |A*(-L+e)-(L+γ+g)*(-1+b)-γ|≤
      ε*(26*|L|+24*|γ|+34):=by
  have hA':|A|≤2:=by
    have h1:|A|=|(A-1)+1|:=by rw [sub_add_cancel]
    rw [h1]
    exact (abs_add_le _ _).trans (by rw [abs_one];linarith)
  have hg':|g|≤1:=by linarith
  have hLg:|L+γ+g|≤|L|+|γ|+1:=by
    have h:=abs_add_le (L+γ) g
    have h':=abs_add_le L γ
    linarith
  have hT1:|(1-A)*L|≤(2*ε)*|L|:=by
    rw [abs_mul,abs_sub_comm 1 A]
    exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  have hT2:|A*e|≤2*(4*ε):=by
    rw [abs_mul]
    exact mul_le_mul hA' he (abs_nonneg _) (by norm_num)
  have hT3:|(L+γ+g)*b|≤(|L|+|γ|+1)*(24*ε):=by
    rw [abs_mul]
    exact mul_le_mul hLg hb (abs_nonneg _) (by positivity)
  rw [show A*(-L+e)-(L+γ+g)*(-1+b)-γ=
    ((1-A)*L+A*e+g)-(L+γ+g)*b by ring]
  refine (jw_abs_sub_le _ _).trans ?_
  have hTri:=abs_add_le ((1-A)*L+A*e) g
  have hTri':=abs_add_le ((1-A)*L) (A*e)
  nlinarith [hT1,hT2,hT3,hTri,hTri']


theorem jw_outerFlux_algebraic_error {z C C':ℂ}{ε U γ:ℝ}
    (hS:0<‖z‖)(hε0:0≤ε)(hε:ε≤1/4)
    (hC:‖z*C-1‖≤2*ε)(hD:‖z^2*C'+1‖≤10*ε)
    (hg:|U-Real.log ‖z‖|≤2*ε):
    |(z*C).re*Real.log ‖C‖-(U+γ)*(z*C'/C).re-γ|≤
      ε*(26*|Real.log ‖z‖|+24*|γ|+34):=by
  obtain ⟨hzNe,hCNe,hRatio⟩:=jwCauchy_logderiv_error hε0 hε hC hD
  let L:=Real.log ‖z‖
  let A:ℝ:=(z*C).re
  let b:ℝ:=(z*C'/C).re+1
  let e:ℝ:=Real.log ‖C‖+L
  let g:ℝ:=U-L
  have hA:|A-1|≤2*ε:=by
    have h:=Complex.abs_re_le_norm (z*C-1)
    simpa [A] using h.trans hC
  have hb:|b|≤24*ε:=by
    have h:=Complex.abs_re_le_norm (z*C'/C+1)
    simpa [b] using h.trans hRatio
  have he:|e|≤4*ε:=by
    have hSmall:‖1-z*C‖≤1/2:=by rw [norm_sub_rev];linarith
    have hh:=jw_log_one_sub_small (1-z*C) hSmall
    have heq:1-(1-z*C)=z*C:=by ring
    rw [heq,norm_mul,Real.log_mul hS.ne' (norm_ne_zero_iff.mpr hCNe)] at hh
    have hNorm:‖1-z*C‖≤2*ε:=by rwa [norm_sub_rev]
    unfold e L
    rw [add_comm]
    exact hh.trans (by linarith)
  have h:=jw_outer_flux_scalar_bound (A:=A) (b:=b) (e:=e) (g:=g) (L:=L) (γ:=γ)
    hε0 hε hA hb he hg
  have hEq:A*(-L+e)-(L+γ+g)*(-1+b)-γ=
      (z*C).re*Real.log ‖C‖-(U+γ)*(z*C'/C).re-γ:=by
    unfold A b e g L
    ring
  rw [hEq] at h
  exact h

theorem jwOuterFluxDensity_formula (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}{δ γ:ℝ}(hδ:0<δ)
    (hSep:∀a∈K,δ≤‖z-a‖)(hne:jwCauchy μ K z≠0):
    jwOuterFluxDensity μ K γ z=
      (z*jwCauchy μ K z).re*Real.log ‖jwCauchy μ K z‖ -
      (jwExteriorPotential μ K z+γ)*(z*jwCauchyDeriv μ K z/jwCauchy μ K z).re:=by
  unfold jwOuterFluxDensity
  rw [(jwExteriorPotential_hasFDerivAt μ hK hδ hSep).fderiv,
    jwExteriorPotentialDerivative_cauchy μ hK hδ hSep,
    jwCauchy_logNorm_radial_derivative μ hK hδ hSep hne]

/-- Quantitative actual outer-circle cancellation. -/
theorem jwOuterFluxDensity_error (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){z:ℂ}{R γ:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R)(hS:0<‖z‖)(hBig:4*R≤‖z‖):
    |jwOuterFluxDensity μ K γ z-γ|≤
      (R/‖z‖)*(26*|Real.log ‖z‖|+24*|γ|+34):=by
  let ε:=R/‖z‖
  have hε0:0≤ε:=div_nonneg hR hS.le
  have hε:ε≤1/4:=by apply (div_le_iff₀ hS).2;linarith
  have hBig':2*R≤‖z‖:=by linarith
  have hC:‖z*jwCauchy μ K z-1‖≤2*ε:=
    (jwCauchy_scaled_error μ hK hMass hR hRad hS hBig').trans_eq (by unfold ε;ring)
  have hD:‖z^2*jwCauchyDeriv μ K z+1‖≤10*ε:=
    (jwCauchy_deriv_scaled_error μ hK hMass hR hRad hS hBig').trans_eq (by unfold ε;ring)
  obtain ⟨_,hne,_⟩:=jwCauchy_logderiv_error hε0 hε hC hD
  have hU:|jwExteriorPotential μ K z-Real.log ‖z‖|≤2*ε:=
    (jwExteriorPotential_infinity_error μ hK hMass hR hRad hS hBig').trans_eq (by unfold ε;ring)
  have hSep:∀a∈K,‖z‖/2≤‖z-a‖:=by
    intro a ha
    have hh:‖z‖≤‖z-a‖+‖a‖:=calc
      _=‖z-a+a‖:=by rw [sub_add_cancel]
      _≤_:=norm_add_le _ _
    linarith [hRad a ha]
  rw [jwOuterFluxDensity_formula μ hK (half_pos hS) hSep hne]
  exact jw_outerFlux_algebraic_error hS hε0 hε hC hD hU

end Caloric.Actual
