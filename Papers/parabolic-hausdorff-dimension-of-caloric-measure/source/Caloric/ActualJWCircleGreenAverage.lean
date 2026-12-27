import Caloric.ActualJWCriticalCircle
import Caloric.ActualJWOuterCircleLimit

noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real Complex

def jwNormalizedCircleGreen (μ:Measure ℂ)(K:Set ℂ)(γ:ℝ)(c:ℂ)(r:ℝ):ℝ:=
  (2*π)⁻¹*∫θ in (0:ℝ)..2*π,jwActualGreenOneForm μ K γ
    (circleMap c r θ) (circleMap 0 r θ*I)

theorem jwNormalizedCircleGreen_eq_average (μ:Measure ℂ)(K:Set ℂ)(γ:ℝ)(c:ℂ)(r:ℝ):
    jwNormalizedCircleGreen μ K γ c r=Real.circleAverage
      (fun z=>jwActualGreenOneForm μ K γ z (I*(z-c))) c r:=by
  unfold jwNormalizedCircleGreen
  rw [Real.circleAverage_def,smul_eq_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change jwActualGreenOneForm μ K γ (circleMap c r θ) (circleMap 0 r θ*I)=
    jwActualGreenOneForm μ K γ (circleMap c r θ) (I*(circleMap c r θ-c))
  rw [circleMap_sub_center,mul_comm I]

theorem jwNormalizedCircleGreen_critical (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)(hConn:IsPreconnected Kᶜ)
    {R:ℝ}(hR:0≤R)(hRad:∀a∈K,‖a‖≤R)(γ:ℝ)
    {ξ:ℂ}(hξ:ξ∉K)(hC:jwCauchy μ K ξ=0){m:ℕ}
    (hOrder:analyticOrderAt (jwCauchy μ K) ξ=m):
    Tendsto (jwNormalizedCircleGreen μ K γ ξ) (𝓝[>] (0:ℝ))
      (𝓝 (-(m:ℝ)*(jwExteriorPotential μ K ξ+γ))):=by
  obtain ⟨n,hn,hOrder',g,hg,hgNe,hf⟩:=jwCauchy_critical_finite_order μ hK hMass hConn hR hRad hξ hC
  have he:n=m:=by exact_mod_cast hOrder'.symm.trans hOrder
  subst n
  have he:jwNormalizedCircleGreen μ K γ ξ=(fun r=>Real.circleAverage (fun z=>jwActualGreenOneForm μ K γ z (I*(z-ξ))) ξ r):=
    funext (jwNormalizedCircleGreen_eq_average μ K γ ξ)
  rw [he]
  exact jw_actual_critical_circle_limit μ hK hξ γ hn hg hgNe hf

theorem jwNormalizedCircleGreen_infty (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1){R γ:ℝ}
    (hR:0≤R)(hRad:∀a∈K,‖a‖≤R):
    Tendsto (jwNormalizedCircleGreen μ K γ 0) atTop (𝓝 γ):=by
  apply (jwOuterFluxCircle_tendsto μ hK hMass hR hRad).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*R)] with S hS hBig
  rw [jwNormalizedCircleGreen_eq_average]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hN:‖z‖=S:=by simpa [mem_sphere,dist_zero_right,abs_of_nonneg (show 0≤S by linarith)] using hz
  change jwOuterFluxDensity μ K γ z=jwActualGreenOneForm μ K γ z (I*(z-0))
  rw [jwOuterFluxDensity_far_eq_algebraic μ hK hMass hR hRad (by rw [hN];linarith) (by rwa [hN])]
  rw [jwActualGreenOneForm,jwGreenOneForm_apply,jwOuterFluxAlgebraic,sub_zero]
  have h1:(jwCauchy μ K z*(I*z)).im=(z*jwCauchy μ K z).re:=by
    rw [show jwCauchy μ K z*(I*z)=(z*jwCauchy μ K z)*I by ring,Complex.mul_I_im]
  have h2:((jwCauchyDeriv μ K z/jwCauchy μ K z)*(I*z)).im=
      (z*jwCauchyDeriv μ K z/jwCauchy μ K z).re:=by
    rw [show (jwCauchyDeriv μ K z/jwCauchy μ K z)*(I*z)=
      (z*jwCauchyDeriv μ K z/jwCauchy μ K z)*I by ring,Complex.mul_I_im]
  rw [h1,h2,mul_comm (Real.log ‖jwCauchy μ K z‖)]

end Caloric.Actual
