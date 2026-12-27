import Caloric.ActualJWBoundaryLevelProfile
import Caloric.ActualJWEntropyOfRoot
import Caloric.ActualJWRadialHomotopy

/-! Common genuine physical level contour receiver. Every field uses
the same actual radial graph and same Green potential, not separate
existential choices. The inside and outside radius gates also
ensure that the contour can be deformed to a safe circular cut. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 2000000

def jwNormalizedContourEntropy (μ:Measure ℂ)(K:Set ℂ)(P:ℝ→ℂ):ℝ:=
  (2*π)⁻¹*jwRadialEntropy (jwCauchy μ K) P

def jwNormalizedContourPositive (μ:Measure ℂ)(K:Set ℂ)(P:ℝ→ℂ):ℝ:=
  (2*π)⁻¹*∫θ in (0:ℝ)..2*π,
    max 0 (Real.log ‖jwCauchy μ K (P θ)‖)*(jwCauchy μ K (P θ)*deriv P θ).im

structure JWPhysicalLevelContour (μ:Measure ℂ)(K A:Set ℂ)(c:ℂ)(γ B:ℝ) where
  inner : ℝ
  outer : ℝ
  level : ℝ
  radius : jwUnitDirections→ℝ
  inner_pos : (0:ℝ) < inner
  radius_continuous : Continuous radius
  radius_bounds : ∀e,radius e∈Ioo inner outer
  height_nonneg : 0≤level
  bound_pos : 0<B
  plateau_compact : IsCompact (jwStarRegion c radius)
  plateau_connected : IsConnected (jwStarRegion c radius)
  physical_interior : A⊆interior (jwStarRegion c radius)
  physical_inner : A⊆closedBall c inner
  plateau_inside : jwStarRegion c radius⊆ball c outer
  frontier_level : ∀z∈frontier (jwStarRegion c radius),jwExteriorPotential μ K z+γ=level
  collar_strict : ∀z∈ball c outer,z∉jwStarRegion c radius→level<jwExteriorPotential μ K z+γ
  radial_safe : ∀z,inner<‖z-c‖→‖z-c‖<outer→z∉K∧jwCauchy μ K z≠0
  circle_smooth : ContDiff ℝ 2 (radius∘jwAngleDirection)
  circle_periodic : Function.Periodic (radius∘jwAngleDirection) (2*π)
  circle_level : ∀θ,jwExteriorPotential μ K (jwRadialGraph c (radius∘jwAngleDirection) θ)+γ=level
  gradient_bound : ∀θ,‖jwCauchy μ K (jwRadialGraph c (radius∘jwAngleDirection) θ)‖≤B
  contour_flux : jwRadialFlux (jwCauchy μ K) (jwRadialGraph c (radius∘jwAngleDirection))=2*π*(μ A).toReal
  contour_green : (∫θ in (0:ℝ)..2*π,jwActualGreenOneForm μ K γ
      (jwRadialGraph c (radius∘jwAngleDirection) θ) (deriv (jwRadialGraph c (radius∘jwAngleDirection)) θ))=
      2*π*(jwNormalizedContourEntropy μ K (jwRadialGraph c (radius∘jwAngleDirection))+level)
  signed_entropy_bound : jwNormalizedContourEntropy μ K (jwRadialGraph c (radius∘jwAngleDirection))≤
      (μ A).toReal*Real.log B
  positive_entropy_bound : jwNormalizedContourPositive μ K (jwRadialGraph c (radius∘jwAngleDirection))≤
      (μ A).toReal*max 0 (Real.log B)
  positive_entropy_nonneg : 0≤jwNormalizedContourPositive μ K (jwRadialGraph c (radius∘jwAngleDirection))
  entropy_le_positive : jwNormalizedContourEntropy μ K (jwRadialGraph c (radius∘jwAngleDirection))≤
      jwNormalizedContourPositive μ K (jwRadialGraph c (radius∘jwAngleDirection))

theorem jwCauchy_union (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    {z:ℂ}(hz:z∉A∪J):jwCauchy μ (A∪J) z=jwCauchy μ A z+jwCauchy μ J z:=by
  unfold jwCauchy
  obtain ⟨d,hd,hs⟩:=jwExterior_compact_separation hA (fun h=>hz (Or.inl h))
  obtain ⟨e,he,ht⟩:=jwExterior_compact_separation hJ (fun h=>hz (Or.inr h))
  exact setIntegral_union hDisj hJ.measurableSet
    (jwCauchyKernel_integrableOn μ hA hd hs) (jwCauchyKernel_integrableOn μ hJ he ht)

theorem jwStarRegion_subset_ball (c:ℂ)(σ:jwUnitDirections→ℝ){b:ℝ}
    (hPos:∀e,0<σ e)(hUp:∀e,σ e<b):jwStarRegion c σ⊆ball c b:=by
  rintro z ⟨⟨e,t⟩,ht,rfl⟩
  rw [mem_ball,dist_eq_norm,jwPolar_norm c e (mul_nonneg ht.2.1 (hPos e).le)]
  exact ((mul_le_mul_of_nonneg_right ht.2.2 (hPos e).le).trans (by simp)).trans_lt (hUp e)

end Caloric.Actual
