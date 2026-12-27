import Caloric.ActualJWPhysicalContour

noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 2000000

theorem jw_physical_contour_of_root (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (c:ℂ)(γ:ℝ){a b B h:ℝ}(ha:0<a)(hB:0<B)(hh:0≤h)
    (σ:jwUnitDirections→ℝ)(hσ:Continuous σ)
    (hBounds:∀e,σ e∈Ioo a b)
    (hLevel:∀e,jwExteriorPotential μ (A∪J) (c+σ e • e.val)+γ=h)
    (hInside:∀x∈A,‖x-c‖≤a)(hOutside:∀x∈J,b≤‖x-c‖)
    (hStrict:∀z∉jwStarRegion c σ,‖z-c‖<b→h<jwExteriorPotential μ (A∪J) z+γ)
    (hSmooth:ContDiff ℝ 2 (σ∘jwAngleDirection))
    (hPer:Function.Periodic (σ∘jwAngleDirection) (2*π))
    (hRad:∀e:jwUnitDirections,∀t∈Ioo a b,
      0<((jwCauchy μ A (c+t • e.val)+jwCauchy μ J (c+t • e.val))*e.val).re)
    (hGrad:∀e,‖jwCauchy μ (A∪J) (c+σ e • e.val)‖≤B):
    ∃Q:JWPhysicalLevelContour μ (A∪J) A c γ B,Q.inner=a∧Q.outer=b∧Q.radius=σ:=by
  let K:=A∪J
  let C:=jwCauchy μ K
  let C₁:=jwCauchyDeriv μ K
  let G:=fun z=>jwExteriorPotential μ K z+γ
  let ρ:=σ∘jwAngleDirection
  let P:=jwRadialGraph c ρ
  have hK:IsCompact K:=hA.union hJ
  have hPos(e:jwUnitDirections):0<σ e:=ha.trans (hBounds e).1
  have hClosed:A⊆closedBall c a:=fun z hz=>by simpa only [mem_closedBall,dist_eq_norm] using hInside z hz
  have hLow:=jwStarRegion_inner_closedBall_interior c σ hσ ha (fun e=>(hBounds e).1)
  have hFront:=jwStarRegion_frontier_eq c σ hσ ha (fun e=>(hBounds e).1.le)
  have hSafe(z:ℂ)(hza:a<‖z-c‖)(hzb:‖z-c‖<b):z∉K∧C z≠0:=by
    have hOff:z∉K:=by
      intro hz
      rcases hz with hz|hz
      · exact (not_le_of_gt hza) (hInside z hz)
      · exact (not_le_of_gt hzb) (hOutside z hz)
    have hzNe:z≠c:=fun he=>by subst z;simp at hza;linarith
    let e:=jwUnitFromCenter c z
    have he:c+‖z-c‖ • e.val=z:=(jwUnitFromCenter_reconstruct hzNe).symm
    have hr:=hRad e ‖z-c‖ ⟨hza,hzb⟩
    rw [he,←jwCauchy_union μ hA hJ hDisj hOff] at hr
    exact ⟨hOff,fun heq=>by change C z=0 at heq;change 0<(C z*e.val).re at hr;rw [heq,zero_mul,Complex.zero_re] at hr;exact lt_irrefl _ hr⟩
  have hPN(θ:ℝ):‖P θ-c‖=ρ θ:=by
    change ‖c+ρ θ • circleMap 0 1 θ-c‖=ρ θ
    exact jwPolar_norm c (jwAngleDirection θ) (hPos (jwAngleDirection θ)).le
  have hPS(θ:ℝ):P θ∉K∧C (P θ)≠0:=hSafe _ (by rw [hPN];exact (hBounds _).1) (by rw [hPN];exact (hBounds _).2)
  have hPC:ContDiff ℝ 2 P:=jwRadialGraph_contDiff hSmooth
  have hPP:Function.Periodic P (2*π):=jwRadialGraph_periodic hPer
  have hLev(θ:ℝ):G (P θ)=h:=hLevel (jwAngleDirection θ)
  have hGd(θ:ℝ):HasFDerivAt G (jwReForm (C (P θ))) (P θ):=by
    obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK (hPS θ).1
    have hd:=(jwExteriorPotential_hasFDerivAt μ hK hδ hSep).add_const γ
    rw [jwExteriorPotentialDerivative_eq_inner_cauchy μ hK hδ hSep] at hd
    exact hd
  have hR(θ:ℝ):0<(C (P θ)*circleMap 0 1 θ).re:=by
    rw [show C (P θ)=jwCauchy μ A (P θ)+jwCauchy μ J (P θ) from jwCauchy_union μ hA hJ hDisj (hPS θ).1]
    exact hRad (jwAngleDirection θ) (ρ θ) (hBounds _)
  have hD(θ:ℝ):HasDerivAt C (C₁ (P θ)) (P θ):=by
    obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK (hPS θ).1
    exact jwCauchy_hasDerivAt μ hK hδ hSep
  have hCC:Continuous (C∘P):=continuous_iff_continuousAt.mpr fun θ=>(hD θ).continuousAt.comp hPC.continuous.continuousAt
  have hC₁C:Continuous (C₁∘P):=continuous_iff_continuousAt.mpr fun θ=>
    (jwCauchyDeriv_differentiableAt_exterior μ hK (hPS θ).1).continuousAt.comp hPC.continuous.continuousAt
  have hPV(θ:ℝ):(C (P θ)*deriv P θ).im=‖C (P θ)‖*‖deriv P θ‖:=
    jw_radial_level_cauchy_flux_pointwise G C c ρ hSmooth
      (fun θ=>hPos (jwAngleDirection θ)) h hLev hGd hR θ
  have hFnon(θ:ℝ):0≤(C (P θ)*deriv P θ).im:=by rw [hPV];positivity
  have hCeq(θ:ℝ):C (P θ)=jwCauchy μ A (P θ)+jwCauchy μ J (P θ):=
    jwCauchy_union μ hA hJ hDisj (hPS θ).1
  have hFlux:jwRadialFlux C P=2*π*(μ A).toReal:=by
    have hFlux':=jw_actual_radial_twoPiece_flux μ hA hJ c ρ hSmooth hPer
      (fun θ=>(hPos (jwAngleDirection θ)).le)
      (fun θ x hx=>(hInside x hx).trans_lt (hBounds (jwAngleDirection θ)).1)
      (fun θ x hx=>(hBounds (jwAngleDirection θ)).2.trans_le (hOutside x hx))
    unfold jwRadialFlux at *
    simpa only [hCeq] using hFlux'
  have hEnt:=jw_actual_radial_green_entropy G C C₁ P hPC hPP h hLev hD hC₁C hR
  have hSigned:=jw_actual_radial_entropy_upper C P hPC hCC (fun θ=>(hPS θ).2) hFnon hB
    (fun θ=>hGrad (jwAngleDirection θ))
  have hPlus:=jwRadialPositiveEntropy_upper C P hPC hCC (fun θ=>(hPS θ).2) hFnon hB
    (fun θ=>hGrad (jwAngleDirection θ))
  rw [hFlux] at hSigned hPlus
  have hpi:0<2*π:=Real.two_pi_pos
  have hLog:Continuous (fun θ=>Real.log ‖C (P θ)‖):=hCC.norm.log (fun θ=>norm_ne_zero_iff.mpr (hPS θ).2)
  have hFC:Continuous (fun θ=>(C (P θ)*deriv P θ).im):=
    Complex.continuous_im.comp (hCC.mul (hPC.continuous_deriv (by norm_num)))
  have hCompare:jwRadialEntropy C P≤∫θ in (0:ℝ)..2*π,max 0 (Real.log ‖C (P θ)‖)*(C (P θ)*deriv P θ).im:=by
    unfold jwRadialEntropy
    apply intervalIntegral.integral_mono_on hpi.le
      ((hLog.mul hFC).intervalIntegrable _ _) (((continuous_const.max hLog).mul hFC).intervalIntegrable _ _)
    intro θ _
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hFnon θ)
  refine ⟨{
    inner:=a,outer:=b,level:=h,radius:=σ,inner_pos:=ha,radius_continuous:=hσ,
    radius_bounds:=hBounds,height_nonneg:=hh,bound_pos:=hB,
    plateau_compact:=jwStarRegion_compact c σ hσ,plateau_connected:=jwStarRegion_connected c σ,
    physical_interior:=hClosed.trans hLow,physical_inner:=hClosed,
    plateau_inside:=jwStarRegion_subset_ball c σ hPos (fun e=>(hBounds e).2),
    frontier_level:=?_,collar_strict:=?_,radial_safe:=hSafe,circle_smooth:=hSmooth,circle_periodic:=hPer,
    circle_level:=hLev,gradient_bound:=fun θ=>hGrad (jwAngleDirection θ),contour_flux:=hFlux,
    contour_green:=?_,signed_entropy_bound:=?_,positive_entropy_bound:=?_,positive_entropy_nonneg:=?_,entropy_le_positive:=?_},rfl,rfl,rfl⟩
  · intro z hz
    rw [hFront] at hz
    obtain ⟨e,rfl⟩:=hz
    exact hLevel e
  · intro z hz hn
    exact hStrict z hn (by simpa only [mem_ball,dist_eq_norm] using hz)
  · change jwRadialGreenIntegral G C (fun z=>C₁ z/C z) P=2*π*((2*π)⁻¹*jwRadialEntropy C P+h)
    rw [hEnt]
    field_simp [hpi.ne']
  · change (2*π)⁻¹*jwRadialEntropy C P≤(μ A).toReal*Real.log B
    calc
      _ ≤ (2*π)⁻¹*(Real.log B*(2*π*(μ A).toReal)):=mul_le_mul_of_nonneg_left hSigned (inv_nonneg.mpr hpi.le)
      _ = _:=by field_simp [hpi.ne'] <;> ring
  · change (2*π)⁻¹*(∫θ in (0:ℝ)..2*π,max 0 (Real.log ‖C (P θ)‖)*(C (P θ)*deriv P θ).im)≤(μ A).toReal*max 0 (Real.log B)
    calc
      _ ≤ (2*π)⁻¹*(max 0 (Real.log B)*(2*π*(μ A).toReal)):=mul_le_mul_of_nonneg_left hPlus (inv_nonneg.mpr hpi.le)
      _ = _:=by field_simp [hpi.ne'] <;> ring
  · apply mul_nonneg (inv_nonneg.mpr hpi.le)
    apply intervalIntegral.integral_nonneg hpi.le
    intro θ _
    exact mul_nonneg (le_max_left _ _) (hFnon θ)
  · exact mul_le_mul_of_nonneg_left hCompare (inv_nonneg.mpr hpi.le)

end Caloric.Actual
