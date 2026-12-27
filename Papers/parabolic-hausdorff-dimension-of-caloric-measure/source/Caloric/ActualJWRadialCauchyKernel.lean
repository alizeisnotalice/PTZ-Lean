import Caloric.ActualJWAngleLogIntegral

/-! Exact Cauchy flux of a single physical pole through a periodic
radial graph. The interior and exterior cases use different
single-valued logarithms, so no general winding theorem is imported. -/
noncomputable section
open scoped Topology
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_radial_graph_get_ne {c:ℂ}{ρ:ℝ→ℝ}(hPos:∀θ,0≤ρ θ){a:ℂ}
    (hRad:∀θ,ρ θ≠‖a-c‖)(θ:ℝ):jwRadialGraph c ρ θ≠a:=by
  intro h
  have hn:=congrArg (fun w:ℂ=>‖w-c‖) h
  rw [jwRadialGraph,show c+ρ θ • circleMap 0 1 θ-c=ρ θ • circleMap 0 1 θ by abel,
    norm_smul,Real.norm_of_nonneg (hPos θ),norm_circleMap_zero] at hn
  simp at hn
  exact hRad θ hn

theorem jw_actual_radial_kernel_inner
    (c a:ℂ)(ρ:ℝ→ℝ)(hρ:ContDiff ℝ 2 ρ)(hPer:Function.Periodic ρ (2*π))
    (hInside:∀θ,‖a-c‖<ρ θ):
    (∫ θ in (0:ℝ)..2*π,(deriv (jwRadialGraph c ρ) θ/
      (jwRadialGraph c ρ θ-a)).im)=2*π:=by
  let P:=jwRadialGraph c ρ
  let e:=circleMap 0 1
  let q:=fun θ=>(P θ-a)/e θ
  let q':ℝ→ℂ:=fun θ=>(deriv P θ*e θ-(P θ-a)*(e θ*I))/(e θ)^2
  have hPC:=jwRadialGraph_contDiff (c:=c) hρ
  have hPP:Function.Periodic P (2*π):=jwRadialGraph_periodic (c:=c) hPer
  have hP'(θ:ℝ):HasDerivAt P (deriv P θ) θ:=
    ((hPC.differentiable (by norm_num)) θ).hasDerivAt
  have hNe (θ:ℝ):e θ≠0:=jwAngleUnit_ne θ
  have hPN (θ:ℝ):P θ-a≠0:= sub_ne_zero.mpr
    (jw_radial_graph_get_ne (fun θ=>(norm_nonneg _).trans (hInside θ).le)
      (fun θ=>(hInside θ).ne') θ)
  have hQ'(θ:ℝ):HasDerivAt q (q' θ) θ:=
    ((hP' θ).sub_const a).div (hasDerivAt_circleMap 0 1 θ) (hNe θ)
  have hQ'C:Continuous q':=
    (((hPC.continuous_deriv (by norm_num)).mul (continuous_circleMap 0 1)).sub
      ((hPC.continuous.sub continuous_const).mul
        ((continuous_circleMap 0 1).mul continuous_const))).div
        ((continuous_circleMap 0 1).pow 2) (fun θ=>pow_ne_zero _ (hNe θ))
  have hQP:Function.Periodic q (2*π):=by
    intro θ
    simp only [q,e,hPP θ,periodic_circleMap 0 1 θ]
  have hQPos (θ:ℝ):0<(q θ).re:=by
    have he:e θ≠0:=hNe θ
    have hQ:q θ=(ρ θ:ℂ)+(c-a)/e θ:=by
      dsimp [q,P,jwRadialGraph]
      field_simp <;> ring
    have hAbs:=Complex.abs_re_le_norm ((c-a)/e θ)
    have hNorm:‖(c-a)/e θ‖=‖a-c‖:=by
      rw [norm_div,norm_sub_rev c a]
      simp [e,norm_circleMap_zero]
    rw [hNorm] at hAbs
    rw [hQ,Complex.add_re,Complex.ofReal_re]
    linarith [neg_le_abs ((c-a)/e θ).re,hInside θ]
  have hI:=jw_right_logDeriv_integral_zero q q' hQ' hQ'C hQP hQPos
  have hE (θ:ℝ):(q' θ/q θ).im=(deriv P θ/(P θ-a)).im-1:=by
    have he:e θ≠0:=hNe θ
    have hz:P θ-a≠0:=hPN θ
    have hh:q' θ/q θ=deriv P θ/(P θ-a)-I:=by
      dsimp [q',q]
      field_simp <;> ring
    rw [hh,Complex.sub_im,Complex.I_im]
  have hC:Continuous (fun θ=>(deriv P θ/(P θ-a)).im):=
    Complex.continuous_im.comp ((hPC.continuous_deriv (by norm_num)).div
      (hPC.continuous.sub continuous_const) hPN)
  simp_rw [hE] at hI
  rw [intervalIntegral.integral_sub (hC.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one] at hI
  linarith

theorem jw_actual_radial_kernel_outer
    (c a:ℂ)(ρ:ℝ→ℝ)(hρ:ContDiff ℝ 2 ρ)(hPer:Function.Periodic ρ (2*π))
    (hPos:∀θ,0≤ρ θ)(hOutside:∀θ,ρ θ<‖a-c‖):
    (∫ θ in (0:ℝ)..2*π,(deriv (jwRadialGraph c ρ) θ/
      (jwRadialGraph c ρ θ-a)).im)=0:=by
  let P:=jwRadialGraph c ρ
  let q:=fun θ=>(P θ-a)/(c-a)
  let q':ℝ→ℂ:=fun θ=>deriv P θ/(c-a)
  have hPC:=jwRadialGraph_contDiff (c:=c) hρ
  have hPP:Function.Periodic P (2*π):=jwRadialGraph_periodic (c:=c) hPer
  have hP'(θ:ℝ):HasDerivAt P (deriv P θ) θ:=
    ((hPC.differentiable (by norm_num)) θ).hasDerivAt
  have hne:c-a≠0:=by
    apply sub_ne_zero.mpr
    intro h
    have hh:=hOutside 0
    rw [h,sub_self,norm_zero] at hh
    exact (hPos 0).not_gt hh
  have hPN (θ:ℝ):P θ-a≠0:=sub_ne_zero.mpr
    (jw_radial_graph_get_ne hPos (fun θ=>(hOutside θ).ne) θ)
  have hQ'(θ:ℝ):HasDerivAt q (q' θ) θ:=
    ((hP' θ).sub_const a).div_const _
  have hQ'C:Continuous q':=(hPC.continuous_deriv (by norm_num)).div_const _
  have hQP:Function.Periodic q (2*π):=by
    intro θ
    simp only [q,hPP θ]
  have hQPos (θ:ℝ):0<(q θ).re:=by
    have hQ:q θ=1+(ρ θ • circleMap 0 1 θ)/(c-a):=by
      dsimp [q,P,jwRadialGraph]
      field_simp <;> ring
    have hNorm:‖(ρ θ • circleMap 0 1 θ)/(c-a)‖=ρ θ/‖a-c‖:=by
      rw [norm_div,norm_smul,Real.norm_of_nonneg (hPos θ),norm_circleMap_zero,
        norm_sub_rev c a]
      norm_num
    have hlt:ρ θ/‖a-c‖<1:=(div_lt_one (lt_of_le_of_lt (hPos θ) (hOutside θ))).mpr (hOutside θ)
    have hAbs:=Complex.abs_re_le_norm ((ρ θ • circleMap 0 1 θ)/(c-a))
    rw [hNorm] at hAbs
    rw [hQ,Complex.add_re,Complex.one_re]
    linarith [neg_le_abs ((ρ θ • circleMap 0 1 θ)/(c-a)).re]
  have hI:=jw_right_logDeriv_integral_zero q q' hQ' hQ'C hQP hQPos
  have hE (θ:ℝ):q' θ/q θ=deriv P θ/(P θ-a):=by
    have hh:=hPN θ
    dsimp [q',q]
    field_simp
  simpa only [hE] using hI

end Caloric.Actual
