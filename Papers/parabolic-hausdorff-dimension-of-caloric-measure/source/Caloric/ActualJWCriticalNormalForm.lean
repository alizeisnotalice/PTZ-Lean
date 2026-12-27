import Caloric.ActualJWGreenSmoothStokes
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Actual local analytic normal form of Green levels at a critical
point of finite order. This is a genuine local inverse chart and
exact monomial real part, not a prescribed saddle multiplicity or
Jordan turning assumption. Source-only. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Classical RealInnerProductSpace
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real InnerProductSpace
set_option maxHeartbeats 3000000

theorem jwExterior_local_primitive_with_derivative (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    ∃F:ℂ→ℂ,AnalyticAt ℂ F z ∧
      (deriv F)=ᶠ[𝓝 z](jwCauchy μ K) ∧
      (fun w=>jwExteriorPotential μ K w)=ᶠ[𝓝 z](fun w=>(F w).re):=by
  obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hz
  let s:=ball z (δ/2)
  have hSO:IsOpen s:=isOpen_ball
  have hzS:z∈s:=mem_ball_self (half_pos hδ)
  have hS:s⊆Kᶜ:=by
    intro w hw h
    have hD:‖w-z‖<δ/2:=by simpa [s,mem_ball,dist_eq_norm] using hw
    linarith [hSep w h,norm_sub_rev z w]
  have hDiff:DifferentiableOn ℂ (jwCauchy μ K) s:=
    (jwCauchy_differentiableOn_exterior μ hK).mono hS
  have hConv:Convex ℝ s:=convex_ball _ _
  obtain ⟨g,hg⟩:=hConv.exists_forall_hasDerivWithinAt hDiff
  let A:ℂ:=((jwExteriorPotential μ K z-(g z).re:ℝ):ℂ)
  let F (w:ℂ):ℂ:=g w+A
  have hFD (w:ℂ)(hw:w∈s):HasDerivAt F (jwCauchy μ K w) w:=
    ((hg w hw).hasDerivAt (hSO.mem_nhds hw)).add_const A
  have hFA:AnalyticAt ℂ F z:=by
    apply DifferentiableOn.analyticAt (s:=s) (fun w hw=>(hFD w hw).differentiableAt.differentiableWithinAt)
    exact hSO.mem_nhds hzS
  let P (w:ℂ):ℝ:=jwExteriorPotential μ K w
  let Q (w:ℂ):ℝ:=(F w).re
  have hPD (w:ℂ)(hw:w∈s):HasFDerivAt P (jwReForm (jwCauchy μ K w)) w:=by
    obtain ⟨η,hη,hSep'⟩:=jwExterior_compact_separation hK (hS hw)
    have hh:=jwExteriorPotential_hasFDerivAt μ hK hη hSep'
    have he:jwExteriorPotentialDerivative μ K w=jwReForm (jwCauchy μ K w):=by
      ext v
      rw [jwExteriorPotentialDerivative_cauchy μ hK hη hSep',jwReForm_apply]
    rwa [he] at hh
  have hQD (w:ℂ)(hw:w∈s):HasFDerivAt Q (jwReForm (jwCauchy μ K w)) w:=by
    have hh:=Complex.reCLM.hasFDerivAt.comp w ((hFD w hw).hasFDerivAt.restrictScalars ℝ)
    have he: Complex.reCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (jwCauchy μ K w)).restrictScalars ℝ)=
          jwReForm (jwCauchy μ K w):=by
      ext v
      simp [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,
        jwReForm_apply,mul_comm]
    rwa [he] at hh
  have hEqD:∀w∈s,fderiv ℝ P w=fderiv ℝ Q w:=fun w hw=>
    (hPD w hw).fderiv.trans (hQD w hw).fderiv.symm
  have hP: DifferentiableOn ℝ P s:=fun w hw=>(hPD w hw).differentiableAt.differentiableWithinAt
  have hQ: DifferentiableOn ℝ Q s:=fun w hw=>(hQD w hw).differentiableAt.differentiableWithinAt
  have hEqz:P z=Q z:=by
    unfold P Q F A
    simp
  have hEq:=hSO.eqOn_of_fderiv_eq hConv.isPreconnected hP hQ hEqD hzS hEqz
  have hEv:∀ᶠw in 𝓝 z,w∈s:=hSO.mem_nhds hzS
  exact ⟨F,hFA,hEv.mono (fun w hw=>(hFD w hw).deriv),hEv.mono fun w hw=>hEq hw⟩

/-- A finite analytic order of the derivative yields an actual
normalized analytic local coordinate with derivative one and
monomial exponent m+1. The constant coefficient a is nonzero. -/
theorem jw_analytic_normal_form {F:ℂ→ℂ}{ξ:ℂ}{m:ℕ}
    (hF:AnalyticAt ℂ F ξ)(hm:analyticOrderAt (deriv F) ξ=m):
    ∃a:ℂ,a≠0∧∃e:OpenPartialHomeomorph ℂ ℂ,
      ξ∈e.source∧e ξ=0∧(fun z=>F z-F ξ)=ᶠ[𝓝 ξ](fun z=>a*(e z)^(m+1)):=by
  let Q(z:ℂ):ℂ:=F z-F ξ
  have hQ:AnalyticAt ℂ Q ξ:=hF.sub analyticAt_const
  have hOrder:analyticOrderAt Q ξ=(m+1:ℕ):=by
    rw [←hF.analyticOrderAt_deriv_add_one,hm,Nat.cast_add,Nat.cast_one]
  obtain ⟨g,hg,hgn,he⟩:=
    (hQ.analyticOrderAt_eq_natCast).mp hOrder
  have hFactor:Q=ᶠ[𝓝 ξ](fun z=>(z-ξ)^(m+1)*g z):=
    he.mono fun z hz=>by simpa [smul_eq_mul] using hz
  let a:=g ξ
  let k:ℕ:=m+1
  let H(z:ℂ):ℂ:=g z/a
  have ha:a≠0:=hgn
  have hk:(k:ℂ)≠0:=by exact_mod_cast (Nat.succ_ne_zero m)
  have hH:AnalyticAt ℂ H ξ:=hg.div analyticAt_const ha
  have hHξ:H ξ=1:=div_self ha
  have hSlit:H ξ∈Complex.slitPlane:=by rw [hHξ];exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  let V(z:ℂ):ℂ:=Complex.exp (Complex.log (H z)/(k:ℂ))
  have hV:AnalyticAt ℂ V ξ:=((hH.clog hSlit).div analyticAt_const hk).cexp'
  have hVξ:V ξ=1:=by simp [V,hHξ]
  have hHN:∀ᶠz in 𝓝 ξ,H z≠0:=
    hH.continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by rw [hHξ];norm_num))
  have hPow:∀ᶠz in 𝓝 ξ,V z^k=H z:=by
    filter_upwards [hHN] with z hz
    unfold V
    rw [←Complex.exp_nat_mul,show (k:ℂ)*(Complex.log (H z)/(k:ℂ))=Complex.log (H z) by
      field_simp,Complex.exp_log hz]
  let ψ(z:ℂ):ℂ:=(z-ξ)*V z
  have hψ:AnalyticAt ℂ ψ ξ:=(analyticAt_id.sub analyticAt_const).mul hV
  have hψD:HasDerivAt ψ 1 ξ:=by
    have h:=((hasDerivAt_id ξ).sub_const ξ).mul hV.differentiableAt.hasDerivAt
    change HasDerivAt ((fun z:ℂ=>z-ξ)*V) 1 ξ
    simpa [hVξ] using h
  have hψD':HasFDerivAt ψ ((ContinuousLinearEquiv.refl ℂ ℂ):ℂ→L[ℂ]ℂ) ξ:=by
    convert hψD.hasFDerivAt using 1
    ext z
    simp
  have hψC:ContDiffAt ℂ 1 ψ ξ:=hψ.contDiffAt
  let e:=hψC.toOpenPartialHomeomorph ψ hψD' one_ne_zero
  have hξ:e ξ=0:=by
    change ψ ξ=0
    simp [ψ]
  have hMem:ξ∈e.source:=hψC.mem_toOpenPartialHomeomorph_source hψD' one_ne_zero
  refine ⟨a,ha,e,hMem,hξ,?_⟩
  filter_upwards [hFactor,hPow] with z hz hzPow
  change Q z=a*ψ z^k
  rw [hz]
  unfold ψ
  rw [mul_pow,hzPow]
  unfold H
  field_simp [ha]
  ring

/-- Actual Green potential has this exact local analytic saddle
chart at each finite-order zero of its actual Cauchy transform. -/
theorem jw_actual_Green_critical_normal_form (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(γ:ℝ){ξ:ℂ}(hξ:ξ∉K){m:ℕ}
    (hm:analyticOrderAt (jwCauchy μ K) ξ=m):
    ∃a:ℂ,a≠0∧∃e:OpenPartialHomeomorph ℂ ℂ,
      ξ∈e.source∧e ξ=0∧
      (fun z=> (jwExteriorPotential μ K z+γ)-(jwExteriorPotential μ K ξ+γ))=ᶠ[𝓝 ξ]
        (fun z=>(a*(e z)^(m+1)).re):=by
  obtain ⟨F,hF,hDer,hReal⟩:=jwExterior_local_primitive_with_derivative μ hK hξ
  have hOrd:analyticOrderAt (deriv F) ξ=m:=(analyticOrderAt_congr hDer).trans hm
  obtain ⟨a,ha,e,hMem,hZero,hEq⟩:=jw_analytic_normal_form hF hOrd
  refine ⟨a,ha,e,hMem,hZero,?_⟩
  have hξEq:=hReal.eq_of_nhds
  filter_upwards [hReal,hEq] with z hz hze
  have hh:=congrArg Complex.re hze
  simp only [Complex.sub_re] at hh
  rw [hz,hξEq]
  linarith

#print axioms jwExterior_local_primitive_with_derivative
#print axioms jw_analytic_normal_form
#print axioms jw_actual_Green_critical_normal_form
end Caloric.Actual
