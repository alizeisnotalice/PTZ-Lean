import Caloric.ActualJWGreenOneForm
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual exterior Green candidate is classically harmonic.
On an open ball avoiding the carrier, take a genuine local holomorphic
primitive of the actual Cauchy transform (Mathlib's proved Poincaré
lemma for convex sets), and compare true real Fréchet derivatives.
The potential is the primitive's real part up to one constant.
No PDE premise or postulated Dirichlet solution. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jwExteriorPotential_local_primitive (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    ∃F:ℂ→ℂ,AnalyticAt ℂ F z ∧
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
  exact ⟨F,hFA,hEv.mono fun w hw=>hEq hw⟩

theorem jwExteriorPotential_harmonicAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    HarmonicAt (jwExteriorPotential μ K) z:=by
  obtain ⟨F,hF,hEq⟩:=jwExteriorPotential_local_primitive μ hK hz
  exact (harmonicAt_congr_nhds hEq).mpr hF.harmonicAt_re

theorem jwExteriorGreen_harmonicAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K)(γ:ℝ):
    HarmonicAt (fun w=>jwExteriorPotential μ K w+γ) z:=
  (jwExteriorPotential_harmonicAt μ hK hz).add (harmonicAt_const γ)

end Caloric.Actual
