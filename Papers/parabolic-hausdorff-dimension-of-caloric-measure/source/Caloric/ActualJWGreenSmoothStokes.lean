import Caloric.ActualJWFiniteCircleStokes
import Caloric.ActualJWExteriorHarmonic
import Caloric.ActualJWCriticalOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The genuine Green form is C¹ on its noncritical exterior,
not merely pointwise differentiable. This discharges the exact
smoothness input of finite-hole Stokes, without any assumed
global Green identity. Source-only. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Classical RealInnerProductSpace
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real InnerProductSpace
set_option maxHeartbeats 2600000

def jwGreenSafeOpen (μ:Measure ℂ)(K:Set ℂ):Set ℂ:=
  {z|z∉K∧jwCauchy μ K z≠0}

theorem jwGreenSafeOpen_isOpen (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K):IsOpen (jwGreenSafeOpen μ K):=by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hN:∀ᶠw in 𝓝 z,w∉K:=hK.isClosed.isOpen_compl.mem_nhds hz.1
  have hC:ContinuousAt (jwCauchy μ K) z:=(jwCauchy_analyticOn_exterior μ hK z hz.1).continuousAt
  have hNZ:∀ᶠw in 𝓝 z,jwCauchy μ K w≠0:=
    hC.eventually (isOpen_compl_singleton.mem_nhds hz.2)
  filter_upwards [hN,hNZ] with w hw hw'
  exact ⟨hw,hw'⟩

theorem jwCauchyDeriv_analyticAt (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    AnalyticAt ℂ (jwCauchyDeriv μ K) z:=by
  have hC:=jwCauchy_analyticOn_exterior μ hK z hz
  have he:jwCauchyDeriv μ K=ᶠ[𝓝 z]deriv (jwCauchy μ K):=by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    obtain ⟨δ,hδ,hSep⟩:=jwExterior_compact_separation hK hw
    exact (jwCauchy_hasDerivAt μ hK hδ hSep).deriv.symm
  exact (analyticAt_congr he).mpr hC.deriv

theorem jwActualGreenOneForm_contDiffOn (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(γ:ℝ):
    ContDiffOn ℝ 1 (jwActualGreenOneForm μ K γ) (jwGreenSafeOpen μ K):=by
  intro z hz
  have hG:ContDiffAt ℝ 1 (fun w=>jwExteriorPotential μ K w+γ) z:=
    (jwExteriorGreen_harmonicAt μ hK hz.1 γ).1.of_le (by norm_num)
  have hC:=jwCauchy_analyticOn_exterior μ hK z hz.1
  have hL:ContDiffAt ℝ 1 (fun w=>Real.log ‖jwCauchy μ K w‖) z:=
    (hC.harmonicAt_log_norm hz.2).1.of_le (by norm_num)
  have hCr:ContDiffAt ℝ 1 (jwCauchy μ K) z:=hC.restrictScalars.contDiffAt
  have hH:ContDiffAt ℝ 1 (fun w=>jwCauchyDeriv μ K w/jwCauchy μ K w) z:=
    ((jwCauchyDeriv_analyticAt μ hK hz.1).div hC hz.2).restrictScalars.contDiffAt
  have hIc:ContDiffAt ℝ 1 (fun w=>jwImForm (jwCauchy μ K w)) z:=
    jwImForm.contDiff.contDiffAt.comp z hCr
  have hIh:ContDiffAt ℝ 1 (fun w=>jwImForm (jwCauchyDeriv μ K w/jwCauchy μ K w)) z:=
    jwImForm.contDiff.contDiffAt.comp z hH
  exact ((hL.smul hIc).sub (hG.smul hIh)).contDiffWithinAt

theorem jw_actual_Green_finite_circle_stokes {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(γ:ℝ)
    (c₀:ℂ){R:ℝ}(hR:0<R)(c:ι→ℂ)(r:ι→ℝ)
    (hr:∀i,0<r i)(hContain:∀i,closedBall (c i) (r i)⊆ball c₀ R)
    (hDisj:Pairwise (fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (hSafe:∀z∈jwCircleSafe c₀ R c r,z∉K∧jwCauchy μ K z≠0):
    (∫θ in (0:ℝ)..(2*Real.pi),jwActualGreenOneForm μ K γ
      (circleMap c₀ R θ) (circleMap 0 R θ*I))=
      ∑i,∫θ in (0:ℝ)..(2*Real.pi),jwActualGreenOneForm μ K γ
        (circleMap (c i) (r i) θ) (circleMap 0 (r i) θ*I):=
  jw_finite_circle_stokes_posangle c₀ hR c r hr hContain hDisj
    (jwActualGreenOneForm μ K γ) (jwGreenSafeOpen_isOpen μ hK) hSafe
    (jwActualGreenOneForm_contDiffOn μ hK γ)
    (fun z hz=>(jw_actual_GreenOneForm_closed μ hK (hSafe z hz).1 (hSafe z hz).2 γ).2)

#print axioms jwActualGreenOneForm_contDiffOn
#print axioms jw_actual_Green_finite_circle_stokes
end Caloric.Actual
