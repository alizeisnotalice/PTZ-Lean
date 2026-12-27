import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Analytic.Constructions

/-! Actual conformal covariance at genuine finite chart points.
Local real harmonic conjugate plus holomorphic composition.
Source-only, no equilibrium/Perron identification assumed. -/
noncomputable section
open scoped Topology
namespace Caloric.Actual
open Set Filter Metric Complex InnerProductSpace

theorem jw_harmonicAt_comp_analytic {u:ℂ→ℝ}{f:ℂ→ℂ}{z:ℂ}
    (hu:HarmonicAt u (f z))(hf:AnalyticAt ℂ f z):
    HarmonicAt (u∘f) z:=by
  obtain ⟨r,hr,hB⟩:=isOpen_iff.1 (isOpen_setOfPred_harmonicAt (f:=u)) (f z) hu
  obtain ⟨F,hF,hEq⟩:=InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (fun w hw=>hB hw)
  have hAn:= (hF (f z) (mem_ball_self hr)).comp hf
  have hEv: (u∘f)=ᶠ[𝓝 z](fun w=>(F (f w)).re):=by
    filter_upwards [hf.continuousAt.tendsto (ball_mem_nhds (f z) hr)] with w hw
    exact (hEq hw).symm
  exact (harmonicAt_congr_nhds hEv).2 hAn.harmonicAt_re

def jwInvertAround (x z:ℂ):ℂ:=(z-x)⁻¹
def jwInvertBack (x w:ℂ):ℂ:=x+w⁻¹

theorem jwInvertAround_analyticAt {x z:ℂ}(h:z≠x):
    AnalyticAt ℂ (jwInvertAround x) z:=by
  unfold jwInvertAround
  apply AnalyticAt.inv
  · fun_prop
  · exact sub_ne_zero.mpr h

theorem jwInvertBack_analyticAt {x w:ℂ}(h:w≠0):
    AnalyticAt ℂ (jwInvertBack x) w:=by
  unfold jwInvertBack
  exact analyticAt_const.add (analyticAt_inv h)

theorem jw_inverted_harmonicAt {u:ℂ→ℝ}{x z:ℂ}(hz:z≠x)
    (hu:HarmonicAt u (jwInvertAround x z)):
    HarmonicAt (u∘jwInvertAround x) z:=
  jw_harmonicAt_comp_analytic hu (jwInvertAround_analyticAt hz)

theorem jw_uninverted_harmonicAt {u:ℂ→ℝ}{x w:ℂ}(hw:w≠0)
    (hu:HarmonicAt u (jwInvertBack x w)):
    HarmonicAt (u∘jwInvertBack x) w:=
  jw_harmonicAt_comp_analytic hu (jwInvertBack_analyticAt hw)

end Caloric.Actual
