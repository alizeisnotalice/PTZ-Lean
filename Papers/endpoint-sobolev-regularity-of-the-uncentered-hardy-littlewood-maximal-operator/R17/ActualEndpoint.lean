import R17.ActualSmoothVariation
import R17.ActualEndpointBVLimit
import R136.BVAbsoluteValueBudget

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual fully unconditioned nonnegative BV endpoint inequality:
all Euclidean dimensions ≥2, all apertures in a compact positive
range, all positive radii, actual Lebesgue measure, actual distributional
polar derivative, and one uniform bound. -/
theorem actual_positive_aperture_BV (d:ℕ) (hd:2≤d) (a A:ℝ) (ha:0<a) (hA:a≤A):
    ∃C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤A→∀u:X d→ℝ,Integrable u volume→
      ∀Gu:R136.PolarGradient univ u,(∀x,0≤u x)→
      let U:=fun x=>(R136.posMax α (fun y=>ENNReal.ofReal (u y)) x).toReal
      LocallyIntegrable U volume ∧ ∃ GU:R136.PolarGradient univ U,
        GU.mass univ≤ENNReal.ofReal C*Gu.mass univ:=by
  cases d with
  | zero=>omega
  | succ n=>
    letI:Nonempty (Fin (n+1)):=⟨⟨0,by omega⟩⟩
    apply actual_positive_aperture_BV_after_smooth hd a A ha hA
    obtain ⟨C,hC,H⟩:=actual_smooth_symmetric_variation n hd ha hA
    exact ⟨C,hC,fun α hα hαA=>by simpa only [SmoothDyadicBandVariation,actualExhaustBand] using H α hα hαA⟩

/-- Actual signed-input BV endpoint for the conventional positive
Hardy–Littlewood operator of |u|, using the true absolute-value polar
derivative receiver. This supplies the exact external BV dependency
requested by R136 without any assumed geometric argument. -/
theorem actual_aperture_BV (d:ℕ) (hd:2≤d) (a A:ℝ) (ha:0<a) (hA:a≤A):
    ∃C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤A→∀u:X d→ℝ,Integrable u volume→
      ∀Gu:R136.PolarGradient univ u,
      let U:=fun x=>(R136.posMax α (fun y=>ENNReal.ofReal |u y|) x).toReal
      LocallyIntegrable U volume ∧ ∃ GU:R136.PolarGradient univ U,
        GU.mass univ≤ENNReal.ofReal C*Gu.mass univ:=by
  obtain ⟨C,hC,H⟩:=actual_positive_aperture_BV d hd a A ha hA
  refine ⟨C*(6*(d:ℝ)),by positivity,?_⟩
  intro α hα hαA u hu Gu
  obtain ⟨G,hG⟩:=R136.actualBV_absolute_polar_budget hu.locallyIntegrable Gu
  obtain ⟨hU,K,hK⟩:=H α hα hαA (fun x=>|u x|) hu.abs G (fun _=>abs_nonneg _)
  refine ⟨hU,K,hK.trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le,mul_assoc]
  exact mul_le_mul_left' hG _

end
end R17
