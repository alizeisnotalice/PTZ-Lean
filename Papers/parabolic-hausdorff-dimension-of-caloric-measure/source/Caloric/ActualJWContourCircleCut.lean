import Caloric.ActualJWPhysicalContour
import Caloric.ActualJWCircleGreenAverage

noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def JWPhysicalLevelContour.cutRadius {μ:Measure ℂ}{K A:Set ℂ}{c:ℂ}{γ B:ℝ}
    (Q:JWPhysicalLevelContour μ K A c γ B):ℝ:=(Q.inner+Q.outer)/2

theorem JWPhysicalLevelContour.cut_mem {μ:Measure ℂ}{K A:Set ℂ}{c:ℂ}{γ B:ℝ}
    (Q:JWPhysicalLevelContour μ K A c γ B):Q.cutRadius∈Ioo Q.inner Q.outer:=by
  have h:= (Q.radius_bounds (jwAngleDirection 0)).1.trans (Q.radius_bounds (jwAngleDirection 0)).2
  unfold cutRadius
  constructor <;> linarith

theorem JWPhysicalLevelContour.cut_green {μ:Measure ℂ}[IsFiniteMeasure μ]{K A:Set ℂ}{c:ℂ}{γ B:ℝ}
    (Q:JWPhysicalLevelContour μ K A c γ B)(hK:IsCompact K):
    jwNormalizedCircleGreen μ K γ c Q.cutRadius=
      jwNormalizedContourEntropy μ K (jwRadialGraph c (Q.radius∘jwAngleDirection))+Q.level:=by
  have hS:IsCompact ({e:ℂ|‖e‖=1}):=by simpa [sphere,dist_eq_norm] using (isCompact_sphere (0:ℂ) 1)
  letI:CompactSpace jwUnitDirections:=isCompact_iff_compactSpace.mp hS
  obtain ⟨e,_,he⟩:=isCompact_univ.exists_isMinOn (⟨jwAngleDirection 0,mem_univ _⟩)
    Q.radius_continuous.continuousOn
  obtain ⟨f,_,hf⟩:=isCompact_univ.exists_isMaxOn (⟨jwAngleDirection 0,mem_univ _⟩)
    Q.radius_continuous.continuousOn
  let a:=min (Q.radius e) Q.cutRadius
  let b:=max (Q.radius f) Q.cutRadius
  have hLo:Q.inner<a:=lt_min (Q.radius_bounds e).1 Q.cut_mem.1
  have hUp:b<Q.outer:=max_lt (Q.radius_bounds f).2 Q.cut_mem.2
  have hR:Q.cutRadius∈Icc a b:=⟨min_le_right _ _,le_max_right _ _⟩
  have hBand:∀θ,(Q.radius∘jwAngleDirection) θ∈Icc a b:=fun θ=>⟨
    (min_le_left _ _).trans (he (mem_univ (jwAngleDirection θ))),
    (hf (mem_univ (jwAngleDirection θ))).trans (le_max_left _ _)⟩
  have hSafe:∀z∈jwClosedAnnulus c a b,z∉K∧jwCauchy μ K z≠0:=fun z hz=>
    Q.radial_safe z (hLo.trans_le hz.1) (hz.2.trans_lt hUp)
  have heq:=jw_actual_radial_Green_circle_integral μ hK γ c (Q.inner_pos.trans hLo) hR
    _ Q.circle_smooth Q.circle_periodic hBand hSafe
  unfold jwNormalizedCircleGreen
  rw [←heq,Q.contour_green]
  field_simp [Real.two_pi_pos.ne']

end Caloric.Actual
