import Caloric.ActualJWStoppedContourSelection
import Caloric.ActualJWStoppedEntropyFromFamily
import Caloric.ActualJWGlobalContourEntropy
/-! Actual unconditional stopped-state entropy estimate. Both local
contour branches are genuine Green level curves of the actual
equilibrium law of the stopped obstacle. The finite cut/Stokes
and weighted critical theorem gives the total signed lower bound,
which the original finite Type-II arithmetic consumes. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem actual_stoppedContour_signed_lower
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hk:2≤k)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    (q:∀i:↥C.active,StoppedContourData C b M i.val):
    -Real.log 2≤∑i,C.stoppedContourSigned b q i:=by
  let μ:=C.contourLaw b
  let K:=C.contourCarrier b
  let γ:ℝ:=(jwLogEnergy μ).toReal
  obtain ⟨hProb,hSupp,hMin,hFin⟩:=C.contourLaw_equilibrium b hNe hBound
  letI:IsProbabilityMeasure μ:=hProb
  obtain ⟨P,hP⟩:=hNe
  let i0:↥C.active:=⟨P,hP⟩
  have hRad:∀z∈K,‖z‖≤1/2:=by
    intro z hz
    simpa [mem_closedBall,dist_zero_right] using hBound hz
  have hNonneg:∀z∉K,0≤jwExteriorPotential μ K z+γ:=by
    intro z hz
    exact jw_equilibrium_green_nonnegative (C.contourCarrier_compact b) μ hSupp hMin hFin z hz
  have hCover:K⊆⋃i:↥C.active,C.contourDisk b i.val:=(C.contourDisk_subtype_union b).subset
  have hLower:=jw_actual_global_contour_entropy_lower μ (C.contourCarrier_compact b)
    (C.contourCarrier_probability_mass b ⟨P,hP⟩ hBound)
    (C.contourCarrier_exterior_preconnected b) γ hRad (fun i:↥C.active=>C.contourDisk b i.val)
    (fun i:↥C.active=>contourCenter b i.val) (fun i=>(q i).bound)
    (fun i=>(q i).localContour) i0 hCover (C.stoppedContour_outer_disjoint b q hk)
    (fun i=>(q i).outer_unit) hNonneg
  exact hLower

end JWStoppingState

theorem jw_actual_stoppedEntropy : JWActualStoppedEntropyAll:=by
  apply jw_actual_stoppedEntropy_of_contours
  intro N k O A D hNe hBound M hM hk hGrowth
  obtain ⟨q⟩:=D.actual_stoppedContour_family 0 hNe hM hk hGrowth hBound
  exact ⟨q,D.actual_stoppedContour_signed_lower 0 hNe hk hBound q⟩

#print axioms JWStoppingState.actual_stoppedContour_signed_lower
#print axioms jw_actual_stoppedEntropy
end Caloric.Actual
