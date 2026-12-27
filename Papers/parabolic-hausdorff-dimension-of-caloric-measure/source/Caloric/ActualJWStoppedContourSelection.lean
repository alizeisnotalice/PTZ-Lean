import Caloric.ActualJWStoppedContourLocal
import Caloric.ActualJWNonboundaryPhysicalContour
import Caloric.ActualJWBoundaryPhysicalContour
/-! Actual finite stopped contour selection. Every active actual disk
has positive mass, each true infinity law minimizes the real
logarithmic energy, and the two analytic level curve theorems apply
with the exact physical shells. The small-mass branch is forced to
be a boundary contour. Source-only pending integrated kernel run. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem actual_stoppedContour_local
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hM:1≤M)(hk:2≤k)
    (hGrowth:∀P∈C.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      C.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active):Nonempty (StoppedContourData C b M P):=by
  let μ:=C.contourLaw b
  let A0:=C.contourDisk b P
  let J:=C.contourOthers b P
  let K:=C.contourCarrier b
  let c:=contourCenter b P
  let r:=C.contourRadius P
  let ℓ:=P.side
  let D:=2*ℓ
  let S:=N+2
  let m:ℝ:=(μ A0).toReal
  let M':ℝ:=18*M
  let α:=m/(jwContourConstant*M'*(S:ℝ))
  let L:=Real.exp 4*α
  obtain ⟨hProb,hA,hJ,hDis,⟨hm,hmℓ⟩,⟨hr,hDr⟩,hIn,hFar,hGrow,
    ⟨hα,hAL,hL,hLog,hBudget⟩,hNonB,hB⟩:=
    C.contour_complete_data b hNe hM hk hGrowth hBound hP
  letI:IsProbabilityMeasure μ:=hProb
  obtain ⟨_,hSupp,hMin,hFin⟩:=C.contourLaw_equilibrium b hNe hBound
  have hPart:K=A0∪J:=C.contourCarrier_partition b hP
  have hSupp':μ (A0∪J)ᶜ=0:=by rw [←hPart];exact hSupp
  have hMin':jwLogEnergy μ=jwLogMinEnergy (A0∪J):=by rw [←hPart];exact hMin
  have hD:0<D:=mul_pos (by norm_num) P.side_pos
  have hMP:0≤M':=by dsimp [M'];linarith
  rcases le_or_gt (2*r) α with hBranch|hBranch
  · have hExist:∃Q:JWPhysicalLevelContour μ K A0 c (jwLogEnergy μ).toReal
        (m/(α-r)+4*M'*(S:ℝ)),Q.inner=α∧Q.outer=L:=by
      rw [hPart]
      exact jw_actual_nonboundary_physical_contour μ hA hJ hDis hSupp' hMin' hFin c
        hr.le hα hBranch hAL hD hL hMP S hIn hm hFar hGrow hLog hBudget
    obtain ⟨Q,_,hO⟩:=hExist
    exact C.stoppedContour_nonboundary_data b hNe hM hk hGrowth hBound hP hBranch Q hO
  · have hD3:3*r<D:=by linarith
    have hDiam:∀x∈A0∪J,∀a∈A0∪J,‖x-a‖≤1:=by
      rw [←hPart]
      intro x hx a ha
      have hxB:‖x‖≤1/2:=by simpa [mem_closedBall,dist_zero_right] using hBound hx
      have haB:‖a‖≤1/2:=by simpa [mem_closedBall,dist_zero_right] using hBound ha
      linarith [norm_sub_le x a]
    have hFar':∀a∈J,D≤‖a-c‖:=by
      intro a ha
      simpa [dist_eq_norm] using (hFar a ha).1
    have hCoeff:2*(3:ℝ)^64*m/r=jwBoundaryGradientFactor*(m/r):=by
      unfold jwBoundaryGradientFactor
      ring
    have hExist:∃Q:JWPhysicalLevelContour μ K A0 c (jwLogEnergy μ).toReal
        (jwBoundaryGradientFactor*(m/r)),Q.inner=r∧Q.outer≤5*r/4:=by
      rw [hPart,←hCoeff]
      exact jw_actual_boundary_physical_contour μ hA hJ hDis hSupp' hMin' hFin
        hDiam c hr hD3 rfl hFar' hm
    obtain ⟨Q,_,hO⟩:=hExist
    exact C.stoppedContour_boundary_data b hNe hM hk hGrowth hBound hP hBranch Q hO

theorem actual_stoppedContour_family
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hM:1≤M)(hk:2≤k)
    (hGrowth:∀P∈C.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      C.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ)):
    Nonempty (∀i:↥C.active,StoppedContourData C b M i.val):=
  ⟨fun i=>Classical.choice (C.actual_stoppedContour_local b hNe hM hk hGrowth hBound i.property)⟩

end JWStoppingState
#print axioms JWStoppingState.actual_stoppedContour_local
#print axioms JWStoppingState.actual_stoppedContour_family
end Caloric.Actual
