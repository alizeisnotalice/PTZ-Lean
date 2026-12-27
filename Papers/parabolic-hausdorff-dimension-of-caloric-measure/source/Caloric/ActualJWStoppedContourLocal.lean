import Caloric.ActualJWStoppedContourFamilyData
/-! Actual two-branch geometric and quantitative receiver for a
local physical level contour. The only inputs beyond the actual
stopped configuration are the corresponding true analytic local
contour (constructed separately), with its precise radius bounds.
No artificial global entropy or carrier premise. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem stoppedContour_nonboundary_data
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hM:1≤M)(hk:2≤k)
    (hGrowth:∀P∈C.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      C.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active):
    let μ:=C.contourLaw b
    let A0:=C.contourDisk b P
    let r:=C.contourRadius P
    let m:ℝ:=(μ A0).toReal
    let S:=N+2
    let α:=m/(jwContourConstant*(18*M)*(S:ℝ))
    let L:=Real.exp 4*α
    ∀(hBranch:2*r≤α)
      (Q:JWPhysicalLevelContour μ (C.contourCarrier b) A0
        (contourCenter b P) (jwLogEnergy μ).toReal (m/(α-r)+4*(18*M)*(S:ℝ))),
      Q.outer=L→Nonempty (StoppedContourData C b M P):=by
  let μ:=C.contourLaw b
  let A0:=C.contourDisk b P
  let r:=C.contourRadius P
  let m:ℝ:=(μ A0).toReal
  let S:=N+2
  let α:=m/(jwContourConstant*(18*M)*(S:ℝ))
  let L:=Real.exp 4*α
  change ∀ (_:2*r≤α)
    (Q:JWPhysicalLevelContour μ (C.contourCarrier b) A0
      (contourCenter b P) (jwLogEnergy μ).toReal (m/(α-r)+4*(18*M)*(S:ℝ))),
      Q.outer=L→Nonempty (StoppedContourData C b M P)
  intro hBranch Q hOut
  obtain ⟨hProb,_,_,_,⟨hm,hmℓ⟩,⟨hr,_⟩,_,_,_,_,_,_⟩:=
    C.contour_complete_data b hNe hM hk hGrowth hBound hP
  have hS:0<S:=by dsimp [S];omega
  have hM':0<18*M:=by linarith
  obtain ⟨_,_,hL,_,_,_,_⟩:=jw_contour_scalar_selection hm P.side_pos hr hM' S hS hmℓ
  have hc:‖contourCenter b P‖≤1/2:=by
    have hcA:contourCenter b P∈A0:=mem_closedBall_self hr.le
    simpa [mem_closedBall,dist_zero_right] using hBound (C.contourDisk_subset b hP hcA)
  refine ⟨{
    bound:=m/(α-r)+4*(18*M)*(S:ℝ)
    localContour:=Q
    outer_le:=?_
    outer_unit:=?_
    global_cap:=?_
    small_cap:=?_ }⟩
  · rw [hOut]
    exact hL.trans (by linarith [P.side_pos])
  · rw [hOut]
    exact jw_nonboundary_outer_unit hm (C.contourMass_le_one b hNe hBound P)
       (by linarith:1≤18*M) S hS hc
  · exact jw_nonboundary_gradient_cap hm P.side_pos hr hM S hS hmℓ hBranch
  · intro ρ δ hρ hρ1 hδ hSmall
    have hh:=jw_typeII_gradient_cap hm hr hM S hS hρ hρ1 hδ hSmall
    exact (not_lt_of_ge hBranch hh.1).elim

theorem stoppedContour_boundary_data
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hM:1≤M)(hk:2≤k)
    (hGrowth:∀P∈C.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      C.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active):
    let μ:=C.contourLaw b
    let A0:=C.contourDisk b P
    let r:=C.contourRadius P
    let m:ℝ:=(μ A0).toReal
    let S:=N+2
    let α:=m/(jwContourConstant*(18*M)*(S:ℝ))
    ∀(hBranch:α<2*r)
      (Q:JWPhysicalLevelContour μ (C.contourCarrier b) A0 (contourCenter b P)
        (jwLogEnergy μ).toReal (jwBoundaryGradientFactor*(m/r))),
      Q.outer≤5*r/4→Nonempty (StoppedContourData C b M P):=by
  let μ:=C.contourLaw b
  let A0:=C.contourDisk b P
  let r:=C.contourRadius P
  let m:ℝ:=(μ A0).toReal
  let S:=N+2
  let α:=m/(jwContourConstant*(18*M)*(S:ℝ))
  change ∀ (_:α<2*r)
    (Q:JWPhysicalLevelContour μ (C.contourCarrier b) A0 (contourCenter b P)
      (jwLogEnergy μ).toReal (jwBoundaryGradientFactor*(m/r))),
      Q.outer≤5*r/4→Nonempty (StoppedContourData C b M P)
  intro hBranch Q hOut
  obtain ⟨hProb,_,_,_,⟨hm,hmℓ⟩,⟨hr,_⟩,_,_,_,_,_,_⟩:=
    C.contour_complete_data b hNe hM hk hGrowth hBound hP
  have hS:0<S:=by dsimp [S];omega
  refine ⟨{
    bound:=jwBoundaryGradientFactor*(m/r)
    localContour:=Q
    outer_le:=?_
    outer_unit:=?_
    global_cap:=?_
    small_cap:=?_ }⟩
  · exact hOut.trans (by linarith [(C.contourRadius_bounds hP).2,P.side_pos])
  · exact jw_boundary_outer_unit hr ((C.contourDisk_subset b hP).trans hBound) hOut
  · exact jw_boundary_gradient_cap hm P.side_pos hr hM S hS hmℓ hBranch
  · intro ρ δ hρ hρ1 hδ hSmall
    exact (jw_typeII_gradient_cap hm hr hM S hS hρ hρ1 hδ hSmall).2

end JWStoppingState
#print axioms JWStoppingState.stoppedContour_nonboundary_data
#print axioms JWStoppingState.stoppedContour_boundary_data
end Caloric.Actual
