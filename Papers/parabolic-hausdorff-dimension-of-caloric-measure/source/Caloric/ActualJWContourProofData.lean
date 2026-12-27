import Caloric.ActualJWContourShells
import Caloric.ActualJWFiniteDiskExterior
/-! Strict positivity and complete actual shell inputs for every
disk of the actual finite stopped class. Connectedness of the
complement of the other disks is the independently proved finite
closed-disk exterior theorem. The actual equilibrium minimum and
genuine harmonic Green positivity discharge m>0. Source-only. -/
noncomputable section
open scoped Classical ENNReal Topology
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem contourLaw_equilibrium (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ)):
    IsProbabilityMeasure (C.contourLaw b)∧
      C.contourLaw b (C.contourCarrier b)ᶜ=0∧
      jwLogEnergy (C.contourLaw b)=jwLogMinEnergy (C.contourCarrier b)∧
      jwLogEnergy (C.contourLaw b)≠∞:=by
  apply contourChart_equilibrium C.actualObstacle_compact (C.nonempty_state_inner hNe) b
  intro x hx y hy
  have hX:‖x‖≤1/2:=by simpa [mem_closedBall,dist_zero_right] using hBound hx
  have hY:‖y‖≤1/2:=by simpa [mem_closedBall,dist_zero_right] using hBound hy
  rw [dist_eq_norm]
  linarith [norm_sub_le x y,hX,hY]

theorem contourOthers_preconnected (C:JWStoppingState N k O A)(b:ℂ)(P:JWGridSquare N):
    IsPreconnected (C.contourOthers b P)ᶜ:=by
  unfold contourOthers contourDisk
  apply jw_finite_closedDisk_exterior_preconnected (C.active.erase P) (contourCenter b) C.contourRadius
  · intro Q hQ
    exact (C.contourRadius_bounds (Finset.mem_erase.mp hQ).2).1.le
  · intro Q hQ R hR hne
    exact C.contourDisks_disjoint b (Finset.mem_erase.mp hQ).2 (Finset.mem_erase.mp hR).2 hne

theorem contourDisk_mass_positive (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active):
    0<C.contourLaw b (C.contourDisk b P):=by
  obtain ⟨hProb,hS,hMin,hFin⟩:=C.contourLaw_equilibrium b hNe hBound
  letI:=hProb
  have hDiam:∀x∈C.contourCarrier b,∀y∈C.contourCarrier b,‖x-y‖≤1:=by
    intro x hx y hy
    have hX:‖x‖≤1/2:=by simpa [mem_closedBall,dist_zero_right] using hBound hx
    have hY:‖y‖≤1/2:=by simpa [mem_closedBall,dist_zero_right] using hBound hy
    linarith [norm_sub_le x y,hX,hY]
  exact jw_equilibrium_separated_disk_mass_positive (C.contourOthers_compact b P)
    (C.contourOthers_preconnected b P) (contourCenter b P) (C.contourRadius_bounds hP).1
    (C.contourCarrier_partition b hP) (C.contourDisk_Others_disjoint b hP)
    (C.contourLaw b) hS hMin hFin hDiam

/-- Actual selection parameters for each stopped disk, with no
assumed m>0 or shell bound. For the nonboundary case, these are
exactly the analytic radial-curve theorem inputs; for the boundary
case, the far separation ≥4r and m/r derivative bound are ready.
Source-only. -/
theorem contour_complete_data
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hM:1≤M)(hk:2≤k)
    (hGrowth:∀P∈C.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      C.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active):
    let μ:=C.contourLaw b
    let K:=C.contourDisk b P
    let J:=C.contourOthers b P
    let c:=contourCenter b P
    let r:=C.contourRadius P
    let ℓ:=P.side
    let D:=2*ℓ
    let S:=N+2
    let m:ℝ:=(μ K).toReal
    let M':ℝ:=18*M
    let α:=m/(jwContourConstant*M'*(S:ℝ))
    let L:=Real.exp 4*α
    IsProbabilityMeasure μ∧IsCompact K∧IsCompact J∧Disjoint K J∧
    (0<m∧m≤M'*ℓ)∧(0<r∧4*r≤D)∧
    (∀z∈K,‖z-c‖≤r)∧
    (∀z∈J,D≤dist z c∧dist z c<(2:ℝ)^S*D)∧
    (∀j<S,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤
      M'*((2:ℝ)^(j+1)*D))∧
    (0<α∧α<L∧L≤D/2∧4≤Real.log L-Real.log α∧
      (4*M'*(S:ℝ))*L≤m/4)∧
    (2*r≤α→m/(α-r)+4*M'*(S:ℝ)≤
      (2*jwContourConstant+4)*M'*(S:ℝ))∧
    (α<2*r→m/r≤2*jwContourConstant*M'*(S:ℝ)):=by
  let μ:=C.contourLaw b
  let K:=C.contourDisk b P
  let J:=C.contourOthers b P
  let c:=contourCenter b P
  let r:=C.contourRadius P
  let ℓ:=P.side
  let D:=2*ℓ
  let S:=N+2
  let m:ℝ:=(μ K).toReal
  let M':ℝ:=18*M
  let α:=m/(jwContourConstant*M'*(S:ℝ))
  let L:=Real.exp 4*α
  have hProb:IsProbabilityMeasure μ:=(C.contourLaw_equilibrium b hNe hBound).1
  letI:=hProb
  have hm:0<m:=ENNReal.toReal_pos (ne_of_gt (C.contourDisk_mass_positive b hNe hBound hP))
    (measure_ne_top μ K)
  obtain ⟨⟨hK,hJ,hDis⟩,⟨hr,hD⟩,hIn,hmℓ,hFar,hGrow⟩:=
    C.contourLaw_shell_data b hNe hM hk hGrowth hBound hP
  obtain ⟨hα,hAL,hL,hLog,hBudget,hNonB,hB⟩:=
    jw_contour_scalar_selection hm P.side_pos hr (show 0<M' by dsimp [M'];linarith)
      S (by dsimp [S];omega) hmℓ
  exact ⟨hProb,hK,hJ,hDis,⟨hm,hmℓ⟩,⟨hr,hD⟩,hIn,hFar,hGrow,
    ⟨hα,hAL,hL.trans (by linarith [P.side_pos]),hLog,hBudget⟩,hNonB,hB⟩

end JWStoppingState
#print axioms JWStoppingState.contourLaw_equilibrium
#print axioms JWStoppingState.contourOthers_preconnected
#print axioms JWStoppingState.contourDisk_mass_positive
#print axioms JWStoppingState.contour_complete_data
end Caloric.Actual
