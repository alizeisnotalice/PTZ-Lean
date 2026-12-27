import Caloric.ActualJWContourShells
/-! Actual separated closed physical collar balls for every active
disk. Both local star contours lie strictly inside their owner
three-quarter side ball (boundary collar≤5r/4<5ℓ/8, nonboundary L≤ℓ/2).
The genuine stopped annuli make all these enclosing balls
pairwise disjoint, including disks of different generations.
Source-only. -/
noncomputable section
open scoped Classical
namespace Caloric.Actual
open Set Metric
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def contourCellBall (b:ℂ)(P:JWGridSquare N):Set ℂ:=
  closedBall (contourCenter b P) (3*P.side/4)

theorem contourDisk_subset_cellBall (C:JWStoppingState N k O A)(b:ℂ)
    {P:JWGridSquare N}(hP:P∈C.active):
    C.contourDisk b P⊆ball (contourCenter b P) (3*P.side/4):=by
  apply closedBall_subset_ball
  linarith [(C.contourRadius_bounds hP).2,P.side_pos]

theorem contourCenters_separated (C:JWStoppingState N k O A)(b:ℂ)(hk:2≤k)
    {P Q:JWGridSquare N}(hP:P∈C.active)(hQ:Q∈C.active)(hne:P≠Q):
    2*P.side≤dist (contourCenter b Q) (contourCenter b P):=by
  apply C.contourOthers_far b hP hk
  exact Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr
    ⟨Finset.mem_erase.mpr ⟨hne.symm,hQ⟩,
      mem_closedBall_self (C.contourRadius_bounds hQ).1.le⟩⟩

theorem contourCellBalls_disjoint (C:JWStoppingState N k O A)(b:ℂ)(hk:2≤k)
    {P Q:JWGridSquare N}(hP:P∈C.active)(hQ:Q∈C.active)(hne:P≠Q):
    Disjoint (contourCellBall b P) (contourCellBall b Q):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hp:dist x (contourCenter b P)≤3*P.side/4:=mem_closedBall.mp hx
  have hq:dist x (contourCenter b Q)≤3*Q.side/4:=mem_closedBall.mp hy
  have hpq:=C.contourCenters_separated b hk hP hQ hne
  have hqp:=C.contourCenters_separated b hk hQ hP hne.symm
  have hDist:=dist_triangle (contourCenter b Q) x (contourCenter b P)
  rw [dist_comm (contourCenter b Q) x] at hDist
  rw [dist_comm (contourCenter b P) (contourCenter b Q)] at hqp
  linarith [P.side_pos,Q.side_pos]

theorem contourCellBall_disjoint_others (C:JWStoppingState N k O A)(b:ℂ)(hk:2≤k)
    {P:JWGridSquare N}(hP:P∈C.active):
    Disjoint (contourCellBall b P) (C.contourOthers b P):=by
  apply Set.disjoint_left.mpr
  intro z hz hJ
  have hzP:dist z (contourCenter b P)≤3*P.side/4:=mem_closedBall.mp hz
  have hFar:=C.contourOthers_far b hP hk z hJ
  linarith [P.side_pos]

theorem contourCellBall_inside_unit (C:JWStoppingState N k O A)(b:ℂ)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active)(hSide:P.side≤1/2):
    contourCellBall b P⊆ball (0:ℂ) 1:=by
  intro z hz
  have hc:contourCenter b P∈C.contourDisk b P:=
    mem_closedBall_self (C.contourRadius_bounds hP).1.le
  have hcN:‖contourCenter b P‖≤1/2:=by
    simpa [mem_closedBall,dist_zero_right] using hBound (C.contourDisk_subset b hP hc)
  have hN:‖z-contourCenter b P‖≤3*P.side/4:=by
    simpa [contourCellBall,mem_closedBall,dist_eq_norm] using hz
  have hh:=norm_add_le (z-contourCenter b P) (contourCenter b P)
  rw [sub_add_cancel] at hh
  exact mem_ball.mpr (by rw [dist_zero_right];linarith)

end JWStoppingState
#print axioms JWStoppingState.contourCenters_separated
#print axioms JWStoppingState.contourCellBalls_disjoint
#print axioms JWStoppingState.contourCellBall_disjoint_others
#print axioms JWStoppingState.contourCellBall_inside_unit
end Caloric.Actual
