import Caloric.ActualJWContourProofData
import Caloric.ActualJWContourCollars
/-! From a genuine local contour of every active disk, the actual
global family is pairwise separated and covers the carrier by the
interiors of its star plateaus. The radius inequality outer≤3ℓ/4
suffices in both branches. Geometry for the independently
verified critical-count/Stokes arguments. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem contourCarrier_exterior_preconnected (C:JWStoppingState N k O A)(b:ℂ):
    IsPreconnected (C.contourCarrier b)ᶜ:=by
  rw [C.contourCarrier_eq b]
  unfold contourDisk
  apply jw_finite_closedDisk_exterior_preconnected C.active (contourCenter b) C.contourRadius
  · intro Q hQ
    exact (C.contourRadius_bounds hQ).1.le
  · intro Q hQ R hR hne
    exact C.contourDisks_disjoint b hQ hR hne

theorem contourCarrier_probability_mass (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ)):
    C.contourLaw b (C.contourCarrier b)=1:=by
  obtain ⟨hP,hS,_,_⟩:=C.contourLaw_equilibrium b hNe hBound
  letI:=hP
  have H:=measure_add_measure_compl (C.contourCarrier_compact b).measurableSet
    (μ:=C.contourLaw b)
  rw [hS,add_zero,measure_univ] at H
  exact H

theorem contour_side_le_one (P:JWGridSquare N):P.side≤1:=by
  have hI:(P.unitSide:ℝ)≤(2:ℝ)^N:=by
    unfold unitSide
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
  unfold side
  have h:=mul_le_mul_of_nonneg_right hI (physicalMesh_pos N).le
  rwa [mul_comm ((2:ℝ)^N),physicalMesh_mul_top] at h

theorem contourCellBall_inside_two (C:JWStoppingState N k O A)(b:ℂ)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active):
    contourCellBall b P⊆ball (0:ℂ) 2:=by
  intro z hz
  have hc:contourCenter b P∈C.contourDisk b P:=
    mem_closedBall_self (C.contourRadius_bounds hP).1.le
  have hcN:‖contourCenter b P‖≤1/2:=by
    simpa [mem_closedBall,dist_zero_right] using hBound (C.contourDisk_subset b hP hc)
  have hN:‖z-contourCenter b P‖≤3*P.side/4:=by
    simpa [contourCellBall,mem_closedBall,dist_eq_norm] using hz
  have hh:=norm_add_le (z-contourCenter b P) (contourCenter b P)
  rw [sub_add_cancel] at hh
  exact mem_ball.mpr (by rw [dist_zero_right];linarith [contour_side_le_one P])

theorem contourFamily_geometry (C:JWStoppingState N k O A)(b:ℂ)(hk:2≤k)
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    (P:↥C.active→Set ℂ)(outer:↥C.active→ℝ)
    (hP:∀i,P i⊆ball (contourCenter b i.val) (outer i))
    (hOuter:∀i,outer i≤3*i.val.side/4)
    (hA:∀i,C.contourDisk b i.val⊆interior (P i)):
    Pairwise (fun i j=>Disjoint (P i) (P j))∧
    (C.contourCarrier b⊆⋃i,interior (P i))∧
    (∀i j:↥C.active,i≠j→
      Disjoint (ball (contourCenter b i.val) (outer i)) (P j))∧
    (∀i,P i⊆ball (0:ℂ) 2):=by
  have hB:∀i,ball (contourCenter b i.val) (outer i)⊆contourCellBall b i.val:=fun i=>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (hOuter i)))
  have hDis:∀i j:↥C.active,i≠j→
      Disjoint (contourCellBall b i.val) (contourCellBall b j.val):=by
    intro i j hne
    exact C.contourCellBalls_disjoint b hk i.property j.property
      (fun h=>hne (Subtype.ext h))
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hne
    exact ((hDis i j hne).mono_left ((hP i).trans (hB i))).mono_right
      ((hP j).trans (hB j))
  · rw [C.contourCarrier_eq b]
    intro z hz
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hz
    obtain ⟨hip,hzP⟩:=Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,hip⟩,hA ⟨i,hip⟩ hzP⟩
  · intro i j hne
    exact ((hDis i j hne).mono_left (hB i)).mono_right ((hP j).trans (hB j))
  · intro i
    exact (hP i).trans ((hB i).trans (C.contourCellBall_inside_two b hBound i.property))

end JWStoppingState
#print axioms JWStoppingState.contourCarrier_exterior_preconnected
#print axioms JWStoppingState.contourCarrier_probability_mass
#print axioms JWStoppingState.contourFamily_geometry
end Caloric.Actual
