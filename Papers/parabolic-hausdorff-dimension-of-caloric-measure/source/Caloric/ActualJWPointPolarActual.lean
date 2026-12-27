import Caloric.ActualJWPointRemoval
import Caloric.ActualPlanarAnnulusExit

/-! Close the sole local logarithmic annulus premise by Yau's
independently kernel-verified exact genuine annular mass. This
proves actual bounded planar point polarity and puncture removal.
Source-only until this bridge is kernel checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex

theorem jw_harmonic_annulus_inner_actual {r R:ℝ}{x:Spatial 2}
    (hr:0<r)(hrx:r<‖x‖)(hxR:‖x‖<R):
    harmonicMeasure (jwSpatialAnnulus r R) x (closedBall 0 r)=
      ENNReal.ofReal (Real.log (R/‖x‖)/Real.log (R/r)):=by
  let D:=actualComplexAnnulus r R
  let z:=diskCoordinate x
  have hD:=actualComplexAnnulus_open r R
  have hz:z∈D:=by simp [D,actualComplexAnnulus,mem_ball,mem_closedBall,dist_zero_right,z,hrx,hxR]
  have hR:r<R:=hrx.trans hxR
  have hMass:=actual_annular_inner_hit hr hR
    (z:=z) (by simpa [z] using hrx) (by simpa [z] using hxR)
  let μ:=complexBrownianMeasure D z
  have hFull:∀ᵐy∂μ,y∈sphere 0 r∪sphere 0 R:=
    (ae_iff.mpr (complexBrownianMeasure_frontier hD hz)).mono fun y hy=>
      actualComplexAnnulus_frontier_subset r R hy
  have hEq:μ (closedBall 0 r)=μ (sphere 0 r):=by
    apply measure_congr
    filter_upwards [hFull] with y hy
    rcases hy with hy|hy
    · exact iff_of_true (sphere_subset_closedBall hy) hy
    · have hN:‖y‖=R:=by simpa [mem_sphere,dist_zero_right] using hy
      have hn:y∉closedBall (0:ℂ) r:=by simp [mem_closedBall,dist_zero_right,hN,hR.not_ge]
      exact iff_of_false hn (fun h=>hn (sphere_subset_closedBall h))
  have hMap:diskCoordinate ⁻¹' D=jwSpatialAnnulus r R:=by
    ext y
    simp [D,actualComplexAnnulus,jwSpatialAnnulus,mem_ball,mem_closedBall,dist_zero_right]
  have hBall:(diskCoordinate:Spatial 2→ℂ) ⁻¹' closedBall 0 r=closedBall 0 r:=by
    ext y;simp [mem_closedBall,dist_zero_right]
  change μ (sphere 0 r)=_ at hMass
  rw [←hEq] at hMass
  unfold μ complexBrownianMeasure at hMass
  rw [Measure.map_apply diskCoordinate.continuous.measurable isClosed_closedBall.measurableSet,
    hMap,hBall] at hMass
  simpa [z] using hMass

theorem jw_harmonic_bounded_point_polar {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D){x:Spatial 2}(hx:x∈D)(hx0:x≠0):
    harmonicMeasure D x {0}=0:=
  jw_bounded_point_polar_of_annulus hD hB hx hx0
    (fun r R hr hrx hxR=>jw_harmonic_annulus_inner_actual hr hrx hxR)

theorem jwComplexExit_bounded_point_polar {D:Set ℂ}
    (hD:IsOpen D)(hB:Bornology.IsBounded D){x:ℂ}(hx:x∈D)(hx0:x≠0):
    jwComplexExit D x {0}=0:=by
  unfold jwComplexExit
  rw [Measure.map_apply diskCoordinate.continuous.measurable (measurableSet_singleton (0:ℂ))]
  have hZero:(diskCoordinate:Spatial 2→ℂ) ⁻¹' {0}={0}:=by ext y;simp
  rw [hZero]
  exact jw_harmonic_bounded_point_polar (hD.preimage diskCoordinate.continuous)
    (complexChart_bounded hB) (by simpa using hx)
    (fun he=>hx0 (by simpa using congrArg diskCoordinate he))

theorem jwComplexExit_puncture_unchanged {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D){x:ℂ}(hx:x∈D)(hx0:x≠0):
    jwComplexExit (D\{0}) x=jwComplexExit D x:=
  jwComplexExit_remove_zero_eq hD hB hx hx0
    (jwComplexExit_bounded_point_polar (hD.sdiff isClosed_singleton)
      (hB.subset diff_subset) ⟨hx,hx0⟩ hx0)

end Caloric.Actual
