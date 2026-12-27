import Caloric.ActualJWInfinityPointPotential
import Mathlib.Analysis.Complex.Harmonic.Poisson

/-! True harmonic comparison on every Euclidean disk, including
continuous boundary traces, obtained directly from Mathlib's
actual positive Poisson kernel formula. This is the comparison
needed by the independently verified PWB upper class. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jw_harmonic_disk_comparison {u v:ℂ→ℝ}{c:ℂ}{r:ℝ}(hr:0<r)
    (hu:ContinuousOn u (closedBall c r))(hv:ContinuousOn v (closedBall c r))
    (huH:HarmonicOnNhd u (ball c r))(hvH:HarmonicOnNhd v (ball c r))
    (hB:∀z∈sphere c r,u z≤v z){w:ℂ}(hw:w∈ball c r):
    u w≤v w:=by
  have huC:HarmonicContOnCl u (ball c r):=
    ⟨huH,by rwa [closure_ball c hr.ne']⟩
  have hvC:HarmonicContOnCl v (ball c r):=
    ⟨hvH,by rwa [closure_ball c hr.ne']⟩
  have hH:=huC.circleAverage_poissonKernel_smul hw
  have hV:=hvC.circleAverage_poissonKernel_smul hw
  rw [←hH,←hV]
  have hK:ContinuousOn (poissonKernel c w) (sphere c |r|):=by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere (show w∉sphere c |r| by
        intro h; exact (mem_ball.mp hw).not_ge (by simpa [abs_of_pos hr] using (mem_sphere.mp h).ge)))
  have hCsub:sphere c |r|⊆closedBall c r:=by simpa [abs_of_pos hr] using
    (sphere_subset_closedBall (x:=c) (ε:=r))
  have hIu:CircleIntegrable (poissonKernel c w • u) c r:=
    (hK.fun_smul (hu.mono hCsub)).circleIntegrable'
  have hIv:CircleIntegrable (poissonKernel c w • v) c r:=
    (hK.fun_smul (hv.mono hCsub)).circleIntegrable'
  apply Real.circleAverage_mono hIu hIv
  intro z hz
  have hz':z∈sphere c r:=by simpa [abs_of_pos hr] using hz
  have ht:‖z-c‖=r:=by simpa [dist_eq_norm] using mem_sphere.mp hz'
  have hw':‖w-c‖<r:=by simpa [dist_eq_norm] using mem_ball.mp hw
  have hP:0≤poissonKernel c w z:=by
    unfold poissonKernel
    apply div_nonneg _ (sq_nonneg _)
    rw [ht]
    nlinarith [norm_nonneg (w-c)]
  change poissonKernel c w z*u z≤poissonKernel c w z*v z
  exact mul_le_mul_of_nonneg_left (hB z hz') hP

end Caloric.Actual
