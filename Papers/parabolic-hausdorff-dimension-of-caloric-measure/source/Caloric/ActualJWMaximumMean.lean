import Caloric.ActualJWExteriorMean
import Mathlib.Topology.Semicontinuity.Basic

/-! Classical maximum principle in the exact form required by the
true equilibrium potential on its unbounded complement. The proof
uses the strict submean perturbation ε|z|² on a compact outer disk;
no connectedness or boundary smoothness is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_usc_localMean_max {f:ℂ→ℝ}(hf:UpperSemicontinuous f)
    {S:Set ℂ}{R c:ℝ}(hR:0<R)(hS:∀z∈S,f z≤c)
    (hOuter:∀z∈sphere (0:ℂ) R,f z≤c)
    (hMean:∀z∈ball (0:ℂ) R,z∉S→
      ∃r>0,sphere z r⊆closedBall (0:ℂ) R ∧ CircleIntegrable f z r ∧
      Real.circleAverage f z r=f z):
    ∀z∈closedBall (0:ℂ) R,f z≤c:=by
  intro x hx
  by_contra! hbad
  let ε:ℝ:=(f x-c)/(2*(R^2+1))
  have hε:0<ε:=div_pos (sub_pos.mpr hbad) (by positivity)
  have hSmall:ε*R^2<f x-c:=by
    unfold ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity:0<2*(R^2+1))).2
    nlinarith [mul_pos (sub_pos.mpr hbad) (show 0<R^2+2 by positivity)]
  let F (z:ℂ):ℝ:=f z+ε*‖z‖^2
  have hF:UpperSemicontinuous F:=hf.add
    (continuous_const.mul (continuous_norm.pow 2)).upperSemicontinuous
  obtain ⟨z,hz,hmax⟩:=UpperSemicontinuousOn.exists_isMaxOn
    ⟨x,hx⟩ (isCompact_closedBall (0:ℂ) R) (hF.upperSemicontinuousOn _)
  have hmaxV:F x≤F z:=hmax hx
  have hzF:c+ε*R^2<F z:=by
    have hpos:0≤ε*‖x‖^2:=by positivity
    change f x+ε*‖x‖^2≤F z at hmaxV
    linarith
  have hzR:‖z‖≤R:=by simpa [dist_zero_right] using mem_closedBall.mp hz
  have hSqr:ε*‖z‖^2≤ε*R^2:=mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg z) hzR 2) hε.le
  have hzNot:z∉S:=by
    intro h
    have hh:=hS z h
    unfold F at hzF
    linarith
  have hzLt:‖z‖<R:=by
    by_contra! h
    have hzS:‖z‖=R:=le_antisymm hzR h
    have hh:=hOuter z (mem_sphere.mpr (by simpa [dist_zero_right] using hzS))
    unfold F at hzF
    linarith
  obtain ⟨r,hr,hSub,hI,hAvg⟩:=hMean z
    (mem_ball.mpr (by simpa [dist_zero_right] using hzLt)) hzNot
  have hSub':sphere z |r|⊆closedBall (0:ℂ) R:=by simpa [abs_of_pos hr] using hSub
  have hPotI:CircleIntegrable (fun w:ℂ=>ε*‖w‖^2) z r:=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn.circleIntegrable'
  have hFi:CircleIntegrable F z r:=hI.add hPotI
  have hUp:Real.circleAverage F z r≤F z:=
    Real.circleAverage_mono_on_of_le_circle hFi
      (fun w hw=>hmax (hSub' hw))
  have hRealEq:Real.circleAverage (fun w:ℂ=>ε*‖w‖^2) z r =
      ε*(‖z‖^2+r^2):=by
    change Real.circleAverage (fun w:ℂ=>ε • (‖w‖^2:ℝ)) z r=_
    rw [Real.circleAverage_fun_smul,jw_circleAverage_normSq,smul_eq_mul]
  have hSum:Real.circleAverage F z r=F z+ε*r^2:=by
    change Real.circleAverage (fun w:ℂ=>f w+ε*‖w‖^2) z r = f z+ε*‖z‖^2+ε*r^2
    rw [Real.circleAverage_fun_add hI hPotI,hAvg,hRealEq]
    ring
  rw [hSum] at hUp
  exact (not_le_of_gt (mul_pos hε (pow_pos hr 2))) (by linarith)

end Caloric.Actual
