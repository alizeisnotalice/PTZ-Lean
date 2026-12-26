import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.CircleAverage
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
lemma analytic_closedBall_circleMean {r:ℝ}(hr:0<r){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (closedBall 0 r)):
    circleAverage f 0 r=f 0:=by
  have hD:DiffContOnCl ℂ f (ball 0 |r|):=by
    rw [abs_of_pos hr]
    exact hf.differentiableOn.diffContOnCl_ball Subset.rfl
  exact hD.circleAverage

lemma analytic_closedBall_re_circleMean {r:ℝ}(hr:0<r){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (closedBall 0 r)):
    circleAverage (fun z=>(f z).re) 0 r=(f 0).re:=by
  have hI:CircleIntegrable f 0 r:=
    (hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hComm:=Complex.reCLM.circleAverage_comp_comm hI
  change circleAverage (Complex.reCLM ∘ f) 0 r=(f 0).re
  simpa only [Function.comp_apply,Complex.reCLM_apply,analytic_closedBall_circleMean hr hf] using hComm

end
end R157
