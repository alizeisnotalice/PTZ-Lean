import R157.CoronaPolarFTC
namespace R157
open Real
open Set Filter Function Complex MeasureTheory Metric
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
lemma periodic_angular_FTC {F G:ℝ→ℂ}
    (hP:Periodic F (2*Real.pi))
    (hDer:∀θ∈uIcc (0:ℝ) (2*Real.pi),HasDerivAt F (G θ) θ)
    (hInt:IntervalIntegrable G volume 0 (2*Real.pi)):
    (∫θ in (0:ℝ)..(2*Real.pi),G θ)=0:=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hInt]
  have H:=hP 0
  rw [zero_add] at H
  rw [H,sub_self]

/-- Actual periodic angular cancellation. -/
theorem corona_angular_derivative_zero {R:ℝ}{F:ℂ→ℂ}(hF:ContDiffOn ℝ 1 F (ball 0 R))
    {r:ℝ}(hr:r∈Ioo (-R) R):
    ∫θ in (0:ℝ)..(2*Real.pi),I*(r:ℂ)*(coronaPolarZ F r θ-coronaPolarBar F r θ)=0:=by
  have hP:Periodic (coronaPolarF F r) (2*Real.pi):=
    fun θ=>by unfold coronaPolarF;rw [coronaUnitCircle_periodic θ]
  let G:=fun θ=>I*(r:ℂ)*(coronaPolarZ F r θ-coronaPolarBar F r θ)
  let j:ℝ→ℂ:=fun θ=>(r:ℂ)*coronaUnitCircle θ
  have hj:ContDiff ℝ 1 j:=by
    have h:ContDiff ℝ ⊤ coronaUnitCircle:=by
      unfold coronaUnitCircle
      exact (Complex.contDiff_exp (𝕜:=ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    exact (contDiff_const.mul (h.of_le (by simp)))
  have hjS:MapsTo j Set.univ (ball (0:ℂ) R):=fun θ _=>coronaPolarMap_mem hr
  have hPath:ContDiff ℝ 1 (coronaPolarF F r):=contDiffOn_univ.mp (hF.comp hj.contDiffOn hjS)
  have hDer:∀θ:ℝ,HasDerivAt (coronaPolarF F r) (G θ) θ:=
    fun θ=>coronaPolar_derivative_angular hF hr
  have hG:G=deriv (coronaPolarF F r):=funext (fun θ=>(hDer θ).deriv.symm)
  have hC:Continuous G:=by
    rw [hG]
    exact hPath.continuous_deriv_one
  have hInt:IntervalIntegrable G volume 0 (2*Real.pi):=hC.intervalIntegrable _ _
  change (∫θ in (0:ℝ)..(2*Real.pi),G θ)=0
  exact periodic_angular_FTC hP (fun θ _=>hDer θ) hInt

end
end R157
