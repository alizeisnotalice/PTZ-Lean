import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
namespace R157
open Real
open Set Filter Metric Complex MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- The mean-log identity for genuinely zero-free analytic functions,
using the proved Jensen divisor formula. -/
lemma analytic_zero_free_circleAverage {f:ℂ→ℂ}{c:ℂ}{r:ℝ}(hr:0<r)
    (hf:AnalyticOnNhd ℂ f (closedBall c r))(hn:∀z∈closedBall c r,f z ≠ 0):
    circleAverage (fun z=>Real.log ‖f z‖) c r=Real.log ‖f c‖:=by
  have hA:AnalyticOnNhd ℂ f (closedBall c |r|):=by rw [abs_of_pos hr];exact hf
  have hN:∀z∈closedBall c |r|,f z≠0:=by rw [abs_of_pos hr];exact hn
  exact AnalyticOnNhd.circleAverage_log_norm_of_ne_zero hA hN

/-- Exact Hurwitz theorem on a connected open domain, derived from
Jensen rather than a separately assumed Rouché theorem. Actual local
uniform convergence on compact subsets is the input. -/
theorem actual_hurwitz_zero_free {U:Set ℂ}(hU:IsOpen U)(hConn:IsPreconnected U)
    {F:ℕ→ℂ→ℂ}{f:ℂ→ℂ}(hF:∀n,AnalyticOnNhd ℂ (F n) U)(hf:AnalyticOnNhd ℂ f U)
    (hZero:∀n,∀z∈U,F n z ≠ 0)
    (hLim:TendstoLocallyUniformlyOn F f atTop U):
    EqOn f 0 U∨∀z∈U,f z ≠ 0:=by
  by_cases hAll:EqOn f 0 U
  · exact Or.inl hAll
  refine Or.inr ?_
  intro z hz hz0
  have hPunct:∀ᶠ w in 𝓝[≠] z,f w ≠ 0:=by
    by_contra! H
    exact hAll (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hConn hz H)
  have hNear:∀ᶠ w in 𝓝 z,w ≠ z→f w ≠ 0:=by
    simpa only [nhdsWithin,Filter.eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using hPunct
  have hOpen:∀ᶠ w in 𝓝 z,w∈U:=hU.mem_nhds hz
  have hBoth:∀ᶠ w in 𝓝 z,w∈U∧(w≠z→f w≠0):=hOpen.and hNear
  obtain ⟨r,hr,hBall⟩:=Metric.eventually_nhds_iff_ball.mp hBoth
  let s:=r/2
  have hs:0<s:=by positivity
  have hsub:closedBall z s⊆U:=fun w hw=>(hBall w (closedBall_subset_ball (by unfold s;linarith) hw)).1
  have hC:∀w∈sphere z s,f w ≠ 0:=by
    intro w hw
    have hwB:w∈ball z r:=closedBall_subset_ball (by unfold s;linarith) (sphere_subset_closedBall hw)
    refine (hBall w hwB).2 ?_
    intro h
    subst w
    have H:(0:ℝ)=s:=by simpa using hw
    exact hs.ne' H.symm
  obtain ⟨w,hw,hmin⟩:=(isCompact_sphere z s).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hs.le)
    ((hf.continuousOn.mono (sphere_subset_closedBall.trans hsub)).norm)
  let a:=‖f w‖/2
  have ha:0<a:=half_pos (norm_pos_iff.mpr (hC w hw))
  have hMin:∀x∈sphere z s,2*a ≤ ‖f x‖:=by
    intro x hx
    have H:=hmin hx
    change ‖f w‖≤‖f x‖ at H
    unfold a
    linarith
  have hUniform:TendstoUniformlyOn F f atTop (sphere z s):=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hLim _ (sphere_subset_closedBall.trans hsub) (isCompact_sphere _ _)
  have hSphere:∀ᶠ n:ℕ in atTop,∀x∈sphere z s,‖F n x‖ ≥ a:=by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUniform) a ha] with n hN
    intro x hx
    have H:=hN x hx
    rw [dist_eq_norm] at H
    have hT:=norm_sub_norm_le (f x) (F n x)
    linarith [hMin x hx]
  have hCenter:Tendsto (fun n=>F n z) atTop (𝓝 (f z)):=hLim.tendsto_at hz
  have hNorm:Tendsto (fun n=>‖F n z‖) atTop (𝓝 0):=by
    simpa [Function.comp_def,hz0] using continuous_norm.continuousAt.tendsto.comp hCenter
  obtain ⟨n,hS,hN⟩:=((hSphere).and (hNorm.eventually (gt_mem_nhds ha))).exists
  have hFn:AnalyticOnNhd ℂ (F n) (closedBall z s):=(hF n).mono hsub
  have hM:=analytic_zero_free_circleAverage hs hFn (fun y hy=>hZero n y (hsub hy))
  have hMer:MeromorphicOn (F n) (sphere z |s|):=by
    rw [abs_of_pos hs]
    exact (hFn.mono sphere_subset_closedBall).meromorphicOn
  have hInt:CircleIntegrable (fun y=>Real.log ‖F n y‖) z s:=hMer.circleIntegrable_log_norm
  have hNonneg:0 ≤ circleAverage (fun y=>Real.log ‖F n y‖-Real.log a) z s:=by
    apply circleAverage_nonneg_of_nonneg
    intro y hy
    rw [abs_of_pos hs] at hy
    exact sub_nonneg.mpr (Real.log_le_log ha (hS y hy))
  rw [circleAverage_fun_sub hInt (circleIntegrable_const (Real.log a) z s),circleAverage_const,hM] at hNonneg
  exact (not_le_of_gt (Real.log_lt_log (norm_pos_iff.mpr (hZero n z hz)) hN)) (sub_nonneg.mp hNonneg)
end
end R157
