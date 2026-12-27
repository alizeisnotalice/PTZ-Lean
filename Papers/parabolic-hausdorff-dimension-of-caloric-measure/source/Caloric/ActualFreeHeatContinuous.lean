import Caloric.ActualWaitThenHitBound
import Caloric.ActualHeatKernel
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Actual heat density continuity at positive time. A Fatou
receiver for every fixed nonnegative Borel terminal test proves
the required lower bound for delayed hits; it is valid when both
the initial point and the free waiting time vary. No uniform
continuity of the eventual boundary hit event is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

theorem heatKernel_continuousAt_pos {n:ℕ}(x:Spatial n){t:ℝ}(ht:0<t):
    ContinuousAt (fun w:Spatial n×ℝ=>heatKernel w.1 w.2) (x,t):=by
  let g(w:Spatial n×ℝ):ℝ:=(4*π*w.2)^(-(n:ℝ)/2)*exp (-‖w.1‖^2/(4*w.2))
  have hG:ContinuousAt g (x,t):=by
    unfold g
    have hT:ContinuousAt (fun w:Spatial n×ℝ=>w.2) (x,t):=continuous_snd.continuousAt
    have hP:ContinuousAt (fun w:Spatial n×ℝ=>4*π*w.2) (x,t):=continuous_const.mul continuous_snd |>.continuousAt
    apply (hP.rpow continuousAt_const (Or.inl (by positivity))).mul
    exact Real.continuous_exp.continuousAt.comp
      (((continuous_norm.comp continuous_fst).pow 2).continuousAt.neg.div
        (continuous_const.mul continuous_snd |>.continuousAt) (by positivity))
  apply hG.congr_of_eventuallyEq
  have hT:ContinuousAt (Prod.snd:Spatial n×ℝ→ℝ) (x,t):=continuous_snd.continuousAt
  filter_upwards [hT.eventually (lt_mem_nhds ht)] with w hw
  simp [heatKernel,hw,g]

def actualHeatDensity {n:ℕ}(x y:Spatial n)(t:ℝ≥0):ℝ≥0∞:=
  ENNReal.ofReal (heatKernel (y-x) (t:ℝ))

theorem actualHeatDensity_measurable {n:ℕ}(x:Spatial n)(t:ℝ≥0):
    Measurable (fun y=>actualHeatDensity x y t):=
  ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp ((measurable_id.sub measurable_const).prodMk measurable_const))

theorem actualHeatDensity_tendsto {n:ℕ}(x:ℕ→Spatial n)(u:ℕ→ℝ≥0)
    {x₀:Spatial n}{u₀:ℝ≥0}(hx:Tendsto x atTop (𝓝 x₀))(hu:Tendsto u atTop (𝓝 u₀))
    (hu₀:0<u₀)(y:Spatial n):
    Tendsto (fun j=>actualHeatDensity (x j) y (u j)) atTop (𝓝 (actualHeatDensity x₀ y u₀)):=by
  apply ENNReal.tendsto_ofReal
  have hPair:Tendsto (fun j=>(y-x j,(u j:ℝ))) atTop (𝓝 (y-x₀,(u₀:ℝ))):=
    (tendsto_const_nhds.sub hx).prodMk_nhds (NNReal.continuous_coe.continuousAt.tendsto.comp hu)
  exact (heatKernel_continuousAt_pos (y-x₀) hu₀).tendsto.comp hPair

theorem actualFreeHeat_fatou {n:ℕ}(x:ℕ→Spatial n)(u:ℕ→ℝ≥0)
    {x₀:Spatial n}{u₀:ℝ≥0}(hx:Tendsto x atTop (𝓝 x₀))(hu:Tendsto u atTop (𝓝 u₀))
    (hu₀:0<u₀)(g:Spatial n→ℝ≥0∞)(hg:Measurable g)(hG:∀y,g y≤1):
    (∫⁻y,g y*actualHeatDensity x₀ y u₀∂volume)≤
      liminf (fun j=>∫⁻y,g y*actualHeatDensity (x j) y (u j)∂volume) atTop:=by
  have hT(y:Spatial n):Tendsto (fun j=>g y*actualHeatDensity (x j) y (u j)) atTop
      (𝓝 (g y*actualHeatDensity x₀ y u₀)):=
    ENNReal.Tendsto.const_mul (actualHeatDensity_tendsto x u hx hu hu₀ y)
      (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (hG y)))
  have hEq(y:Spatial n):liminf (fun j=>g y*actualHeatDensity (x j) y (u j)) atTop=
      g y*actualHeatDensity x₀ y u₀:=(hT y).liminf_eq
  simp_rw [←hEq]
  exact lintegral_liminf_le (fun j=>hg.mul (actualHeatDensity_measurable (x j) (u j)))


end Caloric.Actual
