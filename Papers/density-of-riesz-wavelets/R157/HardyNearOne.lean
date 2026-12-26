import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
namespace R157
open Set Filter Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
def hardyNearOne (n:ℕ):ℝ:=1-((n:ℝ)+2)⁻¹
lemma hardyNearOne_pos (n:ℕ):0<hardyNearOne n:=by
  unfold hardyNearOne
  have H:((n:ℝ)+2)⁻¹<1:=inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  linarith
lemma hardyNearOne_lt (n:ℕ):hardyNearOne n<1:=by
  unfold hardyNearOne
  exact sub_lt_self _ (inv_pos.mpr (by positivity))
lemma hardyNearOne_tendsto:Tendsto hardyNearOne atTop (𝓝 1):=by
  have H:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hS:Tendsto (fun n:ℕ=>((n:ℝ)+2)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def] using H.comp (tendsto_add_atTop_nat 2)
  change Tendsto (fun n:ℕ=>1-((n:ℝ)+2)⁻¹) atTop (𝓝 1)
  simpa only [sub_zero] using tendsto_const_nhds.sub hS

end
end R157
