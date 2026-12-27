import Caloric.ActualBlockWindowRestriction
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Convex.Topology

/-! Genuine connected component of the open remainder.
A continuous trajectory starting at an interior pole cannot
leave its own connected component while still in the open
remainder. Exact first exit and output law, both clocks.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

theorem actual_component_open {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    IsOpen (connectedComponentIn Ω z):=by
  letI:LocallyPathConnectedSpace (SpaceTime n):=(paraHomeomorph n).locallyPathConnectedSpace
  exact hΩ.connectedComponentIn

theorem actual_component_exitTime {n:ℕ}(c:Clock){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z w:SpaceTime n}(hw:w∈connectedComponentIn Ω z)(p:SpatialPath n)(hp:p 0=0):
    exitTime c (connectedComponentIn Ω z) w p=exitTime c Ω w p:=by
  let U:=connectedComponentIn Ω z
  have hU:IsOpen U:=actual_component_open hΩ z
  have hSub:U⊆Ω:=connectedComponentIn_subset Ω z
  have hLe:exitTime c U w p≤exitTime c Ω w p:=exitTime_mono_domain hU hΩ hSub w p
  apply le_antisymm hLe
  by_contra! hlt
  have hFin:exitTime c U w p≠⊤:=ne_top_of_lt hlt
  let T:ℝ≥0:=(exitTime c U w p).toNNReal
  have hT:(T:ℝ≥0∞)=exitTime c U w p:=ENNReal.coe_toNNReal hFin
  let S:=trajectory c w p '' Icc (0:ℝ≥0) T
  have hS:IsPreconnected S:=isPreconnected_Icc.image _ (continuous_trajectory c w p).continuousOn
  have hW:w∈S:=⟨0,⟨le_rfl,zero_le⟩,trajectory_zero c w p hp⟩
  have hIn:S⊆Ω:=by
    rintro y ⟨u,hu,rfl⟩
    apply trajectory_before_exit_mem hΩ
    have huT:(u:ℝ≥0∞)≤(T:ℝ≥0∞):=by exact_mod_cast hu.2
    exact (huT.trans_eq hT).trans_lt hlt
  have hComp:S⊆U:=by
    have he:connectedComponentIn Ω w=U:=(connectedComponentIn_eq hw).symm
    rw [←he]
    exact hS.subset_connectedComponentIn hW hIn
  exact (exitTime_isLeast hU hFin).1 (hComp ⟨T,⟨zero_le,le_rfl⟩,rfl⟩)

theorem actual_component_caloric {n:ℕ}(c:Clock){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z w:SpaceTime n}(hw:w∈connectedComponentIn Ω z):
    caloricMeasure (wienerMeasure n) c (connectedComponentIn Ω z) w=
      caloricMeasure (wienerMeasure n) c Ω w:=by
  let U:=connectedComponentIn Ω z
  have hAE:∀ᵐp∂wienerMeasure n,exitTime c U w p=exitTime c Ω w p:=
    (wiener_zero_ae (wienerLaw_actual n)).mono (fun p hp=>actual_component_exitTime c hΩ hw p hp)
  have hFin:finiteExitSet c U w=ᵐ[wienerMeasure n]finiteExitSet c Ω w:=by
    filter_upwards [hAE] with p he
    simp [finiteExitSet,he]
  have hY:exitPoint c U w=ᵐ[wienerMeasure n]exitPoint c Ω w:=by
    filter_upwards [hAE] with p he
    unfold exitPoint
    rw [he]
  unfold caloricMeasure
  rw [Measure.restrict_congr_set hFin]
  exact Measure.map_congr (hY.filter_mono ae_restrict_le)

end Caloric.Actual
