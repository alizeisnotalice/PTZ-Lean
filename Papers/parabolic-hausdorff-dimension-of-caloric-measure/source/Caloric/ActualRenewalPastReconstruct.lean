import Caloric.ActualRenewalWindowPast

/-! Exact physical reconstruction of the already elapsed accepted
renewal history. Future gaps are filled deterministically; every
earlier physical open status is unchanged. Split from compact
closed-contact geometry so actual known-time sampled-edge proof
can compile independently. Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

theorem renewalPhaseShift_zero_of_phase {w:RenewalPhase}(hw:w∈renewalPhaseDomain):
    renewalPhaseShift 0 w=w:=by
  have hN:palmCycle w.1 (w.2+0)=0:=by
    apply (palmCycle_eq_iff _ _ _).mpr
    rw [add_zero,palmOnset_zero,show (0:ℤ)+1=1 by norm_num,
      show (1:ℤ)=0+1 by norm_num,palmOnset_succ,palmOnset_zero,zero_add]
    exact hw
  change renewalBranch (palmCycle w.1 (w.2+0)) 0 w=w
  rw [hN]
  apply Prod.ext
  · exact palmShift_zero w.1
  · change w.2+0-palmOnset w.1 0=w.2
    rw [add_zero,palmOnset_zero,sub_zero]

def renewalPastReconstruct (t:ℝ)(v:RenewalPastView):RenewalPhase:=
  renewalPhaseShift (-t) (renewalPastFill v)

theorem renewalPastReconstruct_measurable (t:ℝ):Measurable (renewalPastReconstruct t):=
  (renewalPhaseShift_measurable (-t)).comp renewalPastFill_measurable

theorem renewalPastReconstruct_history (t:ℝ)(w:RenewalPhase):
    renewalHistory t (renewalPastReconstruct t (renewalHistory t w))=renewalHistory t w:=by
  let v:=renewalHistory t w
  have hv:0≤v.2:=(renewalPhaseShift_phase t w).1
  have hFill:=renewalPastFill_phase hv
  change renewalPastView (renewalPhaseShift t (renewalPhaseShift (-t) (renewalPastFill v)))=v
  rw [renewalPhaseShift_add,neg_add_cancel,renewalPhaseShift_zero_of_phase hFill]
  apply Prod.ext
  · funext j
    simp [renewalPastView,renewalPastFill,renewalPast,j.property]
  · rfl

theorem renewalPastReconstruct_windows {s t:ℝ}(hst:s≤t)(w:RenewalPhase):
    renewalActualOpenAt s (renewalPastReconstruct t (renewalHistory t w))↔renewalActualOpenAt s w:=by
  rw [renewalActualOpenAt_from_later_history s t hst,renewalPastReconstruct_history,
    ←renewalActualOpenAt_from_later_history s t hst]


end Caloric.Actual
