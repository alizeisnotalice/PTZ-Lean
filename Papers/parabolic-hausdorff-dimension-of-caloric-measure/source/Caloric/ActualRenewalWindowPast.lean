import Caloric.ActualRenewalFiltration
import Caloric.ActualRenewalReflection

/-! Real physical open windows, their closed endpoints and strict
past observability are all derived from the actual separated renewal
onsets. This is used to verify the natural filtration hypotheses for
the actual contact/launch process. Source-only until compilation. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function

def renewalActualOpenAt (h:ℝ)(w:RenewalPhase):Prop:=
  h∈clockOpenWindows 1 (renewalOnset w)

theorem renewalActualOpenAt_age (h:ℝ)(w:RenewalPhase):
    renewalActualOpenAt h w↔0<(renewalHistory h w).2∧(renewalHistory h w).2<1:=by
  let k:=palmCycle w.1 (w.2+h)
  have hk:=palmCycle_spec w.1 (w.2+h)
  change palmOnset w.1 k≤w.2+h∧w.2+h<palmOnset w.1 (k+1) at hk
  have hAge:(renewalHistory h w).2=w.2+h-palmOnset w.1 k:=rfl
  rw [hAge]
  unfold renewalActualOpenAt clockOpenWindows
  simp only [mem_iUnion,mem_Ioo]
  constructor
  · rintro ⟨j,hj,hj'⟩
    unfold renewalOnset at hj hj'
    have hjk:j≤k:=by
      by_contra! h
      have H:= (palmOnset_strictMono w.1).monotone (Int.add_one_le_iff.mpr h)
      linarith [hk.2]
    have he:j=k:=by
      by_contra hne
      have hlt:j<k:=lt_of_le_of_ne hjk hne
      have H:=palmOnset_gap w.1 hlt
      have D:(1:ℝ)≤((k-j):ℝ):=by exact_mod_cast (show (1:ℤ)≤k-j by omega)
      linarith [hk.1]
    subst j
    constructor <;> linarith
  · intro hA
    refine ⟨k,?_ ,?_⟩
    · unfold renewalOnset;linarith [hA.1]
    · unfold renewalOnset;linarith [hA.2]

theorem renewalActualOpenAt_joint_measurable:
    MeasurableSet {v:ℝ×RenewalPhase|renewalActualOpenAt v.1 v.2}:=by
  have hE:{v:ℝ×RenewalPhase|renewalActualOpenAt v.1 v.2}=
      {v|0<(renewalHistory v.1 v.2).2∧(renewalHistory v.1 v.2).2<1}:=by
    ext v;exact renewalActualOpenAt_age v.1 v.2
  rw [hE]
  have hAge:Measurable (fun v:ℝ×RenewalPhase=>(renewalHistory v.1 v.2).2):=
    renewalHistory_joint_measurable.snd
  exact (measurableSet_lt (measurable_const:Measurable (fun _:ℝ×RenewalPhase=>(0:ℝ))) hAge).inter
    (measurableSet_lt hAge (measurable_const:Measurable (fun _:ℝ×RenewalPhase=>(1:ℝ))))

theorem renewalActualOpenAt_history_measurable (h:ℝ):
    MeasurableSet[renewalPastFiltration h] {w|renewalActualOpenAt h w}:=by
  refine ⟨{v:RenewalPastView|0<v.2∧v.2<1},?_ ,?_⟩
  · exact (measurableSet_lt (measurable_const:Measurable (fun _:RenewalPastView=>(0:ℝ)))
      (measurable_snd:Measurable (Prod.snd:RenewalPastView→ℝ))).inter
      (measurableSet_lt (measurable_snd:Measurable (Prod.snd:RenewalPastView→ℝ))
      (measurable_const:Measurable (fun _:RenewalPastView=>(1:ℝ))))
  · ext w;exact (renewalActualOpenAt_age h w).symm

/-- Earlier open/closed physical windows are completely determined by
the current history (not just almost surely, but every sample).
Using a large enough filled invisible current gap is essential when
the observed age exceeds the deterministic block length. -/
theorem renewalActualOpenAt_from_later_history (s t:ℝ)(hst:s≤t)(w:RenewalPhase):
    renewalActualOpenAt s w↔renewalActualOpenAt (s-t) (renewalPastFill (renewalHistory t w)):=by
  rw [renewalActualOpenAt_age,renewalActualOpenAt_age,renewalHistory_factor s t hst]

theorem renewalActualOpenAt_measurable_in_later_history (s t:ℝ)(hst:s≤t):
    MeasurableSet[renewalPastFiltration t] {w|renewalActualOpenAt s w}:=
  (renewalPastFiltration.mono hst) _ (renewalActualOpenAt_history_measurable s)

theorem renewalActualOpenAt_fixed_law (h:ℝ):
    renewalClockMeasure {w|renewalActualOpenAt h w}=1/27:=by
  let A: Set RenewalPhase:={w|0<w.2∧w.2<1}
  have hA:MeasurableSet A:=(measurableSet_lt (measurable_const:Measurable (fun _:RenewalPhase=>(0:ℝ)))
    (measurable_snd:Measurable (Prod.snd:RenewalPhase→ℝ))).inter
    (measurableSet_lt (measurable_snd:Measurable (Prod.snd:RenewalPhase→ℝ))
    (measurable_const:Measurable (fun _:RenewalPhase=>(1:ℝ))))
  have he:{w|renewalActualOpenAt h w}=renewalPhaseShift h⁻¹' A:=by
    ext w;exact renewalActualOpenAt_age h w
  rw [he,←Measure.map_apply (renewalPhaseShift_measurable h) hA,renewalClock_stationary]
  have hEq:A={w|0<w.2∧w.2<1∧1-w.2∈Ioo (0:ℝ) 1}:=by
    ext w
    change (0<w.2∧w.2<1)↔0<w.2∧w.2<1∧(0<1-w.2∧1-w.2<1)
    constructor
    · intro h;exact ⟨h.1,h.2,by constructor <;> linarith [h.1,h.2]⟩
    · intro h;exact ⟨h.1,h.2.1⟩
  rw [hEq,renewalClock_residual_law measurableSet_Ioo (Set.Subset.rfl),Real.volume_Ioo]
  norm_num

end Caloric.Actual
