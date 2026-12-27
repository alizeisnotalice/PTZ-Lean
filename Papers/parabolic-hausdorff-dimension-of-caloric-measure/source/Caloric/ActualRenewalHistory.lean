import Caloric.ActualRenewalSuspension
import Caloric.ActualRenewalHazard

/-! The exact clock history and residual next accepted onset at an
arbitrary physical time. It is adapted to its natural past, rather
than to knowledge of the full future gap. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory Function

def renewalHistory (h:ℝ)(w:RenewalPhase):RenewalPastView:=
  renewalPastView (renewalPhaseShift h w)

def renewalNextDelay (h:ℝ)(w:RenewalPhase):ℝ:=
  renewalNextDelay0 (renewalPhaseShift h w)

theorem renewalHistory_joint_measurable:
    Measurable (fun v:ℝ×RenewalPhase=>renewalHistory v.1 v.2):=by
  have hN:Measurable (fun v:ℝ×RenewalPhase=>palmCycle v.2.1 (v.2.2+v.1)):=
    palmCycle_measurable.comp (measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst))
  have hb (j:ℤ):Measurable (fun v:ℝ×RenewalPhase=>renewalPastView (renewalBranch j v.1 v.2)):=by
    apply renewalPastView_measurable.comp
    unfold renewalBranch
    exact ((palmShift_measurable j).comp measurable_snd.fst).prodMk
      ((measurable_snd.snd.add measurable_fst).sub ((palmOnset_measurable j).comp measurable_snd.fst))
  intro E hE
  have he:(fun v:ℝ×RenewalPhase=>renewalHistory v.1 v.2)⁻¹' E=
      ⋃j:ℤ, {v|palmCycle v.2.1 (v.2.2+v.1)=j}∩
      (fun v=>renewalPastView (renewalBranch j v.1 v.2))⁻¹' E:=by
    ext v
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro hv
      exact ⟨_,rfl,hv⟩
    · rintro ⟨j,hj,hv⟩
      simpa only [renewalHistory,renewalPhaseShift,hj] using hv
  rw [he]
  exact MeasurableSet.iUnion fun j=>(hN (measurableSet_singleton j)).inter (hb j hE)

theorem renewalHistory_measurable (h:ℝ):Measurable (renewalHistory h):=
  renewalPastView_measurable.comp (renewalPhaseShift_measurable h)

theorem renewalNextDelay_measurable (h:ℝ):Measurable (renewalNextDelay h):=
  renewalNextDelay0_measurable.comp (renewalPhaseShift_measurable h)

theorem renewalPhaseShift_phase (h:ℝ)(w:RenewalPhase):
    renewalPhaseShift h w∈renewalPhaseDomain:=
  (renewalBranch_mem_phase_iff _ _ _).mpr rfl

theorem renewalNextDelay_pos (h:ℝ)(w:RenewalPhase):0<renewalNextDelay h w:=
  sub_pos.mpr (renewalPhaseShift_phase h w).2

theorem renewalNextDelay_expression (h:ℝ)(w:RenewalPhase):
    renewalNextDelay h w=
      palmOnset w.1 (palmCycle w.1 (w.2+h)+1)-(w.2+h):=by
  unfold renewalNextDelay renewalNextDelay0 renewalPhaseShift renewalBranch
  rw [renewalGap_shift,zero_add,palmOnset_succ]
  ring

/-- Actual future event is exactly the next accepted physical onset.
No surrogate proposal variable enters the bound. -/
theorem renewal_next_hit_iff (h d:ℝ)(w:RenewalPhase):
    (∃j:ℤ,h<renewalOnset w j∧renewalOnset w j≤h+d)↔renewalNextDelay h w≤d:=by
  let k:=palmCycle w.1 (w.2+h)
  have hk:=palmCycle_spec w.1 (w.2+h)
  change palmOnset w.1 k≤w.2+h∧w.2+h<palmOnset w.1 (k+1) at hk
  rw [renewalNextDelay_expression]
  change (∃j:ℤ,h<renewalOnset w j∧renewalOnset w j≤h+d)↔
    palmOnset w.1 (k+1)-(w.2+h)≤d
  constructor
  · rintro ⟨j,hj,hj'⟩
    have hjp:k<j:=by
      by_contra! hh
      have H: palmOnset w.1 j≤palmOnset w.1 k:=(palmOnset_strictMono w.1).monotone hh
      unfold renewalOnset at hj
      linarith [hk.1]
    have H:(palmOnset w.1 (k+1))≤palmOnset w.1 j:=
      (palmOnset_strictMono w.1).monotone (Int.add_one_le_iff.mpr hjp)
    unfold renewalOnset at hj'
    linarith
  · intro hh
    refine ⟨k+1,?_,?_⟩
    · unfold renewalOnset;linarith [hk.2]
    · unfold renewalOnset;linarith

/-- The next-delay decreases deterministically until the actual next
accepted onset, with no jump before that exact appointment. -/
theorem renewalNextDelay_before_next (h s:ℝ)(w:RenewalPhase)
    (hs:0≤s)(hshort:s<renewalNextDelay h w):
    renewalNextDelay (h+s) w=renewalNextDelay h w-s:=by
  let k:=palmCycle w.1 (w.2+h)
  have hk:=palmCycle_spec w.1 (w.2+h)
  have hExpr:=renewalNextDelay_expression h w
  have hj:palmCycle w.1 (w.2+(h+s))=k:=by
    apply (palmCycle_eq_iff _ _ _).mpr
    change palmOnset w.1 k≤w.2+(h+s)∧w.2+(h+s)<palmOnset w.1 (k+1)
    constructor <;> linarith [hk.1,hk.2]
  rw [renewalNextDelay_expression,renewalNextDelay_expression,hj]
  ring

theorem renewalPhaseShift_joint_measurable:
    Measurable (fun v:ℝ×RenewalPhase=>renewalPhaseShift v.1 v.2):=by
  have hN:Measurable (fun v:ℝ×RenewalPhase=>palmCycle v.2.1 (v.2.2+v.1)):=
    palmCycle_measurable.comp (measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst))
  have hb (j:ℤ):Measurable (fun v:ℝ×RenewalPhase=>renewalBranch j v.1 v.2):=by
    unfold renewalBranch
    exact ((palmShift_measurable j).comp measurable_snd.fst).prodMk
      ((measurable_snd.snd.add measurable_fst).sub ((palmOnset_measurable j).comp measurable_snd.fst))
  intro E hE
  have he:(fun v:ℝ×RenewalPhase=>renewalPhaseShift v.1 v.2)⁻¹' E=
      ⋃j:ℤ, {v|palmCycle v.2.1 (v.2.2+v.1)=j}∩
      (fun v=>renewalBranch j v.1 v.2)⁻¹' E:=by
    ext v
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    constructor
    · intro hv;exact ⟨_,rfl,hv⟩
    · rintro ⟨j,hj,hv⟩
      simpa only [renewalPhaseShift,hj] using hv
  rw [he]
  exact MeasurableSet.iUnion fun j=>(hN (measurableSet_singleton j)).inter (hb j hE)

theorem renewalNextDelay_joint_measurable:
    Measurable (fun v:ℝ×RenewalPhase=>renewalNextDelay v.1 v.2):=
  renewalNextDelay0_measurable.comp renewalPhaseShift_joint_measurable

/-- Translate the actual past hazard identity to every deterministic
physical time by the verified suspension stationarity. -/
theorem actual_renewal_hazard_at_time (t:ℝ)
    (F:RenewalPastView→ℝ≥0∞)(hF:Measurable F)
    (D:RenewalPastView→ℝ)(hD:Measurable D)(hD0:∀w,0≤D w):
    (∫⁻w,{w|renewalNextDelay t w≤D (renewalHistory t w)}.indicator
       (fun w=>F (renewalHistory t w)) w ∂renewalClockMeasure)≤
      ∫⁻w,F (renewalHistory t w)*ENNReal.ofReal (1-exp (-D (renewalHistory t w)))
       ∂renewalClockMeasure:=by
  let L:RenewalPhase→ℝ≥0∞:={w|renewalNextDelay0 w≤D (renewalPastView w)}.indicator
    (fun w=>F (renewalPastView w))
  let R:RenewalPhase→ℝ≥0∞:=fun w=>F (renewalPastView w)*
    ENNReal.ofReal (1-exp (-D (renewalPastView w)))
  have hL:Measurable L:=(hF.comp renewalPastView_measurable).indicator
    (measurableSet_le renewalNextDelay0_measurable (hD.comp renewalPastView_measurable))
  have hR:Measurable R:=(hF.comp renewalPastView_measurable).mul
    (ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_exp.comp
      (hD.comp renewalPastView_measurable).neg)))
  have hLeft:(fun w:RenewalPhase=>{w|renewalNextDelay t w≤D (renewalHistory t w)}.indicator
      (fun w=>F (renewalHistory t w)) w)=L∘renewalPhaseShift t:=by
    funext w
    unfold L renewalNextDelay renewalHistory
    by_cases hh:renewalNextDelay0 (renewalPhaseShift t w)≤D (renewalPastView (renewalPhaseShift t w))
    · rw [indicator_of_mem hh]
      change _={w|renewalNextDelay0 w≤D (renewalPastView w)}.indicator _ (renewalPhaseShift t w)
      rw [indicator_of_mem hh]
    · rw [indicator_of_notMem hh]
      change _={w|renewalNextDelay0 w≤D (renewalPastView w)}.indicator _ (renewalPhaseShift t w)
      rw [indicator_of_notMem hh]
  rw [hLeft]
  change (∫⁻w,L (renewalPhaseShift t w) ∂renewalClockMeasure)≤
    ∫⁻w,R (renewalPhaseShift t w) ∂renewalClockMeasure
  rw [←lintegral_map hL (renewalPhaseShift_measurable t),
    ←lintegral_map hR (renewalPhaseShift_measurable t),
    renewalClock_stationary]
  exact actual_renewal_past_hazard_bound F hF D hD hD0

end Caloric.Actual
