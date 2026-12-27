import Caloric.ActualRenewalWindowPast
import Caloric.ActualRenewalStoppedCountable
import Mathlib.MeasureTheory.Integral.Prod

/-! A direct deterministic-section proof of the actual older-clock
edge bound needed in source Lemma9, avoiding unnecessary arbitrary
real stopping-time discretization for the finite correction tree.
With all non-selected clocks and Brownian path fixed, every
prescribed predecessor/current list not containing the selected
older clock has a fixed actual contact time. Reach-path weights
depend only on its elapsed accepted-clock history. Important
endpoint: a window can be strictly closed at its own onset; the
stationary actual probability of such deterministic launch times
coinciding with onsets is zero (proved below by Lebesgue fibers).
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

theorem renewalOnset_fixed_null (t:ℝ)(j:ℤ):
    renewalClockMeasure {w|renewalOnset w j=t}=0:=by
  let A:Set RenewalPhase:={w|renewalOnset w j=t}
  have hA:MeasurableSet A:=measurableSet_eq_fun (((palmOnset_measurable j).comp measurable_fst).sub measurable_snd) measurable_const
  have hP:(renewalPalm.prod volume) A=0:=by
    rw [Measure.prod_apply hA]
    have he:∀ω:RenewalSample,Prod.mk ω ⁻¹' A={palmOnset ω j-t}:=by
      intro ω;ext u
      change palmOnset ω j-u=t↔u=palmOnset ω j-t
      constructor <;> intro h <;> linarith
    simp_rw [he,measure_singleton,lintegral_zero]
  have hR:((renewalPalm.prod volume).restrict renewalPhaseDomain) A=0:=
    le_antisymm ((Measure.restrict_le_self (μ:=renewalPalm.prod volume) (s:=renewalPhaseDomain) A).trans_eq hP) bot_le
  change renewalClockMeasure A=0
  rw [renewalClockMeasure,Measure.smul_apply,hR,smul_zero]

/-- Exact probability zero of a deterministic time landing on ANY
accepted onset, including all negative and positive indices. -/
theorem renewalOnset_no_atom (t:ℝ):
    renewalClockMeasure {w|∃j:ℤ,renewalOnset w j=t}=0:=by
  have he:{w:RenewalPhase|∃j:ℤ,renewalOnset w j=t}=
      ⋃j:ℤ,{w|renewalOnset w j=t}:=by ext w;simp
  rw [he]
  exact measure_iUnion_null (fun j=>renewalOnset_fixed_null t j)

/-- If a previously closed clock is open after the run, an accepted
onset occurred during the run, except possibly at its left endpoint.
Exclude that null event before using strictly-future next delay. -/
theorem renewal_new_open_next_delay {t d:ℝ}(hd:0≤d)(w:RenewalPhase)
    (hN:¬∃j:ℤ,renewalOnset w j=t)
    (hOld:¬renewalActualOpenAt t w)(hNew:renewalActualOpenAt (t+d) w):
    renewalNextDelay t w≤d:=by
  unfold renewalActualOpenAt clockOpenWindows at hNew
  obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hNew
  have hstart:t<renewalOnset w j:=by
    by_contra! hh
    have hneq:renewalOnset w j≠t:=fun he=>hN ⟨j,he⟩
    apply hOld
    unfold renewalActualOpenAt clockOpenWindows
    apply Set.mem_iUnion.mpr
    exact ⟨j,lt_of_le_of_ne hh hneq,by have:=hj.2;linarith⟩
  exact (renewal_next_hit_iff t d w).mp ⟨j,hstart,hj.1.le⟩

def renewalNewlyOpen (t d:ℝ)(w:RenewalPhase):Prop:=
  ¬renewalActualOpenAt t w∧renewalActualOpenAt (t+d) w

/-- The weighted deterministic accepted-clock hazard is a consequence
of the VERIFIED actual ordinary-gap conditional law, for an
arbitrary F measurable in the actual past σ-algebra. The run
duration d is a fixed external number for this section. -/
theorem renewal_deterministic_new_open_hazard (t d:ℝ)(hd:0≤d)
    (F:RenewalPhase→ℝ≥0∞)(hF:Measurable[renewalPastFiltration t] F):
    (∫⁻w,{w|renewalNewlyOpen t d w}.indicator F w ∂renewalClockMeasure)≤
      ∫⁻w,F w*renewalHazardWeight d ∂renewalClockMeasure:=by
  have hf:Measurable[MeasurableSpace.comap (renewalHistory t) inferInstance] F:=hF
  obtain ⟨f,hfm,heq⟩:=hf.exists_eq_measurable_comp
  have h:=actual_renewal_hazard_at_time t f hfm (fun _=>d) measurable_const (fun _=>hd)
  have hF':∀w:RenewalPhase,F w=f (renewalHistory t w):=fun w=>congrFun heq w
  change (∫⁻w,{w|renewalNextDelay t w≤d}.indicator (fun w=>f (renewalHistory t w)) w ∂renewalClockMeasure)≤
    ∫⁻w,f (renewalHistory t w)*renewalHazardWeight d ∂renewalClockMeasure at h
  simp_rw [←hF'] at h
  refine (lintegral_mono_ae ?_).trans h
  have hN:∀ᵐw∂renewalClockMeasure,¬∃j:ℤ,renewalOnset w j=t:=ae_iff.mpr
    (by simpa only [not_not] using renewalOnset_no_atom t)
  filter_upwards [hN] with w hw
  by_cases hOpen:renewalNewlyOpen t d w
  · have hDelay:=renewal_new_open_next_delay hd w hw hOpen.1 hOpen.2
    rw [indicator_of_mem hOpen,indicator_of_mem hDelay]
  · rw [indicator_of_notMem hOpen]
    exact bot_le

/-- Finite chain path weight is adapted to the fixed external launch
time whenever its underlying incoming density is and every required
open/closed test concerns an earlier contact. Chain labels/states
from OTHER clocks are already fixed in the external sample. -/
theorem renewal_finite_chain_weight_past {N:ℕ}(t:ℝ)(S:Fin N→ℝ)(hS:∀i,S i≤t)
    (b:Fin N→Prop)(F:RenewalPhase→ℝ≥0∞)(hF:Measurable[renewalPastFiltration t] F):
    Measurable[renewalPastFiltration t]
      ({w|∀i,renewalActualOpenAt (S i) w↔b i}.indicator F):=by
  classical
  apply hF.indicator
  have he:{w:RenewalPhase|∀i,renewalActualOpenAt (S i) w↔b i}=
      ⋂i:Fin N, {w|renewalActualOpenAt (S i) w↔b i}:=by ext w;simp
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hi:b i
  · have he:{w:RenewalPhase|renewalActualOpenAt (S i) w↔b i}=
        {w|renewalActualOpenAt (S i) w}:=by ext w;simp only [mem_setOf_eq,hi,iff_true]
    rw [he]
    exact renewalActualOpenAt_measurable_in_later_history (S i) t (hS i)
  · have he:{w:RenewalPhase|renewalActualOpenAt (S i) w↔b i}=
        {w|renewalActualOpenAt (S i) w}ᶜ:=by ext w;simp only [mem_setOf_eq,mem_compl_iff,hi,iff_false]
    rw [he]
    exact (renewalActualOpenAt_measurable_in_later_history (S i) t (hS i)).compl

/-- Genuine integration over all external randomness. The run launch
T(e) and duration D(e) need not be random stopping times in the
selected clock: they are fixed once e is conditioned. This exactly
models each finite prescribed history of decreasing list indices
before the selected older clock is added. No assumed proposal
independence at a random clock-dependent time. -/
theorem actual_renewal_external_edge_hazard {E:Type*}[MeasurableSpace E]
    (ν:Measure E)[SFinite ν](T D:E→ℝ)(hT:Measurable T)(hD:Measurable D)(hd:∀e,0≤D e)
    (F:RenewalPhase×E→ℝ≥0∞)(hFM:Measurable F)
    (hFP:∀e,Measurable[renewalPastFiltration (T e)] (fun w=>F (w,e))):
    (∫⁻v,{v:RenewalPhase×E|renewalNewlyOpen (T v.2) (D v.2) v.1}.indicator F v
      ∂renewalClockMeasure.prod ν)≤
      ∫⁻v,F v*renewalHazardWeight (D v.2) ∂renewalClockMeasure.prod ν:=by
  let G:RenewalPhase×E→ℝ≥0∞:={v|renewalNewlyOpen (T v.2) (D v.2) v.1}.indicator F
  let R:RenewalPhase×E→ℝ≥0∞:=fun v=>F v*renewalHazardWeight (D v.2)
  have hA:MeasurableSet {v:RenewalPhase×E|renewalActualOpenAt (T v.2) v.1}:=
    ((hT.comp measurable_snd).prodMk measurable_fst) renewalActualOpenAt_joint_measurable
  have hB:MeasurableSet {v:RenewalPhase×E|renewalActualOpenAt (T v.2+D v.2) v.1}:=
    (((hT.add hD).comp measurable_snd).prodMk measurable_fst) renewalActualOpenAt_joint_measurable
  have hGM:Measurable G:=hFM.indicator (hA.compl.inter hB)
  have hRM:Measurable R:=hFM.mul (renewalHazardWeight_measurable.comp (hD.comp measurable_snd))
  change (∫⁻v,G v ∂renewalClockMeasure.prod ν)≤∫⁻v,R v ∂renewalClockMeasure.prod ν
  rw [lintegral_prod_symm' G hGM,lintegral_prod_symm' R hRM]
  apply lintegral_mono
  intro e
  exact renewal_deterministic_new_open_hazard (T e) (D e) (hd e) _ (hFP e)

end Caloric.Actual
