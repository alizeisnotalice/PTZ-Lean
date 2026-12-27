import Caloric.ActualRenewalPhysicalKnownEdge
import Caloric.ActualRenewalListDelay

/-! Exact finite-failure bookkeeping for the selected older-clock
section. The physical times below are computed from true first
hits on a fixed external continuous path, excluding the selected
clock, after actual conditional location sampling. Their finite
failure event is known in that clock's INITIAL past, not merely at
some later stopping time. On failure all times are patched back
to start and horizon zero; on the full true finite carrier all are
unchanged. No arbitrary stopping-time infinity-to-zero patch.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

variable {V:Type*}[MeasurableSpace V]

def renewalElapsedFinite {N:ℕ}(S:Fin N→V→ℝ≥0∞)(T U:V→ℝ≥0∞)(v:V):Prop:=
  (∀i,S i v≠⊤)∧T v≠⊤∧U v≠⊤

theorem renewalElapsedFinite_measurable {N:ℕ}(S:Fin N→V→ℝ≥0∞)(hS:∀i,Measurable (S i))
    (T U:V→ℝ≥0∞)(hT:Measurable T)(hU:Measurable U):
    MeasurableSet {v|renewalElapsedFinite S T U v}:=by
  have he:{v:V|renewalElapsedFinite S T U v}=
      (⋂i:Fin N,{v|S i v≠⊤})∩({v|T v≠⊤}∩{v|U v≠⊤}):=by ext v;simp [renewalElapsedFinite]
  rw [he]
  exact (MeasurableSet.iInter fun i=>(measurableSet_eq_fun (hS i) measurable_const).compl).inter
    ((measurableSet_eq_fun hT measurable_const).compl.inter
      (measurableSet_eq_fun hU measurable_const).compl)

def renewalPatchedTime {N:ℕ}(s₀:V→ℝ)(S:Fin N→V→ℝ≥0∞)(T U E:V→ℝ≥0∞)(v:V):ℝ:=
  s₀ v+if renewalElapsedFinite S T U v then (E v).toReal else 0

def renewalPatchedDuration {N:ℕ}(S:Fin N→V→ℝ≥0∞)(T U:V→ℝ≥0∞)(v:V):ℝ:=
  if renewalElapsedFinite S T U v then (U v).toReal-(T v).toReal else 0

theorem renewalPatchedTime_measurable {N:ℕ}(s₀:V→ℝ)(hs₀:Measurable s₀)
    (S:Fin N→V→ℝ≥0∞)(hS:∀i,Measurable (S i))(T U E:V→ℝ≥0∞)
    (hT:Measurable T)(hU:Measurable U)(hE:Measurable E):
    Measurable (renewalPatchedTime s₀ S T U E):=by
  classical
  unfold renewalPatchedTime
  exact hs₀.add (Measurable.ite (renewalElapsedFinite_measurable S hS T U hT hU)
    (ENNReal.measurable_toReal.comp hE) measurable_const)

theorem renewalPatchedDuration_measurable {N:ℕ}(S:Fin N→V→ℝ≥0∞)(hS:∀i,Measurable (S i))
    (T U:V→ℝ≥0∞)(hT:Measurable T)(hU:Measurable U):
    Measurable (renewalPatchedDuration S T U):=by
  classical
  unfold renewalPatchedDuration
  exact Measurable.ite (renewalElapsedFinite_measurable S hS T U hT hU)
    ((ENNReal.measurable_toReal.comp hU).sub (ENNReal.measurable_toReal.comp hT)) measurable_const

theorem renewalPatchedTime_ge_start {N:ℕ}(s₀:V→ℝ)(S:Fin N→V→ℝ≥0∞)(T U E:V→ℝ≥0∞)(v:V):
    s₀ v≤renewalPatchedTime s₀ S T U E v:=by
  classical
  unfold renewalPatchedTime
  split_ifs <;> linarith [(ENNReal.toReal_nonneg : 0≤(E v).toReal)]

theorem renewalPatchedTime_prior_le {N:ℕ}(s₀:V→ℝ)(S:Fin N→V→ℝ≥0∞)(T U:V→ℝ≥0∞)
    (hLe:∀i v,S i v≤T v)(i:Fin N)(v:V):
    renewalPatchedTime s₀ S T U (S i) v≤renewalPatchedTime s₀ S T U T v:=by
  classical
  unfold renewalPatchedTime
  by_cases h:renewalElapsedFinite S T U v
  · rw [if_pos h,if_pos h]
    exact add_le_add_right (ENNReal.toReal_mono h.2.1 (hLe i v)) _
  · rw [if_neg h,if_neg h]

theorem renewalPatchedDuration_nonneg {N:ℕ}(S:Fin N→V→ℝ≥0∞)(T U:V→ℝ≥0∞)
    (hLe:∀v,T v≤U v)(v:V):0≤renewalPatchedDuration S T U v:=by
  classical
  unfold renewalPatchedDuration
  split_ifs with h
  · exact sub_nonneg.mpr (ENNReal.toReal_mono h.2.2 (hLe v))
  · exact le_rfl

theorem renewalPatchedTime_add_duration {N:ℕ}(s₀:V→ℝ)(S:Fin N→V→ℝ≥0∞)(T U:V→ℝ≥0∞)(v:V):
    renewalPatchedTime s₀ S T U T v+renewalPatchedDuration S T U v=
      renewalPatchedTime s₀ S T U U v:=by
  classical
  unfold renewalPatchedTime renewalPatchedDuration
  split_ifs <;> ring

/-- Actual finite elapsed times already known in the selected
clock's INITIAL past: a real measured launch s₀ for each fixed
external sample, with all nested current-list contact functions
measurable in that same initial past. Their true finite carrier
and patched elapsed quantities preserve that filtration. -/
theorem renewal_known_patch_section {N:ℕ}{E:Type*}[MeasurableSpace E]
    (s₀:E→ℝ){r:ℝ}(hr:0<r)
    (S:Fin N→RenewalPhase×E→ℝ≥0∞)(T U:RenewalPhase×E→ℝ≥0∞)
    (hS:∀i e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>S i (w,e)))
    (hT:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>T (w,e)))
    (hU:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>U (w,e)))
    (e:E):
    Measurable[renewalPastFiltration (s₀ e/r)]
      (fun w=>renewalPatchedTime (s₀∘Prod.snd) S T U T (w,e))∧
    Measurable[renewalPastFiltration (s₀ e/r)]
      (fun w=>renewalPatchedDuration S T U (w,e))∧
    ∀i,Measurable[renewalPastFiltration (s₀ e/r)]
      (fun w=>renewalPatchedTime (s₀∘Prod.snd) S T U (S i) (w,e)):=by
  letI : MeasurableSpace RenewalPhase := renewalPastFiltration (s₀ e/r)
  exact ⟨renewalPatchedTime_measurable (fun _=>s₀ e) measurable_const
      (fun i w=>S i (w,e)) (fun i=>hS i e) (fun w=>T (w,e)) (fun w=>U (w,e))
      (fun w=>T (w,e)) (hT e) (hU e) (hT e),
    renewalPatchedDuration_measurable (fun i w=>S i (w,e)) (fun i=>hS i e)
      (fun w=>T (w,e)) (fun w=>U (w,e)) (hT e) (hU e),
    fun i=>renewalPatchedTime_measurable (fun _=>s₀ e) measurable_const
      (fun i w=>S i (w,e)) (fun j=>hS j e) (fun w=>T (w,e)) (fun w=>U (w,e))
      (fun w=>S i (w,e)) (hT e) (hU e) (hS i e)⟩

/-- True older-clock hazard for a finite elapsed prefix of nested
current-list contacts. All elapsed time functions may depend on
the selected clock through the incoming sampled x and its true
past, but no selected future. This receiver will take the actual
phase-section list contact functions rather than an abstract
independence assumption. -/
theorem renewal_actual_chain_patch_hazard {N:ℕ}{E:Type*}[MeasurableSpace E]
    (ν:Measure E)[SFinite ν](s₀:E→ℝ)(hs₀:Measurable s₀){r:ℝ}(hr:0<r)
    (S:Fin N→RenewalPhase×E→ℝ≥0∞)(T U:RenewalPhase×E→ℝ≥0∞)
    (hSM:∀i,Measurable (S i))(hTM:Measurable T)(hUM:Measurable U)
    (hS:∀i e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>S i (w,e)))
    (hT:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>T (w,e)))
    (hU:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>U (w,e)))
    (hLe:∀i v,S i v≤T v)(hUp:∀v,T v≤U v)
    (b:Fin N→E→Prop)(hb:∀i,MeasurableSet {e|b i e})
    (F:RenewalPhase×E→ℝ≥0∞)(hFM:Measurable F)
    (hF:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>F (w,e))):
    let G:RenewalPhase×E→ℝ≥0∞:=
      {v|renewalElapsedFinite S T U v∧∀i,renewalActualOpenAt ((s₀ v.2+(S i v).toReal)/r) v.1↔b i v.2}.indicator F
    (∫⁻v,{v|¬renewalActualOpenAt ((s₀ v.2+(T v).toReal)/r) v.1∧
      renewalActualOpenAt ((s₀ v.2+(U v).toReal)/r) v.1}.indicator G v
      ∂renewalClockMeasure.prod ν)≤
      ∫⁻v,G v*renewalHazardWeight (((U v).toReal-(T v).toReal)/r)∂renewalClockMeasure.prod ν:=by
  let P:=renewalClockMeasure.prod ν
  let L:=renewalPatchedTime (s₀∘Prod.snd) S T U T
  let D:=renewalPatchedDuration S T U
  let Ptime (i:Fin N):=renewalPatchedTime (s₀∘Prod.snd) S T U (S i)
  let Ft:RenewalPhase×E→ℝ≥0∞:={v|renewalElapsedFinite S T U v}.indicator F
  have hFt:Measurable Ft:=hFM.indicator (renewalElapsedFinite_measurable S hSM T U hTM hUM)
  have hFtPast:∀e,Measurable[renewalPastFiltration (s₀ e/r)] (fun w=>Ft (w,e)):=by
    intro e
    change Measurable[renewalPastFiltration (s₀ e/r)]
      ({w|renewalElapsedFinite (fun i w=>S i (w,e)) (fun w=>T (w,e)) (fun w=>U (w,e)) w}.indicator
        (fun w=>F (w,e)))
    letI : MeasurableSpace RenewalPhase := renewalPastFiltration (s₀ e/r)
    exact (hF e).indicator (renewalElapsedFinite_measurable _ (fun i=>hS i e) _ _
      (hT e) (hU e))
  have hPast:=renewal_known_patch_section s₀ hr S T U hS hT hU
  have H:=actual_renewal_known_external_edge_physical ν hr s₀ L D
    (renewalPatchedTime_measurable _ (hs₀.comp measurable_snd) S hSM T U T hTM hUM hTM)
    (renewalPatchedDuration_measurable S hSM T U hTM hUM) (fun e=>(hPast e).1)
    (fun e=>(hPast e).2.1) (fun w e=>renewalPatchedTime_ge_start (s₀∘Prod.snd) S T U T (w,e))
    (renewalPatchedDuration_nonneg S T U hUp) Ptime
    (fun i=>renewalPatchedTime_measurable _ (hs₀.comp measurable_snd) S hSM T U (S i) hTM hUM (hSM i))
    (fun i e=>(hPast e).2.2 i)
    (fun i v=>renewalPatchedTime_prior_le _ _ _ _ hLe i v) b hb Ft hFt hFtPast
  let G:RenewalPhase×E→ℝ≥0∞:=
      {v|renewalElapsedFinite S T U v∧∀i,renewalActualOpenAt ((s₀ v.2+(S i v).toReal)/r) v.1↔b i v.2}.indicator F
  let G':RenewalPhase×E→ℝ≥0∞:=
      {v|∀i,renewalActualOpenAt (Ptime i v/r) v.1↔b i v.2}.indicator Ft
  have hGG:G'=G:=by
    classical
    funext v
    by_cases h:renewalElapsedFinite S T U v
    · have hTimes:∀i,Ptime i v=s₀ v.2+(S i v).toReal:=by
        intro i;simp only [Ptime,renewalPatchedTime,Function.comp_apply,h,if_true]
      simp only [G',G,Ft,Set.indicator_apply,mem_setOf_eq,h,true_and,hTimes,if_true]
    · simp only [G',G,Ft,Set.indicator_apply,mem_setOf_eq,h,false_and,if_false]
      split_ifs <;> rfl
  change (∫⁻v,{v|¬renewalActualOpenAt (L v/r) v.1∧
      renewalActualOpenAt ((L v+D v)/r) v.1}.indicator G' v∂P)≤
        ∫⁻v,G' v*renewalHazardWeight (D v/r)∂P at H
  rw [hGG] at H
  refine le_of_eq_of_le (lintegral_congr (fun v=>?_)) (H.trans_eq (lintegral_congr (fun v=>?_)))
  · classical
    by_cases h:renewalElapsedFinite S T U v
    · have hL:L v=s₀ v.2+(T v).toReal:=by simp only [L,renewalPatchedTime,Function.comp_apply,h,if_true]
      have hEnd:L v+D v=s₀ v.2+(U v).toReal:=by
        rw [show L v+D v=renewalPatchedTime (s₀∘Prod.snd) S T U U v from renewalPatchedTime_add_duration _ _ _ _ _]
        simp only [renewalPatchedTime,Function.comp_apply,h,if_true]
      change {q:RenewalPhase×E|¬renewalActualOpenAt ((s₀ q.2+(T q).toReal)/r) q.1∧
        renewalActualOpenAt ((s₀ q.2+(U q).toReal)/r) q.1}.indicator G v=
        {q:RenewalPhase×E|¬renewalActualOpenAt (L q/r) q.1∧renewalActualOpenAt ((L q+D q)/r) q.1}.indicator G v
      simp only [indicator_apply,mem_setOf_eq]
      rw [hEnd,hL]
    · have hG:G v=0:=indicator_of_notMem (show v∉{q:RenewalPhase×E|
          renewalElapsedFinite S T U q∧∀i,renewalActualOpenAt ((s₀ q.2+(S i q).toReal)/r) q.1↔b i q.2}
          from fun hq=>h hq.1) _
      change {q:RenewalPhase×E|¬renewalActualOpenAt ((s₀ q.2+(T q).toReal)/r) q.1∧
        renewalActualOpenAt ((s₀ q.2+(U q).toReal)/r) q.1}.indicator G v=
        {q:RenewalPhase×E|¬renewalActualOpenAt (L q/r) q.1∧renewalActualOpenAt ((L q+D q)/r) q.1}.indicator G v
      simp [indicator_apply,hG]
  · classical
    by_cases h:renewalElapsedFinite S T U v
    · rw [show D v=(U v).toReal-(T v).toReal from by simp [D,renewalPatchedDuration,h]]
    · simp [G,h]

end Caloric.Actual
