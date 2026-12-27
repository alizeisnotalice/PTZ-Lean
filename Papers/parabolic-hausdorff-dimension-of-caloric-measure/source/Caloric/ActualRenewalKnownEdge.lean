import Caloric.ActualRenewalKnownTime
import Caloric.ActualRenewalStopped
import Caloric.ActualRenewalQuantile

/-! Complete causal receiver for an older accepted clock when the
incoming position is actually sampled from a past-measurable
conditional distribution. Fix external Brownian path, all other
clocks and the uniform draw. Then list-contact times/horizon are
known functions of the selected clock's initial past; actual
stopped-cell measurability and the true no-onset-at-known-launch
lemma apply. Endpoint newly-open event is charged by the arbitrary
real stopped hazard. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

/-- Sample the actual conditional location law by an independent
uniform parameter using only the selected older past at t₀. This
gives initially-known positions even for singular Cantor laws. -/
theorem renewal_initial_past_sample (t₀:ℝ)
    (K:RenewalPhase→Measure ℝ)(hK:Measurable[renewalPastFiltration t₀] K)
    (hP:∀w,IsProbabilityMeasure (K w))(u:ℝ):
    Measurable[renewalPastFiltration t₀] (fun w=>renewalMeasureQuantile (K w) u):=
  renewalMeasureQuantile_past _ K hK hP u

/-- Closure under arbitrary Borel functions of an initially sampled
position and fixed external path data; actual finite list times
are of this form by their Borel closed first-hit receiver. -/
theorem renewal_initial_past_Borel_of_sample {V:Type*}[MeasurableSpace V](t₀:ℝ)
    (K:RenewalPhase→Measure ℝ)(hK:Measurable[renewalPastFiltration t₀] K)
    (hP:∀w,IsProbabilityMeasure (K w))(u:ℝ)
    (G:ℝ→V)(hG:Measurable G):
    Measurable[renewalPastFiltration t₀] (fun w=>G (renewalMeasureQuantile (K w) u)):=
  hG.comp (renewal_initial_past_sample t₀ K hK hP u)

/-- Joint full measurable chain weight for initially-known random
contact times, before testing at a stopped cell. -/
theorem renewal_known_chain_measurable {N:ℕ}(t₀:ℝ)
    (S:Fin N→RenewalPhase→ℝ)(hS:∀i,Measurable[renewalPastFiltration t₀] (S i))
    (b:Fin N→Prop)(F:RenewalPhase→ℝ≥0∞)(hF:Measurable[renewalPastFiltration t₀] F):
    Measurable ({w|∀i,renewalActualOpenAt (S i w) w↔b i}.indicator F):=by
  classical
  apply (hF.mono (renewalPastFiltration.le _) le_rfl).indicator
  have he:{w:RenewalPhase|∀i,renewalActualOpenAt (S i w) w↔b i}=
      ⋂i:Fin N,{w|renewalActualOpenAt (S i w) w↔b i}:=by ext w;simp
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hO:MeasurableSet {w:RenewalPhase|renewalActualOpenAt (S i w) w}:=
    (((hS i).mono (renewalPastFiltration.le _) le_rfl).prodMk measurable_id)
      renewalActualOpenAt_joint_measurable
  by_cases hi:b i
  · have hEq:{w:RenewalPhase|renewalActualOpenAt (S i w) w↔b i}=
        {w|renewalActualOpenAt (S i w) w}:=by
      ext w
      simp only [mem_setOf_eq,hi,iff_true]
    rw [hEq]
    exact hO
  · have hEq:{w:RenewalPhase|renewalActualOpenAt (S i w) w↔b i}=
        {w|renewalActualOpenAt (S i w) w}ᶜ:=by
      ext w
      simp only [mem_setOf_eq,mem_compl_iff,hi,iff_false]
    rw [hEq]
    exact hO.compl

/-- Selected-clock section after the actual past-dependent spatial
sampling. The exact source weight is incoming F multiplied by all
elapsed finite-chain open/closed tests. Initial-past-known launch
T cannot hit an onset almost surely, even though it can depend
on past. Outcome is the true exponential hazard budget. -/
theorem actual_renewal_known_section_edge {N:ℕ}(t₀:ℝ)
    (T D:RenewalPhase→ℝ)(hT:Measurable[renewalPastFiltration t₀] T)
    (hD:Measurable[renewalPastFiltration t₀] D)(h0:∀w,t₀≤T w)(hD0:∀w,0≤D w)
    (S:Fin N→RenewalPhase→ℝ)(hS:∀i,Measurable[renewalPastFiltration t₀] (S i))
    (hLe:∀i w,S i w≤T w)(b:Fin N→Prop)
    (F:RenewalPhase→ℝ≥0∞)(hF:Measurable[renewalPastFiltration t₀] F):
    let G:RenewalPhase→ℝ≥0∞:={w|∀i,renewalActualOpenAt (S i w) w↔b i}.indicator F
    (∫⁻w,{w|renewalNewlyOpen (T w) (D w) w}.indicator G w ∂renewalClockMeasure)≤
      ∫⁻w,G w*renewalHazardWeight (D w) ∂renewalClockMeasure:=by
  let G:RenewalPhase→ℝ≥0∞:={w|∀i,renewalActualOpenAt (S i w) w↔b i}.indicator F
  change (∫⁻w,{w|renewalNewlyOpen (T w) (D w) w}.indicator G w ∂renewalClockMeasure)≤_
  have hGM:Measurable G:=renewal_known_chain_measurable t₀ S hS b F hF
  have hTF:Measurable T:=hT.mono (renewalPastFiltration.le _) le_rfl
  have hDF:Measurable D:=hD.mono (renewalPastFiltration.le _) le_rfl
  have hBound:=actual_renewal_hazard_stopping_time T hTF (renewal_known_time_stop t₀ T hT h0)
    G hGM D hDF hD0 (renewal_known_chain_stopped t₀ T hT h0 S hS hLe b F hF)
    (renewal_known_time_localized t₀ T hT h0 D hD)
  refine (lintegral_mono_ae ?_).trans hBound
  have hA:∀ᵐw∂renewalClockMeasure,¬∃j:ℤ,renewalOnset w j=T w:=
    ae_iff.mpr (by classical simpa only [not_not] using renewal_known_time_no_onset t₀ T hT h0)
  filter_upwards [hA] with w hw
  by_cases ho:renewalNewlyOpen (T w) (D w) w
  · have h:=renewal_new_open_next_delay (hD0 w) w hw ho.1 ho.2
    rw [indicator_of_mem ho,indicator_of_mem h]
  · rw [indicator_of_notMem ho]
    exact bot_le

/-- Integrate the true selected-clock section law over external
randomness including independent uniform draw. Each external e
may have a different deterministic incoming t₀(e). No requirement
that the sampled spatial position be independent of the older
clock: its sectionwise initial-past measurability is exactly
what the actual quantile sampler supplies. -/
theorem actual_renewal_known_external_edge {E:Type*}[MeasurableSpace E]
    (ν:Measure E)[SFinite ν](t₀:E→ℝ)
    (T D:RenewalPhase×E→ℝ)(hTM:Measurable T)(hDM:Measurable D)
    (hT:∀e,Measurable[renewalPastFiltration (t₀ e)] (fun w=>T (w,e)))
    (hD:∀e,Measurable[renewalPastFiltration (t₀ e)] (fun w=>D (w,e)))
    (h0:∀w e,t₀ e≤T (w,e))(hD0:∀v,0≤D v)
    {N:ℕ}(S:Fin N→RenewalPhase×E→ℝ)(hSM:∀i,Measurable (S i))
    (hS:∀i e,Measurable[renewalPastFiltration (t₀ e)] (fun w=>S i (w,e)))
    (hLe:∀i v,S i v≤T v)(b:Fin N→E→Prop)(hb:∀i,MeasurableSet {e|b i e})
    (F:RenewalPhase×E→ℝ≥0∞)(hFM:Measurable F)
    (hF:∀e,Measurable[renewalPastFiltration (t₀ e)] (fun w=>F (w,e))):
    let G:RenewalPhase×E→ℝ≥0∞:={v|∀i,renewalActualOpenAt (S i v) v.1↔b i v.2}.indicator F
    (∫⁻v,{v|renewalNewlyOpen (T v) (D v) v.1}.indicator G v ∂renewalClockMeasure.prod ν)≤
      ∫⁻v,G v*renewalHazardWeight (D v) ∂renewalClockMeasure.prod ν:=by
  classical
  let A:Set (RenewalPhase×E):={v|∀i,renewalActualOpenAt (S i v) v.1↔b i v.2}
  let G:=A.indicator F
  have hA:MeasurableSet A:=by
    have he:A=⋂i:Fin N,{v|renewalActualOpenAt (S i v) v.1↔b i v.2}:=by ext v;simp [A]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    let B:Set (RenewalPhase×E):={v|renewalActualOpenAt (S i v) v.1}
    let C:Set (RenewalPhase×E):={v|b i v.2}
    have hB:MeasurableSet B:=((hSM i).prodMk measurable_fst) renewalActualOpenAt_joint_measurable
    have hC:MeasurableSet C:=measurable_snd (hb i)
    have hEq:{v:RenewalPhase×E|renewalActualOpenAt (S i v) v.1↔b i v.2}=
        (B∩C)∪(Bᶜ∩Cᶜ):=by
      ext v
      change (v∈B↔v∈C)↔((v∈B∧v∈C)∨(v∉B∧v∉C))
      tauto
    rw [hEq]
    exact (hB.inter hC).union (hB.compl.inter hC.compl)
  have hGM:Measurable G:=hFM.indicator hA
  let L:RenewalPhase×E→ℝ≥0∞:={v|renewalNewlyOpen (T v) (D v) v.1}.indicator G
  let R:RenewalPhase×E→ℝ≥0∞:=fun v=>G v*renewalHazardWeight (D v)
  have h1:MeasurableSet {v:RenewalPhase×E|renewalActualOpenAt (T v) v.1}:=
    (hTM.prodMk measurable_fst) renewalActualOpenAt_joint_measurable
  have h2:MeasurableSet {v:RenewalPhase×E|renewalActualOpenAt (T v+D v) v.1}:=
    ((hTM.add hDM).prodMk measurable_fst) renewalActualOpenAt_joint_measurable
  have hL:Measurable L:=hGM.indicator (h1.compl.inter h2)
  have hR:Measurable R:=hGM.mul (renewalHazardWeight_measurable.comp hDM)
  change (∫⁻v,L v ∂renewalClockMeasure.prod ν)≤∫⁻v,R v ∂renewalClockMeasure.prod ν
  rw [lintegral_prod_symm' L hL,lintegral_prod_symm' R hR]
  apply lintegral_mono
  intro e
  exact actual_renewal_known_section_edge (t₀ e) (fun w=>T (w,e)) (fun w=>D (w,e)) (hT e) (hD e)
    (fun w=>h0 w e) (fun w=>hD0 (w,e)) (fun i w=>S i (w,e)) (fun i=>hS i e)
    (fun i w=>hLe i (w,e)) (fun i=>b i e) (fun w=>F (w,e)) (hF e)

end Caloric.Actual
