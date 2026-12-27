import Caloric.ActualRenewalKnownEdge
import Caloric.ActualRenewalGroupQuantile

/-! The physical-unit receiver for the actual selected older-clock
edge, after true conditional-location sampling. This deals with
time-dependent, possibly singular conditional spatial laws and
an arbitrarily fixed external Brownian path/other clock sample.
Inputs must satisfy the genuinely causal initial-past measurability,
not independence. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

/-- Same actual older accepted hazard in physical units. The factor
r is its own physical duration (λ_ℓ² in the manuscript). -/
theorem actual_renewal_known_external_edge_physical {E:Type*}[MeasurableSpace E]
    (ν:Measure E)[SFinite ν]{r:ℝ}(hr:0<r)(t₀:E→ℝ)
    (T D:RenewalPhase×E→ℝ)(hTM:Measurable T)(hDM:Measurable D)
    (hT:∀e,Measurable[renewalPastFiltration (t₀ e/r)] (fun w=>T (w,e)))
    (hD:∀e,Measurable[renewalPastFiltration (t₀ e/r)] (fun w=>D (w,e)))
    (h0:∀w e,t₀ e≤T (w,e))(hD0:∀v,0≤D v)
    {N:ℕ}(S:Fin N→RenewalPhase×E→ℝ)(hSM:∀i,Measurable (S i))
    (hS:∀i e,Measurable[renewalPastFiltration (t₀ e/r)] (fun w=>S i (w,e)))
    (hLe:∀i v,S i v≤T v)(b:Fin N→E→Prop)(hb:∀i,MeasurableSet {e|b i e})
    (F:RenewalPhase×E→ℝ≥0∞)(hFM:Measurable F)
    (hF:∀e,Measurable[renewalPastFiltration (t₀ e/r)] (fun w=>F (w,e))):
    let G:RenewalPhase×E→ℝ≥0∞:={v|∀i,renewalActualOpenAt (S i v/r) v.1↔b i v.2}.indicator F
    (∫⁻v,{v|¬renewalActualOpenAt (T v/r) v.1∧renewalActualOpenAt ((T v+D v)/r) v.1}.indicator G v
      ∂renewalClockMeasure.prod ν)≤
      ∫⁻v,G v*renewalHazardWeight (D v/r) ∂renewalClockMeasure.prod ν:=by
  have h:=actual_renewal_known_external_edge ν (fun e=>t₀ e/r)
    (fun v=>T v/r) (fun v=>D v/r) (hTM.div_const r) (hDM.div_const r)
    (fun e=>(hT e).div_const r) (fun e=>(hD e).div_const r)
    (fun w e=>div_le_div_of_nonneg_right (h0 w e) hr.le)
    (fun v=>div_nonneg (hD0 v) hr.le)
    (fun i v=>S i v/r) (fun i=>(hSM i).div_const r) (fun i e=>(hS i e).div_const r)
    (fun i v=>div_le_div_of_nonneg_right (hLe i v) hr.le) b hb F hFM hF
  simpa only [renewalNewlyOpen,←add_div] using h

/-- Conditional group-supported singular positions can be genuinely
sampled in the initially observed filtration with EVERY sample in
the prescribed group. Each fixed external uniform is allowed to
interact with the actual conditional kernel. Composing with the
Borel list-time functional preserves the same older past. -/
theorem renewal_initial_past_group_sample {V:Type*}[MeasurableSpace V]
    (t₀:ℝ)(K:RenewalPhase→Measure ℝ)(hK:Measurable[renewalPastFiltration t₀] K)
    (hP:∀w,IsProbabilityMeasure (K w)){C:Set ℝ}(hC:MeasurableSet C)(x₀ u:ℝ)
    (G:ℝ→V)(hG:Measurable G):
    Measurable[renewalPastFiltration t₀]
      (fun w=>G (renewalGroupRetract C x₀ (renewalMeasureQuantile (K w) u))):=
  hG.comp (renewalMeasureGroupQuantile_past _ K hK hP hC x₀ u)

end Caloric.Actual
