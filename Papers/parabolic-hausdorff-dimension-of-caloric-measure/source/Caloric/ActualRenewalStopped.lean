import Caloric.ActualRenewalStoppedGrid
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

/-- Arbitrary finite stopping time, with truly adapted input and
horizon. Measurability hypotheses are expressed using stopped cells
for ALL real deterministic times (equivalently measurability at the
stopping time); no independent proposal or strong Markov hypothesis.
Only the actual older accepted-renewal process is used here. -/
theorem actual_renewal_hazard_stopping_time
    (τ:RenewalPhase→ℝ)(hτM:Measurable τ)
    (hτ:∀t,MeasurableSet[renewalPastFiltration t] {w|τ w≤t})
    (F:RenewalPhase→ℝ≥0∞)(hFM:Measurable F)
    (D:RenewalPhase→ℝ)(hDM:Measurable D)(hD0:∀w,0≤D w)
    (hF:∀t,Measurable[renewalPastFiltration t] ({w|τ w≤t}.indicator F))
    (hD:∀t,Measurable[renewalPastFiltration t] ({w|τ w≤t}.indicator D)):
    (∫⁻w,{w|renewalNextDelay (τ w) w≤D w}.indicator F w ∂renewalClockMeasure)≤
        ∫⁻w,F w*renewalHazardWeight (D w) ∂renewalClockMeasure:=by
  let G(n:ℕ):RenewalPhase→ℝ≥0∞:={w|renewalNextDelay (renewalGridApprox n (τ w)) w≤D w}.indicator F
  let R:ℝ≥0∞:=∫⁻w,F w*renewalHazardWeight (D w) ∂renewalClockMeasure
  have hGM:∀n,Measurable (G n):=by
    intro n
    have ht:Measurable (fun w:RenewalPhase=>renewalGridApprox n (τ w)):=by
      exact (measurable_of_countable (renewalGridTime n)).comp ((renewalGridIndex_measurable n).comp hτM)
    have hNextM:Measurable (fun w:RenewalPhase=>renewalNextDelay (renewalGridApprox n (τ w)) w):=
      renewalNextDelay_comp_measurable (T:=fun w:RenewalPhase=>renewalGridApprox n (τ w)) (W:=id) ht measurable_id
    have hA:MeasurableSet {w:RenewalPhase|renewalNextDelay (renewalGridApprox n (τ w)) w≤D w}:=
      measurableSet_le hNextM hDM
    unfold G
    exact hFM.indicator hA
  have hG:∀n,(∫⁻w,G n w ∂renewalClockMeasure)≤R:=by
    intro n
    exact actual_renewal_hazard_countable_stop (I:=ℤ) (fun w=>renewalGridIndex n (τ w))
      ((renewalGridIndex_measurable n).comp hτM) (renewalGridTime n) F D hD0
      (renewal_grid_cell_stopped_measurable τ hτ F hF n)
      (renewal_grid_cell_stopped_measurable τ hτ D hD n)
  have hPoint:∀w:RenewalPhase,
    ({w|renewalNextDelay (τ w) w≤D w}.indicator F) w≤liminf (fun n=>G n w) atTop:=by
    intro w
    by_cases hw:renewalNextDelay (τ w) w≤D w
    · rw [indicator_of_mem hw]
      apply le_liminf_of_le (by isBoundedDefault)
      have hSmall:∀ᶠ n:ℕ in atTop,1/((n+1:ℕ):ℝ)<renewalNextDelay (τ w) w:=by
        have H:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
        simpa only [Nat.cast_add,Nat.cast_one] using H.eventually (gt_mem_nhds (renewalNextDelay_pos (τ w) w))
      filter_upwards [hSmall] with n hn
      have hErr:=renewalGrid_error n (τ w)
      let s:=renewalGridApprox n (τ w)-τ w
      have hs:0≤s:=sub_nonneg.mpr hErr.1
      have hShort:s<renewalNextDelay (τ w) w:=hErr.2.trans hn
      have hNext:=renewalNextDelay_before_next (τ w) s w hs hShort
      have he:τ w+s=renewalGridApprox n (τ w):=by unfold s;ring
      rw [he] at hNext
      have hd':renewalNextDelay (renewalGridApprox n (τ w)) w≤D w:=by linarith
      change F w≤{w|renewalNextDelay (renewalGridApprox n (τ w)) w≤D w}.indicator F w
      rw [indicator_of_mem hd']
    · rw [indicator_of_notMem hw]
      exact bot_le
  calc
    _≤∫⁻w,liminf (fun n=>G n w) atTop ∂renewalClockMeasure:=lintegral_mono hPoint
    _≤liminf (fun n=>∫⁻w,G n w ∂renewalClockMeasure) atTop:=lintegral_liminf_le hGM
    _≤R:=liminf_le_of_frequently_le' ((Eventually.of_forall hG).frequently)
end Caloric.Actual
