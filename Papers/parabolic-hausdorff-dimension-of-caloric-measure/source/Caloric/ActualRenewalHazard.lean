import Caloric.ActualRenewalPastLaw

/-! Genuine conditional accepted-onset hazard in the stationary
renewal phase measure for arbitrary nonnegative measurable past tests
and arbitrary nonnegative past-measurable time horizon. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory
set_option maxHeartbeats 900000

def renewalNextDelay0 (w:RenewalSample×ℝ):ℝ:=renewalGap w.1 0-w.2

theorem renewalNextDelay0_measurable:Measurable renewalNextDelay0:=
  ((renewalGap_measurable 0).comp measurable_fst).sub measurable_snd

theorem renewalNextDelay0_pos_ae:∀ᵐw∂renewalClockMeasure,0<renewalNextDelay0 w:=by
  have h:∀ᵐw∂renewalClockMeasure,w∈renewalPhaseDomain:=ae_iff.mpr renewalClock_phase_full
  filter_upwards [h] with w hw
  exact sub_pos.mpr hw.2

/-- Current-gap race test and its exact state-dependent conditional
probability, before averaging phase and past. -/
theorem renewal_gap_race_test_le
    (u:ℝ)(a:ℝ≥0∞){d:ℝ}(hd:0≤d):
    (∫⁻x:ℝ,(if 0≤u∧u<renewalOrdinaryGap x then
        (if renewalOrdinaryGap x-u≤d then a else 0) else 0) ∂unitExponential)≤
      ∫⁻x:ℝ,(if 0≤u∧u<renewalOrdinaryGap x then
        a*ENNReal.ofReal (1-exp (-d)) else 0) ∂unitExponential:=by
  by_cases hu:0≤u
  · have h1:(fun x:ℝ=>if 0≤u∧u<renewalOrdinaryGap x then
        (if renewalOrdinaryGap x-u≤d then a else 0) else 0)=
        (renewalGapRace u d).indicator (fun _=>a):=by
      funext x
      by_cases hGap:u<renewalOrdinaryGap x
      · by_cases hD:renewalOrdinaryGap x-u≤d
        · have hm:x∈renewalGapRace u d:=(renewalGapRace_iff x u d).2 ⟨hGap,by linarith⟩
          rw [if_pos ⟨hu,hGap⟩,if_pos hD,indicator_of_mem hm]
        · have hm:x∉renewalGapRace u d:=by
            intro hm;have h:=(renewalGapRace_iff x u d).1 hm;exact hD (by linarith [h.2])
          rw [if_pos ⟨hu,hGap⟩,if_neg hD,indicator_of_notMem hm]
      · have hm:x∉renewalGapRace u d:=fun hh=>hGap ((renewalGapRace_iff x u d).1 hh).1
        rw [if_neg (fun hh=>hGap hh.2),indicator_of_notMem hm]
    have h2:(fun x:ℝ=>if 0≤u∧u<renewalOrdinaryGap x then
        a*ENNReal.ofReal (1-exp (-d)) else 0)=
        (renewalGapTail u).indicator (fun _=>a*ENNReal.ofReal (1-exp (-d))):=by
      funext x
      by_cases hGap:u<renewalOrdinaryGap x
      · rw [if_pos ⟨hu,hGap⟩,indicator_of_mem (show x∈renewalGapTail u from hGap)]
      · rw [if_neg (fun h=>hGap h.2),indicator_of_notMem (show x∉renewalGapTail u from hGap)]
    rw [h1,h2,lintegral_indicator_const (renewalGapRace_measurable u d),
      lintegral_indicator_const (renewalGapTail_measurable u)]
    calc
      _≤a*(unitExponential (renewalGapTail u)*ENNReal.ofReal (1-exp (-d))):=
        mul_le_mul_right (renewal_gap_race_bound u hd) a
      _=_:=by ac_rfl
  · simp only [hu,false_and,if_false,lintegral_zero]
    exact le_rfl

/-- Conditional probability of a future accepted onset within D,
tested against arbitrary nonnegative measurable past input. The
horizon may depend on the complete older-clock history at the launch. -/
theorem actual_renewal_past_hazard_bound
    (F:RenewalPastView→ℝ≥0∞)(hF:Measurable F)
    (D:RenewalPastView→ℝ)(hD:Measurable D)(hD0:∀w,0≤D w):
    (∫⁻w,{w|renewalNextDelay0 w≤D (renewalPastView w)}.indicator
        (fun w=>F (renewalPastView w)) w ∂renewalClockMeasure)≤
      ∫⁻w,F (renewalPastView w)*ENNReal.ofReal (1-exp (-D (renewalPastView w)))
        ∂renewalClockMeasure:=by
  let L:RenewalPastView×ℝ→ℝ≥0∞:=fun v=>
    if renewalOrdinaryGap v.2-v.1.2≤D v.1 then F v.1 else 0
  let R:RenewalPastView×ℝ→ℝ≥0∞:=fun v=>
    F v.1*ENNReal.ofReal (1-exp (-D v.1))
  have hGap:Measurable (fun v:RenewalPastView×ℝ=>renewalOrdinaryGap v.2-v.1.2):=by
    unfold renewalOrdinaryGap;fun_prop
  have hL:Measurable L:=Measurable.ite
    (measurableSet_le hGap (hD.comp measurable_fst))
    (hF.comp measurable_fst) measurable_const
  have hR:Measurable R:=(hF.comp measurable_fst).mul
    (ENNReal.measurable_ofReal.comp (measurable_const.sub (Real.measurable_exp.comp
      (hD.comp measurable_fst).neg)))
  have he:(fun w:RenewalSample×ℝ=>{w|renewalNextDelay0 w≤D (renewalPastView w)}.indicator
       (fun w=>F (renewalPastView w)) w)=(fun w=>L (renewalPresentView w)):=by
    funext w
    by_cases hh:renewalNextDelay0 w≤D (renewalPastView w)
    · rw [indicator_of_mem hh]
      exact (if_pos hh).symm
    · rw [indicator_of_notMem hh]
      exact (if_neg hh).symm
  have HL:=renewal_clock_past_current_lintegral L hL
  have HR:=renewal_clock_past_current_lintegral R hR
  have hPoint:∀u:ℝ,∀p:RenewalPastSample,
      (∫⁻x:ℝ,(if 0≤u∧u<renewalOrdinaryGap x then L ((p,u),x) else 0) ∂unitExponential)≤
      ∫⁻x:ℝ,(if 0≤u∧u<renewalOrdinaryGap x then R ((p,u),x) else 0) ∂unitExponential:=by
    intro u p
    unfold L R
    dsimp only
    exact renewal_gap_race_test_le u (F (p,u)) (d:=D (p,u)) (hD0 (p,u))
  have hBound:(∫⁻u:ℝ,∫⁻p:RenewalPastSample,∫⁻x:ℝ,
        (if 0≤u∧u<renewalOrdinaryGap x then L ((p,u),x) else 0)
          ∂unitExponential ∂renewalPastLaw)≤
      ∫⁻u:ℝ,∫⁻p:RenewalPastSample,∫⁻x:ℝ,
        (if 0≤u∧u<renewalOrdinaryGap x then R ((p,u),x) else 0)
          ∂unitExponential ∂renewalPastLaw:=
    lintegral_mono (fun u=>lintegral_mono (hPoint u))
  have hFinal: (∫⁻w,L (renewalPresentView w) ∂renewalClockMeasure)≤
      ∫⁻w,R (renewalPresentView w) ∂renewalClockMeasure:=by
    rw [HL,HR]
    exact mul_le_mul_right hBound _
  exact (congrArg (fun f:(RenewalSample×ℝ)→ℝ≥0∞=>∫⁻w,f w ∂renewalClockMeasure) he).le.trans hFinal

end Caloric.Actual
