import Caloric.ActualCycleScalarBudget
import Caloric.ActualPairContactMarginal

/-! The original actual cycle-to-time formula, conserved mass, and
second-order exponent budget for the real pair contact densities.
The true strict signed entropy gain and the verified physical
transport are both required; no endpoint-density moment premise. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Real Filter MeasureTheory ProbabilityTheory Function intervalIntegral

/-- For every nonnegative measurable function of one output density,
exact stationary expectation equals its genuine Palm closure-cycle
mean (including the zeros in the open portion). -/
theorem actual_pair_moment_cycle (side:Bool) {G:ℝ≥0∞→ℝ≥0∞} (hG:Measurable G) :
    (∫⁻w,G (pairPhaseDensity side w 0)∂renewalClockMeasure)=
      (1/27:ℝ≥0∞)*∫⁻p,G (actualPairClosedOutput p.1 0 side p.2)∂pairCycleMeasure := by
  let H(w:RenewalPhase):=G (pairPhaseDensity side w 0)
  have hH:Measurable H:=hG.comp (pairPhaseDensity_phase_measurable 0 side)
  let J(p:PalmAge):=G (actualPairClosedOutput p.1 0 side p.2)
  have hJ:Measurable J:=hG.comp (actualPairClosedOutput_measurable 0 side)
  change (∫⁻w,H w∂renewalClockMeasure)=(1/27:ℝ≥0∞)*∫⁻p,J p∂pairCycleMeasure
  rw [renewal_mean_closure_cycle H hH,pairCycle_lintegral_formula hJ]
  apply congrArg (fun x:ℝ≥0∞=>(1/27:ℝ≥0∞)*x)
  apply lintegral_congr
  intro ω
  rw [←restrict_Ioo_eq_restrict_Ico]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
  unfold H J
  rw [pairPhaseDensity_covariance,add_zero,pairPhaseDensity_palm_closure ω ⟨hr.1,hr.2.le⟩]

lemma pairCycle_mass_lintegral :
    (∫⁻p,actualPairClosedOutput p.1 0 false p.2+actualPairClosedOutput p.1 0 true p.2∂pairCycleMeasure)=27 := by
  have h := actual_pair_mean_mass
  have h0:=actual_pair_moment_cycle false (G:=id) measurable_id
  have h1:=actual_pair_moment_cycle true (G:=id) measurable_id
  change (∫⁻w,pairPhaseDensity false w 0∂renewalClockMeasure)=(1/27:ℝ≥0∞)*∫⁻p,actualPairClosedOutput p.1 0 false p.2∂pairCycleMeasure at h0
  change (∫⁻w,pairPhaseDensity true w 0∂renewalClockMeasure)=(1/27:ℝ≥0∞)*∫⁻p,actualPairClosedOutput p.1 0 true p.2∂pairCycleMeasure at h1
  rw [lintegral_add_left (pairPhaseDensity_phase_measurable 0 false),h0,h1,←mul_add,
    ←lintegral_add_left (actualPairClosedOutput_measurable 0 false)] at h
  have hm : (27:ℝ≥0∞)*(1/27)=1 := by rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have h := congrArg (fun x:ℝ≥0∞=>(27:ℝ≥0∞)*x) h
  rw [←mul_assoc,hm,one_mul,mul_one] at h
  exact h

lemma pairCycle_mass_real : Integrable (pairCyclePower 0) pairCycleMeasure∧
    (∫p,pairCyclePower 0 p∂pairCycleMeasure)=27 := by
  let F (p:PalmAge):ℝ≥0∞:=actualPairClosedOutput p.1 0 false p.2+actualPairClosedOutput p.1 0 true p.2
  have hF:Measurable F:=(actualPairClosedOutput_measurable 0 false).add (actualPairClosedOutput_measurable 0 true)
  have hFin:(∫⁻p,F p∂pairCycleMeasure)≠⊤ := by rw [pairCycle_mass_lintegral];norm_num
  have hAE:∀ᵐp∂pairCycleMeasure,F p≠⊤ := by
    filter_upwards [pairCycle_output_finite_ae false,pairCycle_output_finite_ae true] with p h0 h1
    exact ENNReal.add_ne_top.mpr ⟨h0,h1⟩
  have hI:Integrable (fun p=> (F p).toReal) pairCycleMeasure:=integrable_toReal_of_lintegral_ne_top hF.aemeasurable hFin
  have he : pairCyclePower 0=ᵐ[pairCycleMeasure](fun p=>(F p).toReal) := by
    filter_upwards [pairCycle_output_finite_ae false,pairCycle_output_finite_ae true] with p h0 h1
    unfold pairCyclePower F
    simp [ENNReal.toReal_add h0 h1]
  refine ⟨hI.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_toReal hF.aemeasurable (hAE.mono (fun _ h=>lt_top_iff_ne_top.mpr h))]
  unfold F
  rw [pairCycle_mass_lintegral]
  norm_num

/-- Literal q-moment gain of the actual stationary output density. -/
theorem actual_pair_stationary_power_gain {θ:ℝ} (hθ0:0≤θ) (hθ1:θ≤1/4) :
    (∫⁻w,(pairPhaseDensity false w 0)^(1+θ)+(pairPhaseDensity true w 0)^(1+θ)∂renewalClockMeasure)≤
      ENNReal.ofReal (1-(205/1000-θ/2*(1024+6*27))*θ/27) := by
  let C:=pairCyclePower 0
  let E:=pairEntropyOnCycle
  let B:=pairCycleTaylorEnvelope
  have hC:=pairCycle_mass_real
  have hE:=actual_pair_cycle_entropy_formula.1
  have hB:=pairCycleTaylorEnvelope_integral
  have hAE:=pairCycleTaylor_AE hθ0 hθ1
  let R (p:PalmAge):ℝ:=C p+θ*E p+(θ^2/2)*B p
  have hR:Integrable R pairCycleMeasure:= (hC.1.add (hE.const_mul _)).add (hB.1.const_mul _)
  have hP:Integrable (pairCyclePower θ) pairCycleMeasure := by
    apply hR.mono' (pairCyclePower_measurable θ).aestronglyMeasurable
    filter_upwards [hAE] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (pairCyclePower_nonneg θ p)]
    exact hp
  have hI:=integral_mono_ae hP hR hAE
  let D : PalmAge→ℝ:=fun p=>θ*E p
  let L : PalmAge→ℝ:=fun p=>(θ^2/2)*B p
  have hc:Integrable C pairCycleMeasure:=hC.1
  have hd:Integrable D pairCycleMeasure:=hE.const_mul _
  have hl:Integrable L pairCycleMeasure:=hB.1.const_mul _
  have hCD:(∫p,(C+D) p∂pairCycleMeasure)=(∫p,C p∂pairCycleMeasure)+∫p,D p∂pairCycleMeasure:=integral_add hc hd
  have hRL:(∫p,R p∂pairCycleMeasure)= (∫p,(C+D) p∂pairCycleMeasure)+∫p,L p∂pairCycleMeasure:=integral_add (hc.add hd) hl
  rw [hCD] at hRL
  rw [hRL] at hI
  unfold C D L E B at hI
  rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,hC.2,hB.2] at hI
  have hGain:=actual_pair_cycle_entropy_gain
  have hBound : (∫p,pairCyclePower θ p∂pairCycleMeasure)≤27+θ*(-205/1000)+(θ^2/2)*(1024+6*27) := by
    linarith [mul_le_mul_of_nonneg_left hGain.le hθ0]
  have hL:(∫⁻p,(actualPairClosedOutput p.1 0 false p.2)^(1+θ)+
      (actualPairClosedOutput p.1 0 true p.2)^(1+θ)∂pairCycleMeasure)=
        ENNReal.ofReal (∫p,pairCyclePower θ p∂pairCycleMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hP (ae_of_all _ (pairCyclePower_nonneg θ))]
    apply lintegral_congr_ae
    filter_upwards [pairCycle_output_finite_ae false,pairCycle_output_finite_ae true] with p h0 h1
    unfold pairCyclePower
    have hExp:0≤1+θ:=by linarith
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hExp,
      ←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hExp,ENNReal.ofReal_toReal h0,ENNReal.ofReal_toReal h1]
  let G(x:ℝ≥0∞):=x^(1+θ)
  have hG:Measurable G:=measurable_id.pow_const _
  have h0:=actual_pair_moment_cycle false hG
  have h1:=actual_pair_moment_cycle true hG
  change (∫⁻w,(pairPhaseDensity false w 0)^(1+θ)∂renewalClockMeasure)=(1/27:ℝ≥0∞)*∫⁻p,(actualPairClosedOutput p.1 0 false p.2)^(1+θ)∂pairCycleMeasure at h0
  change (∫⁻w,(pairPhaseDensity true w 0)^(1+θ)∂renewalClockMeasure)=(1/27:ℝ≥0∞)*∫⁻p,(actualPairClosedOutput p.1 0 true p.2)^(1+θ)∂pairCycleMeasure at h1
  rw [lintegral_add_left ((pairPhaseDensity_phase_measurable 0 false).pow_const _),h0,h1,
    ←mul_add,←lintegral_add_left ((actualPairClosedOutput_measurable 0 false).pow_const _),hL]
  have hh : (1/27:ℝ≥0∞)=ENNReal.ofReal (1/27:ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<27)]
    norm_num
  rw [hh,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end Caloric.Actual
