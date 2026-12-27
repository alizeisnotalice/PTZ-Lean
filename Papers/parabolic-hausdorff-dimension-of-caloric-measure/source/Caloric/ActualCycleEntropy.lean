import Caloric.ActualPairCycleMeasure

/-! Signed cycle entropy on the genuine stationary renewal mixture.
The early singular interval is controlled by an integrable primitive,
the actual far return is nonpositive, and the finite panel estimator
controls the middle separately. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real

def pairEntropyOnCycle (p:PalmAge) := actualClosedPairEntropy p.1 0 p.2

lemma scalarEntropy_lower {u:ℝ} (hu:0≤u) : -1≤scalarEntropy u := by
  by_cases h:u=0
  · simp [h,scalarEntropy]
  · have hp : 0<u := lt_of_le_of_ne hu (Ne.symm h)
    have hl : log u⁻¹≤u⁻¹-1 := log_le_sub_one_of_pos (inv_pos.2 hp)
    rw [log_inv] at hl
    have hm := mul_le_mul_of_nonneg_left hl hu
    have he : u*(u⁻¹-1)=1-u := by field_simp [h] <;> ring
    rw [he] at hm
    unfold scalarEntropy
    nlinarith

lemma pairEntropyOnCycle_lower (p:PalmAge) : -2≤pairEntropyOnCycle p := by
  unfold pairEntropyOnCycle actualClosedPairEntropy
  linarith [scalarEntropy_lower (u:=(actualPairClosedOutput p.1 0 false p.2).toReal) ENNReal.toReal_nonneg,
    scalarEntropy_lower (u:=(actualPairClosedOutput p.1 0 true p.2).toReal) ENNReal.toReal_nonneg]

lemma pairEntropyOnCycle_measurable : Measurable pairEntropyOnCycle := actualClosedPairEntropy_measurable 0

lemma actual_early_entropy_AE :
    ∀ᵐ p ∂pairEarlyMeasure,pairEntropyOnCycle p≤earlyEntropyEnvelope p.2 := by
  unfold pairEarlyMeasure
  apply (Measure.ae_prod_iff_ae_ae (μ:=renewalPalm) (ν:=pairEarlyVolume)
    (measurableSet_le pairEntropyOnCycle_measurable
      ((show Measurable earlyEntropyEnvelope from by unfold earlyEntropyEnvelope;fun_prop).comp measurable_snd))).2
  apply ae_of_all
  intro ω
  have hAE := ae_mono (μ:=pairEarlyVolume) (ν:=volume) Measure.restrict_le_self actual_closed_output_small_caps
  filter_upwards [hAE,(ae_restrict_mem (μ:=volume) measurableSet_Ioo :
    ∀ᵐ r ∂pairEarlyVolume,r∈Ioo 0 (pairWidth^2))] with r hC hr
  have hb1:pairWidth^2≤1 := by norm_num [pairWidth]
  have hB (side:Bool) : (actualPairClosedOutput ω 0 side r).toReal≤(√r)⁻¹ := by
    have h := (hC hr.1 ω side).2 hr.2.le
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (by positivity :0≤1/√r),one_div] at hh
  have h0 := scalarEntropy_early hr.1 (hr.2.le.trans hb1) ENNReal.toReal_nonneg (hB false)
  have h1 := scalarEntropy_early hr.1 (hr.2.le.trans hb1) ENNReal.toReal_nonneg (hB true)
  change scalarEntropy (actualPairClosedOutput ω 0 false r).toReal+
    scalarEntropy (actualPairClosedOutput ω 0 true r).toReal≤2*(√r)⁻¹*log (√r)⁻¹
  linarith

lemma earlyEnvelope_integrable_product :
    Integrable (fun p:PalmAge=>earlyEntropyEnvelope p.2) pairEarlyMeasure := by
  have h : Integrable earlyEntropyEnvelope pairEarlyVolume := by
    unfold pairEarlyVolume
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (sq_nonneg pairWidth)).mp
      (earlyEntropyEnvelope_integrable pairWidth_pos (by norm_num [pairWidth]))
  exact h.comp_snd renewalPalm

lemma earlyEnvelope_integral_product :
    (∫ p,earlyEntropyEnvelope p.2 ∂pairEarlyMeasure)=4*pairWidth*(1-log pairWidth) := by
  unfold pairEarlyMeasure
  rw [integral_prod _ earlyEnvelope_integrable_product]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold pairEarlyVolume
  rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le (sq_nonneg pairWidth)]
  exact actual_early_entropy_integral pairWidth_pos (by norm_num [pairWidth])

lemma actual_early_entropy_integrable : Integrable pairEntropyOnCycle pairEarlyMeasure := by
  have hI : Integrable (fun p:PalmAge=>earlyEntropyEnvelope p.2+2) pairEarlyMeasure :=
    earlyEnvelope_integrable_product.add (integrable_const _)
  apply hI.mono' pairEntropyOnCycle_measurable.aestronglyMeasurable
  have hSupport : ∀ᵐ p ∂pairEarlyMeasure,p.2∈Ioo 0 (pairWidth^2) := by
    unfold pairEarlyMeasure
    apply (Measure.ae_prod_iff_ae_ae (μ:=renewalPalm) (ν:=pairEarlyVolume)
      (measurable_snd measurableSet_Ioo)).2
    exact ae_of_all _ fun _=>ae_restrict_mem measurableSet_Ioo
  filter_upwards [actual_early_entropy_AE,hSupport] with p hp hs
  have hLo := pairEntropyOnCycle_lower p
  have hp1:p.2≤1 := hs.2.le.trans (by norm_num [pairWidth])
  have hRoot:0<√p.2 := sqrt_pos.2 hs.1
  have hInv:1≤(√p.2)⁻¹ := by rw [one_le_inv₀ hRoot];simpa using sqrt_le_sqrt hp1
  have hEnv : 0≤earlyEntropyEnvelope p.2 :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 (sqrt_nonneg _))) (log_nonneg hInv)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

lemma actual_early_entropy_integral_bound :
    (∫ p,pairEntropyOnCycle p ∂pairEarlyMeasure)<2057/10000000 := by
  have h := integral_mono_ae actual_early_entropy_integrable earlyEnvelope_integrable_product actual_early_entropy_AE
  rw [earlyEnvelope_integral_product] at h
  exact h.trans_lt actual_early_entropy_numeric

lemma actual_far_entropy_AE :
    ∀ᵐ p ∂pairFarMeasure,pairEntropyOnCycle p≤0 := by
  filter_upwards [pairFar_age_AE] with p hp
  have hR : 25≤p.2 := hp.2.le
  by_cases hCl:p.2∈actualPairClosedAge p.1 0
  · have hF0 : (1:ℝ≥0∞)≤actualPairClosedOutput p.1 0 false p.2 := by
      unfold actualPairClosedOutput
      simp only [if_pos hCl,if_pos rfl]
      exact le_self_add
    have hF := actual_far_output_ratio p.1 hCl hR
    have hA := actual_far_second_label_small p.1 hCl hR
    have hA' := ENNReal.toReal_mono (by norm_num : (1/16:ℝ≥0∞)≠∞) hA
    have hAt := ne_top_of_le_ne_top (by norm_num : (1/16:ℝ≥0∞)≠∞) hA
    have h32 : (3/2:ℝ≥0∞)≠⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hFt := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨by norm_num,ENNReal.mul_ne_top h32 hAt⟩) hF
    have hF' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨by norm_num,ENNReal.mul_ne_top h32 hAt⟩) hF
    rw [ENNReal.toReal_add (by norm_num) (ENNReal.mul_ne_top h32 hAt),ENNReal.toReal_mul] at hF'
    norm_num at hA' hF'
    have hF1 := ENNReal.toReal_mono hFt hF0
    norm_num at hF1
    exact actual_entropy_far_nonpositive hF1 ENNReal.toReal_nonneg hA' (by linarith)
  · simp [pairEntropyOnCycle,actualClosedPairEntropy,actualPairClosedOutput,hCl,scalarEntropy]

lemma actual_far_entropy_integrable : Integrable pairEntropyOnCycle pairFarMeasure := by
  apply (integrable_const (2:ℝ)).mono' pairEntropyOnCycle_measurable.aestronglyMeasurable
  filter_upwards [actual_far_entropy_AE] with p hp
  rw [Real.norm_eq_abs,abs_le]
  change -(2:ℝ)≤pairEntropyOnCycle p∧pairEntropyOnCycle p≤2
  exact ⟨pairEntropyOnCycle_lower p,hp.trans (by norm_num)⟩

lemma actual_far_entropy_integral_nonpositive :
    (∫ p,pairEntropyOnCycle p ∂pairFarMeasure)≤0 :=
  integral_nonpos_of_ae actual_far_entropy_AE

theorem actual_pair_cycle_entropy_formula :
    Integrable pairEntropyOnCycle pairCycleMeasure ∧
      (∫ p,pairEntropyOnCycle p ∂pairCycleMeasure)=
        (∫ p,pairEntropyOnCycle p ∂pairEarlyMeasure)+
          (∫ p,pairEntropyOnCycle p ∂pairMediumMeasure)+
          (∫ p,pairEntropyOnCycle p ∂pairFarMeasure) := by
  have hE := actual_early_entropy_integrable
  have hM : Integrable pairEntropyOnCycle pairMediumMeasure := actual_medium_entropy_integrable
  have hF := actual_far_entropy_integrable
  rw [pairCycle_measure_split]
  exact ⟨(hE.add_measure hM).add_measure hF,by
    rw [integral_add_measure (hE.add_measure hM) hF,integral_add_measure hE hM]⟩

end Caloric.Actual
