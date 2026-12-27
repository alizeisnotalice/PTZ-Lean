import Caloric.ActualPairMediumEntropy

/-! Signed integration of the actual middle-age estimate over the true
Palm product law. The transported error is nonnegative and integrable,
and the jitter expectation uses the genuine sampled-gap series. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function

def pairMediumAge : Set ℝ := Ioo (pairWidth^2) 25
def pairMediumVolume : Measure ℝ := volume.restrict pairMediumAge
def pairMediumMeasure : Measure (RenewalSample×ℝ) := renewalPalm.prod pairMediumVolume

instance pairMediumVolume_finite : IsFiniteMeasure pairMediumVolume := ⟨by
  unfold pairMediumVolume pairMediumAge
  rw [Measure.restrict_apply_univ,Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top⟩
instance pairMediumMeasure_finite : IsFiniteMeasure pairMediumMeasure := by unfold pairMediumMeasure;infer_instance

lemma pairWidth_pos : 0<pairWidth := by norm_num [pairWidth]
lemma pairWidth_sq_lt_25 : pairWidth^2<25 := by norm_num [pairWidth]

lemma actual_jitter_joint_measurable : Measurable (fun p:RenewalSample×ℝ=>actualExteriorJitter (max p.2 (pairWidth^2)) p.1) := by
  have hPos (p:RenewalSample×ℝ) : 0<max p.2 (pairWidth^2) := (sq_pos_of_pos pairWidth_pos).trans_le (le_max_right _ _)
  have hEq (p:RenewalSample×ℝ) : actualExteriorJitter (max p.2 (pairWidth^2)) p.1=
      (∑'k:ℕ,ENNReal.ofReal (actualExteriorJitterTerm (max p.2 (pairWidth^2)) p.1 k)).toReal := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (actualExteriorJitterTerm_nonneg (hPos p) p.1)
      (actualExteriorJitterTerm_summable (hPos p) p.1),ENNReal.toReal_ofReal]
    · rfl
    · exact actualExteriorJitter_nonneg (hPos p) p.1
  rw [show (fun p:RenewalSample×ℝ=>actualExteriorJitter (max p.2 (pairWidth^2)) p.1)=(fun p=>(∑' k:ℕ,ENNReal.ofReal (actualExteriorJitterTerm (max p.2 (pairWidth^2)) p.1 k)).toReal) from funext hEq]
  apply ENNReal.measurable_toReal.comp
  apply Measurable.tsum
  intro k
  apply ENNReal.measurable_ofReal.comp
  have hJ:Measurable exteriorJ := by unfold exteriorJ;fun_prop
  let S (p:RenewalSample×ℝ) := max p.2 (pairWidth^2)+(k+1:ℕ)*pairSpacing
  have hS:Measurable S := (measurable_snd.max measurable_const).add_const _
  unfold actualExteriorJitterTerm
  exact (hJ.comp hS).sub (hJ.comp (hS.add ((olderPalmExcess_measurable (k+1)).comp measurable_fst)))

def pairMediumJitter (p:RenewalSample×ℝ) : ℝ := pairDrift p.2*actualExteriorJitter (max p.2 (pairWidth^2)) p.1

lemma pairDrift_measurable_global : Measurable pairDrift := by unfold pairDrift exteriorJ;fun_prop
lemma pairProxy_measurable_global : Measurable pairProxy := by unfold pairProxy pairPsi pairLo pairHi pairS pairPower exteriorJ;fun_prop

lemma pairMediumJitter_measurable : Measurable pairMediumJitter :=
  (pairDrift_measurable_global.comp measurable_snd).mul actual_jitter_joint_measurable

lemma pairMediumJitter_nonneg (p:RenewalSample×ℝ) : 0≤pairMediumJitter p :=
  mul_nonneg (le_max_left _ _) (actualExteriorJitter_nonneg ((sq_pos_of_pos pairWidth_pos).trans_le (le_max_right _ _)) p.1)

lemma pairMediumDrift_integrable : Integrable pairDrift pairMediumVolume := by
  unfold pairMediumVolume pairMediumAge
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le pairWidth_sq_lt_25.le).mp
    (pairDrift_integrable (sq_pos_of_pos pairWidth_pos) pairWidth_sq_lt_25.le)

lemma pairMediumProxy_integrable : Integrable pairProxy pairMediumVolume := by
  unfold pairMediumVolume pairMediumAge
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le pairWidth_sq_lt_25.le).mp
    (pairProxy_integrable (sq_pos_of_pos pairWidth_pos) pairWidth_sq_lt_25.le)

lemma pairJitterCoeff_nonneg : 0≤pairJitterCoeff := by unfold pairJitterCoeff pairSpacing;positivity

lemma actual_medium_jitter_lintegral_bound :
    (∫⁻p,ENNReal.ofReal (pairMediumJitter p) ∂pairMediumMeasure)≤
      ENNReal.ofReal (pairJitterCoeff*(∫ r,pairDrift r ∂pairMediumVolume)) := by
  unfold pairMediumMeasure
  let F:=ENNReal.ofReal∘pairMediumJitter
  change (∫⁻p,F p∂renewalPalm.prod pairMediumVolume)≤_
  have hF:Measurable F:=ENNReal.measurable_ofReal.comp pairMediumJitter_measurable
  rw [lintegral_prod_symm' F hF]
  simp only [F,Function.comp_apply]
  calc
    _≤∫⁻r,ENNReal.ofReal (pairDrift r)*ENNReal.ofReal pairJitterCoeff ∂pairMediumVolume := by
      unfold pairMediumVolume pairMediumAge
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      have hPos:0<r := (sq_pos_of_pos pairWidth_pos).trans hr.1
      have he (ω:RenewalSample) : pairMediumJitter (ω,r)=pairDrift r*actualExteriorJitter r ω := by
        unfold pairMediumJitter
        rw [max_eq_left hr.1.le]
      let J:=ENNReal.ofReal∘actualExteriorJitter r
      have hJ:Measurable J:=ENNReal.measurable_ofReal.comp (actualExteriorJitter_measurable hPos)
      have hInt:(∫⁻ω,ENNReal.ofReal (pairMediumJitter (ω,r))∂renewalPalm)=
          ∫⁻ω,ENNReal.ofReal (pairDrift r)*J ω∂renewalPalm := by
        apply lintegral_congr
        intro ω
        rw [he,ENNReal.ofReal_mul (show 0≤pairDrift r from le_max_left _ _)] <;> rfl
      change (∫⁻ω,ENNReal.ofReal (pairMediumJitter (ω,r))∂renewalPalm)≤_
      rw [hInt,lintegral_const_mul _ hJ]
      exact mul_le_mul_right (actual_exterior_jitter_mean hPos) _
    _=_ := by
      let A:=ENNReal.ofReal∘pairDrift
      have hA : Measurable A:=ENNReal.measurable_ofReal.comp pairDrift_measurable_global
      change (∫⁻r,A r*ENNReal.ofReal pairJitterCoeff∂pairMediumVolume)=_
      rw [lintegral_mul_const _ hA]
      change (∫⁻r,ENNReal.ofReal (pairDrift r)∂pairMediumVolume)*ENNReal.ofReal pairJitterCoeff=_
      rw [←ofReal_integral_eq_lintegral_ofReal pairMediumDrift_integrable (ae_of_all _ fun _=>le_max_left _ _),
        mul_comm,←ENNReal.ofReal_mul pairJitterCoeff_nonneg]

lemma actual_medium_error_lintegral_bound :
    (∫⁻p,actualClosedPairError p.1 0 p.2 ∂pairMediumMeasure)≤ENNReal.ofReal (2*pairCap*pairWidth/√π) := by
  unfold pairMediumMeasure
  rw [lintegral_prod _ (actualClosedPairError_measurable 0).aemeasurable]
  apply le_trans _ actual_pair_expected_cycle_error
  apply lintegral_mono
  intro ω
  unfold pairMediumVolume pairMediumAge
  exact lintegral_mono' (Measure.restrict_mono (fun _ hr=>actual_medium_closed ω hr) le_rfl) le_rfl

lemma actual_medium_integrable_jitter : Integrable pairMediumJitter pairMediumMeasure := by
  have hFin: (∫⁻p,ENNReal.ofReal (pairMediumJitter p) ∂pairMediumMeasure)≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top actual_medium_jitter_lintegral_bound
  have hI := integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp pairMediumJitter_measurable).aemeasurable hFin
  have he : (fun p=> (ENNReal.ofReal (pairMediumJitter p)).toReal)=pairMediumJitter :=
    funext fun p=>ENNReal.toReal_ofReal (pairMediumJitter_nonneg p)
  change Integrable (fun p=> (ENNReal.ofReal (pairMediumJitter p)).toReal) pairMediumMeasure at hI
  rw [he] at hI
  exact hI

lemma actual_medium_integrable_error : Integrable (fun p:RenewalSample×ℝ=>(actualClosedPairError p.1 0 p.2).toReal) pairMediumMeasure :=
  integrable_toReal_of_lintegral_ne_top (actualClosedPairError_measurable 0).aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top actual_medium_error_lintegral_bound)

lemma actual_medium_integral_jitter :
    (∫p,pairMediumJitter p ∂pairMediumMeasure)≤pairJitterCoeff*(∫r,pairDrift r ∂pairMediumVolume) := by
  have h:=actual_medium_jitter_lintegral_bound
  rw [←ofReal_integral_eq_lintegral_ofReal actual_medium_integrable_jitter (ae_of_all _ pairMediumJitter_nonneg)] at h
  have ht:0≤pairJitterCoeff*(∫r,pairDrift r ∂pairMediumVolume) :=
    mul_nonneg pairJitterCoeff_nonneg (integral_nonneg fun _=>le_max_left _ _)
  exact (ENNReal.ofReal_le_ofReal_iff ht).mp h

lemma actual_medium_integral_error :
    (∫p,(actualClosedPairError p.1 0 p.2).toReal ∂pairMediumMeasure)≤2*pairCap*pairWidth/√π := by
  have h:=actual_medium_error_lintegral_bound
  have h1 : (∫⁻p,ENNReal.ofReal (actualClosedPairError p.1 0 p.2).toReal ∂pairMediumMeasure)≤
      ∫⁻p,actualClosedPairError p.1 0 p.2 ∂pairMediumMeasure := lintegral_mono fun _=>ENNReal.ofReal_toReal_le
  have h2:=h1.trans h
  rw [←ofReal_integral_eq_lintegral_ofReal actual_medium_integrable_error (ae_of_all _ fun _=>ENNReal.toReal_nonneg)] at h2
  have hC:=pairCap_ge_one actual_pairEta_cap_scalar.1
  have hPos:0≤2*pairCap*pairWidth/√π :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith :0≤pairCap)) pairWidth_pos.le) (sqrt_nonneg π)
  exact (ENNReal.ofReal_le_ofReal_iff hPos).mp h2

lemma actual_medium_productAEBounds : ∀ᵐp ∂pairMediumMeasure,
    p.2∈pairMediumAge ∧ ∀side:Bool,ENNReal.ofReal (1/100000:ℝ)≤actualPairClosedOutput p.1 0 side p.2∧
      actualPairClosedOutput p.1 0 side p.2≤ENNReal.ofReal (2^19:ℝ) := by
  unfold pairMediumMeasure
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · apply ae_of_all
    intro ω
    have hAE : ∀ᵐ r ∂pairMediumVolume,r∈pairMediumAge→∀ω:RenewalSample,∀side:Bool,
      ENNReal.ofReal (1/100000:ℝ)≤actualPairClosedOutput ω 0 side r∧
        actualPairClosedOutput ω 0 side r≤ENNReal.ofReal (2^19:ℝ) :=
      ae_mono Measure.restrict_le_self actual_pair_output_medium_caps
    filter_upwards [hAE,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr hM
    exact ⟨hM,hr hM ω⟩
  · have hM (i:Bool) : MeasurableSet {p:RenewalSample×ℝ|ENNReal.ofReal (1/100000:ℝ)≤actualPairClosedOutput p.1 0 i p.2∧
       actualPairClosedOutput p.1 0 i p.2≤ENNReal.ofReal (2^19:ℝ)} :=
      (measurableSet_le measurable_const (actualPairClosedOutput_measurable 0 i)).inter
        (measurableSet_le (actualPairClosedOutput_measurable 0 i) measurable_const)
    simp only [Bool.forall_bool,Set.setOf_and]
    exact (measurable_snd measurableSet_Ioo).inter ((hM false).inter (hM true))

lemma actual_medium_entropy_integrable : Integrable (fun p:RenewalSample×ℝ=>actualClosedPairEntropy p.1 0 p.2) pairMediumMeasure := by
  let C:ℝ := 30*(2^19+1)
  have hI : Integrable (fun _:RenewalSample×ℝ=>C) pairMediumMeasure := integrable_const _
  apply hI.mono' (actualClosedPairEntropy_measurable 0).aestronglyMeasurable
  filter_upwards [actual_medium_productAEBounds] with p hp
  have hF: (actualPairClosedOutput p.1 0 false p.2).toReal∈Icc (1/100000:ℝ) (2^19) := (real_medium_range (hp.2 false)).2
  have hR: (actualPairClosedOutput p.1 0 true p.2).toReal∈Icc (1/100000:ℝ) (2^19) := (real_medium_range (hp.2 true)).2
  have h0 : (1:ℝ)∈Icc (1/100000:ℝ) (2^19) := by norm_num
  have h1 := actual_entropy_medium_lipschitz hF h0
  have h2 := actual_entropy_medium_lipschitz hR h0
  simp only [scalarEntropy,log_one,mul_zero,sub_zero] at h1 h2
  have hAbs {x:ℝ} (hx:x∈Icc (1/100000:ℝ) (2^19)) : |x-1|≤2^19+1 := by
    rw [abs_sub_comm]
    apply abs_le.2
    constructor <;> linarith [hx.1,hx.2]
  unfold actualClosedPairEntropy
  rw [Real.norm_eq_abs]
  apply (abs_add_le _ _).trans
  unfold scalarEntropy C
  nlinarith [h1,h2,hAbs hF,hAbs hR]

/-- The actual expected medium-age entropy integral, with both literal
proxy integrals still explicit. The appendix certificates instantiate
these analytic upper bounds. -/
theorem actual_medium_entropy_integral_bound :
    (∫p,actualClosedPairEntropy p.1 0 p.2 ∂pairMediumMeasure)≤
      (∫r,pairProxy r ∂pairMediumVolume)+pairJitterCoeff*(∫r,pairDrift r ∂pairMediumVolume)+
      15*(2*pairCap*pairWidth/√π) := by
  let F (p:RenewalSample×ℝ) := pairProxy p.2
  let G (p:RenewalSample×ℝ) := pairMediumJitter p
  let H (p:RenewalSample×ℝ) := 15*(actualClosedPairError p.1 0 p.2).toReal
  have hF : Integrable F pairMediumMeasure := by
    unfold F pairMediumMeasure
    exact pairMediumProxy_integrable.comp_snd renewalPalm
  have hG : Integrable G pairMediumMeasure := actual_medium_integrable_jitter
  have hH : Integrable H pairMediumMeasure := actual_medium_integrable_error.const_mul _
  have hAE : ∀ᵐ p ∂pairMediumMeasure,actualClosedPairEntropy p.1 0 p.2≤F p+G p+H p := by
    unfold pairMediumMeasure
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · apply ae_of_all
      intro ω
      have he:=ae_mono (μ:=pairMediumVolume) (ν:=volume) Measure.restrict_le_self actual_medium_entropy_pointwise
      filter_upwards [he,ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr hm
      have hs:=hr hm ω
      unfold F G H pairMediumJitter
      rw [max_eq_left hm.1.le]
      exact hs
    · exact measurableSet_le (actualClosedPairEntropy_measurable 0)
        (((pairProxy_measurable_global.comp measurable_snd).add pairMediumJitter_measurable).add
          (measurable_const.mul (ENNReal.measurable_toReal.comp (actualClosedPairError_measurable 0))))
  have h := integral_mono_ae actual_medium_entropy_integrable ((hF.add hG).add hH) hAE
  change (∫p,actualClosedPairEntropy p.1 0 p.2∂pairMediumMeasure)≤∫p,(F p+G p)+H p∂pairMediumMeasure at h
  have hAdd1:=integral_add (hF.add hG) hH
  have hAdd2:=integral_add hF hG
  simp only [Pi.add_apply] at hAdd1 hAdd2
  rw [hAdd1,hAdd2] at h
  have h1 : (∫p,F p ∂pairMediumMeasure)=∫r,pairProxy r ∂pairMediumVolume := by
    rw [show pairMediumMeasure=renewalPalm.prod pairMediumVolume from rfl,integral_prod _ hF]
    unfold F
    simp
  rw [h1] at h
  unfold G H at h
  rw [MeasureTheory.integral_const_mul] at h
  linarith [actual_medium_integral_jitter,actual_medium_integral_error]

end Caloric.Actual
