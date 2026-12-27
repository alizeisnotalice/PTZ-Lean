import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Draft actual Palm probability and length-weighted suspension
measure for the stationary renewal clock with spacings 26+Exp(1).
The phase/residual law is literal on Borel sets. Stationarity still
requires the suspension transport proof; it is not postulated here. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory

def unitExponential : Measure ℝ := expMeasure 1

instance unitExponential_probability : IsProbabilityMeasure unitExponential :=
  isProbabilityMeasure_expMeasure (by norm_num)

theorem unitExponential_positive_ae : ∀ᵐ x ∂unitExponential,0≤x := by
  apply ae_iff.mpr
  have H:unitExponential (Iic 0)=0:=by
    rw [←ofReal_cdf unitExponential 0]
    unfold unitExponential
    rw [cdf_expMeasure_eq (by norm_num:0<(1:ℝ))]
    norm_num
  exact le_antisymm ((measure_mono (show {x:ℝ|¬0≤x}⊆Iic 0 from fun x hx=>le_of_lt (lt_of_not_ge hx))).trans_eq H) bot_le

theorem unitExponential_max_lintegral :
    (∫⁻ x : ℝ,ENNReal.ofReal (max 0 x) ∂unitExponential)=1 := by
  let f (x : ℝ) := x*exp (-x)
  have hF : IntegrableOn f (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (p:=1) (s:=1) (by norm_num) (by norm_num)
    simpa [f,rpow_one] using h
  have hInt : (∫ x in Ioi 0,f x)=1 := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=1) (by norm_num) (by norm_num)
    norm_num [rpow_one,Gamma_nat_eq_factorial] at h
    simpa [f] using h
  have hG : Measurable (fun x : ℝ=>ENNReal.ofReal (max 0 x)) := by fun_prop
  have hPDF : Measurable (exponentialPDF 1) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
  change (∫⁻ x,ENNReal.ofReal (max 0 x) ∂(volume.withDensity (exponentialPDF 1)))=1
  rw [lintegral_withDensity_eq_lintegral_mul _ hPDF hG]
  have hEq : (fun x : ℝ=>exponentialPDF 1 x*ENNReal.ofReal (max 0 x))=
      (Ioi 0).indicator (fun x=>ENNReal.ofReal (f x)) := by
    funext x
    by_cases hx:0<x
    · rw [indicator_of_mem hx,exponentialPDF_of_nonneg hx.le,max_eq_right hx.le]
      norm_num only [one_mul]
      rw [←ENNReal.ofReal_mul (exp_nonneg _)]
      unfold f;rw [mul_comm]
    · rw [indicator_of_notMem hx,max_eq_left (le_of_not_gt hx)]
      simp
  change (∫⁻ x:ℝ,exponentialPDF 1 x*ENNReal.ofReal (max 0 x) ∂volume)=1
  rw [hEq,lintegral_indicator measurableSet_Ioi,
    ←ofReal_integral_eq_lintegral_ofReal hF
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx=>mul_nonneg hx.le (exp_nonneg _)),hInt]
  norm_num

abbrev RenewalSample := ℤ→ℝ

def renewalPalm : Measure RenewalSample :=
  Measure.infinitePi (fun _ : ℤ=>unitExponential)

instance renewalPalm_probability : IsProbabilityMeasure renewalPalm := by
  unfold renewalPalm;infer_instance

def renewalGap (ω : RenewalSample) (k : ℤ) := 26+max 0 (ω k)

theorem renewalGap_ge (ω : RenewalSample) (k : ℤ) : 26≤renewalGap ω k :=
  le_add_of_nonneg_right (le_max_left _ _)

theorem renewalGap_measurable (k : ℤ) : Measurable (fun ω=>renewalGap ω k) := by
  unfold renewalGap
  have h:Measurable (fun ω:RenewalSample=>max (0:ℝ) (ω k)):=
    measurable_const.max (measurable_pi_apply k)
  exact measurable_const.add h

theorem renewalGap_mean_lintegral (k : ℤ) :
    (∫⁻ ω,ENNReal.ofReal (renewalGap ω k) ∂renewalPalm)=27 := by
  have hEval : Measure.map (fun ω : RenewalSample=>ω k) renewalPalm=unitExponential :=
    Measure.infinitePi_map_eval _ k
  let f (x : ℝ) := ENNReal.ofReal (26+max 0 x)
  have hf : Measurable f := by unfold f;fun_prop
  change (∫⁻ ω,f (ω k) ∂renewalPalm)=27
  rw [←lintegral_map hf (measurable_pi_apply k),hEval]
  simp_rw [f,ENNReal.ofReal_add (by norm_num : (0:ℝ)≤26) (le_max_left 0 _)]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    unitExponential_max_lintegral]
  norm_num

/-- The common clock is a nonperiodic suspension over true independent
exponential gaps, with origin located uniformly inside a length-biased gap. -/
def renewalPhaseDomain : Set (RenewalSample×ℝ) :=
  {w | 0≤w.2 ∧ w.2<renewalGap w.1 0}

theorem renewalPhaseDomain_measurable : MeasurableSet renewalPhaseDomain :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((renewalGap_measurable 0).comp measurable_fst))

def renewalClockMeasure : Measure (RenewalSample×ℝ) :=
  (1/27:ℝ≥0∞) • ((renewalPalm.prod volume).restrict renewalPhaseDomain)

theorem renewalPhaseVolume :
    (renewalPalm.prod volume) renewalPhaseDomain=27 := by
  rw [Measure.prod_apply renewalPhaseDomain_measurable]
  have hs (ω : RenewalSample) :
      Prod.mk ω ⁻¹' renewalPhaseDomain=Ico 0 (renewalGap ω 0) := rfl
  simp_rw [hs,Real.volume_Ico,sub_zero]
  exact renewalGap_mean_lintegral 0

instance renewalClock_probability : IsProbabilityMeasure renewalClockMeasure := by
  constructor
  rw [renewalClockMeasure,Measure.smul_apply,Measure.restrict_apply_univ,renewalPhaseVolume]
  change (1/27:ℝ≥0∞)*27=1
  rw [one_div,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem renewalClock_phase_full : renewalClockMeasure renewalPhaseDomainᶜ=0 := by
  rw [renewalClockMeasure,Measure.smul_apply,
    Measure.restrict_apply renewalPhaseDomain_measurable.compl,compl_inter_self,
    measure_empty,smul_zero]

/-- Literal residual length subprobability dh/27 for any measurable
Borel set of strictly positive residuals less than one. -/
theorem renewalClock_residual_law {A : Set ℝ} (hA : MeasurableSet A) (hA1 : A⊆Ioo 0 1) :
    renewalClockMeasure {w | 0<w.2 ∧ w.2<1 ∧ 1-w.2∈A}=(1/27:ℝ≥0∞)*volume A := by
  let E : Set ℝ := (fun u : ℝ=>1-u) ⁻¹' A
  have hE : MeasurableSet E := (measurable_const.sub measurable_id) hA
  have hEn (u) (hu:u∈E) : 0<u ∧ u<1 := by
    have h := hA1 hu
    constructor <;> linarith [h.1,h.2]
  have hSet : {w : RenewalSample×ℝ | 0<w.2 ∧ w.2<1 ∧ 1-w.2∈A}=univ×ˢ E := by
    ext w
    simp only [mem_setOf_eq,mem_prod,mem_univ,true_and,E,mem_preimage]
    exact ⟨fun h=>h.2.2,fun h=>⟨(hEn _ h).1,(hEn _ h).2,h⟩⟩
  have hsub : univ×ˢ E⊆renewalPhaseDomain := by
    intro w hw
    have hh := hEn w.2 hw.2
    exact ⟨hh.1.le,hh.2.trans_le (by linarith [renewalGap_ge w.1 0])⟩
  rw [hSet,renewalClockMeasure,Measure.smul_apply,
    Measure.restrict_apply (MeasurableSet.univ.prod hE),inter_eq_left.mpr hsub,
    Measure.prod_prod,measure_univ,one_mul]
  have hPres := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hVol := congrArg (fun m : Measure ℝ=>m A) hPres.map_eq
  rw [Measure.map_apply hPres.measurable hA] at hVol
  exact congrArg (fun m=>(1/27:ℝ≥0∞)*m) hVol

end Caloric.Actual
