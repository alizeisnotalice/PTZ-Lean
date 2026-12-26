import R193.Version4
import R193.Main
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Actual measures for the two scalar models in R193 v5.
The imported source previously defined only survival/density/moment functions.
No geometric Fradelizi comparison is assumed or proved in this file. -/
namespace R193.Actual
open MeasureTheory Set Real Filter
open scoped ENNReal

/-- A genuine Lebesgue density, restricted to a declared support. -/
noncomputable def densityLaw (s : Set ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict s).withDensity (fun x => ENNReal.ofReal (f x))

theorem densityLaw_apply {s a : Set ℝ} {f : ℝ → ℝ}
    (ha : MeasurableSet a) (hf : IntegrableOn f s)
    (hn : ∀ x ∈ s, 0 ≤ f x) (hs : MeasurableSet s) :
    densityLaw s f a = ENNReal.ofReal (∫ x in a ∩ s, f x) := by
  rw [densityLaw, withDensity_apply _ ha, Measure.restrict_restrict ha]
  have hfi : IntegrableOn f (a ∩ s) := hf.mono_set Set.inter_subset_right
  exact (ofReal_integral_eq_lintegral_ofReal hfi
    (ae_restrict_of_forall_mem (ha.inter hs) (fun x hx => hn x hx.2))).symm

theorem densityLaw_integral {s : Set ℝ} {f : ℝ → ℝ}
    (hs : MeasurableSet s) (hf : Measurable f) (hn : ∀ x ∈ s, 0 ≤ f x)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂densityLaw s f = ∫ x in s, g x * f x := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) g]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  simp [ENNReal.toReal_ofReal (hn x hx), smul_eq_mul, mul_comm]

theorem densityLaw_integrable_iff {s : Set ℝ} {f : ℝ → ℝ}
    (hs : MeasurableSet s) (hf : Measurable f) (hn : ∀ x ∈ s, 0 ≤ f x)
    (g : ℝ → ℝ) :
    Integrable g (densityLaw s f) ↔ IntegrableOn (fun x => g x * f x) s := by
  unfold densityLaw IntegrableOn
  rw [integrable_withDensity_iff hf.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hs] with x hx
  simp [ENNReal.toReal_ofReal (hn x hx)]

theorem densityLaw_ae_support {s : Set ℝ} {f : ℝ → ℝ} (hs : MeasurableSet s) :
    ∀ᵐ x ∂densityLaw s f, x ∈ s := by
  rw [ae_iff]
  change densityLaw s f sᶜ = 0
  rw [densityLaw, withDensity_apply _ hs.compl, Measure.restrict_restrict hs.compl]
  simp

noncomputable def exponentialLaw : Measure ℝ :=
  densityLaw (Ioi 0) expPdf

lemma expPdf_meas : Measurable expPdf := by
  unfold expPdf
  fun_prop

lemma expPdf_integrable : IntegrableOn expPdf (Ioi 0) := by
  exact integrableOn_exp_neg_Ioi 0

instance exponentialLaw_probability : IsProbabilityMeasure exponentialLaw := by
  constructor
  rw [exponentialLaw, densityLaw_apply MeasurableSet.univ expPdf_integrable
    (fun x _ => (Real.exp_pos (-x)).le) measurableSet_Ioi, univ_inter]
  change ENNReal.ofReal (∫ x in Ioi 0, Real.exp (-x)) = 1
  rw [integral_exp_neg_Ioi_zero]
  norm_num

theorem exponentialLaw_supported : ∀ᵐ x ∂exponentialLaw, 0 < x :=
  densityLaw_ae_support measurableSet_Ioi

theorem exponentialLaw_survival (t : ℝ) :
    exponentialLaw.real (Ioi t) = expSurv t := by
  rw [MeasureTheory.measureReal_def, exponentialLaw, densityLaw_apply measurableSet_Ioi
    expPdf_integrable (fun x _ => (Real.exp_pos (-x)).le) measurableSet_Ioi]
  rw [Ioi_inter_Ioi]
  change (ENNReal.ofReal (∫ x in Ioi (max t 0), Real.exp (-x))).toReal = _
  rw [integral_exp_neg_Ioi, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  by_cases ht : t ≤ 0
  · simp [expSurv, ht, max_eq_right ht]
  · rw [expSurv_eq (le_of_lt (lt_of_not_ge ht)), max_eq_left (le_of_lt (lt_of_not_ge ht))]

theorem exponentialLaw_moment_integrable {h : ℝ} (hh : -1 < h) :
    Integrable (fun x => x ^ h) exponentialLaw := by
  rw [exponentialLaw, densityLaw_integrable_iff measurableSet_Ioi expPdf_meas
    (fun x _ => (Real.exp_pos (-x)).le)]
  have hG := Real.GammaIntegral_convergent (s := 1+h) (by linarith)
  simpa [expPdf, show 1+h-1=h by ring, mul_comm] using hG

theorem exponentialLaw_moment {h : ℝ} (hh : -1 < h) :
    (∫ x, x ^ h ∂exponentialLaw) = expMoment h := by
  rw [exponentialLaw, densityLaw_integral measurableSet_Ioi expPdf_meas
    (fun x _ => (Real.exp_pos (-x)).le)]
  exact expMoment_eq_integral hh



/-- Genuine one-dimensional simplex marginal, with density zero outside the
support even for n=1 (where the raw function simplexPdf has a zeroth power). -/
noncomputable def simplexLaw (n : ℕ) : Measure ℝ :=
  densityLaw (Ioc 0 (n : ℝ)) (simplexPdf n)

lemma simplexPdf_meas (n : ℕ) : Measurable (simplexPdf n) := by
  unfold simplexPdf
  fun_prop

lemma simplexPdf_cont (n : ℕ) : Continuous (simplexPdf n) := by
  unfold simplexPdf
  fun_prop

lemma simplexPdf_nn (n : ℕ) (x : ℝ) : 0 ≤ simplexPdf n x := by
  unfold simplexPdf
  positivity

lemma simplexPdf_integrable (n : ℕ) : IntegrableOn (simplexPdf n) (Ioc 0 (n : ℝ)) := by
  rw [← integrableOn_Icc_iff_integrableOn_Ioc]
  exact ContinuousOn.integrableOn_compact isCompact_Icc (simplexPdf_cont n).continuousOn

lemma simplexPdf_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≤ n) :
    simplexPdf n x = (1 - x / (n : ℝ)) ^ (n-1) := by
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  unfold simplexPdf
  rw [max_eq_right (sub_nonneg.mpr ((div_le_one hn').mpr hx))]

lemma simplexPdf_tail_integral {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≤ n) :
    ∫ x in Ioc a (n : ℝ), simplexPdf n x = (1 - a / (n : ℝ)) ^ n := by
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hn0 : n ≠ 0 := by omega
  have hc : (n : ℝ) ≠ 0 := ne_of_gt hn'
  have hderiv : ∀ x ∈ uIcc a (n:ℝ),
      HasDerivAt (fun y : ℝ => -((1-y/(n:ℝ))^n))
        ((1-x/(n:ℝ))^(n-1)) x := by
    intro x hx
    have hbase := (hasDerivAt_id x).div_const (n:ℝ)
    have h := (((HasDerivAt.const_sub (1:ℝ) hbase).pow n).neg)
    convert h using 1
    dsimp
    field_simp <;> ring
  have hint : IntervalIntegrable (fun x : ℝ => (1-x/(n:ℝ))^(n-1)) volume a (n:ℝ) :=
    (by fun_prop : Continuous (fun x : ℝ => (1-x/(n:ℝ))^(n-1))).intervalIntegrable _ _
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [div_self hc, sub_self, zero_pow hn0, neg_zero, sub_neg_eq_add, zero_add] at hi
  rw [intervalIntegral.integral_of_le ha] at hi
  rw [← hi]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  exact simplexPdf_eq hn hx.2

theorem simplexLaw_probability {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (simplexLaw n) := by
  constructor
  rw [simplexLaw, densityLaw_apply MeasurableSet.univ (simplexPdf_integrable n)
    (fun x _ => simplexPdf_nn n x) measurableSet_Ioc, univ_inter,
    simplexPdf_tail_integral hn (Nat.cast_nonneg n)]
  norm_num

theorem simplexLaw_supported (n : ℕ) : ∀ᵐ x ∂simplexLaw n, x ∈ Ioc 0 (n:ℝ) :=
  densityLaw_ae_support measurableSet_Ioc

theorem simplexLaw_survival {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (simplexLaw n).real (Ioi t) = simplexSurv n t := by
  rw [MeasureTheory.measureReal_def, simplexLaw, densityLaw_apply measurableSet_Ioi
    (simplexPdf_integrable n) (fun x _ => simplexPdf_nn n x) measurableSet_Ioc,
    inter_comm, Ioc_inter_Ioi]
  have hn' : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  by_cases ht : t ≤ 0
  · rw [max_eq_left ht, simplexPdf_tail_integral hn hn'.le, simplexSurv]
    norm_num [ht]
  · have ht0 : 0 < t := lt_of_not_ge ht
    rw [max_eq_right ht0.le, simplexSurv_eq ht0.le]
    by_cases htn : t ≤ n
    · rw [simplexPdf_tail_integral hn htn,
        max_eq_right (sub_nonneg.mpr ((div_le_one hn').mpr htn))]
      exact ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr ((div_le_one hn').mpr htn)) n)
    · rw [Ioc_eq_empty_of_le (le_of_lt (lt_of_not_ge htn)), setIntegral_empty,
         max_eq_left (sub_nonpos.mpr ((one_le_div hn').mpr (le_of_lt (lt_of_not_ge htn)))) ]
      simp [show n ≠ 0 by omega]

theorem simplexLaw_moment_integrable {n : ℕ} {h : ℝ} (hh : 0 < h) :
    Integrable (fun x => x ^ h) (simplexLaw n) := by
  rw [simplexLaw, densityLaw_integrable_iff measurableSet_Ioc (simplexPdf_meas n)
    (fun x _ => simplexPdf_nn n x), ← integrableOn_Icc_iff_integrableOn_Ioc]
  exact ContinuousOn.integrableOn_compact isCompact_Icc
    ((Real.continuous_rpow_const hh.le).mul (simplexPdf_cont n)).continuousOn

theorem simplexLaw_moment {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    (∫ x, x ^ h ∂simplexLaw n) = simplexMoment n h := by
  rw [simplexLaw, densityLaw_integral measurableSet_Ioc (simplexPdf_meas n)
    (fun x _ => simplexPdf_nn n x), ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
    ← simplexMoment_eq_integral hn hh]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (Nat.cast_nonneg n)] at hx
  dsimp only
  rw [simplexPdf_eq hn hx.2]

end R193.Actual
