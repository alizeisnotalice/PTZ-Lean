import Caloric.ActualOuterPotential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bochner dyadic power bounds at one actual measure-density center.
The origin value is specified, no integration is performed over a
singular undefined kernel. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def centeredLocalCoef (k : ℕ) (s C D : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal C*ENNReal.ofReal D*ENNReal.ofReal ((2:ℝ)^k))*
    (1-ENNReal.ofReal ((1/2:ℝ)^(s-(k:ℝ))))⁻¹

def centeredOuterCoef (k : ℕ) (s C D : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal C*ENNReal.ofReal D*ENNReal.ofReal ((2:ℝ)^s))*
    (1-ENNReal.ofReal ((2:ℝ)^(s-(k:ℝ))))⁻¹

theorem centeredLocalCoef_finite (k : ℕ) {s C D : ℝ} (hs : (k:ℝ)<s) :
    centeredLocalCoef k s C D≠∞ := by
  have ht : ENNReal.ofReal ((1/2:ℝ)^(s-(k:ℝ)))<1 := by
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
      (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hs))
  unfold centeredLocalCoef
  have h := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ht).ne'
  finiteness

theorem centeredOuterCoef_finite (k : ℕ) {s C D : ℝ} (hs : s<(k:ℝ)) :
    centeredOuterCoef k s C D≠∞ := by
  have ht : ENNReal.ofReal ((2:ℝ)^(s-(k:ℝ)))<1 := by
    rw [←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs))
  unfold centeredOuterCoef
  have h := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ht).ne'
  finiteness

/-- Real norm-integral estimate and actual Bochner integrability from
a finite ENNReal norm bound. -/
theorem actual_bochner_of_norm_bound (μ : Measure X) (f : X→E)
    (hf : AEStronglyMeasurable f μ) {B : ℝ≥0∞} (hB : B≠∞)
    (hInt : (∫⁻ x,ENNReal.ofReal ‖f x‖ ∂μ)≤B) :
    Integrable f μ ∧ (∫ x,‖f x‖ ∂μ)≤B.toReal := by
  have hfi : Integrable f μ := ⟨hf,(hasFiniteIntegral_iff_norm f).mpr
    (hInt.trans_lt (lt_top_iff_ne_top.mpr hB))⟩
  refine ⟨hfi,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hfi.norm (ae_of_all _ (fun x=>norm_nonneg (f x)))
  have h := ENNReal.toReal_mono hB (he.trans_le hInt)
  simpa [ENNReal.toReal_ofReal (integral_nonneg (fun x=>norm_nonneg (f x)))] using h

theorem actual_centered_local_integral (μ : Measure X) (x : X) (f : X→E)
    (hf : AEStronglyMeasurable f μ) (h0 : f x=0)
    (k : ℕ) {s : ℝ} (hs : (k:ℝ)<s) {C D : ℝ} (hD : 0≤D)
    (hMass : ∀ ρ : ℝ,0<ρ → μ (ball x ρ)≤ENNReal.ofReal C*ENNReal.ofReal (ρ^s))
    (hF : ∀ y≠x,‖f y‖≤D/(dist y x)^k)
    {r : ℝ} (hr : 0<r) :
    IntegrableOn f (ball x r) μ ∧
      (∫ y in ball x r,‖f y‖ ∂μ)≤(centeredLocalCoef k s C D).toReal*r^(s-(k:ℝ)) := by
  let B := centeredLocalCoef k s C D*ENNReal.ofReal (r^(s-(k:ℝ)))
  have hB : B≠∞ := ENNReal.mul_ne_top (centeredLocalCoef_finite k hs) ENNReal.ofReal_ne_top
  have hbound : (∫⁻ y in ball x r,ENNReal.ofReal ‖f y‖ ∂μ)≤B := by
    have h := localPotential_dyadic_bound μ (fun y=>ENNReal.ofReal ‖f y‖)
      x hr k hs (ENNReal.ofReal C) (ENNReal.ofReal D) (by simp [h0])
      (fun ρ hρ _=>hMass ρ hρ) (by
        intro y hy
        have hd : 0<dist y x := dist_pos.mpr hy
        rw [←ENNReal.ofReal_mul hD]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_neg hd.le,Real.rpow_natCast,←div_eq_mul_inv]
        exact hF y hy)
    refine h.trans_eq ?_
    unfold B centeredLocalCoef
    rw [ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^k)]
    ac_rfl
  have h := actual_bochner_of_norm_bound (μ.restrict (ball x r)) f (hf.mono_measure Measure.restrict_le_self) hB hbound
  refine ⟨h.1,?_⟩
  simpa [B,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤r^(s-(k:ℝ)))] using h.2

/-- The actual global integral exists by the small-ball estimate and
bounded distance kernel away from the fixed center. -/
theorem actual_centered_integrable (μ : Measure X) [IsFiniteMeasure μ] (x : X) (f : X→E)
    (hf : AEStronglyMeasurable f μ) (h0 : f x=0)
    (k : ℕ) {s : ℝ} (hs : (k:ℝ)<s) {C D : ℝ} (hD : 0≤D)
    (hMass : ∀ ρ : ℝ,0<ρ → μ (ball x ρ)≤ENNReal.ofReal C*ENNReal.ofReal (ρ^s))
    (hF : ∀ y≠x,‖f y‖≤D/(dist y x)^k) :
    Integrable f μ := by
  have hl := (actual_centered_local_integral μ x f hf h0 k hs hD hMass hF (r:=1) zero_lt_one).1
  have hm : ∀ᵐ y ∂μ.restrict (ball x 1)ᶜ,‖f y‖≤D := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hd : (1:ℝ)≤dist y x := le_of_not_gt hy
    have hne : y≠x := dist_pos.mp (zero_lt_one.trans_le hd)
    have hpow : (1:ℝ)≤(dist y x)^k := by
      simpa using pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hd k
    exact (hF y hne).trans ((div_le_iff₀ (zero_lt_one.trans_le hpow)).2
      (le_mul_of_one_le_right hD hpow))
  have hfout : IntegrableOn f (ball x 1)ᶜ μ :=
    Integrable.mono' (integrable_const D) (hf.mono_measure Measure.restrict_le_self) hm
  have h := hl.union hfout
  rwa [union_compl_self,integrableOn_univ] at h

theorem actual_centered_outer_integral (μ : Measure X) (x : X) (f : X→E)
    (hf : AEStronglyMeasurable f μ)
    (k : ℕ) {s : ℝ} (hs : s<(k:ℝ)) {C D : ℝ} (hD : 0≤D)
    (hMass : ∀ ρ : ℝ,0<ρ → μ (ball x ρ)≤ENNReal.ofReal C*ENNReal.ofReal (ρ^s))
    (hF : ∀ y≠x,‖f y‖≤D/(dist y x)^k)
    {r : ℝ} (hr : 0<r) :
    IntegrableOn f (ball x r)ᶜ μ ∧
      (∫ y in (ball x r)ᶜ,‖f y‖ ∂μ)≤(centeredOuterCoef k s C D).toReal*r^(s-(k:ℝ)) := by
  let B := centeredOuterCoef k s C D*ENNReal.ofReal (r^(s-(k:ℝ)))
  have hB : B≠∞ := ENNReal.mul_ne_top (centeredOuterCoef_finite k hs) ENNReal.ofReal_ne_top
  have hbound : (∫⁻ y in (ball x r)ᶜ,ENNReal.ofReal ‖f y‖ ∂μ)≤B := by
    have h := outerPotential_dyadic_bound μ (fun y=>ENNReal.ofReal ‖f y‖)
      x hr k hs (ENNReal.ofReal C) (ENNReal.ofReal D) hMass (by
        intro y hy
        have hd : 0<dist y x := dist_pos.mpr hy
        rw [←ENNReal.ofReal_mul hD]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_neg hd.le,Real.rpow_natCast,←div_eq_mul_inv]
        exact hF y hy)
    refine h.trans_eq ?_
    unfold B centeredOuterCoef
    rw [ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^s)]
    ac_rfl
  have h := actual_bochner_of_norm_bound (μ.restrict (ball x r)ᶜ) f
    (hf.mono_measure Measure.restrict_le_self) hB hbound
  refine ⟨h.1,?_⟩
  simpa [B,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤r^(s-(k:ℝ)))] using h.2

end Caloric.Actual
