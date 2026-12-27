import Caloric.ActualMollifierSourceBudget
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Actual finite-scale mass and logarithmic source rate budgets.
The upper entropy bound handles f=0 using the literal x log x
continuous extension. No entropy/energy inequality is assumed here.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem actualSmoothF_continuous {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) : Continuous (actualSmoothF μ ε) := by
  obtain ⟨C,hC,hB⟩ := actualMollifier_bound n
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold actualSmoothF
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>C*(ε^(n+2))⁻¹)
  · exact Eventually.of_forall (fun w=>
      ((actualMollifier_contDiff n ε).continuous.measurable.comp
        (measurable_const.sub continuous_paraValue.measurable)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun w=>ae_of_all _ (fun y=>by
      rw [Real.norm_of_nonneg (actualMollifier_nonneg hε _)]
      exact hB ε hε _))
  · exact integrable_const _
  · exact ae_of_all _ (fun y=>by
      have h : Continuous (fun w=>actualMollifier n ε (w-paraValue y)) :=
        (actualMollifier_contDiff n ε).continuous.comp (continuous_id.sub continuous_const)
      exact h.continuousAt.tendsto)

def smoothMass {n : ℕ} (μ : Measure (SpaceTime n)) (ε : ℝ) (ψ : Spatial n×ℝ→ℝ) :=
  ∫ z,ψ z*actualSmoothF μ ε z

def smoothEntropy {n : ℕ} (μ : Measure (SpaceTime n)) (ε : ℝ) (ψ : Spatial n×ℝ→ℝ) :=
  ∫ z,ψ z*actualSmoothF μ ε z*log (actualSmoothF μ ε z)

def smoothNegativeLogV {n : ℕ} (μ : Measure (SpaceTime n)) (ε : ℝ) (ψ : Spatial n×ℝ→ℝ) :=
  -(∫ z,ψ z*actualSmoothF μ ε z*log (actualSmoothV μ ε z))

theorem weightedSmooth_integrable {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) {ψ : Spatial n×ℝ→ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun z=>ψ z*actualSmoothF μ ε z) ∧
    Integrable (fun z=>ψ z*actualSmoothF μ ε z*log (actualSmoothF μ ε z)) := by
  let f := actualSmoothF μ ε
  have hf := actualSmoothF_continuous μ hε
  refine ⟨(hψ.mul hf).integrable_of_hasCompactSupport hψc.mul_right,?_⟩
  have hfl : Continuous (fun z=>f z*log (f z)) := Real.continuous_mul_log.comp hf
  have he : (fun z=>ψ z*f z*log (f z))=(fun z=>ψ z*(f z*log (f z))) := by
    funext z;ring
  rw [he]
  exact (hψ.mul hfl).integrable_of_hasCompactSupport hψc.mul_right

theorem weightedSmooth_logV_integrable {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) {ψ : Spatial n×ℝ→ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hv : Continuous (actualSmoothV μ ε)) (hvpos : ∀ z,0<actualSmoothV μ ε z) :
    Integrable (fun z=>ψ z*actualSmoothF μ ε z*log (actualSmoothV μ ε z)) := by
  have hc := (hψ.mul (actualSmoothF_continuous μ hε)).mul
    (hv.log (fun z=>(hvpos z).ne'))
  exact hc.integrable_of_hasCompactSupport hψc.mul_right.mul_right

theorem actual_smooth_mass_bounds {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) {ψ : Spatial n×ℝ→ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψrange : ∀ z,0≤ψ z ∧ ψ z≤1) {F : Set (SpaceTime n)} (hF : MeasurableSet F)
    (hψF : ∀ y∈F,∀ z,sourceKernel ε y z≠0 → ψ z=1) :
    (μ F).toReal≤smoothMass μ ε ψ ∧ smoothMass μ ε ψ≤(μ univ).toReal := by
  have hI := (weightedSmooth_integrable μ hε hψ hψc).1
  have hi : Integrable (fun z=>actualSmoothF μ ε z*ψ z) := by simpa only [mul_comm] using hI
  have hLo := actual_source_weight_lower μ hε hψ.measurable hi hF MeasurableSet.univ (subset_univ _)
    1 0 (fun y hy z hz=>(hψF y hy z hz).ge)
    (fun _ _ z _=>(hψrange z).1) (fun y hy=>False.elim (hy (mem_univ _)))
  have hHi := actual_source_weight_upper μ hε hψ.measurable hi MeasurableSet.univ MeasurableSet.univ (subset_univ _)
    1 0 (fun _ _ z _=>(hψrange z).2) (fun y hy=>False.elim (hy.2 (mem_univ _)))
    (fun y hy=>False.elim (hy (mem_univ _)))
  constructor
  · simpa [smoothMass,mul_comm] using hLo
  · simpa [smoothMass,mul_comm] using hHi

theorem actual_log_mul_pow {C ε k : ℝ} (hC : 0<C) (hε : 0<ε) :
    log (C*ε^(-k))=log C+k*log (ε⁻¹) := by
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hε _).ne',Real.log_rpow hε,
    Real.log_inv]
  ring

theorem actual_weighted_log_bound {ψ f A : ℝ} (hψ : 0≤ψ ∧ ψ≤1)
    (hf : 0≤f) (hA : 0≤A) (hlog : 0<f → log f≤A) :
    ψ*log f≤A := by
  by_cases hf0:f=0
  · simp [hf0,hA]
  by_cases hL:log f≤0
  · exact (mul_nonpos_of_nonneg_of_nonpos hψ.1 hL).trans hA
  · exact ((mul_le_mul_of_nonneg_right hψ.2 (le_of_lt (lt_of_not_ge hL))).trans_eq (one_mul _)).trans
      (hlog (lt_of_le_of_ne hf (Ne.symm hf0)))

theorem actual_smooth_entropy_finite_bound {n : ℕ}
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε d η C : ℝ} (hε : 0<ε) (he1 : ε≤1)
    (hd : 0≤d) (hC : 1≤C) (hη : 0≤η)
    {ψ : Spatial n×ℝ→ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψrange : ∀ z,0≤ψ z ∧ ψ z≤1)
    {F U : Set (SpaceTime n)} (hF : MeasurableSet F) (hU : MeasurableSet U) (hFU : F⊆U)
    (hsmall : (μ (U\F)).toReal≤η)
    (hFband : ∀ y∈F,∀ z,sourceKernel ε y z≠0 →
      actualSmoothF μ ε z≤C*ε^(-d))
    (hFglobal : ∀ z,actualSmoothF μ ε z≤C*ε^(-((n+2:ℕ):ℝ)))
    (hψU : ∀ y∉U,∀ z,sourceKernel ε y z≠0 → ψ z=0) :
    smoothEntropy μ ε ψ≤
      (log C+d*log ε⁻¹)*(μ F).toReal+
        (log C+((n+2:ℕ):ℝ)*log ε⁻¹)*η := by
  let f := actualSmoothF μ ε
  let q (z : Spatial n×ℝ) := ψ z*log (f z)
  let A := log C+d*log ε⁻¹
  let B := log C+((n+2:ℕ):ℝ)*log ε⁻¹
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have hℓ : 0≤log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).2 he1)
  have hA : 0≤A := add_nonneg (Real.log_nonneg hC) (mul_nonneg hd hℓ)
  have hB : 0≤B := add_nonneg (Real.log_nonneg hC) (mul_nonneg (Nat.cast_nonneg _) hℓ)
  have hq : Measurable q := hψ.measurable.mul ((actualSmoothF_measurable μ hε).log)
  have hi : Integrable (fun z=>f z*q z) := by
    convert (weightedSmooth_integrable μ hε hψ hψc).2 using 1
    funext z
    unfold q f
    ring
  have H := actual_source_weight_upper μ hε hq hi hF hU hFU A B (by
    intro y hy z hz
    apply actual_weighted_log_bound (hψrange z) (actualSmoothF_nonneg μ hε z) hA
    intro hf
    have h := Real.log_le_log hf (hFband y hy z hz)
    rw [actual_log_mul_pow hC0 hε] at h
    exact h) (by
    intro y hy z hz
    apply actual_weighted_log_bound (hψrange z) (actualSmoothF_nonneg μ hε z) hB
    intro hf
    have h := Real.log_le_log hf (hFglobal z)
    rw [actual_log_mul_pow hC0 hε] at h
    exact h) (by intro y hy z hz;simp [q,hψU y hy z hz])
  have hE : smoothEntropy μ ε ψ=(∫ z,f z*q z) := by
    unfold smoothEntropy
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by unfold q f;ring)
  rw [hE]
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall hB))

theorem actual_smooth_negative_logV_finite_bound {n : ℕ}
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε α η C V₀ : ℝ} (hε : 0<ε) (he1 : ε≤1)
    (hα : 0≤α) (hC : 1≤C) (hV₀ : 1≤V₀) (hη : 0≤η)
    {ψ : Spatial n×ℝ→ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψrange : ∀ z,0≤ψ z ∧ ψ z≤1)
    {F U : Set (SpaceTime n)} (hF : MeasurableSet F) (hU : MeasurableSet U) (hFU : F⊆U)
    (hsmall : (μ (U\F)).toReal≤η)
    (hv : Continuous (actualSmoothV μ ε)) (hvpos : ∀ z,0<actualSmoothV μ ε z)
    (hVband : ∀ y∈F,∀ z,sourceKernel ε y z≠0 →
      actualSmoothV μ ε z≤C*ε^α)
    (hVglobal : ∀ z,ψ z≠0 → actualSmoothV μ ε z≤V₀)
    (hψF : ∀ y∈F,∀ z,sourceKernel ε y z≠0 → ψ z=1)
    (hψU : ∀ y∉U,∀ z,sourceKernel ε y z≠0 → ψ z=0) :
    (α*log ε⁻¹-log C)*(μ F).toReal-log V₀*η≤smoothNegativeLogV μ ε ψ := by
  let f := actualSmoothF μ ε
  let v := actualSmoothV μ ε
  let q (z : Spatial n×ℝ) := -(ψ z*log (v z))
  let A := α*log ε⁻¹-log C
  let B := -log V₀
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have hB : B≤0 := neg_nonpos.mpr (Real.log_nonneg hV₀)
  have hq : Measurable q := (hψ.measurable.mul hv.measurable.log).neg
  have hi : Integrable (fun z=>f z*q z) := by
    convert (weightedSmooth_logV_integrable μ hε hψ hψc hv hvpos).neg using 1
    funext z
    change f z * -(ψ z*log (v z))=-(ψ z*f z*log (v z))
    ring
  have H := actual_source_weight_lower μ hε hq hi hF hU hFU A B (by
    intro y hy z hz
    unfold q A
    rw [hψF y hy z hz,one_mul]
    have h := Real.log_le_log (hvpos z) (hVband y hy z hz)
    rw [Real.log_mul hC0.ne' (Real.rpow_pos_of_pos hε _).ne',Real.log_rpow hε,Real.log_inv] at *
    linarith) (by
    intro y hy z hz
    unfold B q
    by_cases hp:ψ z=0
    · simp [hp,Real.log_nonneg hV₀]
    · have h := Real.log_le_log (hvpos z) (hVglobal z hp)
      apply neg_le_neg
      by_cases hL:log (v z)≤0
      · exact (mul_nonpos_of_nonneg_of_nonpos (hψrange z).1 hL).trans (Real.log_nonneg hV₀)
      · simpa using (mul_le_mul_of_nonneg_right (hψrange z).2 (le_of_not_ge hL)).trans
          (by simpa using h)) (by intro y hy z hz;simp [q,hψU y hy z hz])
  have hE : smoothNegativeLogV μ ε ψ=(∫ z,f z*q z) := by
    unfold smoothNegativeLogV
    rw [←integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by unfold q f v;ring)
  rw [hE]
  exact (show A*(μ F).toReal-log V₀*η≤A*(μ F).toReal+B*(μ (U\F)).toReal by
    unfold B
    nlinarith [mul_le_mul_of_nonneg_left hsmall (Real.log_nonneg hV₀)]).trans H

end Caloric.Actual
