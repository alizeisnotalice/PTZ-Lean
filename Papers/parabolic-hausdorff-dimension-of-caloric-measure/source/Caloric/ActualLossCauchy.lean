import Caloric.ActualContactAreaLoss
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Actual weighted Cauchy error on the compactly bounded region:
the cutoff is squared, E is the genuine contact loss. Draft. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal InnerProductSpace
namespace Caloric.Actual
open Set MeasureTheory Real Filter Metric Function

def contactJetEnergy {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  ‖spatialGradient v z‖^2+v z^2

theorem contactJetEnergy_continuous {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) : Continuous (contactJetEnergy v) :=
  ((smooth_spatialGradient hv).continuous.norm.pow 2).add (hv.continuous.pow 2)

theorem contactB_continuous {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ) : Continuous (contactB ψ v) := by
  unfold contactB
  exact ((smooth_spatialGradient hψ).continuous.inner
    (smooth_spatialGradient hv).continuous).neg.add
    ((timeDerivative_continuous hψ).mul hv.continuous)

theorem contactLoss_weighted_cauchy {n : ℕ}
    {v φ : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    {D : Set (OrdinaryST n)} (hD : IsOpen D) (hK : IsCompact (closure D))
    {a0 a : ℝ} (ha : 0<a) (hF : ∀ z∈D,0≤physDefect v z)
    {C Q : ℝ} (hC : 0≤C) (hQ : 0≤Q)
    (hCB : ∀ z,|contactB (fun w=>φ w^2) v z| ≤
      C*√(φ z^2)*√(contactJetEnergy v z))
    (hEnergy : (∫ z in D,contactJetEnergy v z)≤Q) :
    |∫ z in D,contactLoss v a0 a z*contactB (fun w=>φ w^2) v z|≤
      C*√Q*√(contactLossIntegral (fun w=>φ w^2) v D a0 a) := by
  let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
  let E := contactLoss v a0 a
  let G := contactJetEnergy v
  let Z (z : OrdinaryST n) := Real.sqrt (ψ z)*E z
  let V (z : OrdinaryST n) := Real.sqrt (G z)
  let ν : Measure (OrdinaryST n) := volume.restrict D
  have hDfin : volume D≠⊤ := ne_top_of_le_ne_top hK.measure_ne_top (measure_mono subset_closure)
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hDfin
  have hE := contactLoss_bounds_on hv (a0:=a0) ha hF
  have hEm : Measurable E := contactLoss_measurable hv a0 a
  have hEbound : ∀ z∈D,‖E z‖≤1 := fun z hz=>by
    rw [Real.norm_of_nonneg (hE z hz).1]
    exact (hE z hz).2
  have hψ : ContDiff ℝ 2 ψ := hφ.pow 2
  have hG : Continuous G := contactJetEnergy_continuous hv
  have hV : Continuous V := hG.sqrt
  have hZmeas : Measurable Z := hψ.continuous.sqrt.measurable.mul hEm
  have hψ0 (z) : 0≤ψ z := sq_nonneg _
  have hG0 (z) : 0≤G z := by unfold G contactJetEnergy;positivity
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hψ.continuous.sqrt.continuousOn
  obtain ⟨B',hB'⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  have hZlp : MemLp Z 2 ν := MemLp.of_bound hZmeas.aestronglyMeasurable (max 0 B)
    ((ae_restrict_mem hD.measurableSet).mono (fun z hz=>by
      rw [norm_mul]
      calc
        _≤max 0 B*1 := mul_le_mul ((hB z (subset_closure hz)).trans (le_max_right _ _))
          (hEbound z hz) (norm_nonneg _) (le_max_left _ _)
        _=_ := mul_one _))
  -- Explicit compact L² bound for V.
  have hVlp : MemLp V 2 ν := MemLp.of_bound hV.measurable.aestronglyMeasurable (max 0 B')
    ((ae_restrict_mem hD.measurableSet).mono (fun z hz=>(hB' z (subset_closure hz)).trans (le_max_right _ _)))
  have hZ0 : 0≤ᵐ[ν] Z := (ae_restrict_mem hD.measurableSet).mono
    (fun z hz=>mul_nonneg (Real.sqrt_nonneg _) (hE z hz).1)
  have hV0 : 0≤ᵐ[ν] V := ae_of_all _ fun z=>Real.sqrt_nonneg _
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two hZ0 hV0
    (show MemLp Z (ENNReal.ofReal 2) ν from by simpa using hZlp)
    (show MemLp V (ENNReal.ofReal 2) ν from by simpa using hVlp)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hHolder
  have hZsq : (∫ z,Z z^2 ∂ν)≤contactLossIntegral ψ v D a0 a := by
    have hi : Integrable (fun z=>Z z^2) ν := by
      apply compact_restrict_integrable hD hK (hZmeas.pow_const 2)
      refine ⟨(max 0 B)^2,?_⟩
      intro z hz
      rw [norm_pow,norm_mul]
      apply pow_le_pow_left₀ (by positivity) _ 2
      calc
        _≤max 0 B*1 := mul_le_mul ((hB z (subset_closure hz)).trans (le_max_right _ _))
          (hEbound z hz) (norm_nonneg _) (le_max_left _ _)
        _=_ := mul_one _
    have hj : Integrable (fun z=>ψ z*E z) ν := by
      change IntegrableOn (fun z=>ψ z*E z) D
      simpa only [mul_comm] using compact_restrict_bounded_mul hD hK hEm zero_le_one hEbound hψ.continuous
    apply integral_mono_ae hi hj
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have hzE := hE z hz
    have hh : (E z)^2≤E z := by nlinarith [mul_nonneg hzE.1 (sub_nonneg.mpr hzE.2)]
    unfold Z
    rw [mul_pow,Real.sq_sqrt (hψ0 z)]
    exact mul_le_mul_of_nonneg_left hh (hψ0 z)
  have hVsq : (∫ z,V z^2 ∂ν)≤Q := by
    have he : (fun z=>V z^2)=G := funext fun z=>Real.sq_sqrt (hG0 z)
    rw [he]
    exact hEnergy
  have hPair : Integrable (fun z=>Z z*V z) ν :=
    hZlp.integrable_mul hVlp
  have hBint : Integrable (fun z=>E z*contactB ψ v z) ν :=
    compact_restrict_bounded_mul hD hK hEm zero_le_one hEbound (contactB_continuous hv hψ)
  have hBound : ∀ᵐ z ∂ν,‖E z*contactB ψ v z‖≤C*(Z z*V z) := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    rw [norm_mul,Real.norm_of_nonneg (hE z hz).1,Real.norm_eq_abs]
    unfold Z V ψ G
    calc
      _≤E z*(C*√(φ z^2)*√(contactJetEnergy v z)) :=
        mul_le_mul_of_nonneg_left (hCB z) (hE z hz).1
      _=_ := by ring
  calc
    _=‖∫ z,E z*contactB ψ v z ∂ν‖ := (Real.norm_eq_abs _).symm
    _≤∫ z,‖E z*contactB ψ v z‖ ∂ν := norm_integral_le_integral_norm _
    _≤∫ z,C*(Z z*V z) ∂ν := integral_mono_ae hBint.norm (hPair.const_mul _) hBound
    _=C*(∫ z,Z z*V z ∂ν) := integral_const_mul _ _
    _≤C*(√(∫ z,Z z^2 ∂ν)*√(∫ z,V z^2 ∂ν)) := mul_le_mul_of_nonneg_left hHolder hC
    _≤C*(√(contactLossIntegral ψ v D a0 a)*√Q) := by
      gcongr
    _=_ := by ring

end Caloric.Actual
