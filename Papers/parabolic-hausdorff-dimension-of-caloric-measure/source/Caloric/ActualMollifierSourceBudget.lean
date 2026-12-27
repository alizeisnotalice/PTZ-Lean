import Caloric.ActualMollifierFubini

/-! Exact source-budget transfer from a compact carrier F and nearby
U\F. In the lower bound use the negative of the weight, so no
unjustified sign of log(v) is assumed. All integrals are actual source
and spatial averages. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem actual_source_weight_upper {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) {q : Spatial n×ℝ→ℝ} (hq : Measurable q)
    (hI : Integrable (fun z=>actualSmoothF μ ε z*q z))
    {F U : Set (SpaceTime n)} (hF : MeasurableSet F) (hU : MeasurableSet U) (hFU : F⊆U)
    (A B : ℝ)
    (h₁ : ∀ y∈F,∀ z,sourceKernel ε y z≠0 → q z≤A)
    (h₂ : ∀ y∈U\F,∀ z,sourceKernel ε y z≠0 → q z≤B)
    (h₃ : ∀ y∉U,∀ z,sourceKernel ε y z≠0 → q z=0) :
    (∫ z,actualSmoothF μ ε z*q z)≤
      A*(μ F).toReal+B*(μ (U\F)).toReal := by
  let g : SpaceTime n→ℝ := F.indicator (fun _=>A)+(U\F).indicator (fun _=>B)
  have hg : Integrable g μ := (integrable_const A).indicator hF |>.add
    ((integrable_const B).indicator (hU.diff hF))
  have H := actual_mollifier_weight_fubini μ hε hq hI
  have hbound : sourceAverage ε q≤ᵐ[μ]g := by
    filter_upwards [H.1] with y hy
    have hb (z : Spatial n×ℝ) (hz : sourceKernel ε y z≠0) : q z≤g y := by
      by_cases hyF:y∈F
      · have hnot:y∉U\F := fun h=>h.2 hyF
        simpa [g,hyF,hnot] using h₁ y hyF z hz
      · by_cases hyU:y∈U
        · have hyUF:y∈U\F := ⟨hyU,hyF⟩
          simpa [g,hyF,hyUF] using h₂ y hyUF z hz
        · have hyUF:y∉U\F := fun h=>hyU h.1
          simp [g,hyF,hyUF,h₃ y hyU z hz]
    have h := sourceAverage_mono hε y hy ((sourceKernel_integrable hε y).mul_const (g y)) hb
    exact h.trans_eq (sourceAverage_const hε y (g y))
  rw [H.2.2]
  refine (integral_mono_ae H.2.1 hg hbound).trans_eq ?_
  change (∫ y,F.indicator (fun _=>A) y+(U\F).indicator (fun _=>B) y ∂μ)=_
  rw [integral_add ((integrable_const A).indicator hF) ((integrable_const B).indicator (hU.diff hF)),
    integral_indicator hF,integral_indicator (hU.diff hF)]
  simp [measureReal_def,smul_eq_mul,mul_comm]

theorem actual_source_weight_lower {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) {q : Spatial n×ℝ→ℝ} (hq : Measurable q)
    (hI : Integrable (fun z=>actualSmoothF μ ε z*q z))
    {F U : Set (SpaceTime n)} (hF : MeasurableSet F) (hU : MeasurableSet U) (hFU : F⊆U)
    (A B : ℝ)
    (h₁ : ∀ y∈F,∀ z,sourceKernel ε y z≠0 → A≤q z)
    (h₂ : ∀ y∈U\F,∀ z,sourceKernel ε y z≠0 → B≤q z)
    (h₃ : ∀ y∉U,∀ z,sourceKernel ε y z≠0 → q z=0) :
    A*(μ F).toReal+B*(μ (U\F)).toReal≤(∫ z,actualSmoothF μ ε z*q z) := by
  have hi : Integrable (fun z=>actualSmoothF μ ε z*(-q z)) := by
    convert hI.neg using 1
    funext z
    simp [mul_neg]
  have h := actual_source_weight_upper μ hε hq.neg hi hF hU hFU (-A) (-B)
    (fun y hy z hz=>neg_le_neg (h₁ y hy z hz))
    (fun y hy z hz=>neg_le_neg (h₂ y hy z hz))
    (fun y hy z hz=>by simp [h₃ y hy z hz])
  simp only [Pi.neg_apply,mul_neg,integral_neg,neg_mul] at h
  linarith

end Caloric.Actual
