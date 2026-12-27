import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Actual noninjective weighted area inequality. Instead of assuming
a multiplicity formula, use the proven Haar-image upper bound for
every measurable target set and then measure domination. This does
not require invertible derivatives or injectivity. Draft. -/
noncomputable section
open scoped ENNReal MeasureTheory
namespace Caloric.Actual
open MeasureTheory Set

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
variable {P : E→E} {P' : E→E→L[ℝ] E}
variable {C T : Set E}

def jacobianWeight (P' : E→E→L[ℝ] E) (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal |(P' z).det|

/-- Actual Haar measure restricted to covered target is dominated by
the genuine pushforward of Jacobian-weighted counted Haar measure. -/
theorem contact_cover_measure_domination (hP : Measurable P)
    (hC : MeasurableSet C) (hT : MeasurableSet T)
    (hCover : T⊆P '' C)
    (hDiff : ∀ x∈C,HasFDerivAt P (P' x) x) :
    μ.restrict T ≤ Measure.map P ((μ.restrict C).withDensity (jacobianWeight P')) := by
  apply Measure.le_iff.mpr
  intro A hA
  let S := P ⁻¹' A∩C
  have hS : MeasurableSet S := (hP hA).inter hC
  have hsub : A∩T⊆P '' S := by
    intro y hy
    obtain ⟨x,hx,he⟩ := hCover hy.2
    exact ⟨x,⟨by rw [mem_preimage,he];exact hy.1,hx⟩,he⟩
  rw [Measure.restrict_apply hA,Measure.map_apply hP hA,
    withDensity_apply _ (hP hA),Measure.restrict_restrict (hP hA)]
  change μ (A∩T)≤∫⁻ x in S,jacobianWeight P' x ∂μ
  refine (measure_mono hsub).trans ?_
  unfold jacobianWeight
  exact addHaar_image_le_lintegral_abs_det_fderiv μ hS
    (fun x hx=>(hDiff x hx.2).hasFDerivWithinAt)

/-- Weighted area comparison of the literal nonnegative cutoff,
including the non-injective measured contact map. -/
theorem contact_cover_weighted_lintegral (hP : Measurable P)
    (hC : MeasurableSet C) (hT : MeasurableSet T)
    (hCover : T⊆P '' C)
    (hDiff : ∀ x∈C,HasFDerivAt P (P' x) x)
    (hJac : Measurable (jacobianWeight P'))
    {ψ : E→ℝ≥0∞} (hψ : Measurable ψ) (hSupp : ∀ z, z∉T→ψ z=0) :
    (∫⁻ z, ψ z ∂μ)≤∫⁻ x in C,jacobianWeight P' x*ψ (P x) ∂μ := by
  have hDom := contact_cover_measure_domination μ hP hC hT hCover hDiff
  have hi : T.indicator ψ=ψ := by
    funext z
    by_cases hz : z∈T
    · exact indicator_of_mem hz _
    · simp [hz,hSupp z hz]
  have hh := lintegral_mono' hDom (show ψ≤ψ from le_rfl)
  rw [←lintegral_indicator hT,hi,lintegral_map hψ hP] at hh
  change (∫⁻ z,ψ z ∂μ)≤∫⁻ z,(ψ∘P) z ∂((μ.restrict C).withDensity (jacobianWeight P')) at hh
  rw [lintegral_withDensity_eq_lintegral_mul _ hJac (hψ.comp hP)] at hh
  exact hh

/-- The real integral form used for the actual smooth cutoff, assuming
the genuine integrability conditions (established separately by
compact support and the actual contact Jacobian bound). -/
theorem contact_cover_weighted_integral (hP : Measurable P)
    (hC : MeasurableSet C) (hT : MeasurableSet T) (hCover : T⊆P '' C)
    (hDiff : ∀ x∈C,HasFDerivAt P (P' x) x)
    (hJac : Measurable (jacobianWeight P'))
    {ψ : E→ℝ} (hψ : Measurable ψ)
    (hψ0 : ∀ z,0≤ψ z)
    (hSupp : ∀ z,z∉T→ψ z=0)
    (hInt : Integrable ψ μ)
    (hInt' : Integrable (fun x=>|(P' x).det| *ψ (P x)) (μ.restrict C)) :
    (∫ z,ψ z ∂μ)≤∫ x in C,|(P' x).det| *ψ (P x) ∂μ := by
  have hh := contact_cover_weighted_lintegral μ hP hC hT hCover hDiff hJac
    (ENNReal.measurable_ofReal.comp hψ)
    (fun z hz=>by change ENNReal.ofReal (ψ z)=0;rw [hSupp z hz,ENNReal.ofReal_zero])
  unfold jacobianWeight at hh
  simp only [Function.comp_apply] at hh
  simp_rw [←ENNReal.ofReal_mul (abs_nonneg _)] at hh
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hψ0),
    ←ofReal_integral_eq_lintegral_ofReal hInt' (ae_of_all _ fun x=>mul_nonneg (abs_nonneg _) (hψ0 _))] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun x=>mul_nonneg (abs_nonneg _) (hψ0 _)))).mp hh

end Generic
end Caloric.Actual
