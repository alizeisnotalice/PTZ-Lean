import Caloric.ActualPotentialContinuity

/-! Move the true nonnegative potential semigroup defect identity to
real integrals, preserving all finite mass and pointwise bounds.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

/-- Exact real loss at a deterministic positive step. Bounded
continuous heat tests are the actual potential values, derived from
the true uniform s>n growth. -/
theorem actualPotential_real_loss {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R)
    (x : Spatial n) (t : ℝ) {h : ℝ≥0} (hh : 0<h) :
    actualPotentialReal μ (paraMake (x,t))=
      heatTest (potentialBCF μ hs hC hR hG (t+(h:ℝ))) x h+
        ∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ := by
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform μ hs hC hR hG
  let φ := potentialBCF μ hs hC hR hG (t+(h:ℝ))
  let F (p : SpatialPath n) := φ (physicalPos x h p)
  have hFm : Measurable F := φ.continuous.measurable.comp (physicalPos_variable_measurable x measurable_const)
  have hFi : Integrable F (wienerMeasure n) := Integrable.of_bound hFm.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun _=>φ.norm_coe_le_norm _)
  have hFp (p : SpatialPath n) : 0≤F p := by
    unfold F φ
    rw [potentialBCF_apply]
    exact (hI _).2.1
  have hK : Integrable (heatSourceKernel (paraMake (x,t))) μ := (hI _).1
  have hL := futurePotential_loss (μ:=μ) x t hh
  have hA : ENNReal.ofReal (actualPotentialReal μ (paraMake (x,t)))=futurePotentialWeight μ x t :=
    actualPotentialReal_ofReal μ _ hK
  have hB (p : SpatialPath n) : ENNReal.ofReal (F p)=
      futurePotentialWeight μ (physicalPos x h p) (t+(h:ℝ)) := by
    unfold F φ
    rw [potentialBCF_apply]
    exact actualPotentialReal_ofReal μ _ (hI _).1
  have hD : (∫⁻ w in passedSource t h,heatWeight (w.1-x) (timeValue w.2-t) ∂μ)=
      ENNReal.ofReal (∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hK.integrableOn
      (ae_of_all _ (heatSourceKernel_nonneg _))).symm
  rw [←hA] at hL
  simp_rw [←hB] at hL
  rw [←ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hFp),hD] at hL
  have hnonF : 0≤∫ p,F p ∂wienerMeasure n := integral_nonneg hFp
  have hnonD : 0≤∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ :=
    integral_nonneg (heatSourceKernel_nonneg _)
  rw [←ENNReal.ofReal_add hnonF hnonD] at hL
  have hL' := congrArg ENNReal.toReal hL
  rw [ENNReal.toReal_ofReal (hI _).2.1,ENNReal.toReal_ofReal (add_nonneg hnonF hnonD)] at hL'
  exact hL'

/-- The same true intervening positive source defect has a real bound
of order h^(3/2) uniformly away from the source carrier. -/
theorem actualPotential_real_passed_source_bound {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R)
    {K : Set (SpaceTime n)} (hK : μ Kᶜ=0)
    (x : Spatial n) (t : ℝ) {h : ℝ≥0} (hh : 0<h) {δ : ℝ} (hδ : 0<δ)
    (hsmall : √(h:ℝ)<δ) (hsep : ∀ w∈K,δ≤dist w (paraMake (x,t))) :
    0≤(∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ) ∧
      (∫ w in passedSource t h,heatSourceKernel (paraMake (x,t)) w ∂μ)≤
        (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))*(μ univ).toReal := by
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform μ hs hC hR hG
  let A := passedSource (n:=n) t h
  have hbound := futurePotential_passed_source_bound μ hK x t hh hδ hsmall hsep
  have hFi : Integrable (heatSourceKernel (paraMake (x,t))) (μ.restrict A) := (hI _).1.integrableOn
  have hnon : 0≤(∫ w in A,heatSourceKernel (paraMake (x,t)) w ∂μ) := integral_nonneg (heatSourceKernel_nonneg _)
  refine ⟨hnon,?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ (heatSourceKernel_nonneg _))
  change ENNReal.ofReal (∫ w in A,heatSourceKernel (paraMake (x,t)) w ∂μ)=
      ∫⁻ w in passedSource t h,heatWeight (w.1-x) (timeValue w.2-t) ∂μ at he
  have h' := ENNReal.toReal_mono (by finiteness) (he.trans_le hbound)
  rw [ENNReal.toReal_ofReal hnon,ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (heatTailConstant_pos _).le (by positivity)) (by positivity))] at h'
  exact h'

end Caloric.Actual
