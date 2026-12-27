import Caloric.ActualPotentialStop
import Caloric.ActualElapsedDomain
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! True potential stopping and Tonelli imply the physical surviving
heat density vanishes almost everywhere on a high-dimensional
compact exit carrier. This is the exact G=0 selection input in the
published Lemma 1, not a boundary regularity assumption. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

theorem elapsedExitMeasure_origin_identity {n : ℕ} (P : Measure (SpatialPath n))
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) :
    elapsedExitMeasure P .forward Ω (originST n)=caloricMeasure P .forward Ω (originST n) := by
  rw [elapsedExitMeasure_eq_map P .forward hΩ (originST n)]
  have he : elapsedCoordinate .forward (originST n)=id := by
    funext w
    apply Prod.ext
    · simp [elapsedCoordinate,originST,paraMake]
    · simp [elapsedCoordinate,originST,paraMake]
  rw [he,Measure.map_id]

/-- Exact positive-time potential identity in the real physical
forward origin domain. The convolution of the actual exit law against
the future carrier equals the pole kernel integral. -/
theorem actualPotential_contact_identity {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (ν : Measure (SpaceTime n)) [IsFiniteMeasure ν] {s : ℝ} (hs : (n:ℝ)<s)
    {C : ℝ≥0∞} (hC : C≠∞) {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth ν s C R)
    {Ω K : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hK : K⊆Ωᶜ) (hνK : ν Kᶜ=0) {T : ℝ≥0} (hT : 0<T)
    (hTime : ν {w | (T:ℝ)<timeValue w.2}=0) :
    (∫⁻ w,heatWeight w.1 (timeValue w.2) ∂ν)=
      ∫⁻ w,exitConvolution (elapsedExitMeasure P .forward Ω (originST n)) (timeValue w.2) w.1 ∂ν := by
  letI := hP.probability
  let μ := caloricMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ caloricMeasure;infer_instance
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform ν hs hC hR hG
  have hU : Integrable (actualPotentialReal ν) μ :=
    Integrable.of_bound (actualPotential_continuous ν hs hC hR hG).measurable.aestronglyMeasurable M
      (ae_of_all _ fun w=>by rw [Real.norm_of_nonneg (hI w).2.1];exact (hI w).2.2)
  have h := actualPotential_stop_exit hP ν hs hC hR hG hΩ hΩC hK hνK hT hTime
  have h' := congrArg ENNReal.ofReal h
  have he : ENNReal.ofReal (actualPotentialReal ν (originST n))=
      ∫⁻ w,heatWeight w.1 (timeValue w.2) ∂ν := by
    rw [actualPotentialReal_ofReal ν _ (hI _).1]
    simp [futurePotentialWeight,originST,paraMake]
  rw [he,ofReal_integral_eq_lintegral_ofReal hU (ae_of_all _ fun w=>(hI w).2.1)] at h'
  have hEq (w : SpaceTime n) := actualPotentialReal_ofReal ν w (hI w).1
  simp_rw [hEq] at h'
  have hM' : Measurable (fun p : SpaceTime n×SpaceTime n=>
      heatWeight (p.2.1-p.1.1) (timeValue p.2.2-timeValue p.1.2)) :=
    ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_snd.fst.sub measurable_fst.fst).prodMk
        ((continuous_timeValue.measurable.comp measurable_snd.snd).sub
          (continuous_timeValue.measurable.comp measurable_fst.snd))))
  change (∫⁻ w,heatWeight w.1 (timeValue w.2) ∂ν)=
    ∫⁻ z,∫⁻ w,heatWeight (w.1-z.1) (timeValue w.2-timeValue z.2) ∂ν ∂μ at h'
  rw [lintegral_lintegral_swap hM'.aemeasurable] at h'
  rw [elapsedExitMeasure_origin_identity P hΩ]
  exact h'

/-- Literal G=W−W*μ is zero ν-a.e. on the source carrier in strictly
positive elapsed time. Here ν is any finite measure carried by a
complement-side set with real all-center s>n growth. -/
theorem actual_survivingHeat_contact_zero_ae {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (ν : Measure (SpaceTime n)) [IsFiniteMeasure ν] {s : ℝ} (hs : (n:ℝ)<s)
    {C : ℝ≥0∞} (hC : C≠∞) {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth ν s C R)
    {Ω K : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hz : originST n∈Ω) (hK : K⊆Ωᶜ) (hνK : ν Kᶜ=0)
    (hPos : ν {w | timeValue w.2≤0}=0) {T : ℝ≥0} (hT : 0<T)
    (hTime : ν {w | (T:ℝ)<timeValue w.2}=0) :
    ∀ᵐ w ∂ν,survivingHeatReal (elapsedExitMeasure P .forward Ω (originST n)) (timeValue w.2) w.1=0 := by
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  let W (w : SpaceTime n) := heatWeight w.1 (timeValue w.2)
  let V (w : SpaceTime n) := exitConvolution μ (timeValue w.2) w.1
  have he := actualPotential_contact_identity hP ν hs hC hR hG hΩ hΩC hK hνK hT hTime
  change (∫⁻ w,W w ∂ν)=∫⁻ w,V w ∂ν at he
  have hp : ∀ᵐ w ∂ν,0<timeValue w.2 := ae_iff.mpr (by simpa only [not_lt] using hPos)
  have hle : V≤ᵐ[ν] W := by
    filter_upwards [hp] with w hw
    let t : ℝ≥0 := ⟨timeValue w.2,hw.le⟩
    have ht : 0<t := by exact_mod_cast hw
    exact exitConvolution_le_heatWeight hP (c:=.forward) hΩ hΩC hz ht w.1
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform ν hs hC hR hG
  have hWfin : (∫⁻ w,W w ∂ν)≠∞ := by
    have h := actualPotentialReal_ofReal ν (originST n) (hI _).1
    simp only [originST,paraMake,timeValue_make,futurePotentialWeight,sub_zero] at h
    rw [←h]
    exact ENNReal.ofReal_ne_top
  have hWm : Measurable W := ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
    (measurable_fst.prodMk (continuous_timeValue.measurable.comp measurable_snd)))
  have hAE := ae_eq_of_ae_le_of_lintegral_le hle (he ▸ hWfin) hWm.aemeasurable he.le
  filter_upwards [hAE] with w hw
  unfold survivingHeatReal
  change heatKernel w.1 (timeValue w.2)-(V w).toReal=0
  rw [hw]
  change heatKernel w.1 (timeValue w.2)-(ENNReal.ofReal (heatKernel w.1 (timeValue w.2))).toReal=0
  rw [ENNReal.toReal_ofReal (heatKernel_nonneg _ _),sub_self]

end Caloric.Actual
