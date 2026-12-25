import R367.ActualWeightedCut
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev SpaceTime := ℝ×ℝ
abbrev planarVol : Measure SpaceTime := (volume:Measure ℝ).prod volume

/-- An actual nonnegative measurable dual test, with finite L¹ and L² time
marginal. The class includes the manuscript's bounded compact tests and
the normalized section selectors used below. -/
structure WeightedTest where
  V : SpaceTime→ℝ≥0∞
  hV : Measurable V
  w : ℝ→ℝ
  hw : Measurable w
  hw0 : ∀ t,0 ≤ w t
  marginal : ∀ t, (∫⁻ x:ℝ,V (t,x))=ENNReal.ofReal (w t)
  finiteMass : (∫⁻ t,ENNReal.ofReal (w t))<⊤
  finiteEnergy : (∫⁻ t,ENNReal.ofReal (w t^2))<⊤

def WeightedTest.measure (V : WeightedTest) : Measure SpaceTime := planarVol.withDensity V.V

instance (V : WeightedTest) : IsFiniteMeasure V.measure := ⟨by
  rw [WeightedTest.measure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_prod _ V.hV.aemeasurable]
  simp_rw [V.marginal]
  exact V.finiteMass⟩

instance (V : WeightedTest) : IsFiniteMeasure (timeEnergy V.w) := ⟨by
  rw [timeEnergy,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact V.finiteEnergy⟩

lemma WeightedTest.timeMarginal (V : WeightedTest) :
    Measure.map Prod.fst V.measure = timeWeight V.w := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS,WeightedTest.measure,timeWeight,
    withDensity_apply _ (hS.preimage measurable_fst),withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage measurable_fst),← lintegral_indicator hS,
    lintegral_prod _ (V.hV.indicator (hS.preimage measurable_fst)).aemeasurable]
  apply lintegral_congr
  intro t
  by_cases ht : t∈S
  · have he : (fun x:ℝ=>(Prod.fst ⁻¹' S).indicator V.V (t,x))=(fun x=>V.V (t,x)) := by funext x; simp [ht]
    rw [he,V.marginal,indicator_of_mem ht]
  · have he : (fun x:ℝ=>(Prod.fst ⁻¹' S).indicator V.V (t,x))=(fun _=>0) := by funext x; simp [ht]
    rw [he,lintegral_zero,indicator_of_notMem ht]

def WeightedTest.norm (V : WeightedTest) : ℝ≥0∞ :=
  ((timeEnergy V.w) Set.univ)^(1/2:ℝ)

lemma WeightedTest.norm_ne_top (V : WeightedTest) : V.norm ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)

lemma WeightedTest.pairing (V : WeightedTest) {ρ : SpaceTime→ℝ≥0∞} (hρ : Measurable ρ) :
    (∫⁻ z,ρ z ∂V.measure)=∫⁻ z,V.V z * ρ z ∂planarVol := by
  rw [WeightedTest.measure,lintegral_withDensity_eq_lintegral_mul _ V.hV hρ]
  rfl

end
end R367
