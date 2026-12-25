import R245.ActualSemigroup
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def heatProbability {d:ℕ} (t:ℝ) (x:HeatSpace d) : Measure (HeatSpace d) :=
  volume.withDensity (heatDensity t x)

lemma heatProbability_isProbability {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    IsProbabilityMeasure (heatProbability t x) := by
  constructor
  rw [heatProbability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,heatDensity_mass _ _ ht]

lemma heatPos_prob_integral {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (x:HeatSpace d) :
    heatPos t g x=∫⁻ y,g y ∂heatProbability t x := by
  rw [heatProbability,lintegral_withDensity_eq_lintegral_mul _ (heatDensity_section_measurable t x) hg]
  simp only [heatPos,if_neg (ne_of_gt ht)]
  rfl

/-- Jensen from the actual probability heat kernel and Hölder, valid
without any integrability/finiteness hypothesis on the input. -/
theorem heatPos_jensen {d:ℕ} (t r:ℝ) (ht:0≤t) (hr:1<r)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d) :
    heatPos t g x ^ r ≤ heatPos t (fun y=>g y^r) x := by
  by_cases hz:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  let μ:=heatProbability t x
  letI : IsProbabilityMeasure μ := heatProbability_isProbability t x htp
  have hc := Real.HolderConjugate.conjExponent hr
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hg.aemeasurable
    (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,mul_one] at h
  have hh:=ENNReal.rpow_le_rpow h (by linarith : 0≤r)
  rw [← ENNReal.rpow_mul,show 1/r*r=1 by field_simp [ne_of_gt (by linarith : 0<r)],ENNReal.rpow_one] at hh
  rw [heatPos_prob_integral t htp hg x,heatPos_prob_integral t htp (hg.pow_const _) x]
  exact hh

theorem heatPos_contracts_energy {d:ℕ} (t r:ℝ) (ht:0≤t) (hr:1<r)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) :
    ∫⁻ x,heatPos t g x^r ≤ ∫⁻ x,g x^r := by
  calc
    _ ≤ ∫⁻ x,heatPos t (fun y=>g y^r) x :=
      lintegral_mono (fun x=>heatPos_jensen t r ht hr hg x)
    _ = _ := heatPos_preserves_mass t ht (hg.pow_const _)

lemma heatPos_mono {d:ℕ} (t:ℝ) {g h:HeatSpace d→ℝ≥0∞} (hle:∀ x,g x≤h x) (x:HeatSpace d) :
    heatPos t g x≤heatPos t h x := by
  by_cases ht:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]; exact hle x
  unfold heatPos
  simp only [if_neg ht]
  exact lintegral_mono (fun y=>mul_le_mul_left' (hle y) _)

lemma heatPos_const_mul {d:ℕ} (t:ℝ) (c:ℝ≥0∞) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (x:HeatSpace d) :
    heatPos t (fun y=>c*g y) x=c*heatPos t g x := by
  by_cases ht:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]
  unfold heatPos
  simp only [if_neg ht]
  change (∫⁻ y,heatDensity t x y*(c*g y))=c*(∫⁻ y,heatDensity t x y*g y)
  simp_rw [show ∀ y:HeatSpace d,heatDensity t x y*(c*g y)=c*(heatDensity t x y*g y) by intro y; ac_rfl]
  exact lintegral_const_mul _ ((heatDensity_section_measurable t x).mul hg)

lemma heatPos_ae_congr {d:ℕ} (t:ℝ) (ht:0<t) {g h:HeatSpace d→ℝ≥0∞}
    (he:g=ᵐ[volume]h) (x:HeatSpace d) : heatPos t g x=heatPos t h x := by
  unfold heatPos
  rw [if_neg (ne_of_gt ht),if_neg (ne_of_gt ht)]
  apply lintegral_congr_ae
  filter_upwards [he] with y hy using by rw [hy]

end
end R245
