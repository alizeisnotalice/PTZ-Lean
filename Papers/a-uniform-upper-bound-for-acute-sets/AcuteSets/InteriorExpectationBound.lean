import AcuteSets.LowHeatSurvival

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric ProbabilityTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}
attribute [local instance] Classical.propDecidable

def exitE (C : Set (Point (n+1))) (t : ℝ) (x : Point (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (1-hitProbability C t x)

theorem exitE_measurable {C : Set (Point (n+1))} (hC : MeasurableSet C) (t : ℝ) :
    Measurable (exitE C t) := (measurable_const.sub (hitProbability_measurable hC t)).ennreal_ofReal

theorem exitE_eq_probability {C : Set (Point (n+1))} (hC : MeasurableSet C) (t : ℝ) (x : Point (n+1)) :
    exitE C t x=standardGaussian (n+1) ((fun g=>x+t • g) ⁻¹' Cᶜ) := by
  let A := (fun g : Point (n+1)=>x+t • g) ⁻¹' C
  have hA : MeasurableSet A := hC.preimage (continuous_const.add (continuous_const.smul continuous_id)).measurable
  unfold exitE hitProbability
  change ENNReal.ofReal (1-(standardGaussian (n+1)).real A)=standardGaussian (n+1) Aᶜ
  rw [←measureReal_univ_eq_one (μ:=standardGaussian (n+1)),←measureReal_compl hA,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem body_interior_ae {C : Set (Point (n+1))} (hC : IsCompact C) (hconv : Convex ℝ C) :
    C=ᵐ[(volume : Measure (Point (n+1)))] interior C := by
  have h := hconv.addHaar_frontier (volume : Measure (Point (n+1)))
  rw [frontier,hC.isClosed.closure_eq] at h
  exact ae_eq_set.mpr ⟨h,by rw [diff_eq_empty.mpr interior_subset,measure_empty]⟩

theorem heatExit_E (C : Set (Point (n+1))) (hC : IsCompact C) (hconv : Convex ℝ C)
    (hpos : 0<volume.real C) (t : ℝ) :
    (∫⁻ x in interior C,exitE C t x ∂ambientNormalized C)=ENNReal.ofReal (heatEntry C t) := by
  have hae := body_interior_ae hC hconv
  have hrest : (volume : Measure (Point (n+1))).restrict (interior C)=volume.restrict C :=
    Measure.restrict_congr_set hae.symm
  rw [ambientNormalized,Measure.restrict_smul,hrest]
  have hfin : (volume C)⁻¹≠∞ := ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  have hi := (integrableOn_const (μ:=(volume : Measure (Point (n+1)))) (s:=C) (C:=(1:ℝ)) hC.measure_ne_top).sub
    (hitProbability_integrable hC hC.measurableSet t)
  have hi' : Integrable (fun x : Point (n+1)=>1-hitProbability C t x) ((volume C)⁻¹ • volume.restrict C) := hi.smul_measure hfin
  rw [←heatExit_eq_entry hC t,heatExit,ambientNormalized,Measure.restrict_smul,
    ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun x=>sub_nonneg.mpr (hitProbability_le_one C t x))]
  rfl

theorem reversedSurvival_massE_zero_inside (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x' z : Point (n+1)} (hx' : x'∈interior (secondBody W lam S))
    (hz : z∈secondBody W lam S) (h : ℝ) :
    matchingMassE (reversedSurvival W lam S x' z h)=0 := by
  have he : reversedSurvival W lam S x' z h=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hne
    exact reversedSurvival_nonempty_exterior W hlam hS hx' hne hz
  rw [he,matchingMassE_count,Finset.card_empty,Nat.cast_zero,mul_zero]

theorem survivalExpectation_E_zero_far (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x' : Point (n+1)} (hx' : x'∈interior (secondBody W lam S))
    {h : ℝ} (hu : h < infDist x' (frontier (secondBody W lam S))) (t : ℝ) :
    survivalExpectationE W lam S t h x'=0 := by
  have he : lowCandidates W lam S x' h=∅ := Finset.not_nonempty_iff_eq_empty.mp
    (fun hne=>not_lt_of_ge (lowCandidates_distance_le W hlam hS hx' hne) hu)
  unfold survivalExpectationE reversedSurvival survivalPairs
  simp_rw [he,Finset.filter_empty,Finset.image_empty,matchingMassE_count,Finset.card_empty,Nat.cast_zero,mul_zero]
  rw [lintegral_zero]

/-- Common-Gaussian mass is bounded by true probability of exterior
exit, because every nonempty survivor set reverses at that same z. -/
theorem survivalExpectationE_general_bound (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x' : Point (n+1)} (hx' : x'∈interior (secondBody W lam S))
    (t h : ℝ) :
    survivalExpectationE W lam S t h x'≤rhoE S*exitE (secondBody W lam S) t x' := by
  let A := (fun g : Point (n+1)=>x'+t • g) ⁻¹' (secondBody W lam S)ᶜ
  have hA : MeasurableSet A := (secondBody_compact W lam (S:=S)).measurableSet.compl.preimage
    (continuous_const.add (continuous_const.smul continuous_id)).measurable
  unfold survivalExpectationE
  have hm (g : Point (n+1)) : matchingMassE (reversedSurvival W lam S x' (x'+t • g) h)≤A.indicator (fun _=>rhoE S) g := by
    by_cases hg : g∈A
    · rw [indicator_of_mem hg]
      apply ENNReal.ofReal_le_ofReal
      rw [packingRho_geom]
      exact reversedSurvival_mass_bound W hlam hS hx'
    · rw [indicator_of_notMem hg,reversedSurvival_massE_zero_inside W hlam hS hx' (not_not.mp hg)]
  refine (lintegral_mono hm).trans_eq ?_
  rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    exitE_eq_probability (secondBody_compact W lam (S:=S)).measurableSet]

/-- Interior chart's excluded mass is charged only on actual exits
with the same Gaussian vector. This is the complete shared-randomness
pointwise argument, without an independence premise. -/
theorem survivalExpectationE_near_bound (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) {lam : ℝ} (hlam : 0<lam)
    {y a : Point (n+1)} (ha : ‖a‖=1) {R h u : ℝ} (hh : 0<h) (hu : 0≤u) (huh : u≤h)
    (hx' : y-u • a∈interior (secondBody W lam S)) (hball : closedBall (y-R • a) R⊆secondBody W lam S) (t : ℝ) :
    survivalExpectationE W lam S t h (y-u • a)+
      ENNReal.ofReal (excludedMass (packingRho S) (h-u) (max (R-h) 0))*exitE (secondBody W lam S) t (y-u • a)≤
      rhoE S*exitE (secondBody W lam S) t (y-u • a) := by
  let C := secondBody W lam S
  let x' := y-u • a
  let D := ENNReal.ofReal (excludedMass (packingRho S) (h-u) (max (R-h) 0))
  let A := (fun g : Point (n+1)=>x'+t • g) ⁻¹' Cᶜ
  have hA : MeasurableSet A := (secondBody_compact W lam (S:=S)).measurableSet.compl.preimage
    (continuous_const.add (continuous_const.smul continuous_id)).measurable
  have hm (g : Point (n+1)) : matchingMassE (reversedSurvival W lam S x' (x'+t • g) h)+A.indicator (fun _=>D) g≤
      A.indicator (fun _=>rhoE S) g := by
    by_cases hg : g∈A
    · rw [indicator_of_mem hg,indicator_of_mem hg]
      change matchingMassE (reversedSurvival W lam S (y-u • a) (x'+t • g) h)+
        ENNReal.ofReal (excludedMass (packingRho S) (h-u) (max (R-h) 0))≤rhoE S
      rw [matchingMassE,←ENNReal.ofReal_add (matchingMass_nonneg _) (excludedMass_nonneg _ _ _)]
      exact ENNReal.ofReal_le_ofReal (interior_survival_mass_excluded W hn hS hfull hW hρ hlam ha hh hu huh hx' hball)
    · rw [indicator_of_notMem hg,indicator_of_notMem hg,reversedSurvival_massE_zero_inside W hlam hS hx' (not_not.mp hg),zero_add]
  have he : (∫⁻ G,A.indicator (fun _=>D) G ∂standardGaussian (n+1))=D*exitE C t x' := by
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      exitE_eq_probability (secondBody_compact W lam (S:=S)).measurableSet]
  have he2 : (∫⁻ G,A.indicator (fun _=>rhoE S) G ∂standardGaussian (n+1))=rhoE S*exitE C t x' := by
    rw [lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      exitE_eq_probability (secondBody_compact W lam (S:=S)).measurableSet]
  change _+D*exitE C t x'≤rhoE S*exitE C t x'
  rw [survivalExpectationE,←he,←he2,←lintegral_add_right _ (measurable_const.indicator hA)]
  exact lintegral_mono hm

end AcuteSets
