import AcuteSets.PackingHit

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped Pointwise ENNReal BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}
attribute [local instance] Classical.propDecidable

def arrowHeat (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (t : ℝ) : ℝ :=
  ∫ x in (secondBody W lam S)ᶜ,endpointMass W lam S x*hitProbability (secondBody W lam S) t x ∂ambientNormalized (secondBody W lam S)

def packingLoss (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (t : ℝ) : ℝ :=
  (∫ z in (packingUnion W lam S)ᶜ,hitProbability (packingUnion W lam S) t z)/((2:ℝ)^(n+1)*volume.real (secondBody W lam S))

theorem endpointMass_hit_integrable (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) (t : ℝ) :
    IntegrableOn (fun x=>endpointMass W lam S x*hitProbability (secondBody W lam S) t x)
      (secondBody W lam S)ᶜ volume := by
  let C := secondBody W lam S
  have hC := secondBody_compact W lam (S:=S)
  have hi := (hitProbability_integrable hC hC.measurableSet.compl t).const_mul (packingRho S)
  apply hi.mono' ((endpointMass_measurable W lam S).mul (hitProbability_measurable hC.measurableSet t)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hC.measurableSet.compl] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (endpointMass_nonneg W lam S x) (hitProbability_nonneg C t x))]
  exact mul_le_mul_of_nonneg_right (endpointMass_le_rho W hlam hS hx) (hitProbability_nonneg C t x)

/-- Exact genuine unnormalized packing entry integral counted by the
surviving source multiplicity. -/
theorem packing_hit_counted (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point (n+1)))) {t : ℝ} (ht : 0<t) :
    (∫ z in (packingUnion W lam S)ᶜ,hitProbability (packingUnion W lam S) t z)=
      ∫ x in (secondBody W lam S)ᶜ,((S.card:ℝ)-(arrows W lam S x).card)*hitProbability (secondBody W lam S) t x := by
  let V := packingUnion W lam S
  let C := secondBody W lam S
  have hV := packingUnion_compact W lam S
  have hC := secondBody_compact W lam (S:=S)
  have hi (p : ↥S) := hitProbability_integrable (packCell_compact W lam S p) hV.measurableSet.compl t
  simp_rw [hitProbability_union W hlam hS ht]
  rw [integral_finset_sum _ (fun p _=>hi p)]
  simp_rw [translated_packCell_integral]
  have he (p : ↥S) := survivingIntegrand_exterior W lam p.property t
  simp_rw [he]
  rw [←integral_finset_sum (μ:=(volume : Measure (Point (n+1))).restrict Cᶜ) (f:=fun p : ↥S=>survivingIntegrand W lam S p t) Finset.univ (fun p _=>(survivingIntegrand_integrable W lam (S:=S) p t).integrableOn)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hC.measurableSet.compl] with x hx
  change (∑ p : ↥S,survivingIntegrand W lam S p t x)=
      ((S.card:ℝ)-(arrows W lam S x).card)*hitProbability C t x
  have hh (p : ↥S) : survivingIntegrand W lam S p t x=
      (if secondMap W lam p+x∉openPacking W lam S then (1:ℝ) else 0)*hitProbability C t x := by
    unfold survivingIntegrand
    split <;> simp [C]
  simp_rw [hh]
  rw [←Finset.sum_mul,source_survival_count W hlam hS hx]

/-- Literal identity from (5.4) of the manuscript: the actual packing
entry loss is ρH−J/2, not an abstract counting premise. -/
theorem packing_loss_identity (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S : Set (Point (n+1)))) (hpos : 0<volume.real (secondBody W lam S))
    {t : ℝ} (ht : 0<t) :
    packingRho S*heatEntry (secondBody W lam S) t-arrowHeat W lam S t/2=
      packingLoss W lam S t := by
  let C := secondBody W lam S
  let d := (2:ℝ)^(n+1)
  have hd : 0<d := by dsimp [d]; positivity
  have hC := secondBody_compact W lam (S:=S)
  have hi := hitProbability_integrable hC hC.measurableSet.compl t
  have hj := endpointMass_hit_integrable W hlam hS t
  have he (x : Point (n+1)) : ((S.card:ℝ)-(arrows W lam S x).card)*hitProbability C t x=
      (S.card:ℝ)*hitProbability C t x-(d/2)*(endpointMass W lam S x*hitProbability C t x) := by
    unfold endpointMass
    change _=_ - (d/2)*(2*(arrows W lam S x).card/d*hitProbability C t x)
    field_simp [hd.ne']
    ring
  rw [packingRho,heatEntry,arrowHeat,ambientNormalized,Measure.restrict_smul,
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul,smul_eq_mul,
    packingLoss,packing_hit_counted W hlam hS ht]
  dsimp only [C] at he
  simp_rw [he]
  rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul]
  change (S.card:ℝ)/d*((volume.real C)⁻¹*∫ x in Cᶜ,hitProbability C t x)-
      ((volume.real C)⁻¹*∫ x in Cᶜ,endpointMass W lam S x*hitProbability C t x)/2=
      ((S.card:ℝ)*(∫ x in Cᶜ,hitProbability C t x)-(d/2)*(∫ x in Cᶜ,endpointMass W lam S x*hitProbability C t x))/(d*volume.real C)
  field_simp [hd.ne',hpos.ne']
  ring

end AcuteSets
