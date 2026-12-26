import AcuteSets.LowHeatTranslate

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric ProbabilityTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {S : Finset (Point (n+1))}

theorem lowHeatE_eq_survival (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    {t : ℝ} (ht : 0<t) (h : ℝ) :
    lowHeatE W lam S t h=
      ∫⁻ x' in interior (secondBody W lam S),survivalExpectationE W lam S t h x' ∂ambientNormalized (secondBody W lam S) := by
  let C := secondBody W lam S
  let U := S.product S
  have hC := secondBody_compact W lam (S:=S)
  let L := fun (e : Edge n) (x : Point (n+1))=>if e∈lowArrows W lam S x h then hitE C t x else 0
  let R := fun (e : Edge n) (x : Point (n+1))=>if e∈lowCandidates W lam S x h then
    hitE C t (x+secondMap W lam (e.2-e.1)) else 0
  have hL (e : Edge n) : Measurable (L e) := (hitE_measurable hC.measurableSet t).piecewise (lowArrows_mem_measurable W lam h e) measurable_const
  have hR (e : Edge n) : Measurable (R e) := ((hitE_measurable hC.measurableSet t).comp (continuous_id.add continuous_const).measurable).piecewise
    (lowCandidates_mem_measurable W lam h e) measurable_const
  have h1 (x : Point (n+1)) : matchingMassE (lowArrows W lam S x h)*hitE C t x=
      ∑ e∈U,massWeightE n*L e x := by
    rw [matchingMassE_sum_subset (lowArrows_subset W lam x h),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    unfold L
    split <;> simp
  have h2 (x' : Point (n+1)) : survivalExpectationE W lam S t h x'=
      ∑ e∈U,massWeightE n*R e x' := by
    unfold survivalExpectationE
    have he (G : Point (n+1)) :
        matchingMassE (reversedSurvival W lam S x' (x'+t • G) h)=
        ∑ e∈U,massWeightE n*(if e∈survivalPairs W lam S x' (x'+t • G) h then (1:ℝ≥0∞) else 0) := by
      rw [matchingMassE_count,reversedSurvival_card,←matchingMassE_count,
        matchingMassE_sum_subset (survivalPairs_subset W lam x' (x'+t • G) h)]
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp
    have hm (e : Edge n) : Measurable (fun G : Point (n+1)=>if e∈survivalPairs W lam S x' (x'+t • G) h then (1:ℝ≥0∞) else 0) :=
      measurable_const.piecewise ((survival_mem_joint_measurable W lam h t (S:=S) e).preimage (measurable_const.prodMk measurable_id)) measurable_const
    simp_rw [he]
    rw [lintegral_finset_sum _ (fun e _=>(hm e).const_mul _)]
    apply Finset.sum_congr rfl
    intro e _
    rw [lintegral_const_mul _ (hm e),←lowPair_survival_probability W lam h e x' ht]
  rw [lowHeatE]
  change (∫⁻ x,matchingMassE (lowArrows W lam S x h)*hitE C t x ∂(ambientNormalized C).restrict Cᶜ)=(∫⁻ x,survivalExpectationE W lam S t h x ∂(ambientNormalized C).restrict (interior C))
  simp only [ambientNormalized,Measure.restrict_smul,lintegral_smul_measure]
  congr 1
  simp_rw [h1,h2]
  rw [lintegral_finset_sum _ (fun e _=>(hL e).const_mul _),lintegral_finset_sum _ (fun e _=>(hR e).const_mul _)]
  apply Finset.sum_congr rfl
  intro e _
  rw [lintegral_const_mul _ (hL e),lintegral_const_mul _ (hR e)]
  congr 1
  exact lowPair_translation W lam h t (S:=S) e

end AcuteSets
