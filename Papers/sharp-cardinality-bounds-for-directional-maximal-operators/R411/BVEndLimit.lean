import R411.BVGrid
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def bvSignedVariation (m : ℝ→ℂ) (x : ℝ) : ℝ := variationOnFromTo m univ 0 x

lemma bvSignedVariation_monotone (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) :
    Monotone (bvSignedVariation m) := by
  intro x y h
  exact variationOnFromTo.monotoneOn hm.locallyBoundedVariationOn (mem_univ (0:ℝ))
    (mem_univ x) (mem_univ y) h

lemma bvSignedVariation_below (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) (x : ℝ) :
    -(eVariationOn m univ).toReal ≤ bvSignedVariation m x := by
  by_cases hx : 0≤x
  · exact (neg_nonpos.mpr ENNReal.toReal_nonneg).trans (variationOnFromTo.nonneg_of_le _ _ hx)
  · rw [bvSignedVariation,variationOnFromTo.eq_of_ge _ _ (le_of_not_ge hx)]
    apply neg_le_neg
    exact ENNReal.toReal_mono hm (eVariationOn.mono m inter_subset_left)

lemma bvSignedVariation_dist_bound (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) {x y : ℝ}
    (hxy : x≤y) : dist (m x) (m y) ≤ bvSignedVariation m y-bvSignedVariation m x := by
  have hT : BoundedVariationOn m (univ ∩ Icc x y) := hm.mono inter_subset_left
  have hD := hT.dist_le (x:=x) (y:=y) ⟨mem_univ _,le_rfl,hxy⟩ ⟨mem_univ _,hxy,le_rfl⟩
  rw [←variationOnFromTo.eq_of_le m univ hxy] at hD
  have ha := variationOnFromTo.add hm.locallyBoundedVariationOn (mem_univ (0:ℝ))
    (mem_univ x) (mem_univ y)
  unfold bvSignedVariation
  linarith

/-- Finite actual complex variation alone supplies the left endpoint limit.
This is not a premise of the intended BV multiplier theorem. -/
theorem actual_bv_exists_left_limit (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) :
    ∃ l : ℂ, Tendsto m atBot (nhds l) := by
  let w := bvSignedVariation m
  have hw : Monotone w := bvSignedVariation_monotone m hm
  have hb : BddBelow (range w) := ⟨-(eVariationOn m univ).toReal,by
    rintro _ ⟨x,rfl⟩
    exact bvSignedVariation_below m hm x⟩
  have ht := tendsto_atBot_ciInf hw hb
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨by infer_instance,?_⟩
  intro ε hε
  obtain ⟨A,hA⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp ht) (ε/2) (by positivity))
  refine ⟨m '' Iic A,?_,?_⟩
  · change m ⁻¹' (m '' Iic A) ∈ (atBot : Filter ℝ)
    exact mem_of_superset (eventually_le_atBot A) (fun x hx=>⟨x,hx,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hax := hA x hx
    have hay := hA y hy
    rw [Real.dist_eq] at hax hay
    rcases le_total x y with hxy|hyx
    · exact (bvSignedVariation_dist_bound m hm hxy).trans_lt (by
        change w y-w x<ε
        have hx' := (abs_lt.mp hax).1
        have hy' := (abs_lt.mp hay).2
        linarith)
    · rw [dist_comm]
      exact (bvSignedVariation_dist_bound m hm hyx).trans_lt (by
        change w x-w y<ε
        have hx' := (abs_lt.mp hax).2
        have hy' := (abs_lt.mp hay).1
        linarith)

end
end R411
