import R256.ActualGaussian

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators ProbabilityTheory

noncomputable def gSigma (N : ℕ) (S : Set (Fin N)) : MeasurableSpace (GSpace N) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance

theorem gSigma_le (N : ℕ) (S : Set (Fin N)) :
    gSigma N S ≤ (inferInstance : MeasurableSpace (GSpace N)) := by
  unfold gSigma
  exact iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le

theorem gSigma_mono (N : ℕ) {S T : Set (Fin N)} (hst : S ⊆ T) :
    gSigma N S ≤ gSigma N T := by
  unfold gSigma
  exact iSup_mono fun i => iSup_mono' fun hi => ⟨hst hi,le_rfl⟩

theorem gSigma_indep (N : ℕ) (v : ℝ≥0) {S T : Set (Fin N)} (h : Disjoint S T) :
    Indep (gSigma N S) (gSigma N T) (gMeasure N v) :=
  indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le)
      (g_coordinates_independent N v).iIndep h

theorem gBlockSum_measurable (N : ℕ) (S : Finset (Fin N)) :
    Measurable[gSigma N (↑S : Set (Fin N))] (fun x : GSpace N => ∑ i ∈ S, x i) := by
  apply Finset.measurable_sum
  intro i hi
  apply Measurable.mono (comap_measurable _)
  · unfold gSigma
    exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  · exact le_rfl

theorem g_blocks_event_product {ι : Type*} (N : ℕ) (v : ℝ≥0)
    (B : ι → Set (Fin N)) (E : ι → Set (GSpace N)) (S : Finset ι)
    (hB : (↑S : Set ι).PairwiseDisjoint B)
    (hE : ∀ i ∈ S, MeasurableSet[gSigma N (B i)] (E i)) :
    gMeasure N v (⋂ i ∈ S, E i) = ∏ i ∈ S, gMeasure N v (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let U : Set (Fin N) := ⋃ j ∈ S, B j
    have hdisj : Disjoint (B i) U := by
      refine Set.disjoint_iUnion₂_right.mpr fun j hj => ?_
      exact hB (Finset.mem_insert_self i S) (Finset.mem_insert_of_mem hj) (fun heq => hi (heq ▸ hj))
    have hEi := hE i (Finset.mem_insert_self i S)
    have hrest : MeasurableSet[gSigma N U] (⋂ j ∈ S, E j) :=
      S.measurableSet_biInter (fun j hj =>
        ((gSigma_mono N (Set.subset_iUnion₂ j hj))) _ (hE j (Finset.mem_insert_of_mem hj)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hi]
    rw [((Indep_iff _ _ _).mp (gSigma_indep N v hdisj)) _ _ hEi hrest]
    have hbsmall : (↑S : Set ι).PairwiseDisjoint B := fun j hj k hk hjk =>
      hB (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk
    rw [ih hbsmall (fun j hj => hE j (Finset.mem_insert_of_mem hj))]

theorem g_block_normalized_law (N : ℕ) (v : ℝ≥0) (S : Finset (Fin N))
    (hpos : 0 < (S.card : ℝ) * (v : ℝ)) :
    (gMeasure N v).map
        (fun x : GSpace N => (∑ i ∈ S, x i) / Real.sqrt ((S.card:ℝ)*(v:ℝ))) =
      gaussianReal 0 1 := by
  have hs := Real.sqrt_pos.mpr hpos
  rw [show (fun x : GSpace N => (∑ i ∈ S, x i) / Real.sqrt ((S.card:ℝ)*(v:ℝ))) =
      (fun x => x * (Real.sqrt ((S.card:ℝ)*(v:ℝ)))⁻¹) ∘
      (fun x : GSpace N => ∑ i ∈ S, x i) by funext x; simp [div_eq_mul_inv]]
  rw [← Measure.map_map (by fun_prop) (by fun_prop),g_sum_law,gaussianReal_map_mul_const]
  congr 1
  · simp
  · apply NNReal.eq
    push_cast
    rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

end R256.Actual
