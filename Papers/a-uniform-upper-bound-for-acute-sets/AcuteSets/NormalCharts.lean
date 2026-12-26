import AcuteSets.ExclusionMass

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n m : ℕ}

/-- Actual outward facet box disintegration for every nonnegative
measurable test, with no integrability assumption needed. -/
theorem outward_chart_lintegral (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (i : Fin (m+1)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i)
    (F : Point (n+1)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in outwardRegion N b i,F x)=
      ∫⁻ z in facetBase N b i B,∫⁻ s : ℝ in Ioi 0,F (facetPoint B (b i) z+s • N i) := by
  have hpres := facetNormalMap_preserving B (b i)
  rw [←hpres.setLIntegral_comp_preimage (outwardRegion_measurable N b i) hF,
    facetNormal_outward_preimage N b i B hB]
  rw [setLIntegral_prod_symm (fun p : ℝ×R193.Actual.RealCoords n=>F (facetNormalMap B (b i) p)) (hF.comp hpres.measurable).aemeasurable]
  apply lintegral_congr
  intro z
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have he := hneg.setLIntegral_comp_preimage (s:=Iio (0:ℝ)) measurableSet_Iio
    (f:=fun u=>F (facetNormalMap B (b i) (u,z)))
    (hF.comp (hpres.measurable.comp (measurable_id.prodMk measurable_const)))
  rw [show (Neg.neg : ℝ→ℝ) ⁻¹' Iio 0=Ioi 0 by ext x;simp] at he
  rw [←he]
  apply lintegral_congr
  intro s
  change F (facetNormalMap B (b i) (-s,z))=F (facetPoint B (b i) z+s • N i)
  rw [facetNormalMap_eq,hB,neg_smul,sub_neg_eq_add]

/-- Actual interior facet chart disintegration with the literal
positive tangent-radius interval, for any nonnegative measurable test. -/
theorem inward_chart_lintegral (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b))
    (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty)
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i)
    (F : Point (n+1)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in nearestRegion N b i,F x)=
      ∫⁻ z in facetBase N b i B,∫⁻ u in Ico 0 (facetRadius N b i hne B z),F (facetPoint B (b i) z-u • N i) := by
  let P := {p : ℝ×R193.Actual.RealCoords n | p.2∈facetBase N b i B ∧ 0≤p.1 ∧ p.1<facetRadius N b i hne B p.2}
  let hpres := facetNormalMap_preserving B (b i)
  have hA : MeasurableSet (nearestRegion N b i) := nearestRegion_measurable N b hC.measurableSet i
  have hpre : facetNormalMap B (b i) ⁻¹' nearestRegion N b i=P := by
    have h := facetNormal_eroded_preimage N b hN i hne B hB (v:=0) le_rfl
    have he : erodedBody N b 0∩nearestRegion N b i=nearestRegion N b i := by
      apply inter_eq_right.mpr
      intro x hx j
      simpa only [sub_zero] using hx.1 j
    rw [he] at h
    exact h
  have hP : MeasurableSet P := hpre ▸ hA.preimage hpres.measurable
  rw [←hpres.setLIntegral_comp_preimage hA hF,hpre,←lintegral_indicator hP]
  rw [lintegral_prod_symm' (P.indicator (fun p=>F (facetNormalMap B (b i) p))) ((hF.comp hpres.measurable).indicator hP)]
  have he (z : R193.Actual.RealCoords n) :
      (∫⁻ u : ℝ,P.indicator (fun p=>F (facetNormalMap B (b i) p)) (u,z))=
      (facetBase N b i B).indicator (fun z=>∫⁻ u in Ico 0 (facetRadius N b i hne B z),F (facetPoint B (b i) z-u • N i)) z := by
    by_cases hz : z∈facetBase N b i B
    · rw [indicator_of_mem hz,←lintegral_indicator measurableSet_Ico]
      apply lintegral_congr
      intro u
      have hp : (u,z)∈P↔u∈Ico 0 (facetRadius N b i hne B z) := ⟨fun h=>⟨h.2.1,h.2.2⟩,fun h=>⟨hz,h.1,h.2⟩⟩
      by_cases hu : u∈Ico 0 (facetRadius N b i hne B z)
      · rw [indicator_of_mem (hp.mpr hu),indicator_of_mem hu,facetNormalMap_eq,hB]
      · rw [indicator_of_notMem (fun h=>hu (hp.mp h)),indicator_of_notMem hu]
    · rw [indicator_of_notMem hz]
      have he' (u : ℝ) : P.indicator (fun p=>F (facetNormalMap B (b i) p)) (u,z)=0 :=
        indicator_of_notMem (fun h=>hz h.1) _
      simp_rw [he']
      rw [lintegral_zero]
  simp_rw [he]
  rw [lintegral_indicator (facetBase_measurable N b i B)]

/-- Tonelli form of the actual normalized surface-radius pushforward,
valid for every nonnegative measurable test. -/
theorem radiusLaw_lintegral (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (F : ℝ→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r,F r ∂radiusLaw N b hne B)=(volume (halfspaceBody N b))⁻¹*
      ∑ i,∫⁻ z in facetBase N b i (B i),F (facetRadius N b i (hne i) (B i) z) := by
  rw [radiusLaw,lintegral_smul_measure,lintegral_finset_sum_measure]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_map hF (facetRadius_continuous N b i (hne i) (B i)).measurable

end AcuteSets
