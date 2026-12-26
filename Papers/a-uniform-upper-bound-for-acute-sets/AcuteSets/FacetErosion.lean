import AcuteSets.FacetCoordinates

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter Metric
open scoped InnerProductSpace ENNReal BigOperators Pointwise
variable {n m : ℕ}

def facetRadius (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (z : R193.Actual.RealCoords n) : ℝ := tangentRadius N b i hne (facetPoint B (b i) z)

theorem facetRadius_continuous (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    Continuous (facetRadius N b i hne B) := (tangentRadius_continuous N b i hne).comp (facetPoint_continuous B _)

theorem facetRadius_positive (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    {z : R193.Actual.RealCoords n} (hz : z∈facetBase N b i B) : 0<facetRadius N b i hne B z :=
  tangentRadius_pos N b hN i hne hz

/-- Every continuous test of the actual finite tangent radius is
integrable over the open facet, which lies in a true compact base. -/
theorem facetRadius_integrable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (g : ℝ→ℝ) (hg : Continuous g) : IntegrableOn (fun z=>g (facetRadius N b i hne B z)) (facetBase N b i B) volume :=
  ((hg.comp (facetRadius_continuous N b i hne B)).continuousOn.integrableOn_compact (facetBase_compact_container N b hC B)).mono_set (facetBase_subset_compact N b i B)

/-- The true erosion volume of one nearest-facet region is the integral
of (R−v)_+ over the genuine (d−1)-dimensional face area coordinates.
This derives the inner parallel body's disintegration from Fubini with
unit Jacobian and the actual radius formula. -/
theorem facet_erosion_volume (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (hB : B 0=N i) {v : ℝ} (hv : 0≤v) :
    volume.real (erodedBody N b v∩nearestRegion N b i)=
      ∫ z in facetBase N b i B,max (facetRadius N b i hne B z-v) 0 := by
  let A := erodedBody N b v∩nearestRegion N b i
  let P := {p : ℝ×R193.Actual.RealCoords n | p.2∈facetBase N b i B ∧ v≤p.1 ∧ p.1<facetRadius N b i hne B p.2}
  let R := facetRadius N b i hne B
  let F := facetBase N b i B
  have hA : MeasurableSet A := (erodedBody_compact hC hv).measurableSet.inter (nearestRegion_measurable N b hC.measurableSet i)
  have hp : facetNormalMap B (b i) ⁻¹' A=P := facetNormal_eroded_preimage N b hN i hne B hB hv
  have hpres := facetNormalMap_preserving B (b i)
  have hP : MeasurableSet P := hp ▸ hA.preimage hpres.measurable
  have hvol := hpres.measure_preimage hA.nullMeasurableSet
  rw [hp,Measure.prod_apply_symm hP] at hvol
  have hs (z : R193.Actual.RealCoords n) :
      volume ((fun u : ℝ=>(u,z)) ⁻¹' P)=F.indicator (fun z=>ENNReal.ofReal (R z-v)) z := by
    by_cases hz : z∈F
    · have he : (fun u : ℝ=>(u,z)) ⁻¹' P=Ico v (R z) := by ext u; simp [P,F,R,hz,mem_Ico]
      rw [he,Real.volume_Ico,indicator_of_mem hz]
    · have he : (fun u : ℝ=>(u,z)) ⁻¹' P=∅ := by ext u; simp [P,F,R,hz]
      rw [he,measure_empty,indicator_of_notMem hz]
  simp_rw [hs] at hvol
  rw [lintegral_indicator (facetBase_measurable N b i B)] at hvol
  change volume.real A=∫ z in F,max (R z-v) 0
  have hM : Continuous (fun z=>max (R z-v) 0) := ((facetRadius_continuous N b i hne B).sub continuous_const).max continuous_const
  have hnn : ∀ᵐ z ∂(volume : Measure (R193.Actual.RealCoords n)).restrict F,0≤max (R z-v) 0 := ae_of_all _ (fun _=>le_max_right _ _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hM.aestronglyMeasurable,measureReal_def,←hvol]
  congr 1
  apply lintegral_congr_ae
  apply ae_of_all
  intro z
  change ENNReal.ofReal (R z-v)=ENNReal.ofReal (max (R z-v) 0)
  by_cases hz : 0≤R z-v
  · rw [max_eq_left hz]
  · rw [max_eq_right (le_of_not_ge hz),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hz)]

/-- Genuine finite facet-area sum and its exact inner-volume formula.
The local orthonormal bases are supplied along the actual unit normals. -/
def facetArea (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) : ℝ :=
  ∑ i,volume.real (facetBase N b i (B i))

theorem erosion_facet_sum (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    {v : ℝ} (hv : 0≤v) : volume.real (erodedBody N b v)=
      ∑ i,∫ z in facetBase N b i (B i),max (facetRadius N b i (hne i) (B i) z-v) 0 := by
  rw [erosion_nearest_partition_volume N b hp hC hv]
  exact Finset.sum_congr rfl (fun i _=>facet_erosion_volume N b hN hC i (hne i) (B i) (hB i) hv)

end AcuteSets
