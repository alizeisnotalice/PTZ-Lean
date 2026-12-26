import AcuteSets.SurfaceNormalization

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n m : ℕ}

/-- Actual tangent-radius measure, obtained by pushing genuine (d−1)
Lebesgue area on each open facet through its exact maximum tangent-ball
radius, then dividing by the ambient body volume. -/
def radiusLaw (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) : Measure ℝ :=
  (volume (halfspaceBody N b))⁻¹ • ∑ i,Measure.map (facetRadius N b i (hne i) (B i)) (volume.restrict (facetBase N b i (B i)))

theorem radiusLaw_probability (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) : IsProbabilityMeasure (radiusLaw N b hne B) := by
  refine ⟨?_⟩
  unfold radiusLaw
  rw [Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply]
  have he (i : Fin (m+1)) : Measure.map (facetRadius N b i (hne i) (B i)) (volume.restrict (facetBase N b i (B i))) univ=volume (facetBase N b i (B i)) := by
    rw [Measure.map_apply (facetRadius_continuous N b i (hne i) (B i)).measurable MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  simp_rw [he]
  have hfin (i : Fin (m+1)) : volume (facetBase N b i (B i))≠∞ := facetBase_finite N b hC i (B i)
  have hsum : (∑ i,volume (facetBase N b i (B i)))=volume (halfspaceBody N b) := by
    apply (ENNReal.toReal_eq_toReal (ENNReal.sum_ne_top.mpr fun i _=>hfin i) hC.measure_ne_top).mp
    rw [ENNReal.toReal_sum (fun i _=>hfin i),←measureReal_def,←hA]
    rfl
  rw [hsum]
  exact ENNReal.inv_mul_cancel (ENNReal.toReal_pos_iff.mp hpos).1.ne' hC.measure_ne_top

/-- Tangent radius is strictly positive almost surely under the actual
surface law, even if redundant faces have zero area. -/
theorem radiusLaw_positive_ae (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    ∀ᵐ r ∂radiusLaw N b hne B,0<r := by
  rw [ae_iff]
  have he : {r : ℝ | ¬0<r}=Iic 0 := by ext r; simp
  rw [he,radiusLaw,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply]
  have hz (i : Fin (m+1)) : Measure.map (facetRadius N b i (hne i) (B i)) (volume.restrict (facetBase N b i (B i))) (Iic 0)=0 := by
    have hm := (facetRadius_continuous N b i (hne i) (B i)).measurable
    rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply (hm measurableSet_Iic)]
    have he : facetRadius N b i (hne i) (B i) ⁻¹' Iic 0∩facetBase N b i (B i)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz1,hz2⟩
      exact not_lt_of_ge hz1 (facetRadius_positive N b hN i (hne i) (B i) hz2)
    rw [he,measure_empty]
  simp [hz]

/-- Exact integral of every continuous test against the literal facet
pushforward measure, expressed by its actual per-facet area integrals. -/
theorem radiusLaw_integral (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (g : ℝ→ℝ) (hg : Continuous g) :
    (∫ r,g r ∂radiusLaw N b hne B)=(volume.real (halfspaceBody N b))⁻¹*
      ∑ i,∫ z in facetBase N b i (B i),g (facetRadius N b i (hne i) (B i) z) := by
  have hi (i : Fin (m+1)) : Integrable g (Measure.map (facetRadius N b i (hne i) (B i)) (volume.restrict (facetBase N b i (B i)))) :=
    (integrable_map_measure hg.aestronglyMeasurable (facetRadius_continuous N b i (hne i) (B i)).measurable.aemeasurable).mpr
      (facetRadius_integrable N b hC i (hne i) (B i) g hg)
  rw [radiusLaw,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul,
    integral_finset_sum_measure (fun i _=>hi i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact integral_map_of_stronglyMeasurable (facetRadius_continuous N b i (hne i) (B i)).measurable hg.stronglyMeasurable

theorem radiusLaw_integrable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (g : ℝ→ℝ) (hg : Continuous g) :
    Integrable g (radiusLaw N b hne B) := by
  have hi (i : Fin (m+1)) : Integrable g (Measure.map (facetRadius N b i (hne i) (B i)) (volume.restrict (facetBase N b i (B i)))) :=
    (integrable_map_measure hg.aestronglyMeasurable (facetRadius_continuous N b i (hne i) (B i)).measurable.aemeasurable).mpr
      (facetRadius_integrable N b hC i (hne i) (B i) g hg)
  unfold radiusLaw
  exact (integrable_finset_sum_measure.mpr (fun i _=>hi i)).smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).1.ne')

def erosionFraction (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (v : ℝ) :=
  volume.real (erodedBody N b v)/volume.real (halfspaceBody N b)

/-- The exact original erosion identity F(v)=E(R−v)_+ using genuine
facet area and the actually constructed tangent radii. -/
theorem erosionFraction_eq_radiusIntegral (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    {v : ℝ} (hv : 0≤v) : erosionFraction N b v=∫ r,max (r-v) 0 ∂radiusLaw N b hne B := by
  rw [erosionFraction,radiusLaw_integral N b hC hne B (fun r=>max (r-v) 0) ((continuous_id.sub continuous_const).max continuous_const),
    erosion_facet_sum N b hN hC hp hne B hB hv,div_eq_mul_inv,mul_comm]

theorem erosionFraction_zero (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hpos : 0<volume.real (halfspaceBody N b)) : erosionFraction N b 0=1 := by
  have he : erodedBody N b 0=halfspaceBody N b := by ext x; simp [erodedBody,halfspaceBody]
  rw [erosionFraction,he,div_self hpos.ne']

/-- Exact mean-one radius identity, derived from the actual erosion
formula at zero, rather than postulated as a condition on radius. -/
theorem radiusLaw_mean (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i) :
    ∫ r,r ∂radiusLaw N b hne B=1 := by
  have h := erosionFraction_eq_radiusIntegral N b hN hC hp hne B hB (v:=0) le_rfl
  rw [erosionFraction_zero N b hpos] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [radiusLaw_positive_ae N b hN hne B] with r hr
  change r=max (r-0) 0
  rw [sub_zero,max_eq_left hr.le]

/-- Exact complementary erosion/truncated-radius identity, with all
integrability justified by compact facet coordinate containers. -/
theorem radiusLaw_min_identity (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    {v : ℝ} (hv : 0≤v) : (∫ r,min r v ∂radiusLaw N b hne B)=1-erosionFraction N b v := by
  have hi := radiusLaw_integrable N b hC hpos hne B (fun r=>min r v) (continuous_id.min continuous_const)
  have hj := radiusLaw_integrable N b hC hpos hne B (fun r=>max (r-v) 0) ((continuous_id.sub continuous_const).max continuous_const)
  have he : (fun r : ℝ=>min r v+max (r-v) 0)=id := by
    funext r
    by_cases h : r≤v
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero];rfl
    · have hh := le_of_not_ge h
      rw [min_eq_right hh,max_eq_left (sub_nonneg.mpr hh)];change v+(r-v)=r;ring
  have hh := integral_add hi hj
  rw [he] at hh
  change (∫ r,r ∂radiusLaw N b hne B)=(∫ r,min r v ∂radiusLaw N b hne B)+(∫ r,max (r-v) 0 ∂radiusLaw N b hne B) at hh
  rw [radiusLaw_mean N b hN hC hpos hp hne B hB,←erosionFraction_eq_radiusIntegral N b hN hC hp hne B hB hv] at hh
  linarith

end AcuteSets
