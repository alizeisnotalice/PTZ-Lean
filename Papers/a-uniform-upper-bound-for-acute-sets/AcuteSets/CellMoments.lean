import AcuteSets.QuantileCapBound
import AcuteSets.SpreadLemma

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

/-- Actual normalized directional absolute moment of a symmetric convex
body in the established covariance coordinates. -/
theorem actual_abs_moment_bound {C : Set (Point (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hpos : 0<volume.real C) (hsym : -C=C)
    (hvariance : ∀ v : Point (n+1), directionalMoment C v=‖v‖^2)
    {a : Point (n+1)} (ha : ‖a‖=1) :
    (∫ x,|⟪a,x⟫_ℝ| ∂normalizedBody C)≤Real.sqrt 3/2 := by
  obtain ⟨B,hB,hLaw⟩ := directional_marginal_law ha hC.measurableSet
  let D := basisCoords B '' C
  have hD : IsCompact D := hC.image (basisCoords B).continuous
  have hDv : Convex ℝ D := hconv.linear_image (basisCoords B).toLinearMap
  have hDsym : -D=D := by
    ext x; constructor
    · intro hx
      have hnx : -x∈D := by simpa using hx
      obtain ⟨y,hy,he⟩ := hnx
      have hny : -y∈C := by rw [←hsym]; simpa using hy
      exact ⟨-y,hny,by rw [map_neg,he,neg_neg]⟩
    · rintro ⟨y,hy,rfl⟩
      have hny : -y∈C := by rw [←hsym]; simpa using hy
      have hx : -(basisCoords B y)∈D := ⟨-y,hny,map_neg _ _⟩
      simpa using hx
  have hvol : volume D=volume C := by
    rw [←(basisCoords_preserving B).measure_preimage hD.measurableSet.nullMeasurableSet,
      show (basisCoords B) ⁻¹' D=C from preimage_image_eq _ (basisCoords B).injective]
  have hDpos : 0<volume.real D := by rw [measureReal_def,hvol,←measureReal_def]; exact hpos
  have hvar : ∫ t : ℝ,t^2*sectionDensity D t=1 := by
    rw [basisCoords_density_second hC hpos B,hvariance,hB,ha]; norm_num
  have hbound := symmetric_density_abs_bound (sectionDensity_nonneg D) (sectionDensity_even hDsym)
    (sectionDensity_antitone hD hDv hDsym) (sectionDensity_integrable hD hDpos)
    (sectionDensity_second_integrable hD hDpos) (sectionDensity_integral_one hD hDpos) hvar
  have hm : Measurable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  rw [←integral_map_of_stronglyMeasurable hm continuous_abs.stronglyMeasurable,hLaw,
    integral_withDensity_eq_integral_toReal_smul (sectionDensityENN_measurable hD.measurableSet)
      (ae_of_all _ (sectionDensityENN_lt_top hD hDpos))]
  simpa only [sectionDensityENN_toReal,smul_eq_mul,mul_comm] using hbound

/-- Literal parent cell using any actual compact body and translation
vector, not a finite atom or a discretized surrogate. -/
def halfCell (C : Set (Point (n+1))) (p : Point (n+1)) : Set (Point (n+1)) :=
  (1/2:ℝ) • (({p}:Set _)+C)

theorem halfCell_image (C : Set (Point (n+1))) (p : Point (n+1)) :
    halfCell C p=(fun x : Point (n+1)=>(1/2:ℝ) • (p+x)) '' C := by
  ext x; constructor
  · rintro ⟨u,⟨v,hv,z,hz,rfl⟩,rfl⟩
    have he := mem_singleton_iff.mp hv; subst v
    exact ⟨z,hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact smul_mem_smul_set (add_mem_add (mem_singleton _) hz)

theorem halfCell_compact {C : Set (Point (n+1))} (hC : IsCompact C) (p : Point (n+1)) :
    IsCompact (halfCell C p) := by
  rw [halfCell_image]
  exact hC.image (continuous_const_smul _ |>.comp (continuous_const.add continuous_id))

theorem halfCell_volume (C : Set (Point (n+1))) (p : Point (n+1)) :
    volume.real (halfCell C p)=(1/2:ℝ)^(n+1)*volume.real C := by
  rw [halfCell,measureReal_def,Measure.addHaar_smul_of_nonneg _ (by norm_num),
    finrank_euclideanSpace_fin,volume_translate,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),←measureReal_def]

/-- Exact translation transport of normalized actual body volume. -/
theorem normalizedBody_translate (C : Set (Point (n+1))) (p : Point (n+1)) :
    Measure.map (fun x=>p+x) (normalizedBody C)=normalizedBody (({p}:Set _)+C) := by
  have hm : Measurable (fun x : Point (n+1)=>p+x) := (continuous_const.add continuous_id).measurable
  ext A hA
  rw [Measure.map_apply hm hA,normalizedBody,normalizedBody,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hm hA),Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,volume_translate]
  congr 1
  have he : (fun x : Point (n+1)=>p+x) ⁻¹' (A∩(({p}:Set _)+C)) = (fun x=>p+x) ⁻¹' A∩C := by
    ext x; constructor
    · rintro ⟨hx,⟨u,hu,z,hz,he⟩⟩
      have hp := mem_singleton_iff.mp hu; subst u
      have e : z=x := add_left_cancel he
      exact ⟨hx,e ▸ hz⟩
    · rintro ⟨hx,hz⟩
      exact ⟨hx,⟨p,mem_singleton _,x,hz,rfl⟩⟩
  rw [←he,show (fun x : Point (n+1)=>p+x)=(fun x=>x+p) by funext x; exact add_comm p x,measure_preimage_add_right]

/-- Genuine affine contraction transports normalized volume of C to the
true half-cell. -/
theorem normalizedBody_halfCell (C : Set (Point (n+1))) (p : Point (n+1)) :
    Measure.map (fun x=>(1/2:ℝ) • (p+x)) (normalizedBody C)=normalizedBody (halfCell C p) := by
  let H : Point (n+1) ≃L[ℝ] Point (n+1) := ContinuousLinearEquiv.smulLeft (Units.mk0 (1/2:ℝ) (by norm_num))
  have hH (x : Point (n+1)) : H x=(1/2:ℝ) • x := rfl
  have hm : Measurable (fun x : Point (n+1)=>p+x) := (continuous_const.add continuous_id).measurable
  have he : (fun x : Point (n+1)=>(1/2:ℝ) • (p+x))=H ∘ (fun x=>p+x) := by funext x; exact (hH _).symm
  rw [he,←Measure.map_map H.continuous.measurable hm,normalizedBody_translate,normalizedBody_map]
  congr 1

/-- Actual first moment of the affine half-cell, with arbitrary compact
body, in any direction. -/
theorem halfCell_normalized_first {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (p a : Point (n+1)) :
    (∫ x,⟪a,x⟫_ℝ ∂normalizedBody (halfCell C p))=
      (⟪a,p⟫_ℝ+(∫ x,⟪a,x⟫_ℝ ∂normalizedBody C))/2 := by
  letI := normalizedBody_probability hC hpos
  have hm : Measurable (fun x : Point (n+1)=>(1/2:ℝ) • (p+x)) :=
    ((continuous_const_smul _).comp (continuous_const.add continuous_id)).measurable
  have hstrong : StronglyMeasurable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) := (continuous_const.inner continuous_id).stronglyMeasurable
  rw [←normalizedBody_halfCell,integral_map_of_stronglyMeasurable hm hstrong]
  simp_rw [real_inner_smul_right,inner_add_right]
  have hi : Integrable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) (normalizedBody C) := compact_normalized_integrable hC hpos _ (continuous_const.inner continuous_id)
  rw [integral_const_mul,integral_add (integrable_const _) hi,integral_const]
  simp
  ring

/-- Unnormalized first moment of a half-cell, retaining actual Lebesgue
volume and the exact 2^(−d) factor. -/
theorem halfCell_first {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (p a : Point (n+1)) :
    (∫ x in halfCell C p,⟪a,x⟫_ℝ) = ((1/2:ℝ)^(n+1))*volume.real C*
      ((⟪a,p⟫_ℝ+(∫ x,⟪a,x⟫_ℝ ∂normalizedBody C))/2) := by
  have h := halfCell_normalized_first hC hpos p a
  rw [normalizedBody,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul,halfCell_volume] at h
  have hc : 0<(1/2:ℝ)^(n+1)*volume.real C := mul_pos (by positivity) hpos
  exact (inv_mul_eq_iff_eq_mul₀ hc.ne').mp h

end AcuteSets
