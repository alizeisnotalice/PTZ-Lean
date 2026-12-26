import AcuteSets.ActualQuantile
import AcuteSets.AbsoluteMoment
import AcuteSets.CapComparison

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

def directionLaw (C : Set (Point (n+1))) (a : Point (n+1)) : Measure ℝ :=
  Measure.map (fun x=>⟪a,x⟫_ℝ) (normalizedBody C)

theorem directionLaw_probability {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (a : Point (n+1)) : IsProbabilityMeasure (directionLaw C a) := by
  letI := normalizedBody_probability hC hpos
  exact isProbabilityMeasure_map (continuous_const.inner continuous_id).measurable.aemeasurable

theorem directionLaw_noAtoms {C : Set (Point (n+1))} (hC : MeasurableSet C)
    {a : Point (n+1)} (ha : ‖a‖=1) : NoAtoms (directionLaw C a) := by
  obtain ⟨B,hB,h⟩ := directional_marginal_law ha hC
  change Measure.map (fun x=>⟪a,x⟫_ℝ) (normalizedBody C)=_ at h
  rw [directionLaw,h]
  infer_instance

/-- Every true height CDF equals normalized volume of the actual closed
lower cap. It is atomless by the true slice density, not by an assumption
on a selected finite set of heights. -/
theorem directionCDF_eq {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (a : Point (n+1)) (t : ℝ) :
    cdf (directionLaw C a) t=(volume.real C)⁻¹*volume.real (C∩{x | ⟪a,x⟫_ℝ≤t}) := by
  letI := directionLaw_probability hC hpos a
  have hmeas : Measurable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  rw [cdf_eq_real,directionLaw,measureReal_def,Measure.map_apply hmeas measurableSet_Iic,
    normalizedBody,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hmeas measurableSet_Iic),ENNReal.toReal_mul,ENNReal.toReal_inv,←measureReal_def,←measureReal_def]
  rw [inter_comm]
  rfl

/-- Actual finite-height support bounds for normalized volume of an
arbitrary compact cell family or convex body. -/
theorem directionCDF_endpoints {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (a : Point (n+1)) :
    ∃ L R : ℝ, L≤R ∧ cdf (directionLaw C a) L=0 ∧ cdf (directionLaw C a) R=1 := by
  have h := hC.image (continuous_const.inner continuous_id : Continuous (fun x : Point (n+1)=>⟪a,x⟫_ℝ))
  obtain ⟨l,hl⟩ := h.bddBelow
  obtain ⟨r,hr⟩ := h.bddAbove
  let L := min l r-1
  let R := max l r+1
  have hLR : L≤R := by dsimp [L,R]; linarith [min_le_left l r,le_max_left l r]
  have hL : C∩{x | ⟪a,x⟫_ℝ≤L}=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hxL⟩
    have ht := hl (mem_image_of_mem (fun x : Point (n+1)=>⟪a,x⟫_ℝ) hx)
    change l≤⟪a,x⟫_ℝ at ht
    change ⟪a,x⟫_ℝ≤min l r-1 at hxL
    linarith [min_le_left l r]
  have hR : C∩{x | ⟪a,x⟫_ℝ≤R}=C := by
    apply inter_eq_left.mpr
    intro x hx
    have ht := hr (mem_image_of_mem (fun x : Point (n+1)=>⟪a,x⟫_ℝ) hx)
    change ⟪a,x⟫_ℝ≤r at ht
    change ⟪a,x⟫_ℝ≤max l r+1
    linarith [le_max_right l r]
  refine ⟨L,R,hLR,?_,?_⟩
  · rw [directionCDF_eq hC hpos,hL,measureReal_empty,mul_zero]
  · rw [directionCDF_eq hC hpos,hR,inv_mul_cancel₀ hpos.ne']

/-- Literal pushed-forward quantile law and lower-cap volumes for the
actual compact body. All real levels in (0,1) are represented. -/
theorem directional_quantile_representation {C : Set (Point (n+1))}
    (hC : IsCompact C) (hpos : 0<volume.real C) {a : Point (n+1)} (ha : ‖a‖=1) :
    ∃ Q : ℝ→ℝ, Monotone Q ∧
      Measure.map Q ((volume : Measure ℝ).restrict (Ioo 0 1))=directionLaw C a ∧
      (∀ u∈Ioo (0:ℝ) 1, volume.real (C∩{x | ⟪a,x⟫_ℝ≤Q u})=u*volume.real C) ∧
      (∀ u∈Ioo (0:ℝ) 1, ∀ t, u*volume.real C≤volume.real (C∩{x | ⟪a,x⟫_ℝ≤t}) → Q u≤t) ∧
      ∃ L R : ℝ, ∀ u, Q u∈Icc L R := by
  let μ := directionLaw C a
  letI := directionLaw_probability hC hpos a
  letI := directionLaw_noAtoms hC.measurableSet ha
  obtain ⟨L,R,hLR,hL,hR⟩ := directionCDF_endpoints hC hpos a
  have hcont := atomless_cdf_continuous μ
  let Q := boundedQuantile (cdf μ) L R
  refine ⟨Q,boundedQuantile_mono hcont hLR hR,boundedQuantile_law μ hLR hL hR,?_,?_,L,R,?_⟩
  · intro u hu
    have h := boundedQuantile_level hcont (monotone_cdf μ) hLR hL hR hu
    rw [show cdf μ (Q u)=_ from directionCDF_eq hC hpos a (Q u)] at h
    -- Normalize and cancel without an assumed probability mass.
    have ht := congrArg (fun v : ℝ => volume.real C*v) h
    change volume.real C*((volume.real C)⁻¹*volume.real (C∩{x | ⟪a,x⟫_ℝ≤Q u}))=volume.real C*u at ht
    rw [←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul] at ht
    simpa [mul_comm] using ht
  · intro u hu t ht
    apply (boundedQuantile_le_iff hcont (monotone_cdf μ) hLR hL hR hu t).mpr
    rw [show cdf μ t=_ from directionCDF_eq hC hpos a t]
    have hh := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hpos.le)
    rwa [show (volume.real C)⁻¹*(u*volume.real C)=u by field_simp [hpos.ne']] at hh
  · intro u
    exact (boundedQuantile_mem hcont hLR hR u).1

/-- Ordinary integrals of every strongly measurable scalar function are
transported by the true quantile representation. -/
theorem directional_quantile_integral {C : Set (Point (n+1))} {a : Point (n+1)}
    {Q : ℝ→ℝ} (hQ : Monotone Q)
    (hLaw : Measure.map Q ((volume : Measure ℝ).restrict (Ioo 0 1))=directionLaw C a)
    (f : ℝ→ℝ) (hf : StronglyMeasurable f) :
    (∫ u in Ioo 0 1,f (Q u))=∫ x,f (⟪a,x⟫_ℝ) ∂normalizedBody C := by
  have hmeas : Measurable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  rw [←integral_map_of_stronglyMeasurable hQ.measurable hf,hLaw,directionLaw,
    integral_map_of_stronglyMeasurable hmeas hf]

end AcuteSets
