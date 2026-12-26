import AcuteSets.LogSquareMoment

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

def absDirectionLaw (C : Set (Point (n+1))) (a : Point (n+1)) (c : ℝ) : Measure ℝ :=
  Measure.map (fun x=>|⟪a,x⟫_ℝ-c|) (normalizedBody C)

theorem absDirectionLaw_probability {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (a : Point (n+1)) (c : ℝ) : IsProbabilityMeasure (absDirectionLaw C a c) := by
  letI := normalizedBody_probability hC hpos
  exact isProbabilityMeasure_map ((continuous_const.inner continuous_id).sub continuous_const).abs.measurable.aemeasurable

theorem absDirectionLaw_noAtoms {C : Set (Point (n+1))} (hC : MeasurableSet C)
    {a : Point (n+1)} (ha : ‖a‖=1) (c : ℝ) : NoAtoms (absDirectionLaw C a c) := by
  letI := directionLaw_noAtoms hC ha
  have hm : Measurable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  have hmc : Measurable (fun t : ℝ=>|t-c|) := (continuous_id.sub continuous_const).abs.measurable
  have hmap : absDirectionLaw C a c=Measure.map (fun t : ℝ=>|t-c|) (directionLaw C a) := by
    rw [directionLaw,Measure.map_map hmc hm]
    rfl
  refine ⟨fun u=>?_⟩
  rw [hmap,Measure.map_apply hmc (measurableSet_singleton u)]
  apply measure_mono_null (t:= ({c+u}:Set ℝ)∪{c-u})
  · intro x hx
    change |x-c|=u at hx
    by_cases h : 0≤x-c
    · rw [abs_of_nonneg h] at hx
      exact Or.inl (by change x=c+u; linarith)
    · rw [abs_of_nonpos (le_of_not_ge h)] at hx
      exact Or.inr (by change x=c-u; linarith)
  · exact measure_union_null (measure_singleton _) (measure_singleton _)

/-- The CDF of the absolute centered height is the normalized volume of
the genuine centered slab, at every real height including endpoints. -/
theorem absDirectionCDF_eq {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (a : Point (n+1)) (c t : ℝ) :
    cdf (absDirectionLaw C a c) t=(volume.real C)⁻¹*volume.real (C∩{x | |⟪a,x⟫_ℝ-c|≤t}) := by
  letI := absDirectionLaw_probability hC hpos a c
  have hm : Measurable (fun x : Point (n+1)=>|⟪a,x⟫_ℝ-c|) := ((continuous_const.inner continuous_id).sub continuous_const).abs.measurable
  rw [cdf_eq_real,absDirectionLaw,measureReal_def,Measure.map_apply hm measurableSet_Iic,
    normalizedBody,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hm measurableSet_Iic),
    ENNReal.toReal_mul,ENNReal.toReal_inv,←measureReal_def,←measureReal_def,inter_comm]
  rfl

theorem absDirectionCDF_zero {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) {a : Point (n+1)} (ha : ‖a‖=1) (c : ℝ) : cdf (absDirectionLaw C a c) 0=0 := by
  let μ := absDirectionLaw C a c
  letI := absDirectionLaw_probability hC hpos a c
  letI := absDirectionLaw_noAtoms hC.measurableSet ha c
  have hm : Measurable (fun x : Point (n+1)=>|⟪a,x⟫_ℝ-c|) := ((continuous_const.inner continuous_id).sub continuous_const).abs.measurable
  have h : μ (Iic 0)=μ {0} := by
    unfold μ absDirectionLaw
    rw [Measure.map_apply hm measurableSet_Iic,Measure.map_apply hm (measurableSet_singleton (0:ℝ))]
    congr 1
    ext x; simp only [mem_preimage,mem_Iic,mem_singleton_iff]
    exact ⟨fun h=>le_antisymm h (abs_nonneg _),fun h=>h.le⟩
  change cdf μ 0=0
  rw [cdf_eq_real,measureReal_def,h,measure_singleton,ENNReal.toReal_zero]

theorem absDirectionCDF_endpoint {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (a : Point (n+1)) (c : ℝ) :
    ∃ R : ℝ, 0<R ∧ cdf (absDirectionLaw C a c) R=1 := by
  have h := hC.image (((continuous_const.inner continuous_id).sub continuous_const).abs : Continuous (fun x : Point (n+1)=>|⟪a,x⟫_ℝ-c|))
  obtain ⟨r,hr⟩ := h.bddAbove
  let R := max 0 r+1
  have hRpos : 0<R := by dsimp [R]; linarith [le_max_left 0 r]
  have hR : C∩{x | |⟪a,x⟫_ℝ-c|≤R}=C := by
    apply inter_eq_left.mpr
    intro x hx
    have ht := hr (mem_image_of_mem (fun x : Point (n+1)=>|⟪a,x⟫_ℝ-c|) hx)
    change |⟪a,x⟫_ℝ-c|≤r at ht
    change |⟪a,x⟫_ℝ-c|≤max 0 r+1
    linarith [le_max_right 0 r]
  exact ⟨R,hRpos,by rw [absDirectionCDF_eq hC hpos,hR,inv_mul_cancel₀ hpos.ne']⟩

/-- A genuine absolute centered height quantile of the actual body. All
levels, exact slab masses, law, positivity and comparisons are derived. -/
theorem abs_directional_quantile {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) {a : Point (n+1)} (ha : ‖a‖=1) (c : ℝ) :
    ∃ Q : ℝ→ℝ, Monotone Q ∧
      Measure.map Q ((volume : Measure ℝ).restrict (Ioo 0 1))=absDirectionLaw C a c ∧
      (∀ u∈Ioo (0:ℝ) 1,cdf (absDirectionLaw C a c) (Q u)=u) ∧
      (∀ u∈Ioo (0:ℝ) 1, volume.real (C∩{x | |⟪a,x⟫_ℝ-c|≤Q u})=u*volume.real C) ∧
      (∀ u∈Ioo (0:ℝ) 1, ∀ t, u*volume.real C≤volume.real (C∩{x | |⟪a,x⟫_ℝ-c|≤t}) → Q u≤t) ∧
      (∀ u∈Ioo (0:ℝ) 1,0<Q u) ∧
      ∃ R : ℝ, 0<R ∧ ∀ u,Q u∈Icc 0 R := by
  let μ := absDirectionLaw C a c
  letI := absDirectionLaw_probability hC hpos a c
  letI := absDirectionLaw_noAtoms hC.measurableSet ha c
  have hL := absDirectionCDF_zero hC hpos ha c
  obtain ⟨R,hRpos,hR⟩ := absDirectionCDF_endpoint hC hpos a c
  have hcont := atomless_cdf_continuous μ
  let Q := boundedQuantile (cdf μ) 0 R
  have hlevel (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) := boundedQuantile_level hcont (monotone_cdf μ) hRpos.le hL hR hu
  refine ⟨Q,boundedQuantile_mono hcont hRpos.le hR,boundedQuantile_law μ hRpos.le hL hR,hlevel,?_,?_,?_,R,hRpos,?_⟩
  · intro u hu
    have hh := hlevel u hu
    rw [show cdf μ (Q u)=_ from absDirectionCDF_eq hC hpos a c (Q u)] at hh
    have ht := congrArg (fun t : ℝ=>volume.real C*t) hh
    change volume.real C*((volume.real C)⁻¹*volume.real (C∩{x | |⟪a,x⟫_ℝ-c|≤Q u}))=volume.real C*u at ht
    rw [←mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul] at ht
    simpa [mul_comm] using ht
  · intro u hu t ht
    apply (boundedQuantile_le_iff hcont (monotone_cdf μ) hRpos.le hL hR hu t).mpr
    rw [show cdf μ t=_ from absDirectionCDF_eq hC hpos a c t]
    have hh := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hpos.le)
    rwa [show (volume.real C)⁻¹*(u*volume.real C)=u by field_simp [hpos.ne']] at hh
  · intro u hu
    have hq := (boundedQuantile_mem hcont hRpos.le hR u).1.1
    apply lt_of_le_of_ne hq
    intro h
    have hl := hlevel u hu
    change cdf μ (Q u)=u at hl
    change 0=Q u at h
    rw [←h,hL] at hl
    exact hu.1.ne' hl.symm
  · intro u
    exact (boundedQuantile_mem hcont hRpos.le hR u).1

/-- Actual quantile integral law for arbitrary strongly measurable tests,
including the squared absolute projection. -/
theorem abs_quantile_integral {C : Set (Point (n+1))} {a : Point (n+1)} {c : ℝ}
    {Q : ℝ→ℝ} (hQ : Monotone Q)
    (hLaw : Measure.map Q ((volume : Measure ℝ).restrict (Ioo 0 1))=absDirectionLaw C a c)
    (f : ℝ→ℝ) (hf : StronglyMeasurable f) :
    (∫ u in Ioo 0 1,f (Q u))=∫ x,f (|⟪a,x⟫_ℝ-c|) ∂normalizedBody C := by
  have hm : Measurable (fun x : Point (n+1)=>|⟪a,x⟫_ℝ-c|) := ((continuous_const.inner continuous_id).sub continuous_const).abs.measurable
  rw [←integral_map_of_stronglyMeasurable hQ.measurable hf,hLaw,absDirectionLaw,
    integral_map_of_stronglyMeasurable hm hf]

end AcuteSets
