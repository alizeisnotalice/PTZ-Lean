import AcuteSets.CellMoments

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise
variable {n : ℕ}

def positiveHalf (C : Set (Point (n+1))) (a : Point (n+1)) := C∩{x | 0≤⟪a,x⟫_ℝ}
def negativeHalf (C : Set (Point (n+1))) (a : Point (n+1)) := C∩{x | ⟪a,x⟫_ℝ≤0}

theorem positiveHalf_compact {C : Set (Point (n+1))} (hC : IsCompact C) (a : Point (n+1)) :
    IsCompact (positiveHalf C a) := hC.inter_right (isClosed_le continuous_const (continuous_const.inner continuous_id))

theorem negativeHalf_compact {C : Set (Point (n+1))} (hC : IsCompact C) (a : Point (n+1)) :
    IsCompact (negativeHalf C a) := hC.inter_right (isClosed_le (continuous_const.inner continuous_id) continuous_const)

theorem halfBody_union (C : Set (Point (n+1))) (a : Point (n+1)) : positiveHalf C a∪negativeHalf C a=C := by
  ext x; simp only [positiveHalf,negativeHalf,mem_union,mem_inter_iff,mem_setOf_eq]
  exact ⟨fun h=>h.elim And.left And.left,fun h=>(le_total 0 ⟪a,x⟫_ℝ).elim (fun h0=>Or.inl ⟨h,h0⟩) (fun h0=>Or.inr ⟨h,h0⟩)⟩

theorem halfBody_reflect {C : Set (Point (n+1))} (hsym : -C=C) (a : Point (n+1)) :
    -(positiveHalf C a)=negativeHalf C a := by
  ext x; constructor
  · intro hx
    have hh : -x∈positiveHalf C a := by simpa using hx
    have hxC : x∈C := by rw [←hsym]; simpa using hh.1
    have hs : 0≤⟪a,-x⟫_ℝ := hh.2
    rw [inner_neg_right] at hs
    exact ⟨hxC,neg_nonneg.mp hs⟩
  · intro hx
    have hxC : -x∈C := by rw [←hsym]; simpa using hx.1
    have hs : ⟪a,x⟫_ℝ≤0 := hx.2
    have hp : -x∈positiveHalf C a := ⟨hxC,by change 0≤⟪a,-x⟫_ℝ; rw [inner_neg_right]; exact neg_nonneg.mpr hs⟩
    simpa using hp

/-- The shared mid-hyperplane is genuinely Lebesgue-null by absolute
continuity of the actual one-dimensional marginal. -/
theorem halfBody_inter_null {C : Set (Point (n+1))} (hC : IsCompact C)
    {a : Point (n+1)} (ha : ‖a‖=1) : volume (positiveHalf C a∩negativeHalf C a)=0 := by
  letI := directionLaw_noAtoms hC.measurableSet ha
  have h := measure_singleton (μ:=directionLaw C a) (0:ℝ)
  have hm : Measurable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
  rw [directionLaw,Measure.map_apply hm (measurableSet_singleton (0:ℝ)),normalizedBody,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hm (measurableSet_singleton (0:ℝ)))] at h
  have he : (fun x : Point (n+1)=>⟪a,x⟫_ℝ) ⁻¹' {0}∩C=positiveHalf C a∩negativeHalf C a := by
    ext x; simp only [positiveHalf,negativeHalf,mem_preimage,mem_singleton_iff,mem_inter_iff,mem_setOf_eq]
    constructor
    · rintro ⟨hx,hxC⟩; exact ⟨⟨hxC,hx.ge⟩,hxC,hx.le⟩
    · rintro ⟨⟨hxC,h1⟩,_,h2⟩; exact ⟨le_antisymm h2 h1,hxC⟩
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr hC.measure_ne_top)

/-- True inward/outward halves each have exactly half of the symmetric
body volume. -/
theorem halfBody_volume {C : Set (Point (n+1))} (hC : IsCompact C) (hsym : -C=C)
    {a : Point (n+1)} (ha : ‖a‖=1) :
    volume.real (positiveHalf C a)=volume.real C/2 ∧ volume.real (negativeHalf C a)=volume.real C/2 := by
  have h := measureReal_union₀ (negativeHalf_compact hC a).measurableSet.nullMeasurableSet
    (halfBody_inter_null hC ha : AEDisjoint volume (positiveHalf C a) (negativeHalf C a))
    (positiveHalf_compact hC a).measure_ne_top (negativeHalf_compact hC a).measure_ne_top
  rw [halfBody_union] at h
  have he : volume.real (positiveHalf C a)=volume.real (negativeHalf C a) := by
    rw [←halfBody_reflect hsym,measureReal_def,measureReal_def,volume_reflect]
  constructor <;> linarith

/-- Set integral over the positive half equals integral of the positive
part over the whole actual body. -/
theorem positiveHalf_integral (C : Set (Point (n+1))) (a : Point (n+1)) :
    (∫ x in positiveHalf C a,⟪a,x⟫_ℝ) = ∫ x in C,max (⟪a,x⟫_ℝ) 0 := by
  let P : Set (Point (n+1)) := {x | 0≤⟪a,x⟫_ℝ}
  have hm : MeasurableSet P := measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable
  have he : P∩C=positiveHalf C a := inter_comm _ _
  rw [←he,←Measure.restrict_restrict hm,←integral_indicator hm]
  congr 1
  funext x
  by_cases h : x∈P
  · rw [indicator_of_mem h,max_eq_left h]
  · rw [indicator_of_notMem h,max_eq_right (le_of_not_ge h)]

/-- The negative half first moment is minus the whole-body negative
part, with no omission of mid-plane mass in the identity. -/
theorem negativeHalf_integral (C : Set (Point (n+1))) (a : Point (n+1)) :
    (∫ x in negativeHalf C a,⟪a,x⟫_ℝ) = -(∫ x in C,max (-⟪a,x⟫_ℝ) 0) := by
  have he : negativeHalf C a=positiveHalf C (-a) := by ext x; simp [negativeHalf,positiveHalf,inner_neg_left]
  rw [he]
  have h := positiveHalf_integral C (-a)
  simp only [inner_neg_left,integral_neg] at h
  linarith

/-- The actual first moments of the two genuine half-body probability
laws equal ± the original absolute moment, in a mean-zero body. -/
theorem halfBody_normalized_first {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (hsym : -C=C) {a : Point (n+1)} (ha : ‖a‖=1) :
    (∫ x,⟪a,x⟫_ℝ ∂normalizedBody (positiveHalf C a))=(∫ x,|⟪a,x⟫_ℝ| ∂normalizedBody C) ∧
    (∫ x,⟪a,x⟫_ℝ ∂normalizedBody (negativeHalf C a))=-(∫ x,|⟪a,x⟫_ℝ| ∂normalizedBody C) := by
  have hv := halfBody_volume hC hsym ha
  have hm := normalizedBody_mean_zero hsym a
  have hmn := normalizedBody_mean_zero hsym (-a)
  have hn := compact_negpart_integral hC hpos a hm
  have hp := compact_negpart_integral hC hpos (-a) hmn
  simp only [inner_neg_left,neg_neg,abs_neg] at hp
  simp only [normalizedBody,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul] at hp hn ⊢
  rw [hv.1,hv.2,positiveHalf_integral,negativeHalf_integral]
  constructor
  · rw [show (volume.real C/2)⁻¹=2*(volume.real C)⁻¹ by field_simp [hpos.ne']]
    linarith [hp]
  · rw [show (volume.real C/2)⁻¹=2*(volume.real C)⁻¹ by field_simp [hpos.ne']]
    linarith [hn]

end AcuteSets
