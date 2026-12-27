import Caloric.ActualJWLogEnergy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! Actual positive logarithmic capacity of a compact unit segment.
Consequently every bounded planar open domain has a compact
positive-capacity subset of its complement, as required by the
classical Jones–Wolff theorem. The probability is the genuine
length-one restricted Lebesgue measure on the segment, not an
assumed equilibrium measure. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real

def jwSegment (a : ℝ) : Set ℂ :=
  (fun t : ℝ=>((a+t:ℝ):ℂ)) '' Icc 0 1

def jwSegmentMeasure (a : ℝ) : Measure ℂ :=
  Measure.map (fun t : ℝ=>((a+t:ℝ):ℂ)) (volume.restrict (Icc (0:ℝ) 1))

theorem jwSegment_map_continuous (a : ℝ) :
    Continuous (fun t : ℝ=>((a+t:ℝ):ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_const.add continuous_id)

theorem jwSegment_compact (a : ℝ) : IsCompact (jwSegment a) :=
  isCompact_Icc.image (jwSegment_map_continuous a)

theorem jwSegment_diameter_one (a : ℝ) :
    ∀ x∈jwSegment a,∀ y∈jwSegment a,dist x y≤1 := by
  rintro x ⟨t,ht,rfl⟩ y ⟨u,hu,rfl⟩
  change dist ((a+t:ℝ):ℂ) ((a+u:ℝ):ℂ)≤1
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq]
  apply abs_le.mpr
  constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]

instance jwSegmentMeasure_probability (a : ℝ) : IsProbabilityMeasure (jwSegmentMeasure a) := by
  constructor
  rw [jwSegmentMeasure,Measure.map_apply (jwSegment_map_continuous a).measurable
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

theorem jwSegmentMeasure_full (a : ℝ) :
    jwSegmentMeasure a (jwSegment a)ᶜ=0 := by
  rw [jwSegmentMeasure,Measure.map_apply (jwSegment_map_continuous a).measurable
    (jwSegment_compact a).measurableSet.compl,
    Measure.restrict_apply ((jwSegment_compact a).measurableSet.compl.preimage
      (jwSegment_map_continuous a).measurable)]
  have he : ((fun t : ℝ=>((a+t:ℝ):ℂ)) ⁻¹' (jwSegment a)ᶜ)∩Icc 0 1=∅ := by
    ext t
    simp only [mem_inter_iff,mem_preimage,Set.mem_empty_iff_false,iff_false]
    rintro ⟨ht,hIcc⟩
    exact ht (mem_image_of_mem _ hIcc)
  rw [he,measure_empty]

theorem jwSegmentMeasure_ball_growth (a : ℝ) (z : ℂ) (r : ℝ) (hr : 0<r) :
    jwSegmentMeasure a (ball z r)≤ENNReal.ofReal (2*r^((1:ℝ))) := by
  rw [Real.rpow_one,jwSegmentMeasure,Measure.map_apply (jwSegment_map_continuous a).measurable
    measurableSet_ball]
  have hsub : (fun t : ℝ=>((a+t:ℝ):ℂ)) ⁻¹' ball z r⊆Ioo (z.re-a-r) (z.re-a+r) := by
    intro t ht
    have hn : ‖((a+t:ℝ):ℂ)-z‖<r := by simpa [mem_ball,dist_eq_norm] using ht
    have h := (Complex.abs_re_le_norm (((a+t:ℝ):ℂ)-z)).trans_lt hn
    rw [Complex.sub_re,Complex.ofReal_re,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  calc
    _≤(volume : Measure ℝ) ((fun t : ℝ=>((a+t:ℝ):ℂ)) ⁻¹' ball z r) :=
      Measure.restrict_le_self _
    _≤volume (Ioo (z.re-a-r) (z.re-a+r)) := measure_mono hsub
    _=_ := by rw [Real.volume_Ioo];congr 1;ring

theorem jwSegment_positive_capacity (a : ℝ) :
    0<jwLogCapacity (jwSegment a) := by
  apply (Real.exp_pos (-(Real.log 2+1)/(1:ℝ))).trans_le
  exact jwLogCapacity_lower_of_growth (jwSegment a) (jwSegmentMeasure a)
    (jwSegmentMeasure_full a) (by norm_num) (by norm_num)
    (jwSegmentMeasure_ball_growth a)

/-- The original JW positive-capacity-complement premise, at least
one explicitly constructed compact subset of diameter one on which
the normalized logarithmic kernel is the usual kernel. This is the
requisite positivity, not the analytic Dirichlet or Green-function
theory that will use it. -/
theorem bounded_planar_complement_positive_capacity_witness {D : Set ℂ}
    (hD : Bornology.IsBounded D) :
    ∃ K⊆Dᶜ,IsCompact K ∧
      (∀ x∈K,∀ y∈K,dist x y≤1) ∧ 0<jwLogCapacity K := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0:ℂ)).mp hD
  let a:=max R 0+1
  refine ⟨jwSegment a,?_,jwSegment_compact a,jwSegment_diameter_one a,
    jwSegment_positive_capacity a⟩
  rintro _ ⟨t,ht,rfl⟩
  intro h
  have hn : ‖((a+t:ℝ):ℂ)‖<R := by simpa [mem_ball,dist_zero_right] using hR h
  have hnon:0≤a+t:=by unfold a;linarith [le_max_right R (0:ℝ),ht.1]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon] at hn
  have hRa : R<a := by unfold a;linarith [le_max_left R (0:ℝ)]
  linarith [ht.1]

#print axioms jwSegment_positive_capacity
#print axioms bounded_planar_complement_positive_capacity_witness
end Caloric.Actual
