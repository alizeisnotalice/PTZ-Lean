import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Topology

/-- The actual CDF of an atomless probability law is continuous; this
follows from its Stieltjes measure, whose singleton masses are its jumps. -/
theorem atomless_cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hs := (cdf μ).measure_singleton x
  rw [measure_cdf,measure_singleton] at hs
  have hnonneg : 0≤cdf μ x-leftLim (cdf μ) x := sub_nonneg.mpr ((cdf μ).mono.leftLim_le le_rfl)
  have hz : cdf μ x-leftLim (cdf μ) x=0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hs.symm) hnonneg
  apply ((cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim).mpr
  rw [(cdf μ).rightLim_eq]
  linarith

/-- Quantiles on a genuine bounded support, with clipping only outside
the open probability interval. -/
def boundedQuantile (F : ℝ→ℝ) (L R u : ℝ) : ℝ :=
  sInf {x | x∈Icc L R ∧ min 1 (max 0 u)≤F x}

theorem boundedQuantile_mem {F : ℝ→ℝ} (hF : Continuous F) {L R : ℝ}
    (hLR : L≤R) (hR : F R=1) (u : ℝ) :
    boundedQuantile F L R u∈Icc L R ∧ min 1 (max 0 u)≤F (boundedQuantile F L R u) := by
  let A : Set ℝ := {x | x∈Icc L R ∧ min 1 (max 0 u)≤F x}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const hF)
  have hne : A.Nonempty := ⟨R,⟨hLR,le_rfl⟩,by rw [hR]; exact min_le_left _ _⟩
  exact hA.sInf_mem hne

theorem boundedQuantile_mono {F : ℝ→ℝ} (hF : Continuous F) {L R : ℝ}
    (hLR : L≤R) (hR : F R=1) : Monotone (boundedQuantile F L R) := by
  intro u v huv
  have hv := boundedQuantile_mem hF hLR hR v
  apply csInf_le (show BddBelow {x | x∈Icc L R ∧ min 1 (max 0 u)≤F x} from ⟨L,fun _ hx=>hx.1.1⟩)
  exact ⟨hv.1,(min_le_min_left 1 (max_le_max_left 0 huv)).trans hv.2⟩

theorem boundedQuantile_le_iff {F : ℝ→ℝ} (hF : Continuous F) (hm : Monotone F)
    {L R : ℝ} (hLR : L≤R) (hL : F L=0) (hR : F R=1)
    {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (t : ℝ) :
    boundedQuantile F L R u≤t ↔ u≤F t := by
  have hq := boundedQuantile_mem hF hLR hR u
  rw [max_eq_right hu.1.le,min_eq_right hu.2.le] at hq
  constructor
  · intro ht
    exact hq.2.trans (hm ht)
  · intro ht
    have hLt : L≤t := by
      by_contra! h
      have hf := hm h.le
      rw [hL] at hf
      linarith [hu.1]
    by_cases hRt : t≤R
    · apply csInf_le (show BddBelow {x | x∈Icc L R ∧ min 1 (max 0 u)≤F x} from ⟨L,fun _ hx=>hx.1.1⟩)
      exact ⟨⟨hLt,hRt⟩,by rw [max_eq_right hu.1.le,min_eq_right hu.2.le];exact ht⟩
    · exact hq.1.2.trans (le_of_not_ge hRt)

/-- No atomless probability levels are skipped, including possible
flat intervals of the increasing CDF. -/
theorem boundedQuantile_level {F : ℝ→ℝ} (hF : Continuous F) (hm : Monotone F)
    {L R : ℝ} (hLR : L≤R) (hL : F L=0) (hR : F R=1)
    {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) : F (boundedQuantile F L R u)=u := by
  have hq := boundedQuantile_mem hF hLR hR u
  rw [max_eq_right hu.1.le,min_eq_right hu.2.le] at hq
  have hu' : u∈Icc (F L) (F (boundedQuantile F L R u)) := by rw [hL]; exact ⟨hu.1.le,hq.2⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hq.1.1 hF.continuousOn hu'
  have hqle := (boundedQuantile_le_iff hF hm hLR hL hR hu x).mpr he.ge
  exact le_antisymm ((hm hqle).trans he.le) hq.2

/-- The quantile law is the actual full probability law, not a numerical
sampling statement. Its CDF identity is proved on every real threshold. -/
theorem boundedQuantile_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    {L R : ℝ} (hLR : L≤R) (hL : cdf μ L=0) (hR : cdf μ R=1) :
    Measure.map (boundedQuantile (cdf μ) L R) ((volume : Measure ℝ).restrict (Ioo 0 1))=μ := by
  let Q := boundedQuantile (cdf μ) L R
  have hF := atomless_cdf_continuous μ
  have hm := boundedQuantile_mono hF hLR hR
  have hQ : Measurable Q := hm.measurable
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by simp⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hQ measurableSet_Iic,Measure.restrict_apply (hQ measurableSet_Iic),←ofReal_cdf]
  have he : Q ⁻¹' Iic t∩Ioo 0 1=Iic (cdf μ t)∩Ioo 0 1 := by
    ext u; constructor
    · rintro ⟨hu,hu1⟩
      exact ⟨(boundedQuantile_le_iff hF (monotone_cdf μ) hLR hL hR hu1 t).mp hu,hu1⟩
    · rintro ⟨hu,hu1⟩
      exact ⟨(boundedQuantile_le_iff hF (monotone_cdf μ) hLR hL hR hu1 t).mpr hu,hu1⟩
  rw [he]
  rcases eq_or_lt_of_le (cdf_le_one μ t) with ht|ht
  · have he' : Iic (cdf μ t)∩Ioo 0 1=Ioo (0:ℝ) 1 := by
      rw [ht,inter_eq_right.mpr (fun x hx=>hx.2.le)]
    rw [he',ht,Real.volume_Ioo,sub_zero]
  · have he' : Iic (cdf μ t)∩Ioo 0 1=Ioc 0 (cdf μ t) := by
      ext u;constructor
      · rintro ⟨hu,hu1⟩;exact ⟨hu1.1,hu⟩
      · rintro ⟨hu,hu1⟩;exact ⟨hu1,hu,hu1.trans_lt ht⟩
    rw [he',Real.volume_Ioc,sub_zero]

end AcuteSets
