import Caloric.ActualParabolic
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Literal upper and lower Hausdorff dimensions of measures in the
paper. Core null-set and countable carrier bridges. Draft. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory Filter

section Generic
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Infimum over all genuine full Borel carriers. -/
def upperMeasureDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ E : Set X,⨅ (_ : MeasurableSet E) (_ : μ Eᶜ=0), dimH E

/-- Infimum over every Borel subset of positive original measure. -/
def lowerMeasureDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ E : Set X,⨅ (_ : MeasurableSet E) (_ : 0<μ E), dimH E

theorem upperMeasureDim_le_carrier (μ : Measure X) {E : Set X}
    (hE : MeasurableSet E) (hfull : μ Eᶜ=0) :
    upperMeasureDim μ≤dimH E := by
  unfold upperMeasureDim
  exact iInf_le_of_le E (iInf_le_of_le hE (iInf_le _ hfull))

theorem lowerMeasureDim_le_positive (μ : Measure X) {E : Set X}
    (hE : MeasurableSet E) (hpos : 0<μ E) :
    lowerMeasureDim μ≤dimH E := by
  unfold lowerMeasureDim
  exact iInf_le_of_le E (iInf_le_of_le hE (iInf_le _ hpos))

theorem le_upperMeasureDim_iff (μ : Measure X) (d : ℝ≥0∞) :
    d≤upperMeasureDim μ ↔ ∀ E : Set X,MeasurableSet E→μ Eᶜ=0→d≤dimH E := by
  simp only [upperMeasureDim,le_iInf_iff]

theorem le_lowerMeasureDim_iff (μ : Measure X) (d : ℝ≥0∞) :
    d≤lowerMeasureDim μ ↔ ∀ E : Set X,MeasurableSet E→0<μ E→d≤dimH E := by
  simp only [lowerMeasureDim,le_iInf_iff]

theorem upperDim_mono_absolutelyContinuous {μ ν : Measure X} (h : ν≪μ) :
    upperMeasureDim ν≤upperMeasureDim μ := by
  apply (le_upperMeasureDim_iff μ _).2
  intro E hE hfull
  exact upperMeasureDim_le_carrier _ hE (h hfull)

theorem lowerDim_anti_absolutelyContinuous {μ ν : Measure X} (h : ν≪μ) :
    lowerMeasureDim μ≤lowerMeasureDim ν := by
  apply (le_lowerMeasureDim_iff ν _).2
  intro E hE hpos
  have hm : 0<μ E := by
    by_contra! hh
    exact hpos.ne' (h (le_antisymm hh zero_le))
  exact lowerMeasureDim_le_positive _ hE hm

theorem upperDim_null_equiv {μ ν : Measure X} (h₁ : ν≪μ) (h₂ : μ≪ν) :
    upperMeasureDim μ=upperMeasureDim ν :=
  le_antisymm (upperDim_mono_absolutelyContinuous h₂)
    (upperDim_mono_absolutelyContinuous h₁)

theorem lowerDim_null_equiv {μ ν : Measure X} (h₁ : ν≪μ) (h₂ : μ≪ν) :
    lowerMeasureDim μ=lowerMeasureDim ν :=
  le_antisymm (lowerDim_anti_absolutelyContinuous h₁)
    (lowerDim_anti_absolutelyContinuous h₂)

theorem positive_smul_null_iff {μ : Measure X} {c : ℝ≥0∞} (hc : c≠0)
    (E : Set X) : (c • μ) E=0 ↔ μ E=0 := by
  rw [smul_apply,smul_eq_mul,mul_eq_zero]
  simp [hc]

theorem upperDim_positive_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c≠0) :
    upperMeasureDim (c • μ)=upperMeasureDim μ := by
  apply upperDim_null_equiv
  · intro E hE
    exact (positive_smul_null_iff hc E).1 hE
  · intro E hE
    exact (positive_smul_null_iff hc E).2 hE

theorem lowerDim_positive_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c≠0) :
    lowerMeasureDim (c • μ)=lowerMeasureDim μ := by
  apply lowerDim_null_equiv
  · intro E hE
    exact (positive_smul_null_iff hc E).1 hE
  · intro E hE
    exact (positive_smul_null_iff hc E).2 hE

theorem upperDim_restrict_le (μ : Measure X) (E : Set X) :
    upperMeasureDim (μ.restrict E)≤upperMeasureDim μ :=
  upperDim_mono_absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous

theorem lowerDim_restrict_ge (μ : Measure X) (E : Set X) :
    lowerMeasureDim μ≤lowerMeasureDim (μ.restrict E) :=
  lowerDim_anti_absolutelyContinuous Measure.restrict_le_self.absolutelyContinuous

/-- Actual absolute continuity w.r.t. Hausdorff measure gives the
lower dimension of every positive Borel part. -/
theorem lowerDim_of_AC_hausdorff {μ : Measure X} {d : ℝ≥0}
    (h : μ≪μH[(d:ℝ)]) : (d:ℝ≥0∞)≤lowerMeasureDim μ := by
  apply (le_lowerMeasureDim_iff μ _).2
  intro E hE hpos
  by_contra! hD
  have hz := measure_zero_of_dimH_lt h hD
  exact hpos.ne' hz

/-- Every full carrier is positive for a nonzero measure. -/
theorem lowerDim_le_upperDim {μ : Measure X} (hμ : μ≠0) :
    lowerMeasureDim μ≤upperMeasureDim μ := by
  apply (le_upperMeasureDim_iff μ _).2
  intro E hE hfull
  have hpos : 0<μ E := by
    by_contra! hh
    have hz : μ E=0 := le_antisymm hh zero_le
    have hu : μ univ=0 := by
      rw [←union_compl_self E,measure_union disjoint_compl_right hE.compl,hz,hfull,add_zero]
    exact hμ (Measure.measure_univ_eq_zero.mp hu)
  exact lowerMeasureDim_le_positive _ hE hpos

/-- Countably many actual full carriers with bounded Hausdorff
dimension can be joined without raising their dimension. -/
theorem dimH_countable_carrier {ι : Type*} [Countable ι] (E : ι→Set X)
    {d : ℝ≥0∞} (h : ∀ i,dimH (E i)≤d) :
    dimH (⋃ i,E i)≤d := by rw [dimH_iUnion]; exact iSup_le h

end Generic

abbrev parabolicUpperDim {n : ℕ} (μ : Measure (SpaceTime n)) := upperMeasureDim μ
abbrev parabolicLowerDim {n : ℕ} (μ : Measure (SpaceTime n)) := lowerMeasureDim μ

end Caloric.Actual
