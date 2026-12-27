import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Tactic

/-! Draft actual probability measure assigning equal conditional
mass to every retained branch of a countable digit tree; usable for
the deterministic temporal anchor and spatial-time sparse packing
construction. The mass formula is a literal cylinder measure. -/
noncomputable section
open scoped ENNReal BigOperators
namespace Caloric.Actual
open Set MeasureTheory ProbabilityTheory Finset

abbrev AnchorDigits (K : ℕ) := ℕ→Fin K

def anchorDigitMeasure (K : ℕ) : Measure (AnchorDigits K) :=
  Measure.infinitePi (fun _ : ℕ=>uniformOn (univ : Set (Fin K)))

instance anchorDigitProbability (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (anchorDigitMeasure K) := by
  unfold anchorDigitMeasure
  infer_instance

def anchorPrefixCylinder {K : ℕ} (j : ℕ) (e : Fin j→Fin K) : Set (AnchorDigits K) :=
  {ω | ∀ i : Fin j,ω i=e i}

theorem anchorPrefixCylinder_measurable {K : ℕ} (j : ℕ) (e : Fin j→Fin K) :
    MeasurableSet (anchorPrefixCylinder j e) := by
  have h : anchorPrefixCylinder j e=⋂ i : Fin j,{ω | ω i=e i} := by
    ext ω;simp [anchorPrefixCylinder]
  rw [h]
  exact MeasurableSet.iInter fun i=>(measurable_pi_apply (i:ℕ)) (measurableSet_singleton _)

theorem anchorPrefixCylinder_mass {K : ℕ} [NeZero K] (j : ℕ) (e : Fin j→Fin K) :
    anchorDigitMeasure K (anchorPrefixCylinder j e)=((K:ℝ≥0∞)⁻¹)^j := by
  let T (i : ℕ) : Set (Fin K) :=
    if hi:i<j then {e ⟨i,hi⟩} else univ
  have h : anchorPrefixCylinder j e=((Finset.range j : Finset ℕ):Set ℕ).pi T := by
    ext ω
    simp only [anchorPrefixCylinder,mem_setOf_eq,Set.mem_pi,Finset.mem_coe,Finset.mem_range]
    constructor
    · intro hw i hi
      simpa [T,hi] using hw ⟨i,hi⟩
    · intro hw i
      simpa [T,i.isLt] using hw i i.isLt
  unfold anchorDigitMeasure
  rw [h,Measure.infinitePi_pi _ (fun i _=>by
    unfold T;split_ifs <;> first | exact measurableSet_singleton _ | exact MeasurableSet.univ)]
  calc
    _=∏ i∈Finset.range j,(K:ℝ≥0∞)⁻¹ := by
      apply Finset.prod_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      simp [T,hlt,uniformOn_univ]
    _=_ := by simp

end Caloric.Actual
