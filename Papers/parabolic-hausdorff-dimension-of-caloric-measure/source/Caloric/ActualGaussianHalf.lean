import Caloric.ActualSurvivingHeat
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Draft actual Gaussian half-space probabilities for arbitrary
positive variance, and free Brownian coordinate laws. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory

theorem actual_centeredGaussian_positive_half {v : ℝ≥0} (hv : v≠0) :
    gaussianReal 0 v (Ioi 0)=1/2 := by
  let μ := gaussianReal 0 v
  letI : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  have hNeg : Measure.map (fun x : ℝ=>-x) μ=μ := by
    simpa [μ] using (gaussianReal_map_neg (μ:=0) (v:=v))
  have hEq : μ (Ioi 0)=μ (Iio 0) := by
    have h := congrArg (fun m : Measure ℝ=>m (Ioi 0)) hNeg
    rw [Measure.map_apply measurable_neg measurableSet_Ioi] at h
    have he : ((fun x : ℝ=>-x) ⁻¹' Ioi 0)=Iio 0 := by ext x;simp
    rw [he] at h
    exact h.symm
  have hU : μ (Ioi 0∪Iio 0)=1 := by
    have hSet : Ioi (0:ℝ)∪Iio 0=({0}:Set ℝ)ᶜ := by
      ext x;simp only [mem_union,mem_Ioi,mem_Iio,mem_compl_iff,mem_singleton_iff]
      constructor
      · rintro (h|h)
        · exact ne_of_gt h
        · exact ne_of_lt h
      · intro h
        rcases lt_or_gt_of_ne h with h|h
        · exact Or.inr h
        · exact Or.inl h
    rw [hSet,measure_compl (measurableSet_singleton 0) (by simp)]
    simp
  have hdis : Disjoint (Ioi (0:ℝ)) (Iio 0) := by
    rw [Set.disjoint_left]
    intro x hx hx';exact (lt_asymm (show 0<x from hx) (show x<0 from hx'))
  rw [measure_union hdis measurableSet_Iio,←hEq] at hU
  have hfin : μ (Ioi 0)≠⊤ := measure_ne_top μ _
  have hp : (μ (Ioi 0)).toReal=1/2 := by
    have h := congrArg ENNReal.toReal hU
    rw [ENNReal.toReal_add hfin hfin] at h
    norm_num at h
    linarith
  rw [←ENNReal.ofReal_toReal hfin,hp]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem actual_wiener_coordinate_law {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) (i : Fin n)
    (x : ℝ) (t : ℝ≥0) :
    Measure.map (fun p : SpatialPath n=>x+√(2:ℝ)*p t i) P=gaussianReal x (2*t) := by
  have h := gaussianReal_const_mul ((hP.scalarBrownian i).hasLaw_eval t) (√(2:ℝ))
  have h' := gaussianReal_const_add h x
  have hs : (NNReal.mk ((√(2:ℝ))^2) (sq_nonneg _))=2 := by
    apply NNReal.eq
    simp [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [hs] at h'
  simpa only [mul_zero,zero_add] using h'.map_eq

theorem actual_wiener_coordinate_positive_half {n : ℕ} (i : Fin n)
    {t : ℝ≥0} (ht : 0<t) :
    wienerMeasure n {p | 0<√(2:ℝ)*p t i}=1/2 := by
  have h := congrArg (fun m : Measure ℝ=>m (Ioi 0))
    (actual_wiener_coordinate_law (wienerLaw_actual n) i 0 t)
  have he : Measurable (fun p : SpatialPath n=>p t i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)
  have hm : Measurable (fun p : SpatialPath n=>0+√(2:ℝ)*p t i) :=
    measurable_const.add (measurable_const.mul he)
  rw [Measure.map_apply hm measurableSet_Ioi,actual_centeredGaussian_positive_half (by positivity)] at h
  change wienerMeasure n {p | 0<0+√(2:ℝ)*p t i}=1/2 at h
  simpa only [zero_add] using h

end Caloric.Actual
