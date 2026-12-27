import Caloric.ActualReleaseError
import Mathlib.Topology.EMetricSpace.Weak

/-! Exact L¹ transport tools for nonnegative density discrepancy.
Using extended-real positive and negative parts avoids cancellations
between infinite quantities; all physical receivers are finite where
needed for real entropy. No extra factor is incurred under summation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory

lemma pairOutputError_eq_edist (f g:ℝ≥0∞) : pairOutputError f g=edist f g := by
  rw [ENNReal.edist_eq_max]
  unfold pairOutputError
  rcases le_total f g with h|h
  · rw [tsub_eq_zero_of_le h,zero_add,max_eq_right (zero_le)]
  · rw [tsub_eq_zero_of_le h,add_zero,max_eq_left (zero_le)]

lemma pairOutputError_mul_left (f g w:ℝ≥0∞) (hw:w≠⊤) :
    pairOutputError (w*f) (w*g)=w*pairOutputError f g := by
  simp_rw [pairOutputError_eq_edist]
  exact ENNReal.edist_mul_left f g hw

lemma pairOutputError_add_same (f g a:ℝ≥0∞) (ha:a≠⊤) :
    pairOutputError (a+f) (a+g)=pairOutputError f g := by
  simp_rw [pairOutputError_eq_edist]
  exact ENNReal.edist_add_left f g ha

lemma pairOutputError_le_of_two {f g d:ℝ≥0∞} (h1:f≤g+d) (h2:g≤f+d) :
    pairOutputError f g≤d := by
  unfold pairOutputError
  rcases le_total f g with h|h
  · rw [tsub_eq_zero_of_le h,zero_add,tsub_le_iff_right]
    simpa [add_comm] using h2
  · rw [tsub_eq_zero_of_le h,add_zero,tsub_le_iff_right]
    simpa [add_comm] using h1

lemma le_add_pairOutputError_left (f g:ℝ≥0∞) : f≤g+pairOutputError f g := by
  unfold pairOutputError
  have hh : f-g≤(f-g)+(g-f) := le_self_add
  have h1 := tsub_le_iff_right.mp hh
  simpa [add_comm] using h1

lemma le_add_pairOutputError_right (f g:ℝ≥0∞) : g≤f+pairOutputError f g := by
  unfold pairOutputError
  have hh : g-f≤(f-g)+(g-f) := le_add_self
  have h1 := tsub_le_iff_right.mp hh
  simpa [add_comm] using h1

lemma pairOutputError_add_le (a b c d:ℝ≥0∞) :
    pairOutputError (a+b) (c+d)≤pairOutputError a c+pairOutputError b d := by
  apply pairOutputError_le_of_two
  · exact (add_le_add (le_add_pairOutputError_left a c) (le_add_pairOutputError_left b d)).trans_eq (by ac_rfl)
  · exact (add_le_add (le_add_pairOutputError_right a c) (le_add_pairOutputError_right b d)).trans_eq (by ac_rfl)

lemma pairOutputError_tsum_le {ι:Type*} (f g:ι→ℝ≥0∞) :
    pairOutputError (∑' i,f i) (∑' i,g i)≤∑' i,pairOutputError (f i) (g i) := by
  apply pairOutputError_le_of_two
  · rw [←ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum (fun i=>le_add_pairOutputError_left _ _)
  · rw [←ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum (fun i=>le_add_pairOutputError_right _ _)

theorem pairOutputError_lintegral_le {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (f g:X→ℝ≥0∞) (hf:Measurable f) (hg:Measurable g) :
    pairOutputError (∫⁻x,f x ∂μ) (∫⁻x,g x ∂μ)≤∫⁻ x,pairOutputError (f x) (g x) ∂μ := by
  apply pairOutputError_le_of_two
  · rw [←lintegral_add_left hg]
    exact lintegral_mono fun x=>le_add_pairOutputError_left _ _
  · rw [←lintegral_add_left hf]
    exact lintegral_mono fun x=>le_add_pairOutputError_right _ _

end Caloric.Actual
