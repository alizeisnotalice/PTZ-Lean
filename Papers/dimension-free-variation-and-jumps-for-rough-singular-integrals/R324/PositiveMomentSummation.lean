import Mathlib
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {X:Type*}[MeasurableSpace X]

/-- Subadditive power of the true nonnegative L^s quasi-norm, with no
assumption on finiteness of the underlying measure. -/
def positiveMoment (μ:Measure X)(s:ℝ)(f:X→ℝ≥0∞):ℝ≥0∞:=
  if 1≤s then (∫⁻x,f x^s ∂μ)^(1/s) else ∫⁻x,f x^s ∂μ

lemma positiveMoment_mono (μ:Measure X){s:ℝ}(hs:0<s){f g:X→ℝ≥0∞}(h:∀x,f x≤g x):
    positiveMoment μ s f≤positiveMoment μ s g:=by
  unfold positiveMoment
  split_ifs
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono (fun x=>ENNReal.rpow_le_rpow (h x) hs.le)
  · exact lintegral_mono (fun x=>ENNReal.rpow_le_rpow (h x) hs.le)

lemma positiveMoment_add (μ:Measure X){s:ℝ}(hs:0<s){f g:X→ℝ≥0∞}
    (hf:Measurable f)(hg:Measurable g):
    positiveMoment μ s (fun x=>f x+g x)≤positiveMoment μ s f+positiveMoment μ s g:=by
  unfold positiveMoment
  split_ifs with h
  · exact ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable h
  · calc
      (∫⁻x,(f x+g x)^s ∂μ) ≤ ∫⁻x,f x^s+g x^s ∂μ:=
        lintegral_mono (fun x=>ENNReal.rpow_add_le_add_rpow _ _ hs.le (le_of_not_ge h))
      _=(∫⁻x,f x^s ∂μ)+(∫⁻x,g x^s ∂μ):=lintegral_add_left' (hf.pow_const s).aemeasurable _

lemma positiveMoment_zero (μ:Measure X){s:ℝ}(hs:0<s):positiveMoment μ s (fun _=>0)=0:=by
  simp [positiveMoment,hs,ENNReal.zero_rpow_of_pos hs,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs)]

lemma positiveMoment_mul_const (μ:Measure X){s:ℝ}(hs:0<s)(c:ℝ≥0∞)
    {f:X→ℝ≥0∞}(hf:Measurable f):
    positiveMoment μ s (fun x=>c*f x)=c^(min 1 s)*positiveMoment μ s f:=by
  unfold positiveMoment
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul'' (c^s) (hf.pow_const s).aemeasurable]
  split_ifs with h
  · rw [min_eq_left h,ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul]
    congr 2
    field_simp [hs.ne']
  · rw [min_eq_right (le_of_not_ge h)]

lemma rpow_iSup_positive {s:ℝ}(hs:0<s)(f:ℕ→ℝ≥0∞):
    (⨆n,f n)^s=⨆n,(f n)^s:=by
  let e:ℝ≥0∞≃oℝ≥0∞:=(ENNReal.strictMono_rpow_of_pos hs).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hs.ne.symm).2
  exact e.map_iSup f

lemma positiveMoment_iSup (μ:Measure X){s:ℝ}(hs:0<s)
    {f:ℕ→X→ℝ≥0∞}(hf:∀n,Measurable (f n))(hm:Monotone f):
    positiveMoment μ s (fun x=>⨆n,f n x)=⨆n,positiveMoment μ s (f n):=by
  unfold positiveMoment
  simp_rw [rpow_iSup_positive hs]
  rw [lintegral_iSup (fun n=>(hf n).pow_const s) (fun i j hij x=>ENNReal.rpow_le_rpow (hm hij x) hs.le)]
  by_cases h:1≤s
  · simp only [if_pos h,rpow_iSup_positive (one_div_pos.mpr hs)]
  · simp only [if_neg h]

/-- Uniform countable quasi-Minkowski inequality, directly for actual
Lebesgue moments; power min(1,s) is indispensable at s<1. -/
theorem positiveMoment_tsum (μ:Measure X){s:ℝ}(hs:0<s)
    (f:ℕ→X→ℝ≥0∞)(hf:∀n,Measurable (f n)):
    positiveMoment μ s (fun x=>∑'n,f n x)≤∑'n,positiveMoment μ s (f n):=by
  have hfin:∀n,positiveMoment μ s (fun x=>∑i∈Finset.range n,f i x)≤
      ∑i∈Finset.range n,positiveMoment μ s (f i):=by
    intro n
    induction n with
    | zero=>simp [positiveMoment_zero μ hs]
    | succ n ih=>
      simp only [Finset.sum_range_succ]
      exact (positiveMoment_add μ hs ((Finset.range n).measurable_sum (fun i _=>hf i)) (hf n)).trans (add_le_add_right ih _)
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  rw [positiveMoment_iSup μ hs (fun n=>(Finset.range n).measurable_sum (fun i _=>hf i))]
  · exact iSup_mono hfin
  · intro i j hij x
    exact Finset.sum_le_sum_of_subset (Finset.range_subset.mpr hij)
end
end R324
