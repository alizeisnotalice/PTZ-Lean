import R411.BVAdjusted
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def actualAdjustedBVSymbol {n : ℕ} (m : ℝ→ℂ) (l : ℂ) (j : ℕ)
    (hm : BoundedVariationOn m univ) (v : DVec n) : ActualSymbol n where
  m ξ := bvAdjustedStep m l j (inner ℝ ξ v)
  measurable := (bvAdjustedStep_measurable m l j).comp (by fun_prop)
  C := ‖l‖+(eVariationOn m univ).toReal
  bound ξ := bvAdjustedStep_bound m l j hm _

def actualBVSymbol {n : ℕ} (m : ℝ→ℂ) (l : ℂ) (hm : BoundedVariationOn m univ)
    (hr : ∀ x,ContinuousWithinAt m (Ici x) x) (hl : Tendsto m atBot (nhds l)) (v : DVec n) : ActualSymbol n where
  m ξ := m (inner ℝ ξ v)
  measurable := (actual_bv_measurable m hr).comp (by fun_prop)
  C := ‖l‖+(eVariationOn m univ).toReal
  bound ξ := actual_bv_bound m l hm hr hl _

lemma actualBVStep_component {n : ℕ} (v : DVec n) (s : ℝ) (c : ℂ) (u : ActualL2 n) :
    (actualFourierL2 n (c • actualFixedHalfspace v s u) : DVec n→ℂ) =ᵐ[volume]
      fun ξ=> (if s < inner ℝ ξ v then c else 0)*actualFourierL2 n u ξ := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (actualFourierL2 n (actualFixedHalfspace v s u)),
    actualFourierProjection_freq_ae (fixedHalfspaceSet v s) (fixedHalfspaceSet_measurable v s) u] with ξ h1 h2
  change (c • actualFourierL2 n (actualFixedHalfspace v s u)) ξ = _
  change (actualFourierL2 n (actualFixedHalfspace v s u)) ξ = _ at h2
  rw [h1,Pi.smul_apply,h2]
  by_cases h : s < inner ℝ ξ v
  · rw [Set.indicator_of_mem (show ξ∈fixedHalfspaceSet v s from h),if_pos h]
    rfl
  · rw [Set.indicator_of_notMem (show ξ∉fixedHalfspaceSet v s from h),if_neg h]
    simp

lemma actualBVStep_partial_sum {n : ℕ} (v : DVec n) (m : ℝ→ℂ) (a : ℕ→ℝ)
    (k : ℕ) (u : ActualL2 n) :
    (actualFourierL2 n (∑ i ∈ Finset.range k, (m (a (i+1))-m (a i)) • actualFixedHalfspace v (a i) u) : DVec n→ℂ) =ᵐ[volume]
      fun ξ=> (∑ i ∈ Finset.range k, if a i < inner ℝ ξ v then m (a (i+1))-m (a i) else 0)*actualFourierL2 n u ξ := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero,map_zero,zero_mul]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (DVec n))
  | succ k ih =>
    rw [Finset.sum_range_succ,map_add]
    filter_upwards [ih,actualBVStep_component v (a k) (m (a (k+1))-m (a k)) u,
      Lp.coeFn_add (actualFourierL2 n (∑ i ∈ Finset.range k, (m (a (i+1))-m (a i)) • actualFixedHalfspace v (a i) u))
        (actualFourierL2 n ((m (a (k+1))-m (a k)) • actualFixedHalfspace v (a k) u))] with ξ h1 h2 h3
    rw [h3,Pi.add_apply,h1,h2,Finset.sum_range_succ,add_mul]

/-- Literal actual spectral identity for the finite adjusted step symbol. -/
theorem actualAdjustedBVMultiplier_eq {n : ℕ} (m : ℝ→ℂ) (l : ℂ) (j : ℕ)
    (hm : BoundedVariationOn m univ) (v : DVec n) (u : ActualL2 n) :
    actualFourierMultiplier (actualAdjustedBVSymbol m l j hm v) u =
      l • u + ∑ i ∈ Finset.range (bvGridCount j),
        (m (bvGrid j (i+1))-m (bvGrid j i)) • actualFixedHalfspace v (bvGrid j i) u := by
  apply (actualFourierL2 n).injective
  rw [map_add,map_smul]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualAdjustedBVSymbol m l j hm v) u,
    actualBVStep_partial_sum v m (bvGrid j) (bvGridCount j) u,
    Lp.coeFn_smul l (actualFourierL2 n u),
    Lp.coeFn_add (l • actualFourierL2 n u)
      (actualFourierL2 n (∑ i ∈ Finset.range (bvGridCount j),
        (m (bvGrid j (i+1))-m (bvGrid j i)) • actualFixedHalfspace v (bvGrid j i) u))] with ξ h1 h2 h3 h4
  rw [h1,h4,Pi.add_apply,h3,h2]
  simp [actualAdjustedBVSymbol,bvAdjustedStep,Pi.smul_apply,smul_eq_mul,add_mul]

end
end R411
