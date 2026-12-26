import R411.OffsetModulation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- A right-sampled step approximation: the coefficient increment appears
strictly past the left endpoint. At knots the prior step is exact. -/
def bvStep (m : ℝ→ℂ) (a : ℕ→ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  m (a 0) + ∑ i ∈ Finset.range k, if a i < x then m (a (i+1)) - m (a i) else 0

lemma bvStep_measurable (m : ℝ→ℂ) (a : ℕ→ℝ) (k : ℕ) :
    Measurable (bvStep m a k) := by
  unfold bvStep
  apply measurable_const.add
  exact Finset.measurable_sum _ (fun i _ =>
    measurable_const.piecewise (measurableSet_lt measurable_const measurable_id) measurable_const)

lemma bvStep_variation_sum (m : ℝ→ℂ) (a : ℕ→ℝ) (ha : Monotone a) (k : ℕ)
    (hm : BoundedVariationOn m univ) :
    ∑ i ∈ Finset.range k, ‖m (a (i+1))-m (a i)‖ ≤ (eVariationOn m univ).toReal := by
  have h := eVariationOn.sum_le m (s:=univ) k ha (fun _=>mem_univ _)
  simp_rw [edist_dist,dist_eq_norm] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at h
  have hh := ENNReal.toReal_mono hm h
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hh
  exact hh

lemma bvStep_norm_bound (m : ℝ→ℂ) (a : ℕ→ℝ) (ha : Monotone a) (k : ℕ)
    (hm : BoundedVariationOn m univ) (x : ℝ) :
    ‖bvStep m a k x‖ ≤ ‖m (a 0)‖ + (eVariationOn m univ).toReal := by
  unfold bvStep
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => ?_).trans (bvStep_variation_sum m a ha k hm)
  split_ifs <;> simp

/-- If the strict cut includes exactly an initial segment of the knots,
the complex step sum telescopes to the sampled genuine symbol value. -/
lemma bvStep_eq_prefix (m : ℝ→ℂ) (a : ℕ→ℝ) {k j : ℕ} (hjk : j≤k) (x : ℝ)
    (hx : ∀ i<k, a i<x ↔ i<j) :
    bvStep m a k x = m (a j) := by
  have ht : ∀ i ∈ Finset.range k, (if a i<x then m (a (i+1))-m (a i) else 0) =
      if i<j then m (a (i+1))-m (a i) else 0 := by
    intro i hi
    by_cases h : i<j
    · simp [h,(hx i (Finset.mem_range.mp hi)).mpr h]
    · have hneg : ¬a i<x := fun hh => h ((hx i (Finset.mem_range.mp hi)).mp hh)
      simp only [if_neg h,if_neg hneg]
  unfold bvStep
  rw [Finset.sum_congr rfl ht]
  rw [← Finset.sum_filter]
  have hs : (Finset.range k).filter (fun i=>i<j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h=>h.2,fun h=>⟨h.trans_le hjk,h⟩⟩
  rw [hs]
  have htel (r : ℕ) : m (a 0) + ∑ i ∈ Finset.range r,(m (a (i+1))-m (a i)) = m (a r) := by
    induction r with
    | zero => simp
    | succ r hr =>
      rw [Finset.sum_range_succ,←add_assoc,hr]
      abel
  exact htel j

end
end R411
