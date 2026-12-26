import R411.BVEndLimit
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def bvAdjustedStep (m : ℝ→ℂ) (l : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  l + ∑ i ∈ Finset.range (bvGridCount j),
    if bvGrid j i < x then m (bvGrid j (i+1))-m (bvGrid j i) else 0

lemma bvAdjustedStep_eq (m : ℝ→ℂ) (l : ℂ) (j : ℕ) (x : ℝ) :
    bvAdjustedStep m l j x = bvGridStep m j x + l - m (bvGrid j 0) := by
  unfold bvAdjustedStep bvGridStep bvStep
  abel

lemma bvAdjustedStep_measurable (m : ℝ→ℂ) (l : ℂ) (j : ℕ) :
    Measurable (bvAdjustedStep m l j) := by
  change Measurable (fun x => bvAdjustedStep m l j x)
  simp_rw [bvAdjustedStep_eq]
  exact ((bvStep_measurable m (bvGrid j) (bvGridCount j)).add measurable_const).sub measurable_const

lemma bvAdjustedStep_bound (m : ℝ→ℂ) (l : ℂ) (j : ℕ) (hm : BoundedVariationOn m univ) (x : ℝ) :
    ‖bvAdjustedStep m l j x‖≤‖l‖+(eVariationOn m univ).toReal := by
  unfold bvAdjustedStep
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => ?_).trans (bvStep_variation_sum m (bvGrid j) (bvGrid_monotone j) (bvGridCount j) hm)
  split_ifs <;> simp

lemma bvAdjustedStep_tendsto (m : ℝ→ℂ) (l : ℂ)
    (hr : ∀ x,ContinuousWithinAt m (Ici x) x) (hl : Tendsto m atBot (nhds l)) (x : ℝ) :
    Tendsto (fun j=>bvAdjustedStep m l j x) atTop (nhds (m x)) := by
  have hg : Tendsto (fun j : ℕ=>bvGrid j 0) atTop atBot := by
    have he : (fun j : ℕ=>bvGrid j 0) = (fun j : ℕ=> -(j:ℝ)) := by
      funext j
      simp [bvGrid]
    rw [he]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((bvGridStep_tendsto m hr x).add (tendsto_const_nhds (x:=l))).sub (hl.comp hg)
  simpa only [bvAdjustedStep_eq,Function.comp_apply,add_sub_cancel_right] using h

lemma actual_bv_measurable (m : ℝ→ℂ) (hr : ∀ x,ContinuousWithinAt m (Ici x) x) :
    Measurable m := by
  apply measurable_of_tendsto_metrizable (fun j=>bvStep_measurable m (bvGrid j) (bvGridCount j))
  exact tendsto_pi_nhds.2 (bvGridStep_tendsto m hr)

lemma actual_bv_bound (m : ℝ→ℂ) (l : ℂ) (hm : BoundedVariationOn m univ)
    (hr : ∀ x,ContinuousWithinAt m (Ici x) x) (hl : Tendsto m atBot (nhds l)) (x : ℝ) :
    ‖m x‖≤‖l‖+(eVariationOn m univ).toReal :=
  le_of_tendsto_of_tendsto (bvAdjustedStep_tendsto m l hr hl x).norm tendsto_const_nhds
    (Eventually.of_forall fun j=>bvAdjustedStep_bound m l j hm x)

end
end R411
