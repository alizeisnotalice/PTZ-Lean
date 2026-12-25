import R136.BVCutoffPolar
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma strongContinuityLocus_local_measurable {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume):MeasurableSet (strongContinuityLocus u):=by
  have hΦ(k:ℕ):∃φ:BVSpace d→ℝ,ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧ ∀ x∈closedBall (0:BVSpace d) ((k:ℝ)+1),φ x=1:=by
    obtain ⟨φ,hφ,hK,_,_,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:BVSpace d) ((k:ℝ)+1))
      isOpen_univ (subset_univ _)
    exact ⟨φ,hφ,hK,hOne⟩
  choose Φ hΦdiff hΦK hΦOne using hΦ
  let w(k:ℕ):BVSpace d→ℝ:=fun y=>Φ k y*u y
  have hW(k:ℕ):Integrable (w k) volume:=compact_cutoff_integrable hu (hΦdiff k).continuous (hΦK k)
  have hEq:strongContinuityLocus u=⋃k:ℕ,ball (0:BVSpace d) ((k:ℝ)+1)∩strongContinuityLocus (w k):=by
    ext x
    constructor
    · rintro ⟨L,hL⟩
      obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
      have hx:x∈ball (0:BVSpace d) ((k:ℝ)+1):=by simp only [mem_ball,dist_zero_right];linarith
      refine mem_iUnion.mpr ⟨k,hx,L,strongApproxValue_of_eventuallyEq ?_ hL⟩
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      change u y=Φ k y*u y
      rw [hΦOne k y (ball_subset_closedBall hy),one_mul]
    · intro hx
      obtain ⟨k,hk, L,hL⟩:=mem_iUnion.mp hx
      refine ⟨L,strongApproxValue_of_eventuallyEq ?_ hL⟩
      filter_upwards [isOpen_ball.mem_nhds hk] with y hy
      change Φ k y*u y=u y
      rw [hΦOne k y (ball_subset_closedBall hy),one_mul]
  rw [hEq]
  exact MeasurableSet.iUnion (fun k=>measurableSet_ball.inter (strongContinuityLocus_measurable (hW k)))

end
end R136
