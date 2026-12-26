import R339.CSWZBranchProfileTailGeometry
import R339.CSWZFurstRegularGeometry
import R339.CSWZRegularInterpolation
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000
/-- Dense subset of a genuinely near-linear reference satisfies the
actual all-radii regularity hypothesis with explicit relative losses. -/
theorem uniform_nearlinear_dense_regular {d B n:ℕ}{U P:Finset (Param d)}(hB:0 < B)
    (hUg:GridPoints (baseScale B n) U)(hU:CubeUniform B n U)
    (hBox:∀p∈U,p∈unitCube d)(hP:P⊆U)(hPn:P.Nonempty)
    {t ξ C:ℝ}(ht:0 ≤ t)(hξ:0 ≤ ξ)(hC:0 ≤ C)(hDensity:(U.card:ℝ) ≤ C*P.card)
    (hNear:∀i ≤ n,|cubeBranchLog B U i-t*(i:ℝ)| ≤ ξ*(n:ℝ)):
    RegularGridSupport (B*n) P t
      (max (C*(baseScale B n)^(-ξ))
        ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*(baseScale B n)^(-2*ξ))):=by
  let δ:=baseScale B n
  let K:=max (C*δ^(-ξ)) ((5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*δ^(-2*ξ))
  have hδ:=baseScale_pos B n
  have hPow:=cubeBranchLog_nearlinear_power hB (cubeUniform_nonempty hU) hNear
  refine ⟨hPn,gridPoint_subset hUg hP,fun p hp=>hBox p (hP hp),?_,?_⟩
  · have H:δ^ξ*δ^(-t) ≤ U.card:=by simpa only [cubeParent_id hUg] using (hPow n le_rfl).1
    have H':δ^(-t) ≤ δ^(-ξ)*(U.card:ℝ):=by
      rw [show δ^(-ξ)=(δ^ξ)⁻¹ from Real.rpow_neg hδ.le ξ]
      apply (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hδ ξ)).mpr
      linarith only [H]
    refine H'.trans ?_
    calc
      _ ≤ δ^(-ξ)*(C*P.card):=mul_le_mul_of_nonneg_left hDensity (by positivity)
      _=C*δ^(-ξ)*P.card:=by ring
      _ ≤ K*P.card:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · intro x r R hr hR
    have hR0:0 < R:=(hδ.trans_le hr).trans_le hR
    have hSub:closedPart P x R⊆U.filter fun p=>p∈ball x (2*R):=by
      intro p hp
      obtain ⟨hpP,hpR⟩:=closedPart_mem.mp hp
      exact Finset.mem_filter.mpr ⟨hP hpP,Metric.mem_ball.mpr (by linarith only [hpR,hR0])⟩
    have H:=uniform_nearlinear_all_radii hB hUg hU hBox ht hξ hPow x r (2*R) hr (by linarith only [hR,hR0])
    calc
      _ ≤ (projectionCoverCount r (U.filter fun p=>p∈ball x (2*R)):ℝ):=by exact_mod_cast Finset.card_le_card (Finset.image_subset_image hSub)
      _ ≤ _:=H
      _=(5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*δ^(-2*ξ)*(R/r)^t:=by
        rw [mul_div_assoc,Real.mul_rpow (by norm_num) (div_nonneg hR0.le ((hδ.trans_le hr).le))]
        ring
      _ ≤ K*(R/r)^t:=mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (div_nonneg hR0.le (hδ.trans_le hr).le) _)
end
end R339.CSWZ
