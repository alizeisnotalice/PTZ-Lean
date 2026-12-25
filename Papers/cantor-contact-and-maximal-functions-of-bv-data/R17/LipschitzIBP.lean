import R17.BallBandGradient
import Mathlib.Analysis.Calculus.Rademacher

namespace R17
open MeasureTheory Set Filter Real Metric
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}

private def epsSeq (n:ℕ):ℝ := ((n:ℝ)+1)⁻¹
private theorem epsSeq_pos (n:ℕ):0<epsSeq n := by unfold epsSeq;positivity
private theorem epsSeq_le_one (n:ℕ):epsSeq n≤1 := by
  unfold epsSeq
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
private theorem epsSeq_tendsto_punctured : Tendsto epsSeq atTop (𝓝[≠] (0:ℝ)) := by
  have H : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto epsSeq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp H
  rw [tendsto_nhdsWithin_iff]
  exact ⟨ht,Eventually.of_forall fun n=>(epsSeq_pos n).ne'⟩

/-- Directional derivative integrates to zero for an actual compactly
supported Lipschitz function. Unlike a smooth IBP lemma, this explicitly
uses difference quotients, Haar translations, Rademacher and dominated
convergence, so it applies to the nonsmooth maxima in §5 of R132. -/
theorem integral_fderiv_zero_lipschitz {f : X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) (v:X d) :
    (∫ x,fderiv ℝ f x v ∂volume)=0 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  let Q : ℕ→X d→ℝ := fun n x=>(f (x+epsSeq n • v)-f x)/epsSeq n
  let W:=closedBall (0:X d) (R+‖v‖)
  let M:ℝ:=(K:ℝ)*‖v‖
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hM : 0≤M := by positivity
  have hbound : ∀ n x, ‖Q n x‖≤W.indicator (fun _=>M) x := by
    intro n x
    have ht := epsSeq_pos n
    have ht1 := epsSeq_le_one n
    by_cases hx : x∈W
    · rw [indicator_of_mem hx]
      have H := hf.dist_le_mul (x+epsSeq n • v) x
      have H' : |f (x+epsSeq n • v) - f x|≤(K:ℝ)*epsSeq n*‖v‖ := by
        simpa [Real.dist_eq,dist_eq_norm,norm_smul,Real.norm_of_nonneg ht.le,mul_assoc] using H
      rw [show ‖Q n x‖ = |f (x+epsSeq n • v) - f x|/epsSeq n by
        simp [Q,Real.norm_eq_abs,abs_div,abs_of_pos ht]]
      apply (div_le_iff₀ ht).mpr
      dsimp [M]
      nlinarith
    · rw [indicator_of_notMem hx]
      have hn : R+‖v‖<‖x‖ := lt_of_not_ge (by
        intro H;apply hx;simpa [W,mem_closedBall,dist_zero_right] using H)
      have hxR : ¬ x∈closedBall (0:X d) R := by
        intro H
        have H' : ‖x‖≤R := by simpa using H
        linarith [norm_nonneg v]
      have hxR' : ¬ (x+epsSeq n • v)∈closedBall (0:X d) R := by
        intro H
        have H' : ‖x+epsSeq n • v‖≤R := by simpa using H
        have htri : ‖x‖≤‖x+epsSeq n • v‖+‖epsSeq n • v‖ := by
          simpa using norm_sub_le (x+epsSeq n • v) (epsSeq n • v)
        rw [norm_smul,Real.norm_of_nonneg ht.le] at htri
        nlinarith [mul_le_mul_of_nonneg_right ht1 (norm_nonneg v)]
      have hx0 : f x=0 := by
        by_contra H
        exact hxR (hR (subset_tsupport f H))
      have hy0 : f (x+epsSeq n • v)=0 := by
        by_contra H
        exact hxR' (hR (subset_tsupport f H))
      simp [Q,hx0,hy0]
  have hW : Integrable (W.indicator (fun _=>M)) volume := by
    rw [integrable_indicator_iff (by exact measurableSet_closedBall)]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hmeas (n:ℕ): AEStronglyMeasurable (Q n) volume := by
    apply Continuous.aestronglyMeasurable
    dsimp [Q]
    have hfC := hf.continuous
    fun_prop
  have hlim : ∀ᵐ x ∂(volume : Measure (X d)),
      Tendsto (fun n=>Q n x) atTop (𝓝 (fderiv ℝ f x v)) := by
    filter_upwards [hf.ae_differentiableAt (μ:=volume)] with x hx
    have hd := hx.hasFDerivAt.hasLineDerivAt v
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd)
    have H := hs.comp epsSeq_tendsto_punctured
    apply H.congr'
    filter_upwards with n
    simp [Q, slope_def_field, (epsSeq_pos n).ne', mul_comm]
  have hD := tendsto_integral_of_dominated_convergence _ hmeas hW
    (fun n=>Eventually.of_forall (hbound n)) hlim
  have h0 : ∀n,∫ x,Q n x ∂volume=0 := by
    intro n
    have hm := measurePreserving_add_right (volume : Measure (X d)) (epsSeq n • v)
    have hi : Integrable (fun x=>f (x+epsSeq n • v)) volume :=
      (hm.integrable_comp_emb (measurableEmbedding_addRight _)).mpr hfi
    have he := hm.integral_comp (measurableEmbedding_addRight _) f
    simp only [Q, div_eq_mul_inv, integral_mul_const]
    rw [integral_sub hi hfi,he,sub_self,zero_mul]
  have hconst : Tendsto (fun n=>∫ x,Q n x ∂volume) atTop (𝓝 0) := by
    simpa [h0] using (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ :ℕ=>0) atTop (𝓝 0))
  exact tendsto_nhds_unique hD hconst

end
end R17
