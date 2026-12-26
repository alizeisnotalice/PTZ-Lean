import R369.ActualMultiplier
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]

lemma rankOne_adjoint_pair (m:𝕜) (ψ:E) (φ:F) (x:E) (y:F):
    inner 𝕜 (rankOne (star m) φ ψ y) x=inner 𝕜 y (rankOne m ψ φ x):=by
  rw [rankOne_apply,rankOne_apply,inner_smul_left,inner_smul_right,map_mul,starRingEnd_apply,starRingEnd_apply,star_star]
  have H:star (inner 𝕜 φ y)=inner 𝕜 y φ:=inner_conj_symm y φ
  rw [H]
  ring

lemma rankOne_series_adjoint_normpair (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (x:E) (y:F)
    (h:Summable (fun i=>rankOne (m i) (ψ i) (φ i) x))
    (h':Summable (fun i=>rankOne (star (m i)) (φ i) (ψ i) y)):
    ‖inner 𝕜 y (∑' i,rankOne (m i) (ψ i) (φ i) x)‖=
      ‖inner 𝕜 x (∑' i,rankOne (star (m i)) (φ i) (ψ i) y)‖:=by
  have H:∀ s:Finset ℕ,‖inner 𝕜 y (∑ i∈s,rankOne (m i) (ψ i) (φ i) x)‖=
      ‖inner 𝕜 x (∑ i∈s,rankOne (star (m i)) (φ i) (ψ i) y)‖:=by
    intro s
    rw [norm_inner_symm x,inner_sum,sum_inner]
    simp_rw [rankOne_adjoint_pair]
  have h1:Tendsto (fun s:Finset ℕ=>‖inner 𝕜 y (∑ i∈s,rankOne (m i) (ψ i) (φ i) x)‖) atTop
      (𝓝 ‖inner 𝕜 y (∑' i,rankOne (m i) (ψ i) (φ i) x)‖):=
    (((innerSL 𝕜 y).continuous.tendsto _).comp h.hasSum).norm
  have h2:Tendsto (fun s:Finset ℕ=>‖inner 𝕜 x (∑ i∈s,rankOne (star (m i)) (φ i) (ψ i) y)‖) atTop
      (𝓝 ‖inner 𝕜 x (∑' i,rankOne (star (m i)) (φ i) (ψ i) y)‖):=
    (((innerSL 𝕜 x).continuous.tendsto _).comp h'.hasSum).norm
  exact tendsto_nhds_unique h1 (h2.congr (fun s=>(H s).symm))

/-- Original invertible-multiplier lower-frame inequalities for both
rescaled families, with the actual inverse operator norm and Bessel
bound. -/
theorem actual_lower_frames (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F)
    (α β:ℕ→𝕜) (hfac:∀ i,α i*star (β i)=m i) {L:ℝ} (hL:0≤L)
    (ha:seriesBessel (𝕜:=𝕜) (fun i=>α i • φ i)≤ENNReal.ofReal L)
    (hb:seriesBessel (𝕜:=𝕜) (fun i=>β i • ψ i)≤ENNReal.ofReal L)
    (S:E≃L[𝕜]F) (hS:∀ x:E,S x=∑' i,rankOne (m i) (ψ i) (φ i) x):
    (∀ x:E,‖(S.symm:F→L[𝕜]E)‖⁻¹*‖x‖≤Real.sqrt L*Real.sqrt (∑' i,‖inner 𝕜 (β i • ψ i) x‖^2)) ∧
    (∀ y:F,‖(S.symm:F→L[𝕜]E)‖⁻¹*‖y‖≤Real.sqrt L*Real.sqrt (∑' i,‖inner 𝕜 (α i • φ i) y‖^2)):=by
  let N:=‖(S.symm:F→L[𝕜]E)‖
  have hA (x:E):‖S x‖≤Real.sqrt L*Real.sqrt (∑' i,‖inner 𝕜 (β i • ψ i) x‖^2):=by
    rw [hS]
    simpa only [one_smul] using factor_multiplier_norm_bound m ψ φ α β hfac hL ha (fun _=>1) (fun _=>by simp) x hb
  constructor
  · intro x
    have H:‖x‖≤N*‖S x‖:=by simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using (S.symm:F→L[𝕜]E).le_opNorm (S x)
    by_cases hN:N=0
    · change N⁻¹*‖x‖≤_
      rw [hN,inv_zero,zero_mul]
      positivity
    have hN':0<N:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hN)
    exact (show N⁻¹*‖x‖≤‖S x‖ from by rw [←div_eq_inv_mul];exact (div_le_iff₀ hN').mpr (by simpa [mul_comm] using H)).trans (hA x)
  · intro y
    by_cases hy:y=0
    · simp [hy]
    have hfac' (i:ℕ):β i*star (α i)=star (m i):=by
      rw [←hfac i,star_mul,star_star]
    let T:=∑' i,rankOne (star (m i)) (φ i) (ψ i) y
    have hT:‖T‖≤Real.sqrt L*Real.sqrt (∑' i,‖inner 𝕜 (α i • φ i) y‖^2):=by
      simpa only [T,one_smul] using factor_multiplier_norm_bound (fun i=>star (m i)) φ ψ β α hfac' hL hb (fun _=>1) (fun _=>by simp) y ha
    let x:=S.symm y
    have hSum:Summable (fun i=>rankOne (m i) (ψ i) (φ i) x):=by
      simpa only [one_smul] using factored_multiplier_summable m ψ φ α β hfac hL ha hb (fun _=>1) (fun _=>by simp) x
    have hSum':Summable (fun i=>rankOne (star (m i)) (φ i) (ψ i) y):=by
      simpa only [one_smul] using factored_multiplier_summable (fun i=>star (m i)) φ ψ β α hfac' hL hb ha (fun _=>1) (fun _=>by simp) y
    have hP:‖inner 𝕜 y y‖=‖inner 𝕜 x T‖:=by
      have H:=rankOne_series_adjoint_normpair m ψ φ x y hSum hSum'
      rw [←hS x] at H
      change ‖inner 𝕜 y (S x)‖=‖inner 𝕜 x T‖ at H
      rw [show S x=y from S.apply_symm_apply y] at H
      exact H
    rw [inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)] at hP
    have hX:‖x‖≤N*‖y‖:=(S.symm:F→L[𝕜]E).le_opNorm y
    have H:‖y‖^2≤N*‖y‖*‖T‖:=hP.le.trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _)))
    have hY:0<‖y‖:=norm_pos_iff.mpr hy
    have hY2:‖y‖≤N*‖T‖:=by
      apply (mul_le_mul_right hY).mp
      convert H using 1 <;> ring
    by_cases hN:N=0
    · change N⁻¹*‖y‖≤_
      rw [hN,inv_zero,zero_mul]
      positivity
    have hN':0<N:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hN)
    exact (show N⁻¹*‖y‖≤‖T‖ from by rw [←div_eq_inv_mul];exact (div_le_iff₀ hN').mpr (by simpa [mul_comm] using hY2)).trans hT

end
end R369.Actual
