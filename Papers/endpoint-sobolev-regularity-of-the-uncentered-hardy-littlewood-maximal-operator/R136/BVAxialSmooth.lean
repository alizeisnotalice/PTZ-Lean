import R136.BVPolarLimitStructure
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_test_deriv_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x v:BVSpace d):
    fderiv ℝ (mollification u n) x v=-(∫ y,u y*fderiv ℝ (fun z=>(shrinkingBump d n).normed volume (x-z)) y v) :=by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) g:=φ.contDiff_normed (μ:=volume)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have H:=hgs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hg1 x
  change fderiv ℝ (u ⋆[lsmul ℝ ℝ,volume] g) x v=_
  rw [H.fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hu (hgs.fderiv ℝ) (hg1.continuous_fderiv (by norm_num)) x v]
  have hd(y:BVSpace d):fderiv ℝ (fun z=>g (x-z)) y v= -(fderiv ℝ g (x-y) v) := by
    have H:=((hg1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
    change fderiv ℝ (g ∘ fun z=>x-z) y v=-(fderiv ℝ g (x-y) v)
    rw [H.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.neg_apply,zero_sub,map_neg]
  change (∫ y,u y*fderiv ℝ g (x-y) v)=-(∫ y,u y*fderiv ℝ (fun z=>g (x-z)) y v)
  simp_rw [hd,mul_neg,integral_neg,neg_neg]

lemma axial_mollification_deriv {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {D:Set (BVSpace d)} {e:BVSpace d} (hA:AxialDistribution D u e)
    (n:ℕ) (x:BVSpace d) (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    (∀ v:BVSpace d,@inner ℝ _ _ e v=0→fderiv ℝ (mollification u n) x v=0) ∧
    0  ≤  fderiv ℝ (mollification u n) x e:=by
  let φ:=shrinkingBump d n
  let ψ:=fun y:BVSpace d=>φ.normed volume (x-y)
  have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=(φ.contDiff_normed (μ:=volume)).comp (by fun_prop)
  have hψK:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  have H:=hA ψ hψ hψK ((shifted_bump_support φ x).trans hsub)
  constructor
  · intro v hv
    rw [mollification_test_deriv_eq hu n x v]
    exact neg_eq_zero.mpr (H.1 v hv)
  · rw [mollification_test_deriv_eq hu n x e]
    exact H.2 (fun _=>φ.nonneg_normed (μ:=volume) _)

lemma innerBall_subset_outer {d:ℕ} {R:ℝ} (n:ℕ) {x:BVSpace d}
    (hx:x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)):
    closedBall x (shrinkingBump d n).rOut⊆ball (0:BVSpace d) R:=by
  intro y hy
  change dist y 0< R
  have H:=dist_triangle y x 0
  change dist y x ≤ (shrinkingBump d n).rOut at hy
  change dist x 0< R-(shrinkingBump d n).rOut at hx
  linarith

lemma axialProjection_norm {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (x:BVSpace d):
    ‖(@inner ℝ _ _ e x)•e‖  ≤  ‖x‖:=by
  rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  simpa [he] using abs_real_inner_le_norm e x

lemma axialProjection_perp {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (x:BVSpace d):
    @inner ℝ _ _ e (x-(@inner ℝ _ _ e x)•e)=0:=by
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one,sub_self]

lemma axial_mollification_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e) (n:ℕ)
    (x:BVSpace d) (hx:x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)):
    mollification u n x=mollification u n ((@inner ℝ _ _ e x)•e) :=by
  let y:=(@inner ℝ _ _ e x)•e
  let v:=x-y
  let S:=ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)
  have hy:y∈S:=by
    change y∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)
    rw [mem_ball,dist_zero_right]
    have hx':‖x‖< R-(shrinkingBump d n).rOut:=by simpa [mem_ball,dist_zero_right] using hx
    exact (axialProjection_norm e he x).trans_lt hx'
  let f:=fun t:ℝ=>mollification u n (y+t•v)
  have hf:ContDiff ℝ 1 f:=((mollification_contDiff hu n).of_le (by norm_num)).comp (by fun_prop)
  have hder(t:ℝ) (ht:t∈Icc (0:ℝ) 1):HasDerivAt f 0 t:=by
    have hz:y+t•v∈S:=by
      have H: (1-t)•y+t•x∈S:=(convex_ball _ _) hy hx (by linarith [ht.2]) ht.1 (by ring)
      have HE:(1-t)•y+t•x=y+t•v:=by dsimp [v];rw [sub_smul,one_smul,smul_sub];abel
      rwa [HE] at H
    have H:=((mollification_contDiff hu n).differentiable (by norm_num) (y+t•v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add y)
    have hv:@inner ℝ _ _ e v=0:=axialProjection_perp e he x
    have h0: fderiv ℝ (mollification u n) (y+t•v) v=0:=
      (axial_mollification_deriv hu hA n _ (innerBall_subset_outer n hz)).1 v hv
    simpa [h0,f] using H
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t ht=>hder t (by simpa using ht))
    (continuous_const.intervalIntegrable 0 1)
  have H':f 1-f 0=0:=by simpa using H.symm
  simpa [f,v,sub_eq_zero] using H'

lemma axial_smoothed_profile_monotone {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e) (n:ℕ):
    MonotoneOn (fun t:ℝ=>mollification u n (t•e)) (Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut)):=by
  let f:=fun t:ℝ=>mollification u n (t•e)
  have hf:ContDiff ℝ 1 f:=((mollification_contDiff hu n).of_le (by norm_num)).comp (by fun_prop)
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hf.continuous.continuousOn (hf.differentiable (by norm_num)).differentiableOn
  intro t ht
  rw [interior_Ioo] at ht
  have hz:t•e∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut):=by
    rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_lt]
    exact ht
  have H:=((mollification_contDiff hu n).differentiable (by norm_num) (t•e)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const e)
  have H':HasDerivAt f (fderiv ℝ (mollification u n) (t•e) e) t:=by simpa [f] using H
  change 0 ≤ deriv f t
  rw [H'.deriv]
  exact (axial_mollification_deriv hu hA n _ (innerBall_subset_outer n hz)).2

end
end R136
