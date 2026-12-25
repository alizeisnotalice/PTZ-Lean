import R263.ActualJoint
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

lemma jointDensity_ne_top {d:ℕ} (t:ℝ) (x:Space d) (v:ℝ×Space d):
    jointDensity t x v≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
lemma jointDensity_pos {d:ℕ} (t:ℝ) (ht:0<t) (x:Space d) (v:ℝ×Space d) (hv:0<v.1):
    0<jointDensity t x v :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (k_pos ht hv)).ne' (ENNReal.ofReal_pos.mpr (heatKernel_pos hv x v.2)).ne'

lemma jointMeasure_pos_ae (d:ℕ):∀ᵐ v ∂jointMeasure d,0<v.1 := by
  unfold jointMeasure
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact Eventually.of_forall fun z=>hs

lemma poissonPos_joint_integral {d:ℕ} {t:ℝ} (ht:0<t) {g:Space d→ℝ≥0∞}
    (hg:Measurable g) (x:Space d):
    poissonPos t g x = ∫⁻ v, jointDensity t x v*g v.2 ∂jointMeasure d := by
  rw [poissonPos_subordination ht hg]
  unfold jointMeasure
  have hm:Measurable (fun v:ℝ×Space d=>jointDensity t x v*g v.2):=(jointDensity_meas t x).mul (hg.comp measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioi
  refine Eventually.of_forall fun s hs=>?_
  have hsp:0<s:=hs
  unfold jointDensity R245.heatPos
  rw [if_neg hsp.ne']
  change ENNReal.ofReal (k t s)*(∫⁻z,heatDensity s x z*g z)=
    ∫⁻z,ENNReal.ofReal (k t s)*heatDensity s x z*g z
  simp_rw [mul_assoc]
  rw [lintegral_const_mul _ ((heatDensity_section_measurable _ _).mul hg)]

theorem actual_joint_holder {d:ℕ} {a c α t:ℝ} (ha:1<a) (hc:0<c) (ht:0<t)
    (hD:0<discriminant a c α) (x y:Space d) (hxy:radius (y-x)≤α*t)
    {g:Space d→ℝ≥0∞} (hg:Measurable g):
    poissonPos t g y≤(poissonPos (c*t) (fun z=>g z^a) x)^(1/a)*
      (ENNReal.ofReal (c^(1-conjExp a)/√(discriminant a c α)))^(1/conjExp a) := by
  let q:=conjExp a
  have haq:a.HolderConjugate q:= (Real.holderConjugate_iff_eq_conjExponent ha).mpr rfl
  have ha0:0<a:=by linarith
  have hq:1<q:=conjExp_gt_one ha
  have hq0:0<q:=by linarith
  let A:ℝ×Space d→ℝ≥0∞:=jointDensity (c*t) x
  let B:ℝ×Space d→ℝ≥0∞:=jointDensity t y
  let F:ℝ×Space d→ℝ≥0∞:=fun v=>g v.2*A v^(1/a)
  let G:ℝ×Space d→ℝ≥0∞:=fun v=>B v*A v^(-(1/a))
  have hF:Measurable F := (hg.comp measurable_snd).mul ((jointDensity_meas _ x).pow_const _)
  have hG:Measurable G := (jointDensity_meas _ y).mul ((jointDensity_meas _ x).pow_const _)
  have hprod:∀ᵐ v ∂jointMeasure d, B v*g v.2=F v*G v := by
    filter_upwards [jointMeasure_pos_ae d] with v hv
    have hA0:A v≠0:=(jointDensity_pos _ (mul_pos hc ht) x v hv).ne'
    have hAt:A v≠⊤:=jointDensity_ne_top _ _ _
    dsimp [F,G]
    rw [show g v.2*A v^(1/a)*(B v*A v^(-(1/a)))=
      (B v*g v.2)*(A v^(1/a)*A v^(-(1/a))) by ac_rfl,
      ← ENNReal.rpow_add _ _ hA0 hAt,add_neg_cancel,ENNReal.rpow_zero,mul_one]
  have hFa (v:ℝ×Space d):F v^a=A v*(g v.2)^a:=by
    unfold F
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le,← ENNReal.rpow_mul,
      show 1/a*a=1 by field_simp,ENNReal.rpow_one,mul_comm]
  have hGq (v:ℝ×Space d):G v^q=B v^q*A v^(1-q) := by
    unfold G
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,← ENNReal.rpow_mul]
    congr 2
    dsimp [q,conjExp]
    field_simp [ne_of_gt ha0,ne_of_gt (sub_pos.mpr ha)]
  rw [poissonPos_joint_integral ht hg y,lintegral_congr_ae hprod]
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (jointMeasure d) haq hF.aemeasurable hG.aemeasurable
  change (∫⁻ v,F v*G v ∂jointMeasure d)≤_ at H
  simp_rw [hFa,hGq] at H
  have hAeq:(∫⁻ v,A v*g v.2^a ∂jointMeasure d)=poissonPos (c*t) (fun z=>g z^a) x :=
    (poissonPos_joint_integral (mul_pos hc ht) (hg.pow_const _) x).symm
  rw [hAeq] at H
  exact H.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow (joint_moment_bound ha hc ht hD x y hxy)
    (by positivity:0≤1/q)) _)

end
end R263
