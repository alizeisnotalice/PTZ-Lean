import R136.BVMollificationGradient
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1200000

def smoothKernel {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (n:ℕ) (x:BVSpace d):ℝ≥0∞:=
  ∫⁻ y,ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)) ∂G.mass

lemma smoothKernel_measurable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (n:ℕ):
    Measurable (smoothKernel G n) := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have h:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal ((shrinkingBump d n).normed volume (z.1-z.2))):=by
    exact (((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal
  exact h.lintegral_prod_right

lemma smoothKernel_integral {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ x,smoothKernel G n x ∂volume)=G.mass univ := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let φ:=shrinkingBump d n
  have hm:Measurable (φ.normed (volume:Measure (BVSpace d))):=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable
  have hF:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (φ.normed volume (z.1-z.2))):=
    (hm.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  unfold smoothKernel
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hMass(y:BVSpace d):(∫⁻ x,ENNReal.ofReal (φ.normed volume (x-y)) ∂volume)=1:=by
    have H:=(measurePreserving_sub_right volume y).lintegral_comp hm.ennreal_ofReal
    rw [H,←ofReal_integral_eq_lintegral_ofReal
      ((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed (μ:=volume)))
      (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one]
  change (∫⁻ y, ∫⁻ x, ENNReal.ofReal (φ.normed volume (x-y)) ∂volume ∂G.mass)=_
  rw [lintegral_congr hMass]
  simp

lemma smooth_pointwise_translation {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x v:BVSpace d):
    ENNReal.ofReal |mollification u n (x+v)-mollification u n x|≤
      ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v) := by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  let F:=mollification u n
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ 1 g:=φ.contDiff_normed (μ:=volume) (n:=1)
  have hF:ContDiff ℝ 1 F:=hgs.contDiff_convolution_right (lsmul ℝ ℝ) hu hg
  have hderiv(t:ℝ):HasDerivAt (fun s:ℝ=>F (x+s•v)) (fderiv ℝ F (x+t•v) v) t:=by
    have H:=((hF.differentiable (by norm_num) (x+t•v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x))
    simpa using H
  have hD:Continuous (fun t:ℝ=>fderiv ℝ F (x+t•v) v):=
    ((hF.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply continuous_const
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _=>hderiv t)
    (hD.intervalIntegrable 0 1)
  simp only [one_smul,zero_smul,add_zero] at hFTC
  change ENNReal.ofReal |F (x+v)-F x|≤_
  rw [←hFTC,←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm zero_le_one)).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one,ofReal_integral_eq_lintegral_ofReal
    ((hD.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_mono
  intro t
  have H:=mollification_directional_bound hu G n (x+t•v) v (subset_univ _)
  have hφ:Continuous (fun y:BVSpace d=>φ.normed volume (x+t•v-y)):=
    (φ.contDiff_normed (μ:=volume) (n:=0)).continuous.comp (by fun_prop)
  have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x+t•v-y)):=
    (isCompact_closedBall (x+t•v) φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ _)
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun y:BVSpace d=>φ.normed volume (x+t•v-y)) G.mass :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (Eventually.of_forall hB)
  have hE:ENNReal.ofReal (∫ y,φ.normed volume (x+t•v-y) ∂G.mass)=smoothKernel G n (x+t•v):=
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))
  rw [← Real.norm_eq_abs] at H
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by rw [ENNReal.ofReal_mul (norm_nonneg _),hE])

theorem smooth_translation_L1 {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (v:BVSpace d):
    (∫⁻ x,ENNReal.ofReal |mollification u n (x+v)-mollification u n x| ∂volume)≤
      ENNReal.ofReal ‖v‖*G.mass univ := by
  calc
    _≤∫⁻ x,∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v) :=
      lintegral_mono fun x=>smooth_pointwise_translation hu G n x v
    _=∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x,ENNReal.ofReal ‖v‖*smoothKernel G n (x+t•v) := by
      apply lintegral_lintegral_swap
      exact (measurable_const.mul ((smoothKernel_measurable G n).comp
        (measurable_fst.add (measurable_snd.smul measurable_const)))).aemeasurable
    _=∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal ‖v‖*G.mass univ := by
      apply lintegral_congr
      intro t
      have hm:Measurable (fun x:BVSpace d=>smoothKernel G n (x+t•v)):=
        (smoothKernel_measurable G n).comp (measurable_id.add measurable_const)
      rw [lintegral_const_mul _ hm]
      have H:=(measurePreserving_add_right volume (t•v)).lintegral_comp (smoothKernel_measurable G n)
      rw [H,smoothKernel_integral]
    _=_:=by rw [setLIntegral_const,Real.volume_Ioc];simp

end
end R136
