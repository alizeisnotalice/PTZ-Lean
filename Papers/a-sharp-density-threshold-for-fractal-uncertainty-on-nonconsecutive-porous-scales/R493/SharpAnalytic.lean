import R493.SharpGeometry
import R493.ActualLinearChange
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

/-- True scalar dilation continuous linear equivalence. -/
def dilationChange {d : ℕ} (t : ℝ) (ht : t≠0) : ActualLinearChange d where
  toLinearEquiv := {
    toLinearMap := (t • ContinuousLinearMap.id ℝ (DVec d)).toLinearMap
    invFun := fun x => t⁻¹ • x
    left_inv := by intro x; change t⁻¹ • (t • x)=x; rw [←mul_smul,inv_mul_cancel₀ ht,one_smul]
    right_inv := by intro x; change t • (t⁻¹ • x)=x; rw [←mul_smul,mul_inv_cancel₀ ht,one_smul] }
  continuous_toFun := (t • ContinuousLinearMap.id ℝ (DVec d)).continuous
  continuous_invFun := continuous_const.smul continuous_id

lemma dilationChange_apply {d : ℕ} (t : ℝ) (ht : t≠0) (x : DVec d) :
    dilationChange t ht x=t•x := rfl
lemma dilationChange_symm_apply {d : ℕ} (t : ℝ) (ht : t≠0) (x : DVec d) :
    (dilationChange t ht).symm x=t⁻¹•x := rfl

lemma dilationDual_apply {d : ℕ} (t : ℝ) (ht : t≠0) (x : DVec d) :
    actualDualChange (dilationChange t ht) x=t⁻¹•x := by
  apply ext_inner_left ℝ
  intro y
  rw [←actualDualChange_pair,dilationChange_symm_apply,real_inner_smul_left,real_inner_smul_right]

lemma regionEnergy_ne_top {d : ℕ} (X : Set (DVec d)) (f : ActualL2 d) :
    regionEnergy X f≠⊤ := by
  have hh : regionEnergy X f ≤ ∫⁻ x, ‖f x‖ₑ^2 :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  rw [←actualL2_norm_sq_energy f] at hh
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh

lemma regionNorm_le_norm {d : ℕ} (X : Set (DVec d)) (f : ActualL2 d) :
    regionNorm X f ≤ ‖f‖ := by
  have hh : regionEnergy X f ≤ ∫⁻ x, ‖f x‖ₑ^2 :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  rw [←actualL2_norm_sq_energy f] at hh
  unfold regionNorm
  have hE := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hE
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hE⟩

lemma regionPullback_energy {d : ℕ} (A : ActualLinearChange d)
    {X : Set (DVec d)} (hX : MeasurableSet X) (f : ActualL2 d) :
    regionEnergy (A⁻¹' X) (actualPullback A f)=
      ENNReal.ofReal (actualJacobianFactor A)*regionEnergy X f := by
  unfold regionEnergy
  have hh :
      (∫⁻ x in A⁻¹' X,‖actualPullback A f x‖ₑ^2)=∫⁻ x in A⁻¹' X,‖f (A x)‖ₑ^2 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (actualPullback_ae A f)] with x hx
    rw [hx]
  rw [hh,←lintegral_map ((Lp.stronglyMeasurable f).measurable.enorm.pow_const 2) A.continuous.measurable,
    ←Measure.restrict_map A.continuous.measurable hX,actualLinearChange_map,Measure.restrict_smul,
    lintegral_smul_measure,smul_eq_mul]

lemma regionPullback_norm {d : ℕ} (A : ActualLinearChange d)
    {X : Set (DVec d)} (hX : MeasurableSet X) (f : ActualL2 d) :
    regionNorm (A⁻¹' X) (actualPullback A f)=
      Real.sqrt (actualJacobianFactor A)*regionNorm X f := by
  unfold regionNorm
  rw [regionPullback_energy A hX,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (actualJacobianFactor_pos A).le,Real.sqrt_mul (actualJacobianFactor_pos A).le]

lemma dilation_ball_preimage {d : ℕ} (T c : ℝ) (hT : 0 < T) :
    (dilationChange (d:=d) T hT.ne')⁻¹' Metric.closedBall (0:DVec d) c=
      Metric.closedBall 0 (c/T) := by
  ext x
  simp only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,dilationChange_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hT]
  rw [le_div_iff₀ hT,mul_comm]

/-- Compact smooth positive bump in frequency; its inverse Fourier has
strictly positive value at the origin and exact frequency support. -/
theorem compactFrequency_witness (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ f : 𝓢(DVec d,ℂ), f 0≠0 ∧
      (∀ ξ, ξ∉Metric.closedBall 0 c → 𝓕 (⇑f) ξ=0) := by
  let B : ContDiffBump (0:DVec d) := ⟨c/2,c,by linarith,by linarith⟩
  let g : DVec d→ℂ := fun x => (B x:ℂ)
  have hgD : ContDiff ℝ (↑(⊤ : ℕ∞)) g := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hgS : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact B.hasCompactSupport.isCompact (by
      intro x hx; apply subset_closure
      intro hh
      exact hx (by simp [g,hh]))
  let G := fupCompactSchwartz g hgD hgS
  let f := (SchwartzMap.fourierTransformCLE ℂ).symm G
  refine ⟨f,?_,?_⟩
  · have hb0 : B 0=1 := B.one_of_mem_closedBall (by simp [B]; linarith)
    have hInt : 0 < ∫ y : DVec d,B y :=
      integral_pos_of_integrable_nonneg_nonzero B.continuous B.integrable B.nonneg'
        (by rw [hb0]; norm_num)
    have hf0 : f 0 = (∫ y : DVec d,B y : ℝ) := by
      change ((SchwartzMap.fourierTransformCLE ℂ).symm G : DVec d→ℂ) 0=_
      rw [SchwartzMap.fourierTransformCLE_symm_apply,Real.fourierIntegralInv_eq']
      simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
      exact Complex.ofRealCLM.integral_comp_comm B.integrable
    rw [hf0]
    exact_mod_cast hInt.ne'
  · intro ξ hξ
    have hh : SchwartzMap.fourierTransformCLE ℂ f=G :=
      (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply G
    change (SchwartzMap.fourierTransformCLE ℂ f) ξ=0
    rw [hh]
    change (B ξ:ℂ)=0
    have hball : ξ∉Metric.ball 0 B.rOut := by
      intro hh
      exact hξ (Metric.ball_subset_closedBall hh)
    rw [←B.support_eq] at hball
    simp [Function.notMem_support.mp hball]

lemma regionSchwartz_pos {d : ℕ} (c : ℝ) (hc : 0 < c) (f : 𝓢(DVec d,ℂ))
    (hf : f 0≠0) : 0 < regionNorm (Metric.closedBall 0 c) (schwartzEmbed d f) := by
  unfold regionNorm
  apply Real.sqrt_pos.2
  rw [ENNReal.toReal_pos_iff]
  refine ⟨?_,lt_top_iff_ne_top.mpr (regionEnergy_ne_top _ _)⟩
  have he : regionEnergy (Metric.closedBall 0 c) (schwartzEmbed d f)=
      ∫⁻ x in Metric.closedBall (0:DVec d) c,‖f x‖ₑ^2 := by
    unfold regionEnergy
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (f.coeFn_toLp 2 volume)] with x hx
    change schwartzEmbed d f x=f x at hx
    rw [hx]
  rw [he]
  apply (lintegral_pos_iff_support (f.continuous.measurable.enorm.pow_const 2)).2
  have hsup : Function.support (fun x : DVec d => ‖f x‖ₑ^2)=Function.support f := by
    ext x
    simp [Function.mem_support]
  rw [hsup,Measure.restrict_apply f.continuous.isOpen_support.measurableSet]
  have hopen : IsOpen (Function.support f ∩ Metric.ball 0 c) :=
    f.continuous.isOpen_support.inter Metric.isOpen_ball
  have hne : (Function.support f ∩ Metric.ball 0 c).Nonempty := ⟨0,hf,by simp [Metric.mem_ball,hc]⟩
  exact (hopen.measure_pos volume hne).trans_le (measure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall))

/-- Actual full reciprocal-ball lower threshold, with all real a,b,
arbitrary positive N, exact fixed positive norm ratio, and true Schwartz F. -/
theorem paper_R493_sharp : PaperR493Sharp := by
  intro d hd ν a b hν hν' ha ha' hb hb' hab
  let c := reciprocalConstant ν
  have hc : 0 < c := reciprocalConstant_pos hν'
  obtain ⟨f0,hf0,hfreq⟩ := compactFrequency_witness d c hc
  let F := schwartzEmbed d f0
  have hreg := regionSchwartz_pos c hc f0 hf0
  have hFn : 0 < ‖F‖ := hreg.trans_le (regionNorm_le_norm _ _)
  let α := regionNorm (Metric.closedBall 0 c) F / ‖F‖
  have hα : 0 < α := div_pos hreg hFn
  refine ⟨α,hα,?_⟩
  intro N hN
  let T := reciprocalClock a N
  have hT : 0 < T := reciprocalClock_pos a N
  let D := dilationChange (d:=d) T hT.ne'
  let fN := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ D f0
  have hgeom := reciprocalBall_geometry d N ν a b hd hν hν' ha ha' hab
  refine ⟨c/T,c*T,hgeom.1,hgeom.2.1,hgeom.2.2.1,hgeom.2.2.2.1,
    sharpA a N,sharpB a N,hgeom.2.2.2.2.1,hgeom.2.2.2.2.2.1,hgeom.2.2.2.2.2.2,
    fN,?_,?_,?_⟩
  · intro hz
    have hh := congrArg (fun g : 𝓢(DVec d,ℂ) => g 0) hz
    change f0 (D 0)=0 at hh
    rw [map_zero] at hh
    exact hf0 hh
  · unfold FreqSupport
    rw [←actualPullback_schwartz,actualFourierL2_pullback]
    let G := SchwartzMap.fourierTransformCLM ℂ f0
    rw [actualFourierL2_on_schwartz]
    filter_upwards [Lp.coeFn_smul (actualJacobianFactor D:ℂ) (actualPullback (actualDualChange D) (schwartzEmbed d G)),
      actualPullback_ae (actualDualChange D) (schwartzEmbed d G),
      (actualLinearChange_qmp (actualDualChange D)).ae_eq (G.coeFn_toLp 2 volume)] with ξ h1 h2 h3
    intro hξ
    rw [h1,Pi.smul_apply,h2]
    change schwartzEmbed d G (actualDualChange D ξ)=G (actualDualChange D ξ) at h3
    rw [h3]
    have hξ' : actualDualChange D ξ∉Metric.closedBall 0 c := by
      intro hx
      apply hξ
      change actualDualChange (dilationChange T hT.ne') ξ∈Metric.closedBall 0 c at hx
      rw [dilationDual_apply] at hx
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hT.le)] at hx
      rw [Metric.mem_closedBall,dist_zero_right]
      have h := mul_le_mul_of_nonneg_left hx hT.le
      rwa [←mul_assoc,mul_inv_cancel₀ hT.ne',one_mul,mul_comm T c] at h
    change (actualJacobianFactor D:ℂ) * 𝓕 (⇑f0) (actualDualChange D ξ)=0
    rw [hfreq _ hξ',mul_zero]
  · change regionNorm (Metric.closedBall 0 (c/T)) (schwartzEmbed d fN)=α*‖schwartzEmbed d fN‖
    rw [←actualPullback_schwartz]
    rw [←dilation_ball_preimage T c hT]
    rw [regionPullback_norm D Metric.isClosed_closedBall.measurableSet,actualPullback_norm]
    dsimp [α,F]
    field_simp [hFn.ne'] <;> ring

end
end R493
