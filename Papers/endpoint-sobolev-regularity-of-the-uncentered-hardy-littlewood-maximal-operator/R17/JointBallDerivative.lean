import R17.ActualWeakGradient
import R17.OptimalRadiusTailPoint
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 2700000
variable {d:ℕ} [Nonempty (Fin d)]

def vectorBallAvg (F:X d→X d) (c:X d) (r:ℝ):X d:=
  ((volume (ball (0:X d) 1)).toReal)⁻¹ • ∫u in ball (0:X d) 1,F (c+r • u) ∂volume

def radialBallAvg (F:X d→X d) (c:X d) (r:ℝ):ℝ:=
  ((volume (ball (0:X d) 1)).toReal)⁻¹ * ∫u in ball (0:X d) 1,@inner ℝ _ _ (F (c+r • u)) u ∂volume

def jointAvgDerivative (F:X d→X d) (z:X d×ℝ):(X d×ℝ)→L[ℝ]ℝ:=
  avgDifferential (vectorBallAvg F z.1 z.2) (radialBallAvg F z.1 z.2)

def paramVelocity (u:X d):(X d×ℝ)→L[ℝ](X d):=
  ContinuousLinearMap.fst ℝ (X d) ℝ+(ContinuousLinearMap.snd ℝ (X d) ℝ).smulRight u

@[simp] lemma paramVelocity_apply (u:X d) (v:X d×ℝ):paramVelocity u v=v.1+v.2 • u:=by
  simp [paramVelocity]

lemma paramVelocity_norm {u:X d} (hu:‖u‖≤1):‖paramVelocity u‖≤2:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [paramVelocity_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h1:‖v.1‖≤‖v‖:=norm_fst_le v
  have h2:‖v.2‖≤‖v‖:=norm_snd_le v
  have h3:‖v.2‖*‖u‖≤‖v‖:=by simpa using mul_le_mul h2 hu (norm_nonneg _) (norm_nonneg _)
  linarith

lemma paramVelocity_continuous:Continuous (paramVelocity (d:=d)):=by
  unfold paramVelocity
  exact continuous_const.add (ContinuousLinearMap.smulRightL ℝ (X d×ℝ) (X d) (ContinuousLinearMap.snd ℝ _ _)).continuous

lemma paramVelocity_deriv (u:X d)(z:X d×ℝ):
    HasFDerivAt (fun z:X d×ℝ=>z.1+z.2 • u) (paramVelocity u) z:=
  (paramVelocity u).hasFDerivAt

lemma actual_gradient_inner (g:X d→ℝ)(x v:X d):
    @inner ℝ _ _ (gradient g x) v=fderiv ℝ g x v:=by
  rw [←InnerProductSpace.toDual_apply,gradient,LinearIsometryEquiv.apply_symm_apply]

/-- Literal smooth joint parametric derivative on center and radius.
Only local boundedness on the compact parameter-by-unit-ball region
is used; no compact support assumption on the smooth input. -/
lemma smooth_joint_unitAvg_hasFDerivAt {g:X d→ℝ}(hg:ContDiff ℝ 1 g) (z:X d×ℝ):
    HasFDerivAt (fun z:X d×ℝ=>unitAvg g z.1 z.2)
      (jointAvgDerivative (gradient g) z) z:=by
  let μ:Measure (X d):=volume.restrict (ball 0 1)
  let f:=fun (z:X d×ℝ) (u:X d)=>g (z.1+z.2 • u)
  let f':=fun (z:X d×ℝ) (u:X d)=>(fderiv ℝ g (z.1+z.2 • u)).comp (paramVelocity u)
  have hf':Continuous (Function.uncurry f'):=by
    unfold f' Function.uncurry
    exact ((hg.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_comp (paramVelocity_continuous.comp continuous_snd)
  have hk:IsCompact ((closedBall z 1)×ˢclosedBall (0:X d) 1):=isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩:=hk.bddAbove_image hf'.norm.continuousOn
  have hbound:∀p∈closedBall z 1,∀u∈closedBall (0:X d) 1,‖f' p u‖≤B:=
    fun p hp u hu=>hB ⟨(p,u),⟨hp,hu⟩,rfl⟩
  have hD:∀p u,HasFDerivAt (fun z=>f z u) (f' p u) p:=fun p u=>
    ((hg.differentiable (by norm_num) (p.1+p.2 • u)).hasFDerivAt.comp p (paramVelocity_deriv u p))
  have H:HasFDerivAt (fun z=>∫u,f z u ∂μ) (∫u,f' z u ∂μ) z:=by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=μ) (F':=f') (ε:=1) (bound:=fun _=>B) one_pos
    · exact Eventually.of_forall fun p=>(hg.continuous.comp (by fun_prop : Continuous (fun u:X d=>p.1+p.2 • u))).aestronglyMeasurable
    · exact ((hg.continuous.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    · exact (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with u hu p hp
      exact hbound p (ball_subset_closedBall hp) u (ball_subset_closedBall hu)
    · exact integrableOn_const measure_ball_lt_top.ne
    · exact Eventually.of_forall fun u p _=>hD p u
  have H':=H.const_smul ((volume (ball (0:X d) 1)).toReal)⁻¹
  have heq:jointAvgDerivative (gradient g) z=((volume (ball (0:X d) 1)).toReal)⁻¹ • ∫u,f' z u ∂μ:=by
    apply ContinuousLinearMap.ext
    intro v
    have hI:Integrable (f' z) μ:=(hf'.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    have hG:Continuous (gradient g):=(InnerProductSpace.toDual ℝ (X d)).symm.continuous.comp (hg.continuous_fderiv (by norm_num))
    have hGI:Integrable (fun u=>gradient g (z.1+z.2 • u)) μ:=
      (hG.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    have hRadI:Integrable (fun u=>@inner ℝ _ _ (gradient g (z.1+z.2 • u)) u) μ:=
      ((hG.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).inner continuous_id).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    simp only [jointAvgDerivative,avgDifferential_apply,vectorBallAvg,radialBallAvg,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hI,real_inner_smul_left]
    have he:@inner ℝ _ _ (∫u,gradient g (z.1+z.2 • u) ∂μ) v.1=
        ∫u,@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1 ∂μ:=by
      rw [real_inner_comm]
      have H:=(innerSL ℝ v.1).integral_comp_comm hGI
      refine H.symm.trans (integral_congr_ae (Eventually.of_forall ?_))
      intro u
      change @inner ℝ _ _ v.1 (gradient g (z.1+z.2 • u))= @inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1
      exact real_inner_comm _ _
    change _=((volume (ball (0:X d) 1)).toReal)⁻¹*∫u,f' z u v ∂μ
    rw [he]
    have hh : (fun u=>f' z u v)=(fun u=>@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1+
        v.2*@inner ℝ _ _ (gradient g (z.1+z.2 • u)) u):=by
      funext u
      change fderiv ℝ g (z.1+z.2 • u) (paramVelocity u v)=@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1+v.2*@inner ℝ _ _ (gradient g (z.1+z.2 • u)) u
      rw [paramVelocity_apply,←actual_gradient_inner,
        inner_add_right,real_inner_smul_right]
    have hI1:Integrable (fun u=>@inner ℝ _ _ (gradient g (z.1+z.2 • u)) v.1) μ:=
      ((hG.comp (show Continuous (fun u:X d=>z.1+z.2 • u) by fun_prop)).inner (continuous_const (y:=v.1))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:X d) 1) |>.mono_set ball_subset_closedBall
    rw [hh,integral_add hI1 (hRadI.const_mul _),integral_const_mul]
    ring
  have hfun:(fun p:X d×ℝ=>unitAvg g p.1 p.2)=(fun p=>((volume (ball (0:X d) 1)).toReal)⁻¹ • ∫u,f p u ∂μ):=by
    funext p
    simp only [unitAvg,R136.ballAvg,μ,f,div_eq_inv_mul,smul_eq_mul]
  rw [hfun,heq]
  exact H'

end
end R17
