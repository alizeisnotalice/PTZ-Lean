import R144.ActualRKernel

namespace R144.Actual
open Complex Set
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def conjCoeff (a:KernelSpan H):KernelSpan H:=Finsupp.mapRange (starRingEnd ℂ) (map_zero _) a

lemma conjCoeff_support (a:KernelSpan H):(conjCoeff a).support=a.support:=by
  unfold conjCoeff
  exact Finsupp.support_mapRange_of_injective _ _ (starRingEnd ℂ).injective

lemma conjCoeff_sub (a b:KernelSpan H):conjCoeff (a-b)=conjCoeff a-conjCoeff b:=by
  ext x
  simp [conjCoeff,map_sub]

def uSpan (a:RKernelSpan H):DruryHilbert H:=a.down
def vSpan (a:RKernelSpan H):DruryHilbert H:=conjCoeff a.down

lemma span_norm_identity (a:RKernelSpan H):
    ‖uSpan a‖^2+‖vSpan a‖^2=2*‖a‖^2:=by
  classical
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ)]
  unfold uSpan vSpan
  rw [UniformSpace.Completion.inner_coe,UniformSpace.Completion.inner_coe]
  change (kernelForm a.down a.down).re+(kernelForm (conjCoeff a.down) (conjCoeff a.down)).re=
    2*(rKernelForm a a).re
  let S:=a.down.support
  have he (g:Ball H→Ball H→ℂ):
      (∑ x∈S,∑ y∈S,g x y)=∑ x:{x//x∈S},∑ y:{y//y∈S},g x.val y.val:=by
    rw [Finset.sum_subtype S (fun _=>Iff.rfl)]
    apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_subtype S (fun _=>Iff.rfl) _
  unfold kernelForm rKernelForm Finsupp.sum
  simp only [conjCoeff_support]
  simp only [conjCoeff,Finsupp.mapRange_apply]
  -- all three finite quadratic sums have the same support
  change (∑ x∈S,∑ y∈S,conj (a.down x)*a.down y*K x.val y.val).re+
    (∑ x∈S,∑ y∈S,conj (conj (a.down x))*conj (a.down y)*K x.val y.val).re =
    2*(∑ x∈S,∑ y∈S,conj (a.down x)*a.down y*RK x y).re
  rw [he,he,he]
  have h:=R_quadratic_average (fun x:{x//x∈S}=>x.val) (fun x=>a.down x.val)
  linarith

lemma uSpan_bound (a:RKernelSpan H):‖uSpan a‖≤Real.sqrt 2*‖a‖:=by
  have h:=span_norm_identity a
  have hs:‖uSpan a‖^2≤(Real.sqrt 2*‖a‖)^2:=by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖vSpan a‖]
  nlinarith [norm_nonneg a,Real.sqrt_nonneg 2,show 0≤Real.sqrt 2*‖a‖ by positivity]

lemma vSpan_bound (a:RKernelSpan H):‖vSpan a‖≤Real.sqrt 2*‖a‖:=by
  have h:=span_norm_identity a
  have hs:‖vSpan a‖^2≤(Real.sqrt 2*‖a‖)^2:=by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖uSpan a‖]
  nlinarith [norm_nonneg a,Real.sqrt_nonneg 2,show 0≤Real.sqrt 2*‖a‖ by positivity]

lemma uSpan_uniformContinuous:UniformContinuous (@uSpan H _ _):=by
  refine (LipschitzWith.of_dist_le_mul (K:=2) ?_).uniformContinuous
  intro a b
  have he:uSpan (a-b)=uSpan a-uSpan b:=by
    change ((a.down-b.down:KernelSpan H):DruryHilbert H)=_
    rw [UniformSpace.Completion.coe_sub]
    rfl
  simpa only [dist_eq_norm,NNReal.coe_ofNat,he] using
    (uSpan_bound (a-b)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg (a-b)))

lemma vSpan_uniformContinuous:UniformContinuous (@vSpan H _ _):=by
  refine (LipschitzWith.of_dist_le_mul (K:=2) ?_).uniformContinuous
  intro a b
  have he:vSpan (a-b)=vSpan a-vSpan b:=by
    unfold vSpan
    change ((conjCoeff (a.down-b.down):KernelSpan H):DruryHilbert H)=_
    rw [conjCoeff_sub,UniformSpace.Completion.coe_sub]
  simpa only [dist_eq_norm,NNReal.coe_ofNat,he] using
    (vSpan_bound (a-b)).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg (a-b)))

def uExt : RealKernelHilbert H→DruryHilbert H:=UniformSpace.Completion.extension uSpan
def vExt : RealKernelHilbert H→DruryHilbert H:=UniformSpace.Completion.extension vSpan

lemma uExt_continuous:Continuous (@uExt H _ _):=UniformSpace.Completion.continuous_extension
lemma vExt_continuous:Continuous (@vExt H _ _):=UniformSpace.Completion.continuous_extension

@[simp] lemma uExt_coe (a:RKernelSpan H):uExt (a:RealKernelHilbert H)=uSpan a:=
  UniformSpace.Completion.extension_coe uSpan_uniformContinuous a
@[simp] lemma vExt_coe (a:RKernelSpan H):vExt (a:RealKernelHilbert H)=vSpan a:=
  UniformSpace.Completion.extension_coe vSpan_uniformContinuous a

theorem rKernel_norm_identity (a:RealKernelHilbert H):
    ‖uExt a‖^2+‖vExt a‖^2=2*‖a‖^2:=by
  refine UniformSpace.Completion.induction_on a ?_ ?_
  · exact isClosed_eq ((uExt_continuous.norm.pow 2).add (vExt_continuous.norm.pow 2))
      (continuous_const.mul (continuous_norm.pow 2))
  · intro a
    rw [uExt_coe,vExt_coe,UniformSpace.Completion.norm_coe,span_norm_identity]

lemma uExt_norm_bound (a:RealKernelHilbert H):‖uExt a‖≤Real.sqrt 2*‖a‖:=by
  have h:=rKernel_norm_identity a
  have hs:‖uExt a‖^2≤(Real.sqrt 2*‖a‖)^2:=by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖vExt a‖]
  nlinarith [norm_nonneg a,Real.sqrt_nonneg 2,show 0≤Real.sqrt 2*‖a‖ by positivity]

def uMap : RealKernelHilbert H→L[ℂ] DruryHilbert H where
  toLinearMap := {
    toFun := uExt
    map_add' := by
      intro a b
      refine UniformSpace.Completion.induction_on₂ a b ?_ ?_
      · exact isClosed_eq (uExt_continuous.comp (continuous_fst.add continuous_snd))
          ((uExt_continuous.comp continuous_fst).add (uExt_continuous.comp continuous_snd))
      · intro a b
        rw [←UniformSpace.Completion.coe_add,uExt_coe,uExt_coe,uExt_coe]
        change ((a.down+b.down:KernelSpan H):DruryHilbert H)=_
        rw [UniformSpace.Completion.coe_add]
        rfl
    map_smul' := by
      intro c a
      refine UniformSpace.Completion.induction_on a ?_ ?_
      · exact isClosed_eq (uExt_continuous.comp (continuous_const.smul continuous_id))
          (continuous_const.smul uExt_continuous)
      · intro a
        rw [←UniformSpace.Completion.coe_smul,uExt_coe,uExt_coe]
        change ((c•a.down:KernelSpan H):DruryHilbert H)=_
        rw [UniformSpace.Completion.coe_smul]
        rfl }
  cont := uExt_continuous

@[simp] lemma uMap_apply (a:RealKernelHilbert H):uMap a=uExt a:=rfl

lemma uMap_norm_bound:‖(uMap:RealKernelHilbert H→L[ℂ] DruryHilbert H)‖≤Real.sqrt 2:=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) uExt_norm_bound

@[simp] lemma uMap_kernelVector (x:Ball H):uMap (rKernelVector x)=kernelVector x:=by
  rw [uMap_apply,rKernelVector,uExt_coe,uSpan]
  rfl

theorem rKernelEval_adjoint (f:DruryHilbert H) (x:Ball H):
    rKernelEval (uMap.adjoint f) x=druryEval f x:=by
  unfold rKernelEval
  rw [ContinuousLinearMap.adjoint_inner_right,uMap_kernelVector]
  rfl

lemma rKernelEval_span_average (a:RKernelSpan H) (x:Ball H):
    rKernelEval (a:RealKernelHilbert H) x=
      (druryEval (uSpan a) x+conj (druryEval (vSpan a) x))/2:=by
  classical
  unfold rKernelEval druryEval rKernelVector kernelVector uSpan vSpan
  rw [UniformSpace.Completion.inner_coe,UniformSpace.Completion.inner_coe,UniformSpace.Completion.inner_coe]
  change rKernelForm (RKernelSpan.mk (Finsupp.single x 1)) a =
    (kernelForm (Finsupp.single x 1) a.down+conj (kernelForm (Finsupp.single x 1) (conjCoeff a.down)))/2
  simp [rKernelForm,kernelForm,Finsupp.sum_single_index]
  unfold Finsupp.sum
  rw [conjCoeff_support]
  simp only [conjCoeff,Finsupp.mapRange_apply, map_sum,map_mul,starRingEnd_self_apply]
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y hy
  rw [RK_average]
  ring

theorem rKernelEval_average (a:RealKernelHilbert H) (x:Ball H):
    rKernelEval a x=(druryEval (uExt a) x+conj (druryEval (vExt a) x))/2:=by
  refine UniformSpace.Completion.induction_on a ?_ ?_
  · apply isClosed_eq
    · exact continuous_const.inner continuous_id
    · exact (((continuous_const.inner uExt_continuous).add
        (Complex.continuous_conj.comp (continuous_const.inner vExt_continuous))).div_const 2)
  · intro a
    rw [uExt_coe,vExt_coe]
    exact rKernelEval_span_average a x

end
end R144.Actual
