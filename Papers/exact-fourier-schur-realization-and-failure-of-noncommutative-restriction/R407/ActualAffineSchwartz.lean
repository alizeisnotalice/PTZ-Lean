import R407.ActualBoundedMul
namespace R407
open MeasureTheory Filter Matrix
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

section Generic
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma affine_temperate (L:E ≃L[ℝ] E) (c:E) :
    (fun x=>L (x-c)).HasTemperateGrowth := by
  have hD (x:E) : HasFDerivAt (fun y=>L (y-c)) L.toContinuousLinearMap x := by
    change HasFDerivAt ((L:E→E) ∘ fun y=>y-c) L.toContinuousLinearMap x
    simpa only [ContinuousLinearMap.comp_id] using (L.toContinuousLinearMap.hasFDerivAt (x:=x-c)).comp x ((hasFDerivAt_id x).sub_const c)
  have he : fderiv ℝ (fun x=>L (x-c))=fun _=>L.toContinuousLinearMap := by
    funext x
    exact (hD x).fderiv
  apply Function.HasTemperateGrowth.of_fderiv (by rw [he];exact Function.HasTemperateGrowth.const _) (fun x=>(hD x).differentiableAt)
    (k:=1) (C:=‖L.toContinuousLinearMap‖*(1+‖c‖))
  intro x
  simp only [pow_one]
  refine (L.toContinuousLinearMap.le_opNorm (x-c)).trans ?_
  have hn:=norm_sub_le x c
  have h : ‖x-c‖≤(1+‖c‖)*(1+‖x‖) := by nlinarith [mul_nonneg (norm_nonneg c) (norm_nonneg x),norm_nonneg c,norm_nonneg x]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma affine_antilip (L:E ≃L[ℝ] E) (c:E) :
    ∃K:ℝ≥0,AntilipschitzWith K (fun x=>L (x-c)) := by
  refine ⟨‖L.symm.toContinuousLinearMap‖₊,?_⟩
  intro x y
  simpa only [edist_dist,dist_sub_right] using L.antilipschitz (x-c) (y-c)

end Generic

variable {Γ:Type*} [Group Γ] {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

def matLinearAction (g:Γ) : RealMat d ≃ₗ[ℝ] RealMat d where
  toFun:=matrixAction ρ g
  invFun:=matrixAction ρ g⁻¹
  left_inv x:=by rw [←matrixAction_mul,inv_mul_cancel,matrixAction_one]
  right_inv x:=by rw [←matrixAction_mul,mul_inv_cancel,matrixAction_one]
  map_add' x y:=by
    change alphaAct (ρ g) (x+y)=alphaAct (ρ g) x+alphaAct (ρ g) y
    exact Matrix.mul_add _ _ _
  map_smul' c x:=by
    change alphaAct (ρ g) (c•x)=c•alphaAct (ρ g) x
    unfold alphaAct
    exact Matrix.mul_smul _ _ _

def matEuclideanAction (g:Γ) : R493.DVec (d*d) ≃L[ℝ] R493.DVec (d*d) :=
  (((matEuclidean d).symm.trans (matLinearAction ρ g)).trans (matEuclidean d)).toContinuousLinearEquiv

lemma matEuclideanAction_apply (g:Γ) (x:RealMat d) :
    matEuclideanAction ρ g (matEuclidean d x)=matEuclidean d (matrixAction ρ g x) := by
  change matEuclidean d (matrixAction ρ g ((matEuclidean d).symm (matEuclidean d x)))=_
  rw [LinearEquiv.symm_apply_apply]

def affineSchwartz (g:Γ) (v:RealMat d) (f:𝓢(R493.DVec (d*d),ℂ)) :
    𝓢(R493.DVec (d*d),ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (affine_temperate (matEuclideanAction ρ g⁻¹) (matEuclidean d v))
    (affine_antilip (matEuclideanAction ρ g⁻¹) (matEuclidean d v)).choose_spec f

lemma affineSchwartz_apply (g:Γ) (v x:RealMat d) (f:𝓢(R493.DVec (d*d),ℂ)) :
    affineSchwartz ρ g v f (matEuclidean d x)=f (matEuclidean d ((affineMat ρ v g).symm x)) := by
  change f (matEuclideanAction ρ g⁻¹ (matEuclidean d x-matEuclidean d v))=_
  rw [←map_sub,matEuclideanAction_apply]
  rfl

lemma matSchwartzEmbed_ae (f:𝓢(R493.DVec (d*d),ℂ)) :
    (matSchwartzEmbed f:RealMat d→ℂ)=ᵐ[volume] fun x=>f (matEuclidean d x) := by
  have h1:=lpPullbackEquiv_ae (matEuclideanMeas d) (matEuclidean_measurePreserving d) (R493.schwartzEmbed (d*d) f)
  have h2:=(matEuclidean_measurePreserving d).quasiMeasurePreserving.ae (SchwartzMap.coeFn_toLp f (p:=2) (μ:=volume))
  exact h1.trans h2

lemma matSchwartzEmbed_dense : DenseRange (matSchwartzEmbed (d:=d)) := by
  have h1 : DenseRange (fun f:𝓢(R493.DVec (d*d),ℂ)=>R493.schwartzEmbed (d*d) f) :=
    R493.actualSchwartz_dense
  exact (matPullbackL2 d).surjective.denseRange.comp h1 (matPullbackL2 d).continuous

lemma physicalAffine_on_schwartz (g:Γ) (v:RealMat d) (f:𝓢(R493.DVec (d*d),ℂ)) :
    lpPullbackEquiv (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (matSchwartzEmbed f) =
    matSchwartzEmbed (affineSchwartz ρ g v f) := by
  have h1:=lpPullbackEquiv_ae (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (matSchwartzEmbed f)
  have h2:=((affineMat_preserving ρ v g).symm (affineMat ρ v g)).quasiMeasurePreserving.ae (matSchwartzEmbed_ae f)
  apply Lp.ext
  filter_upwards [h1,h2,matSchwartzEmbed_ae (affineSchwartz ρ g v f)] with x hx1 hx2 hx3
  rw [hx1,hx2,hx3,affineSchwartz_apply]

end
end R407
