import R407.ActualMeasuredField
namespace R407
open MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d:ℕ} {Γ:Type*} [Group Γ]
variable (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)

lemma matPairing_add_left (v w ξ:RealMat d) :
    matPairing (v+w) ξ=matPairing v ξ+matPairing w ξ := by
  rw [matPairing,Matrix.transpose_add,Matrix.add_mul,Matrix.trace_add]; rfl

def affineMat (v:RealMat d) (g:Γ) : RealMat d ≃ᵐ RealMat d where
  toFun w := v+matrixAction ρ g w
  invFun w := matrixAction ρ g⁻¹ (w-v)
  left_inv w := by
    change matrixAction ρ g⁻¹ (v+matrixAction ρ g w-v)=w
    rw [add_sub_cancel_left,←matrixAction_mul,inv_mul_cancel,matrixAction_one]
  right_inv w := by
    change v+matrixAction ρ g (matrixAction ρ g⁻¹ (w-v))=w
    rw [←matrixAction_mul,mul_inv_cancel,matrixAction_one,add_sub_cancel]
  measurable_toFun := (continuous_const.add (matrixAction_cont ρ g)).measurable
  measurable_invFun := (matrixAction_cont ρ g⁻¹).measurable.comp (continuous_id.sub continuous_const).measurable

lemma affineMat_preserving (v:RealMat d) (g:Γ) :
    MeasurePreserving (affineMat ρ v g) volume volume := by
  haveI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  exact (measurePreserving_add_left volume v).comp (matrixAction_measurePreserving ρ g)

def matChar (v ξ:RealMat d) : ℂ :=
  Complex.exp ((-2*Real.pi*matPairing v ξ:ℝ)*Complex.I)

lemma matChar_norm (v ξ:RealMat d) : ‖matChar v ξ‖=1 := by
  simp [matChar,Complex.norm_exp]

lemma matChar_affine (v w ξ:RealMat d) (g:Γ) :
    matChar (affineMat ρ v g w) ξ =
      matChar v ξ * matChar w (realDualAct ρ g⁻¹ ξ) := by
  change matChar (v+matrixAction ρ g w) ξ=_
  have h : matPairing (matrixAction ρ g w) ξ=matPairing w (realDualAct ρ g⁻¹ ξ) := by
    unfold matrixAction realDualAct
    rw [map_inv]
    exact matPairing_alphaAct_betaAct (ρ g) w ξ
  unfold matChar
  rw [matPairing_add_left,h,←Complex.exp_add]
  push_cast
  ring_nf

/-- Actual Fourier change of variables on every physical fiber, using the
genuine Lebesgue-preserving affine map. This proves the pointwise integral
covariance in §3 independently of an L² multiplier or norm assumption. -/
theorem actual_fourier_affine (f:RealMat d → ℂ) (v ξ:RealMat d) (g:Γ) :
    matFourierIntegral (f ∘ (affineMat ρ v g).symm) ξ =
      matChar v ξ * matFourierIntegral f (realDualAct ρ g⁻¹ ξ) := by
  unfold matFourierIntegral
  change ∫ x,matChar x ξ*f ((affineMat ρ v g).symm x) = _
  let F : RealMat d → ℂ := fun x=>matChar x ξ*f ((affineMat ρ v g).symm x)
  have hi := (affineMat_preserving ρ v g).integral_comp' F
  rw [←show ∫ x,F x = _ from rfl,←hi]
  change (∫ w,matChar (affineMat ρ v g w) ξ * f ((affineMat ρ v g).symm (affineMat ρ v g w))) = _
  simp_rw [MeasurableEquiv.symm_apply_apply,matChar_affine]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp only [matChar,mul_assoc]

end
end R407
