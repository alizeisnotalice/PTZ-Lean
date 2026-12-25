import R407.ActualAffineSchwartz
namespace R407
open MeasureTheory Filter Matrix
open scoped ENNReal SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

lemma matChar_cont (v:RealMat d) : Continuous (matChar v) := by
  have hpair : Continuous (fun ξ:RealMat d=>matPairing v ξ) := by
    simp_rw [←matEuclidean_inner]
    exact continuous_const.inner (matEuclidean d).toContinuousLinearEquiv.continuous
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul hpair)).mul continuous_const)

def frequencyBeta (g:Γ) : RealMat d ≃ᵐ RealMat d :=
  affineMat (dualRep ρ) 0 g⁻¹

lemma frequencyBeta_apply (g:Γ) (ξ:RealMat d) :
    frequencyBeta ρ g ξ=realDualAct ρ g⁻¹ ξ := by
  change 0+matrixAction (dualRep ρ) g⁻¹ ξ=_
  rw [zero_add,dualRep_act_eq]
  rfl

lemma frequencyBeta_preserving (g:Γ) :
    MeasurePreserving (frequencyBeta ρ g) volume volume :=
  affineMat_preserving (dualRep ρ) 0 g⁻¹

def scalarPhysicalAffine (v:RealMat d) (g:Γ) : MatL2 d ≃ₗᵢ[ℂ] MatL2 d :=
  lpPullbackEquiv (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g))

def scalarFrequencyAffine (v:RealMat d) (g:Γ) : MatL2 d →L[ℂ] MatL2 d :=
  (boundedMulOp (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le)).comp
    (lpPullbackEquiv (frequencyBeta ρ g) (frequencyBeta_preserving ρ g)).toContinuousLinearEquiv.toContinuousLinearMap

lemma scalarFrequencyAffine_ae (v:RealMat d) (g:Γ) (f:MatL2 d) :
    (scalarFrequencyAffine ρ v g f:RealMat d→ℂ)=ᵐ[volume]
      fun ξ=>matChar v ξ*f (realDualAct ρ g⁻¹ ξ) := by
  let U:=lpPullbackEquiv (frequencyBeta ρ g) (frequencyBeta_preserving ρ g)
  have hu := lpPullbackEquiv_ae (frequencyBeta ρ g) (frequencyBeta_preserving ρ g) f
  have hb := boundedMulOp_ae (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le) (U f)
  filter_upwards [hu,hb] with ξ h1 h2
  change boundedMulOp (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le) (U f) ξ=_
  rw [h2,h1,frequencyBeta_apply]

lemma scalarCovariance_on_schwartz (v:RealMat d) (g:Γ) (f:𝓢(R493.DVec (d*d),ℂ)) :
    matFourierL2 d (scalarPhysicalAffine ρ v g (matSchwartzEmbed f)) =
      scalarFrequencyAffine ρ v g (matFourierL2 d (matSchwartzEmbed f)) := by
  rw [show scalarPhysicalAffine ρ v g (matSchwartzEmbed f)=matSchwartzEmbed (affineSchwartz ρ g v f)
    from physicalAffine_on_schwartz ρ g v f]
  apply Lp.ext
  have h1 := matFourierL2_on_schwartz (affineSchwartz ρ g v f)
  have h2 := scalarFrequencyAffine_ae ρ v g (matFourierL2 d (matSchwartzEmbed f))
  have h3 := (betaAct_measurePreserving (ρ g⁻¹)).quasiMeasurePreserving.ae (matFourierL2_on_schwartz f)
  filter_upwards [h1,h2,h3] with ξ hx1 hx2 hx3
  change matFourierL2 d (matSchwartzEmbed f) (realDualAct ρ g⁻¹ ξ)=matFourierIntegral (fun x=>f (matEuclidean d x)) (realDualAct ρ g⁻¹ ξ) at hx3
  rw [hx1,hx2,hx3]
  have he : (fun x=>affineSchwartz ρ g v f (matEuclidean d x)) =
    (fun x=>f (matEuclidean d x)) ∘ (affineMat ρ v g).symm := by
    funext x
    exact affineSchwartz_apply ρ g v x f
  rw [he]
  exact actual_fourier_affine ρ (fun x=>f (matEuclidean d x)) v ξ g

/-- Actual L² Fourier conjugation of every determinant-one affine change
of physical coordinates, extended from the proved Schwartz integral identity
by genuine dense range and continuity. -/
theorem scalarFourier_covariance (v:RealMat d) (g:Γ) (f:MatL2 d) :
    matFourierL2 d (scalarPhysicalAffine ρ v g f) =
      scalarFrequencyAffine ρ v g (matFourierL2 d f) := by
  have h := matSchwartzEmbed_dense (d:=d)
  exact congrFun (h.equalizer ((matFourierL2 d).continuous.comp (scalarPhysicalAffine ρ v g).continuous)
    ((scalarFrequencyAffine ρ v g).continuous.comp (matFourierL2 d).continuous)
    (funext (fun s=>scalarCovariance_on_schwartz ρ v g s))) f

end
end R407
