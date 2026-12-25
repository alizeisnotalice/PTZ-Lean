import R407.ActualBoundedMul
namespace R407
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ}

def productLabelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C) :
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) →L[ℂ]
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  boundedMulOp (fun p:RealMat d×Γ=>m p.2)
    ((measurable_of_countable m).comp measurable_snd) (fun p=>hm p.2)

lemma productLabelMul_ae (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    (productLabelMul m hm f:RealMat d×Γ → ℂ)=ᵐ[volume.prod Measure.count] fun p=>m p.2*f p :=
  boundedMulOp_ae _ _ _ f

lemma fiberLp_labelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) (g:Γ) :
    fiberLp volume (productLabelMul m hm f) g=m g • fiberLp volume f g := by
  have h := (counted_ae_eq volume (Lp.stronglyMeasurable (productLabelMul m hm f)).measurable
    (((measurable_of_countable m).comp measurable_snd).mul (Lp.stronglyMeasurable f).measurable)).mp
    (productLabelMul_ae m hm f) g
  apply Lp.ext
  filter_upwards [fiberLp_ae volume (productLabelMul m hm f) g,fiberLp_ae volume f g,
    Lp.coeFn_smul (m g) (fiberLp volume f g),h] with x h1 h2 h3 h4
  change fiberLp volume (productLabelMul m hm f) g x=(m g • fiberLp volume f g) x
  rw [h1,h3]
  change productLabelMul m hm f (x,g)=m g * fiberLp volume f g x
  rw [h4,h2]
  rfl

lemma partialCoefficients_LabelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) (g:Γ) :
    partialCoefficients d (productLabelMul m hm f) g=m g • partialCoefficients d f g := by
  unfold partialCoefficients
  rw [fiberLp_labelMul m hm f g,LinearIsometryEquiv.map_smul]

variable (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- The actual physical multiplication by the continuous constant-in-vector
symbol, on all Haar L² convolution vectors. -/
def haarLabelMul (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C) :
    HaarHilbert (actualHaar ρ) →L[ℂ] HaarHilbert (actualHaar ρ) :=
  (actualHaarToProduct ρ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((productLabelMul m hm).comp (actualHaarToProduct ρ).toContinuousLinearEquiv.toContinuousLinearMap)

lemma haarLabelMul_coords (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)) :
    actualHaarToProduct ρ (haarLabelMul ρ m hm f)=productLabelMul m hm (actualHaarToProduct ρ f) := by
  change actualHaarToProduct ρ ((actualHaarToProduct ρ).symm _)=_
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem haarLabelMul_ae (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)) :
    (haarLabelMul ρ m hm f:ActualG ρ→ℂ)=ᵐ[actualHaar ρ]
      fun x=>m (actualGCoords ρ x).2*f x := by
  let e:=actualGMeasEquiv ρ
  have he:=actualHaar_coords ρ
  have h1:=lpPullbackEquiv_ae e he (productLabelMul m hm (actualHaarToProduct ρ f))
  have h2:=he.quasiMeasurePreserving.ae (productLabelMul_ae m hm (actualHaarToProduct ρ f))
  have h3:=lpPullbackEquiv_ae e he (actualHaarToProduct ρ f)
  have hf:lpPullbackEquiv e he (actualHaarToProduct ρ f)=f :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hf] at h3
  filter_upwards [h1,h2,h3] with x hx1 hx2 hx3
  change lpPullbackEquiv e he (productLabelMul m hm (actualHaarToProduct ρ f)) x=m (e x).2*f x
  rw [hx1,hx2,←hx3]

theorem haarLabelMul_phase_isometry (m:Γ→ℂ) (hm:∀g,‖m g‖=1)
    (f:HaarHilbert (actualHaar ρ)) :
    ‖haarLabelMul ρ m (fun g=>(hm g).le) f‖=‖f‖ := by
  rw [←(actualHaarToProduct ρ).norm_map,haarLabelMul_coords]
  have h:=boundedMulOp_norm (μ:=((volume:Measure (RealMat d)).prod (Measure.count:Measure Γ)))
    (fun p:RealMat d×Γ=>m p.2) ((measurable_of_countable m).comp measurable_snd)
    (fun p=>(hm p.2).le) (fun p=>hm p.2) (actualHaarToProduct ρ f)
  change ‖boundedMulOp _ _ _ (actualHaarToProduct ρ f)‖=‖f‖
  rw [h,LinearIsometryEquiv.norm_map]

/-- Genuine L² version of the intertwining in §4 on every Haar vector.
The actual physical coefficient multiplication becomes the Schur product
in every pair of countable orbit indices, almost everywhere over all V*. -/
theorem actual_L2_Schur_intertwine (m:Γ→ℂ) {C:ℝ} (hm:∀g,‖m g‖≤C)
    (f:HaarHilbert (actualHaar ρ)) (t s:Γ) :
    (fun x=>actualField ρ (fun g=>partialCoefficients d
      (actualHaarToProduct ρ (haarLabelMul ρ m hm f)) g) x t s)
    =ᵐ[volume] fun x=>m (t*s⁻¹)*actualField ρ
      (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s := by
  rw [haarLabelMul_coords]
  have h := Lp.coeFn_smul (m (t*s⁻¹)) (partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹))
  rw [←partialCoefficients_LabelMul m hm (actualHaarToProduct ρ f) (t*s⁻¹)] at h
  have hp:MeasurePreserving (realDualAct ρ t) volume volume:=betaAct_measurePreserving (ρ t)
  exact hp.quasiMeasurePreserving.ae h

end
end R407
