import R407.ActualScalarCovariance
namespace R407
open MeasureTheory Filter Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

lemma actualHaarToProduct_ae (f:HaarHilbert (actualHaar ρ)) :
    (actualHaarToProduct ρ f:RealMat d×Γ→ℂ)=ᵐ[volume.prod Measure.count] fun p=>f ((actualGMeasEquiv ρ).symm p) := by
  let e:=actualGMeasEquiv ρ
  have h := lpPullbackEquiv_ae e (actualHaar_coords ρ) (actualHaarToProduct ρ f)
  have hident:lpPullbackEquiv e (actualHaar_coords ρ) (actualHaarToProduct ρ f)=f :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hident] at h
  have he := (actualHaar_coords ρ).symm e
  filter_upwards [he.quasiMeasurePreserving.ae h] with p hp
  change f (e.symm p)=actualHaarToProduct ρ f (e (e.symm p)) at hp
  rw [MeasurableEquiv.apply_symm_apply] at hp
  exact hp.symm

lemma physRegCoords_measurePreserving (v:RealMat d) (g:Γ) :
    MeasurePreserving (fun p:RealMat d×Γ=>((affineMat ρ v g).symm p.1,g⁻¹*p.2))
      ((volume:Measure (RealMat d)).prod Measure.count) (volume.prod Measure.count) := by
  letI : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩
  exact ((affineMat_preserving ρ v g).symm (affineMat ρ v g)).prod
    (measurePreserving_mul_left Measure.count g⁻¹)

lemma physicalRegular_product_ae (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f):RealMat d×Γ→ℂ)
    =ᵐ[volume.prod Measure.count] fun p=>actualHaarToProduct ρ f ((affineMat ρ v g).symm p.1,g⁻¹*p.2) := by
  let e:=actualGMeasEquiv ρ
  have h1 := actualHaarToProduct_ae ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  have h2 := ((actualHaar_coords ρ).symm e).quasiMeasurePreserving.ae (actual_leftRegular_formula ρ v g f)
  have h3 := (physRegCoords_measurePreserving ρ v g).quasiMeasurePreserving.ae (actualHaarToProduct_ae ρ f)
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  rw [hp1,hp2,hp3]
  rfl

lemma regularFiber_eq (v:RealMat d) (g t:Γ) (f:HaarHilbert (actualHaar ρ)) :
    fiberLp volume (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) t =
      scalarPhysicalAffine ρ v g (fiberLp volume (actualHaarToProduct ρ f) (g⁻¹*t)) := by
  let h:=actualHaarToProduct ρ f
  let h':=actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  have H := (counted_ae_eq volume (Lp.stronglyMeasurable h').measurable
    ((Lp.stronglyMeasurable h).measurable.comp (physRegCoords_measurePreserving ρ v g).measurable)).mp
    (physicalRegular_product_ae ρ v g f) t
  have h1 := fiberLp_ae volume h' t
  have h2 := lpPullbackEquiv_ae (affineMat ρ v g).symm
    ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (fiberLp volume h (g⁻¹*t))
  have h3 := ((affineMat_preserving ρ v g).symm (affineMat ρ v g)).quasiMeasurePreserving.ae
    (fiberLp_ae volume h (g⁻¹*t))
  apply Lp.ext
  filter_upwards [H,h1,h2,h3] with x hx hx1 hx2 hx3
  change fiberLp volume h' t x=scalarPhysicalAffine ρ v g (fiberLp volume h (g⁻¹*t)) x
  rw [hx1,hx]
  change h ((affineMat ρ v g).symm x,g⁻¹*t) =
    lpPullbackEquiv (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (fiberLp volume h (g⁻¹*t)) x
  rw [hx2,hx3]

lemma regularFourierFiber_eq (v:RealMat d) (g t:Γ) (f:HaarHilbert (actualHaar ρ)) :
    partialCoefficients d (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) t =
      scalarFrequencyAffine ρ v g (partialCoefficients d (actualHaarToProduct ρ f) (g⁻¹*t)) := by
  unfold partialCoefficients
  rw [regularFiber_eq,scalarFourier_covariance]

/-- Exact partial-Fourier conjugation of the genuine regular representation,
on every Haar L² vector and all countably many group labels. -/
theorem actual_regular_Fourier_covariance (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (actualGroupPartialFourier ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f):RealMat d×Γ→ℂ)
      =ᵐ[volume.prod Measure.count]
      fun p=>matChar v p.1*actualGroupPartialFourier ρ f (realDualAct ρ g⁻¹ p.1,g⁻¹*p.2) := by
  let u:=actualGroupPartialFourier ρ f
  let u':=actualGroupPartialFourier ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  let F:RealMat d×Γ→ℂ:=fun p=>matChar v p.1*u (realDualAct ρ g⁻¹ p.1,g⁻¹*p.2)
  have hFm:Measurable F := by
    apply measurable_from_prod_countable
    intro i
    change Measurable (fun x:RealMat d=>matChar v x*u (realDualAct ρ g⁻¹ x,g⁻¹*i))
    exact (matChar_cont v).measurable.mul ((Lp.stronglyMeasurable u).measurable.comp
      ((realDualAct_measurable ρ g⁻¹).prodMk (show Measurable (fun _:RealMat d=>g⁻¹*i) from measurable_const)))
  apply (counted_ae_eq volume (Lp.stronglyMeasurable u').measurable hFm).mpr
  intro t
  have h1 := (counted_ae_eq volume (Lp.stronglyMeasurable u').measurable
    (measurable_from_prod_countable (fun j=>(Lp.stronglyMeasurable (partialCoefficients d
      (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) j)).measurable))).mp
    (actualGroupPartialFourier_ae ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) t
  have h2 := scalarFrequencyAffine_ae ρ v g (partialCoefficients d (actualHaarToProduct ρ f) (g⁻¹*t))
  rw [←regularFourierFiber_eq] at h2
  have h3 := (counted_ae_eq volume (Lp.stronglyMeasurable u).measurable
    (measurable_from_prod_countable (fun j=>(Lp.stronglyMeasurable (partialCoefficients d (actualHaarToProduct ρ f) j)).measurable))).mp
    (actualGroupPartialFourier_ae ρ f) (g⁻¹*t)
  have h4 := (betaAct_measurePreserving (ρ g⁻¹)).quasiMeasurePreserving.ae h3
  filter_upwards [h1,h2,h4] with ξ hξ1 hξ2 hξ4
  change u' (ξ,t) = matChar v ξ * u (realDualAct ρ g⁻¹ ξ,g⁻¹*t)
  change u (realDualAct ρ g⁻¹ ξ,g⁻¹*t)=partialCoefficients d (actualHaarToProduct ρ f) (g⁻¹*t) (realDualAct ρ g⁻¹ ξ) at hξ4
  rw [hξ1,hξ2,hξ4]

end
end R407
