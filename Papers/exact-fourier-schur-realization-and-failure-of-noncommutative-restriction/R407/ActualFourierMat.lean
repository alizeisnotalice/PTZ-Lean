import R407.ActualFlat
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section

section Pullback
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X} {ν:Measure Y}

def lpPullbackEquiv (e:X≃ᵐY) (h:MeasurePreserving e μ ν) :
    (Lp ℂ 2 ν) ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let T := Lp.compMeasurePreservingₗᵢ ℂ e h (p:=2) (E:=ℂ)
  let S := Lp.compMeasurePreservingₗᵢ ℂ e.symm (h.symm e) (p:=2) (E:=ℂ)
  have hsurj : Function.Surjective T := by
    intro x
    refine ⟨S x,?_⟩
    apply Lp.ext
    have hS := Lp.coeFn_compMeasurePreserving x (h.symm e)
    have hST := h.quasiMeasurePreserving.ae hS
    have hT := Lp.coeFn_compMeasurePreserving (S x) h
    filter_upwards [hST,hT] with t ht hs
    change T (S x) t = x t
    change S x (e t)=x (e.symm (e t)) at ht
    rw [show T (S x) t=S x (e t) from hs,ht]
    simp
  exact LinearIsometryEquiv.ofSurjective T hsurj

lemma lpPullbackEquiv_ae (e:X≃ᵐY) (h:MeasurePreserving e μ ν) (f:Lp ℂ 2 ν) :
    (lpPullbackEquiv e h f:X → ℂ)=ᵐ[μ] fun x=>f (e x) :=
  Lp.coeFn_compMeasurePreserving f h
end Pullback

def matEuclideanMeas (d:ℕ) : RealMat d ≃ᵐ R493.DVec (d*d) where
  toEquiv := (matEuclidean d).toEquiv
  measurable_toFun := (matEuclidean_measurePreserving d).measurable
  measurable_invFun := (matEuclidean d).symm.toContinuousLinearEquiv.continuous.measurable

abbrev MatL2 (d:ℕ) := Lp ℂ 2 (volume:Measure (RealMat d))

def matPullbackL2 (d:ℕ) : R493.ActualL2 (d*d) ≃ₗᵢ[ℂ] MatL2 d :=
  lpPullbackEquiv (matEuclideanMeas d) (matEuclidean_measurePreserving d)

/-- A genuine unitary Fourier transform on every full real matrix space,
transporting the independently proved actual Euclidean Schwartz completion. -/
def matFourierL2 (d:ℕ) : MatL2 d ≃ₗᵢ[ℂ] MatL2 d :=
  ((matPullbackL2 d).symm.trans (R493.actualFourierL2 (d*d))).trans (matPullbackL2 d)

def matFourierIntegral {d:ℕ} (f:RealMat d → ℂ) (ξ:RealMat d) : ℂ :=
  ∫ x : RealMat d,Complex.exp ((-2*Real.pi*matPairing x ξ:ℝ)*Complex.I)*f x

lemma matFourierIntegral_pullback {d:ℕ} (f:R493.DVec (d*d) → ℂ) (ξ:RealMat d) :
    matFourierIntegral (fun x=>f (matEuclidean d x)) ξ =
      𝓕 f (matEuclidean d ξ) := by
  rw [Real.fourierIntegral_eq']
  unfold matFourierIntegral
  have he (x:RealMat d) :
      Complex.exp ((-2*Real.pi*matPairing x ξ:ℝ)*Complex.I)*f (matEuclidean d x) =
      (fun a:R493.DVec (d*d)=>Complex.exp ((-2*Real.pi*⟪a,matEuclidean d ξ⟫:ℝ)*Complex.I)*f a) (matEuclidean d x) := by
    dsimp only
    rw [matEuclidean_inner]
  simp_rw [he]
  have hm : MeasurePreserving (matEuclideanMeas d) volume volume := matEuclidean_measurePreserving d
  have hh := hm.integral_comp'
    (fun a:R493.DVec (d*d)=>Complex.exp ((-2*Real.pi*⟪a,matEuclidean d ξ⟫:ℝ)*Complex.I)*f a)
  simpa [smul_eq_mul] using hh

def matSchwartzEmbed {d:ℕ} (f:𝓢(R493.DVec (d*d),ℂ)) : MatL2 d :=
  matPullbackL2 d (R493.schwartzEmbed (d*d) f)

theorem matFourierL2_on_schwartz {d:ℕ} (f:𝓢(R493.DVec (d*d),ℂ)) :
    matFourierL2 d (matSchwartzEmbed f) =ᵐ[volume]
      matFourierIntegral (fun x=>f (matEuclidean d x)) := by
  have hE : matFourierL2 d (matSchwartzEmbed f) =
      matSchwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) := by
    unfold matFourierL2 matSchwartzEmbed
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,R493.actualFourierL2_on_schwartz]
  rw [hE]
  have h := lpPullbackEquiv_ae (matEuclideanMeas d) (matEuclidean_measurePreserving d)
    (R493.schwartzEmbed (d*d) (SchwartzMap.fourierTransformCLM ℂ f))
  have hcore := (SchwartzMap.coeFn_toLp (SchwartzMap.fourierTransformCLM ℂ f) (p:=2) (μ:=volume))
  have hc := (matEuclidean_measurePreserving d).quasiMeasurePreserving.ae hcore
  filter_upwards [h,hc] with ξ hξ hξ'
  change matSchwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) ξ = _
  rw [show matSchwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) ξ =
    R493.schwartzEmbed (d*d) (SchwartzMap.fourierTransformCLM ℂ f) (matEuclidean d ξ) from hξ]
  change ((SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume) (matEuclidean d ξ)=_
  rw [hξ',matFourierIntegral_pullback]
  rfl

end
end R407
