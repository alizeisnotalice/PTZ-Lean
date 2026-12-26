import R157.ActualFourierAffine
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
namespace R157
open Set Filter Real MeasureTheory FourierTransform SchwartzMap UnitAddTorus
open scoped ENNReal Topology BigOperators FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

lemma schwartz_translate_growth (k:ZVec (d+1)):Function.HasTemperateGrowth (fun x:X (d+1)=>x+latticeVec k):=
  (ContinuousLinearMap.id ℝ (X (d+1))).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)
def schwartzTranslate (k:ZVec (d+1)) : 𝓢(X (d+1),ℂ)→L[ℂ]𝓢(X (d+1),ℂ):=
  SchwartzMap.compCLMOfAntilipschitz ℂ (schwartz_translate_growth k)
    (show AntilipschitzWith 1 (fun x:X (d+1)=>x+latticeVec k) from (isometry_add_right _).antilipschitz)
lemma schwartzTranslate_apply (k:ZVec (d+1))(f:𝓢(X (d+1),ℂ))(x:X (d+1)):
    schwartzTranslate k f x=f (x+latticeVec k):=rfl

def schwartzSpatialAffine (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:𝓢(X (d+1),ℂ)):𝓢(X (d+1),ℂ):=
  (Real.sqrt ((detAbs A)^j):ℂ)•SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A^j) (schwartzTranslate k f)
lemma schwartzSpatialAffine_apply (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:𝓢(X (d+1),ℂ))(x:X (d+1)):
    schwartzSpatialAffine A j k f x=(Real.sqrt ((detAbs A)^j):ℂ)*f ((A^j) x+latticeVec k):=rfl
lemma actualSpatialAffine_schwartz (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:𝓢(X (d+1),ℂ)):
    actualSpatialAffine A j k (f.toLp 2)= (schwartzSpatialAffine A j k f).toLp 2:=by
  apply Lp.ext
  have h1:=actualSpatialAffine_ae A j k (f.toLp 2)
  have h2:=(((measurePreserving_add_right (volume:Measure (X (d+1))) (latticeVec k)).quasiMeasurePreserving).comp
    (dilation_quasi (A^j))).ae_eq (f.coeFn_toLp 2)
  have hS:((schwartzSpatialAffine A j k f).toLp 2 (volume:Measure (X (d+1))))=ᵐ[volume]
      (schwartzSpatialAffine A j k f : X (d+1)→ℂ):=(schwartzSpatialAffine A j k f).coeFn_toLp 2
  filter_upwards [h1,h2,hS] with x h1 h2 hS
  change actualSpatialAffine A j k (f.toLp 2 (volume:Measure (X (d+1)))) x=((schwartzSpatialAffine A j k f).toLp 2 (volume:Measure (X (d+1)))) x
  rw [h1,hS,schwartzSpatialAffine_apply]
  simp only [Function.comp_apply] at h2
  rw [h2]
lemma normalized_sqrt_inv {x:ℝ}(hx:0<x):
    Real.sqrt x*x⁻¹=Real.sqrt x⁻¹:=by
  have hS:0<Real.sqrt x:=Real.sqrt_pos.2 hx
  rw [Real.sqrt_inv]
  field_simp [hS.ne',hx.ne']
  nlinarith [Real.sq_sqrt hx.le]

/-- Genuine Fourier covariance on the dense Schwartz class, no
abstract affine-covariance lemma assumed. -/
lemma fourier_schwartz_spatialAffine (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:𝓢(X (d+1),ℂ))(ξ:X (d+1)):
    (𝓕 (schwartzSpatialAffine A j k f)) ξ=
      (Real.sqrt ((detAbs (adjointAut A))^(-j)):ℂ)*
      (𝓕 f) (((adjointAut A)^(-j)) ξ)*positivePhase (adjointAut A) j k ξ:=by
  rw [SchwartzMap.fourier_coe]
  have hF:((schwartzSpatialAffine A j k f):X (d+1)→ℂ)= (Real.sqrt ((detAbs A)^j):ℂ)•
      ((fun x=>f (x+latticeVec k)) ∘ (A^j)):=by funext x;rfl
  rw [hF]
  let g:X (d+1)→ℂ:=fun x=>f (x+latticeVec k)
  have hM:Measurable g:=f.continuous.measurable.comp (measurable_id.add_const _)
  have hScalar:∀(u:X (d+1)→ℂ)(c:ℂ),𝓕 (c•u) ξ=c*𝓕 u ξ:=by
    intro u c
    rw [Real.fourier_eq',Real.fourier_eq']
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    rw [integral_const_mul]
  rw [hScalar,fourier_linear_change (A^j) g hM]
  unfold g
  rw [fourier_lattice_translate,adjointAut_zpow,←zpow_neg,SchwartzMap.fourier_coe,detAbs_zpow,adjointAut_detAbs,zpow_neg]
  rw [←mul_assoc,←mul_assoc,←Complex.ofReal_inv,←Complex.ofReal_mul,normalized_sqrt_inv (zpow_pos (detAbs_pos _) _)]
  unfold positivePhase
  simp only [zpow_neg]
  ring

/-- Genuine Fourier covariance on all of L², via the actual dense
Schwartz embedding and continuity of both actual normalized maps. -/
theorem actual_L2_affine_fourier_covariance (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:FreqL2 (d+1)):
    actualFourier (d+1) (actualSpatialAffine A j k f)=actualFourierAffine (adjointAut A) j k (actualFourier (d+1) f):=by
  let P:=fun f:FreqL2 (d+1)=>actualFourier (d+1) (actualSpatialAffine A j k f)=actualFourierAffine (adjointAut A) j k (actualFourier (d+1) f)
  let e : 𝓢(X (d+1),ℂ)→L[ℝ]FreqL2 (d+1):=SchwartzMap.toLpCLM ℝ ℂ 2 (volume:Measure (X (d+1)))
  have hDense:DenseRange e:=SchwartzMap.denseRange_toLpCLM (μ:=(volume:Measure (X (d+1)))) (p:=2) ENNReal.ofNat_ne_top
  apply DenseRange.induction_on (p:=P) hDense f
  · exact isClosed_eq ((actualFourier (d+1)).continuous.comp (actualSpatialAffine A j k).continuous)
      ((actualFourierAffine (adjointAut A) j k).continuous.comp (actualFourier (d+1)).continuous)
  · intro g
    change actualFourier (d+1) (actualSpatialAffine A j k (g.toLp 2 (volume:Measure (X (d+1)))))=
      actualFourierAffine (adjointAut A) j k (actualFourier (d+1) (g.toLp 2 (volume:Measure (X (d+1)))))
    rw [actualSpatialAffine_schwartz]
    change 𝓕 ((schwartzSpatialAffine A j k g).toLp 2)=actualFourierAffine (adjointAut A) j k (𝓕 (g.toLp 2))
    rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    have hLeft:= (𝓕 (schwartzSpatialAffine A j k g)).coeFn_toLp 2
    have hRight:=actualFourierAffine_ae (adjointAut A) j k ((𝓕 g).toLp 2)
    have hG:= (dilation_quasi ((adjointAut A)^(-j))).ae_eq ((𝓕 g).coeFn_toLp 2)
    filter_upwards [hLeft,hRight,hG] with x hL hR hGx
    simp only [Function.comp_apply] at hGx
    rw [hL,hR,hGx]
    exact fourier_schwartz_spatialAffine A j k g x
end
end R157
