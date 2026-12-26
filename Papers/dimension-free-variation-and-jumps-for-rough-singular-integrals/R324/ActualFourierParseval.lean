import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
namespace R324
open MeasureTheory Filter Set Complex Real
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]

lemma fourier_conj_inverse (f:V→ℂ)(x:V):
    𝓕 (fun y=>conj (f y)) x=conj (𝓕⁻ f x):=by
  rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq',←integral_conj]
  apply integral_congr_ae (Eventually.of_forall _)
  intro y
  simp only [smul_eq_mul,map_mul,←Complex.exp_conj, map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

/-- Actual Parseval pairing directly from Mathlib Fourier inversion and
Fubini. This is a true Euclidean Fourier statement, not an abstract
isometry premise. The domain currently consists of integrable data whose
comparison Fourier transform is integrable. -/
theorem actual_fourier_parseval_pair {f g:V→ℂ}(hf:Integrable f)(hg:Integrable g)
    (hG:Integrable (𝓕 g))(hgc:Continuous g):
    (∫ξ,𝓕 f ξ*conj (𝓕 g ξ))=∫x,f x*conj (g x):=by
  have hConj:Integrable (fun ξ=>conj (𝓕 g ξ)):=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hG
  have hFlip:(innerₗ V).flip=innerₗ V:=by ext x y;change ⟪y,x⟫ = ⟪x,y⟫;exact real_inner_comm _ _
  have H:=VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ V)
    Real.continuous_fourierChar continuous_inner hf hConj
  rw [hFlip] at H
  change (∫ξ,𝓕 f ξ*conj (𝓕 g ξ))=∫x,f x*𝓕 (fun ξ=>conj (𝓕 g ξ)) x at H
  have he:∀x,𝓕 (fun ξ=>conj (𝓕 g ξ)) x=conj (g x):=fun x=>by
    rw [fourier_conj_inverse, hgc.fourier_inversion hg hG]
  simp_rw [he] at H
  exact H

/-- Exact squared L² equality for smooth integrable Fourier pairs. -/
theorem actual_fourier_parseval_L2 {f:V→ℂ}(hf:Integrable f)(hF:Integrable (𝓕 f))
    (hc:Continuous f)(hBound:∃M:ℝ,∀x,‖f x‖≤M):
    (∫ξ,‖𝓕 f ξ‖^2)=∫x,‖f x‖^2:=by
  obtain ⟨M,hM⟩:=hBound
  have hConj:Integrable (fun ξ=>conj (𝓕 f ξ)):=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have hPhi:∀ξ,‖𝓕 f ξ‖≤∫x,‖f x‖:=fun ξ=>VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hI1:Integrable (fun ξ=>𝓕 f ξ*conj (𝓕 f ξ)):=by
    simpa only [mul_comm] using (hF.bdd_mul hConj.aestronglyMeasurable
      ⟨∫x,‖f x‖,fun ξ=>by simpa using hPhi ξ⟩)
  have hconjf:Integrable (fun x=>conj (f x)):=Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hI2:Integrable (fun x=>f x*conj (f x)):=by
    simpa only [mul_comm] using (hf.bdd_mul hconjf.aestronglyMeasurable ⟨M,fun x=>by simpa using hM x⟩)
  have hP:=congrArg Complex.re (actual_fourier_parseval_pair hf hf hF hc)
  change RCLike.re (∫ξ,𝓕 f ξ*conj (𝓕 f ξ))=RCLike.re (∫x,f x*conj (f x)) at hP
  rw [←integral_re hI1,←integral_re hI2] at hP
  simpa only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] using hP
end
end R324
