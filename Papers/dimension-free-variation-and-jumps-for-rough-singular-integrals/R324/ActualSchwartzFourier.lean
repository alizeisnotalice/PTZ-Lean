import R324.ActualFourierParseval
import Mathlib.Analysis.Distribution.SchwartzSpace
namespace R324
open MeasureTheory Filter Set Complex Real Module
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]

/-- Genuine Euclidean Fourier transform sends Schwartz space into itself.
The required all-orders norm decay is built from actual Fourier derivative
identities already in Mathlib, with zero-frequency case treated separately. -/
def actualSchwartzFourier (f:SchwartzMap V ℂ):SchwartzMap V ℂ where
  toFun:=𝓕 (f:V→ℂ)
  smooth':=by
    have h:=VectorFourier.contDiff_fourierIntegral (innerSL ℝ) (N:=⊤)
      (fun k _=>f.integrable_pow_mul volume k)
    exact h
  decay':=by
    intro k n
    let B:ℝ:=(2*π*‖innerSL ℝ (E:=V)‖)^n*(2*n+2)^k*
      ∑p∈Finset.range (n+1) ×ˢ Finset.range (k+1),∫x:V,‖x‖^p.1*‖iteratedFDeriv ℝ p.2 (f:V→ℂ) x‖
    have hB:0≤B:=by unfold B;positivity
    refine ⟨B,?_⟩
    intro x
    have h:=VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le 
      (L:=innerSL ℝ) (μ:=volume) (K:=⊤) (N:=⊤) (f.smooth' )
      (fun i j _ _=>f.integrable_pow_mul_iteratedFDeriv volume i j)
      (k:=n) (n:=k) (by simp) (by simp) x x
    have he:(innerSL ℝ (E:=V)) x x=‖x‖^2:=real_inner_self_eq_norm_sq _
    rw [he,abs_of_nonneg (sq_nonneg _),←pow_mul] at h
    have h':‖x‖^(2*k)*‖iteratedFDeriv ℝ n (𝓕 (f:V→ℂ)) x‖≤‖x‖^k*B:=by
      simpa only [B,mul_assoc,Real.fourierIntegral] using h
    by_cases hz:‖x‖^k=0
    · rw [hz,zero_mul]
      exact hB
    · have hp:0<‖x‖^k:=lt_of_le_of_ne (pow_nonneg (norm_nonneg _) _) (Ne.symm hz)
      rw [two_mul,pow_add,mul_assoc] at h'
      exact le_of_mul_le_mul_left h' hp

@[simp] lemma actualSchwartzFourier_apply (f:SchwartzMap V ℂ)(x:V):
    actualSchwartzFourier f x=𝓕 (f:V→ℂ) x:=rfl

lemma schwartz_fourier_integrable (f:SchwartzMap V ℂ):Integrable (𝓕 (f:V→ℂ)):=
  (actualSchwartzFourier f).integrable

theorem actual_schwartz_parseval (f:SchwartzMap V ℂ):
    (∫ξ,‖𝓕 (f:V→ℂ) ξ‖^2)=∫x,‖f x‖^2:=by
  apply actual_fourier_parseval_L2 f.integrable (schwartz_fourier_integrable f) f.continuous
  obtain ⟨M,hM⟩:=f.decay' 0 0
  exact ⟨M,fun x=>by simpa using hM x⟩
end
end R324
