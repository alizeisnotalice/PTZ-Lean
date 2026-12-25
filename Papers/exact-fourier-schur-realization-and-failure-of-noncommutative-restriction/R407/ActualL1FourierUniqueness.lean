import R407.ActualFourierMat
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 1000000

/-- Fourier uniqueness on actual Euclidean L¹, via bilinear Fourier duality,
Schwartz inversion, and distributional test-function separation. -/
theorem actual_euclidean_L1_fourier_zero {n:ℕ} {h:R493.DVec n→ℂ}
    (hh:Integrable h) (hz:∀ξ,𝓕 h ξ=0) : h=ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable
  intro g hg hcs
  let k:R493.DVec n→ℂ:=fun x=>g x
  have hk:ContDiff ℝ (↑(⊤:ℕ∞)) k:=Complex.ofRealCLM.contDiff.comp hg
  have hsupport:HasCompactSupport k:=by
    apply hcs.mono
    intro x hx
    exact fun hzero=>hx (by simp [k,hzero])
  let φ:=R493.actualSchwartzOfCompact k hk hsupport
  let ψ:𝓢(R493.DVec n,ℂ):=(SchwartzMap.fourierTransformCLE ℂ).symm φ
  have hψ : 𝓕 (⇑ψ) = k := by
    change ⇑((SchwartzMap.fourierTransformCLE ℂ) ψ)=k
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have he:=R493.actual_fourier_bilinear hh ψ.integrable
  simp_rw [hz,zero_mul,integral_zero,hψ] at he
  simpa [k,Complex.real_smul,mul_comm] using he.symm

theorem actual_matrix_L1_fourier_zero {d:ℕ} {h:RealMat d→ℂ}
    (hh:Integrable h) (hz:∀ξ,matFourierIntegral h ξ=0) :
    h=ᵐ[volume] 0 := by
  let e:=matEuclideanMeas d
  let f:R493.DVec (d*d)→ℂ:=h ∘ e.symm
  have he:=matEuclidean_measurePreserving d
  have hp:=he.symm e
  have hf:Integrable f:=(hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hh
  have hF:∀ξ,𝓕 f ξ=0 := by
    intro ξ
    obtain ⟨x,rfl⟩:∃x,matEuclidean d x=ξ:=(matEuclidean d).surjective ξ
    rw [←matFourierIntegral_pullback]
    have hk:(fun x=>f (matEuclidean d x))=h:=by
      funext x
      change h (e.symm (e x))=h x
      rw [MeasurableEquiv.symm_apply_apply]
    rw [hk,hz]
  have hzero:=actual_euclidean_L1_fourier_zero hf hF
  have ht:=he.quasiMeasurePreserving.ae hzero
  filter_upwards [ht] with x hx
  change h (e.symm (e x))=0 at hx
  rw [MeasurableEquiv.symm_apply_apply] at hx
  exact hx

end
end R407
