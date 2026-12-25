import R411.FourierTranslation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

/-- The completed Euclidean Fourier map agrees with the ordinary Fourier
integral whenever the physical function and its integral transform are L². -/
theorem actualFourierL2_eq_integral {n : ℕ} {f : DInput n}
    (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hF2 : MemLp (𝓕 f) 2 volume) :
    actualFourierL2 n (hf2.toLp f)=hF2.toLp (𝓕 f) := by
  apply (actualFourierL2 n).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply ext_inner_left ℂ
  intro v
  refine actualSchwartz_dense.induction_on v
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro h
  change inner ℂ (schwartzEmbed n h) (hf2.toLp f)=
    inner ℂ (schwartzEmbed n h) ((actualFourierL2 n).symm (hF2.toLp (𝓕 f)))
  rw [← (actualFourierL2 n).inner_map_map (schwartzEmbed n h)
    ((actualFourierL2 n).symm (hF2.toLp (𝓕 f))),
    LinearIsometryEquiv.apply_symm_apply,actualFourierL2_on_schwartz]
  simp only [L2.inner_def, RCLike.inner_apply]
  have hphys : (∫ x, hf2.toLp f x * star ((schwartzEmbed n h) x)) =
      ∫ x, f x * star (h x) := by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp,h.coeFn_toLp 2 volume] with x h1 h2
    change hf2.toLp f x * star (h.toLp 2 volume x)=_
    rw [h1,h2]
  let H := SchwartzMap.fourierTransformCLM ℂ h
  have hfreq : (∫ ξ, hF2.toLp (𝓕 f) ξ * star ((schwartzEmbed n H) ξ)) =
      ∫ ξ, 𝓕 f ξ * star (𝓕 (⇑h) ξ) := by
    apply integral_congr_ae
    filter_upwards [hF2.coeFn_toLp,H.coeFn_toLp 2 volume] with ξ h1 h2
    change hF2.toLp (𝓕 f) ξ * star (H.toLp 2 volume ξ)=_
    rw [h1,h2]
    rfl
  change (∫ x, hf2.toLp f x * star ((schwartzEmbed n h) x)) =
      ∫ ξ, hF2.toLp (𝓕 f) ξ * star ((schwartzEmbed n H) ξ)
  rw [hphys,hfreq]
  have hH : Integrable (𝓕 (⇑h)) := H.integrable
  have hHc : Integrable (fun ξ=>star (𝓕 (⇑h) ξ)) :=
    hH.norm.mono' H.continuous.star.aestronglyMeasurable (by filter_upwards; simp)
  rw [actual_fourier_bilinear hf hHc]
  congr 1
  funext x
  rw [actual_fourier_conj_inverse, Continuous.fourier_inversion h.continuous h.integrable hH]

end
end R411
