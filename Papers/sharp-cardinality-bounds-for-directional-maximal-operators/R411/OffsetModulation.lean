import R411.FourierTranslation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Source-only draft: direct common physical modulation receiver for the
fixed offsets of §8. No claim of kernel acceptance until independently checked. -/
def actualFrequencyShiftModulation {n : ℕ} (t : DVec n) (u : ActualL2 n) : ActualL2 n :=
  (actualFourierL2 n).symm (actualTranslate t (actualFourierL2 n u))

lemma actualFrequencyShiftModulation_norm {n : ℕ} (t : DVec n) (u : ActualL2 n) :
    ‖actualFrequencyShiftModulation t u‖ = ‖u‖ := by
  rw [actualFrequencyShiftModulation, (actualFourierL2 n).symm.norm_map,
    actualTranslate_norm, (actualFourierL2 n).norm_map]

lemma actualFrequencyShiftModulation_continuous {n : ℕ} (t : DVec n) :
    Continuous (actualFrequencyShiftModulation t) := by
  exact (actualFourierL2 n).symm.continuous.comp
    ((actualTranslate t).continuous.comp (actualFourierL2 n).continuous)

lemma actualFourierL2_inverse_on_schwartz {n : ℕ} (f : 𝓢(DVec n,ℂ)) :
    (actualFourierL2 n).symm (schwartzEmbed n f)=
      schwartzEmbed n ((SchwartzMap.fourierTransformCLE ℂ).symm f) := by
  apply (actualFourierL2 n).injective
  rw [LinearIsometryEquiv.apply_symm_apply, actualFourierL2_on_schwartz]
  congr 1
  exact ((SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply f).symm

lemma translateInverseFourier_integral {n : ℕ} (t : DVec n) (f : DInput n) (x : DVec n) :
    𝓕⁻ (fun ξ=>f (ξ+t)) x=(translationPhase (-t)).m x*𝓕⁻ f x := by
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg, Real.fourierIntegralInv_eq_fourierIntegral_neg,
    translateFourier_integral]
  congr 1
  simp [translationPhase,inner_neg_left,inner_neg_right]

lemma actualSymbolMul_continuous {n : ℕ} (m : ActualSymbol n) : Continuous (actualSymbolMul m) := by
  have H : Continuous (actualFourierMultiplier m) :=
    ((actualFourierMultiplierLM m).mkContinuous m.C (actualFourierMultiplier_norm_le m)).continuous
  have he : actualSymbolMul m = fun f => actualFourierL2 n (actualFourierMultiplier m ((actualFourierL2 n).symm f)) := by
    funext f
    simp [actualFourierMultiplier]
  rw [he]
  exact (actualFourierL2 n).continuous.comp (H.comp (actualFourierL2 n).symm.continuous)

/-- Exact physical common phase, proved using true inverse Schwartz Fourier translation and density, not assumed as an intertwining law. -/
theorem actualFrequencyShiftModulation_eq_mul {n : ℕ} (t : DVec n) (u : ActualL2 n) :
    actualFrequencyShiftModulation t u=actualSymbolMul (translationPhase (-t)) u := by
  refine actualSchwartz_dense.induction_on u (isClosed_eq
    (actualFrequencyShiftModulation_continuous t) (actualSymbolMul_continuous (translationPhase (-t)))) ?_
  intro f
  let g := SchwartzMap.fourierTransformCLM ℂ f
  have he : (SchwartzMap.fourierTransformCLE ℂ).symm g=f :=
    (SchwartzMap.fourierTransformCLE ℂ).symm_apply_apply f
  change actualFrequencyShiftModulation t (schwartzEmbed n f) = actualSymbolMul (translationPhase (-t)) (schwartzEmbed n f)
  rw [actualFrequencyShiftModulation,actualFourierL2_on_schwartz,actualTranslate_schwartz,
    actualFourierL2_inverse_on_schwartz]
  apply Lp.ext
  filter_upwards [((SchwartzMap.fourierTransformCLE ℂ).symm (translateSchwartz t g)).coeFn_toLp 2 volume,
    actualSymbolMul_ae (translationPhase (-t)) (schwartzEmbed n f), f.coeFn_toLp 2 volume] with x h1 h2 h3
  change (schwartzEmbed n ((SchwartzMap.fourierTransformCLE ℂ).symm (translateSchwartz t g))) x = _ at h1
  change (schwartzEmbed n f) x = _ at h3
  change (schwartzEmbed n ((SchwartzMap.fourierTransformCLE ℂ).symm (translateSchwartz t g))) x = _
  rw [h1,h2,h3]
  change ((SchwartzMap.fourierTransformCLE ℂ).symm (translateSchwartz t g)) x=(translationPhase (-t)).m x*f x
  rw [SchwartzMap.fourierTransformCLE_symm_apply]
  change 𝓕⁻ (fun ξ=>g (ξ+t)) x=(translationPhase (-t)).m x*f x
  rw [translateInverseFourier_integral]
  congr 1
  simpa [SchwartzMap.fourierTransformCLE_symm_apply] using congrArg (fun h : 𝓢(DVec n,ℂ)=>h x) he

lemma actualFrequencyShiftModulation_norm_ae {n : ℕ} (t : DVec n) (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume, ‖actualFrequencyShiftModulation t u x‖=‖u x‖ := by
  rw [actualFrequencyShiftModulation_eq_mul]
  filter_upwards [actualSymbolMul_ae (translationPhase (-t)) u] with x hx
  rw [hx,norm_mul]
  have h : ‖(translationPhase (-t)).m x‖=1 := by
    rw [translationPhase,Complex.norm_exp];simp
  rw [h,one_mul]

def fixedHalfspaceSet {n : ℕ} (v : DVec n) (s : ℝ) : Set (DVec n) :=
  {ξ | s < inner ℝ ξ v}
lemma fixedHalfspaceSet_measurable {n : ℕ} (v : DVec n) (s : ℝ) :
    MeasurableSet (fixedHalfspaceSet v s) :=
  measurableSet_lt measurable_const (show Measurable (fun ξ : DVec n => inner ℝ ξ v) by fun_prop)
def actualFixedHalfspace {n : ℕ} (v : DVec n) (s : ℝ) (f : ActualL2 n) : ActualL2 n :=
  actualFourierProjection (fixedHalfspaceSet v s) (fixedHalfspaceSet_measurable v s) f

/-- Exact frequency threshold translation for the common shift. -/
theorem actualFixedHalfspace_shift {n : ℕ} (v t : DVec n) (s : ℝ)
    (ht : inner ℝ t v=s) (u : ActualL2 n) :
    actualFixedHalfspace v s u = actualFrequencyShiftModulation (-t)
      (actualFixedHalfspace v 0 (actualFrequencyShiftModulation t u)) := by
  apply (actualFourierL2 n).injective
  rw [actualFrequencyShiftModulation,LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have h1 := actualFourierProjection_freq_ae (fixedHalfspaceSet v s) (fixedHalfspaceSet_measurable v s) u
  have h2 := actualTranslate_ae (-t) (actualFourierL2 n (actualFixedHalfspace v 0 (actualFrequencyShiftModulation t u)))
  have h3 := (measurePreserving_add_right (volume : Measure (DVec n)) (-t)).quasiMeasurePreserving.ae
    (actualFourierProjection_freq_ae (fixedHalfspaceSet v 0) (fixedHalfspaceSet_measurable v 0) (actualFrequencyShiftModulation t u))
  have h4 : (actualFourierL2 n (actualFrequencyShiftModulation t u):DVec n→ℂ)=ᵐ[volume]
      fun ξ=>actualFourierL2 n u (ξ+t) := by
    rw [actualFrequencyShiftModulation,LinearIsometryEquiv.apply_symm_apply]
    exact actualTranslate_ae t (actualFourierL2 n u)
  have h5 := (measurePreserving_add_right (volume : Measure (DVec n)) (-t)).quasiMeasurePreserving.ae h4
  filter_upwards [h1,h2,h3,h5] with ξ a b c d
  change (actualFourierL2 n (actualFixedHalfspace v s u)) ξ=_
  change (actualFourierL2 n (actualFixedHalfspace v s u)) ξ = _ at a
  change (actualFourierL2 n (actualFixedHalfspace v 0 (actualFrequencyShiftModulation t u))) (ξ+(-t)) = _ at c
  rw [a,b,c]
  have he : ξ+(-t)∈fixedHalfspaceSet v 0 ↔ ξ∈fixedHalfspaceSet v s := by
    change 0 < inner ℝ (ξ+(-t)) v ↔ s < inner ℝ ξ v
    rw [inner_add_left,inner_neg_left,ht]
    simpa [sub_eq_add_neg] using (sub_pos : 0 < inner ℝ ξ v - s ↔ s < inner ℝ ξ v)
  by_cases h : ξ∈fixedHalfspaceSet v s
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mpr h),d]
    congr 1;abel
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun hn=>h (he.mp hn))]

end
end R411
