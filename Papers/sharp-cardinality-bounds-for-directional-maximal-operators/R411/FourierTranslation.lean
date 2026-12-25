import R411.LowerComplete
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def actualTranslate {n : ℕ} (y : DVec n) : ActualL2 n→ₗᵢ[ℂ] ActualL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x=>x+y) (measurePreserving_add_right volume y)
lemma actualTranslate_ae {n : ℕ} (y : DVec n) (f : ActualL2 n) :
    (actualTranslate y f : DVec n→ℂ)=ᵐ[volume] fun x=>f (x+y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume y)
lemma actualTranslate_norm {n : ℕ} (y : DVec n) (f : ActualL2 n) :
    ‖actualTranslate y f‖=‖f‖ := (actualTranslate y).norm_map f

def translateSchwartz {n : ℕ} (y : DVec n) (f : 𝓢(DVec n,ℂ)) : 𝓢(DVec n,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g:=fun x : DVec n=>x+y)
    (by
      apply Function.HasTemperateGrowth.of_fderiv (k:=1) (C:=1+‖y‖)
      · have H : fderiv ℝ (fun x : DVec n=>x+y)=fun _=>ContinuousLinearMap.id ℝ (DVec n) := by
          funext x
          exact ((hasFDerivAt_id x).add_const y).fderiv
        rw [H]
        exact Function.HasTemperateGrowth.const _
      · exact differentiable_id.add (differentiable_const _)
      · intro x
        rw [pow_one]
        exact (norm_add_le x y).trans (by nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]))
    (isometry_add_right y).antilipschitz f
@[simp] lemma translateSchwartz_apply {n : ℕ} (y : DVec n) (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    translateSchwartz y f x=f (x+y) := rfl
lemma actualTranslate_schwartz {n : ℕ} (y : DVec n) (f : 𝓢(DVec n,ℂ)) :
    actualTranslate y (schwartzEmbed n f)=schwartzEmbed n (translateSchwartz y f) := by
  apply Lp.ext
  have hf : (schwartzEmbed n f : DVec n→ℂ)=ᵐ[volume] f := f.coeFn_toLp 2 volume
  have hfy := (measurePreserving_add_right (volume:Measure (DVec n)) y).quasiMeasurePreserving.ae hf
  filter_upwards [actualTranslate_ae y (schwartzEmbed n f),hfy,
    show (schwartzEmbed n (translateSchwartz y f) : DVec n→ℂ)=ᵐ[volume] translateSchwartz y f from
      (translateSchwartz y f).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1,h2,h3,translateSchwartz_apply]

def translationPhase {n : ℕ} (y : DVec n) : ActualSymbol n where
  m ξ := Complex.exp ((2*Real.pi*inner ℝ y ξ:ℝ)*Complex.I)
  C := 1
  measurable := by fun_prop
  bound ξ := by rw [Complex.norm_exp]; simp

lemma translateFourier_integral {n : ℕ} (y : DVec n) (f : DInput n) (ξ : DVec n) :
    𝓕 (fun x=>f (x+y)) ξ=(translationPhase y).m ξ*𝓕 f ξ := by
  have H := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume:Measure (DVec n)) (innerₗ (DVec n)) f y) ξ
  simpa [translationPhase,Real.fourierChar_apply,Circle.smul_def,smul_eq_mul,Real.fourierIntegral] using H

/-- Exact Fourier translation formula on the genuine completed L² space. -/
theorem actualTranslate_eq_multiplier {n : ℕ} (y : DVec n) (f : ActualL2 n) :
    actualTranslate y f=actualFourierMultiplier (translationPhase y) f := by
  have hC : Continuous (actualFourierMultiplier (translationPhase y)) :=
    ((actualFourierMultiplierLM (translationPhase y)).mkContinuous 1 (fun f=>by
      simpa [translationPhase] using actualFourierMultiplier_norm_le (translationPhase y) f)).continuous
  refine actualSchwartz_dense.induction_on f (isClosed_eq (actualTranslate y).continuous hC) ?_
  intro u
  change actualTranslate y (schwartzEmbed n u)=actualFourierMultiplier (translationPhase y) (schwartzEmbed n u)
  apply (actualFourierL2 n).injective
  rw [actualTranslate_schwartz,actualFourierL2_on_schwartz]
  apply Lp.ext
  filter_upwards [(SchwartzMap.fourierTransformCLM ℂ (translateSchwartz y u)).coeFn_toLp 2 volume,
    actualFourierMultiplier_freq_ae (translationPhase y) (schwartzEmbed n u),
    show (actualFourierL2 n (schwartzEmbed n u):DVec n→ℂ)=ᵐ[volume] (SchwartzMap.fourierTransformCLM ℂ u) by
      rw [actualFourierL2_on_schwartz]; exact (SchwartzMap.fourierTransformCLM ℂ u).coeFn_toLp 2 volume] with ξ h1 h2 h3
  change ((SchwartzMap.fourierTransformCLM ℂ (translateSchwartz y u)).toLp 2 volume : DVec n→ℂ) ξ=_ 
  rw [h1,h2,h3]
  change 𝓕 (fun x=>u (x+y)) ξ=(translationPhase y).m ξ*𝓕 (⇑u) ξ
  exact translateFourier_integral y u ξ

end
end R411
