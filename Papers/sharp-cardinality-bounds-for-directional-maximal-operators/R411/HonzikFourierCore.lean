import R411.HonzikSliding
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- All smooth compactly supported test functions belong to the actual
Schwartz core, by compactness of the support of each derivative. -/
def honzikCompactSchwartz {n : ℕ} (h : DVec n→ℂ) (hD : ContDiff ℝ (↑(⊤ : ℕ∞)) h)
    (hS : HasCompactSupport h) : 𝓢(DVec n,ℂ) where
  toFun := h
  smooth' := hD
  decay' := by
    intro k j
    have hCS := hS.iteratedFDeriv (𝕜:=ℝ) j
    let F (x : DVec n) := ‖x‖^k*‖iteratedFDeriv ℝ j h x‖
    have hF : Continuous F := continuous_norm.pow k |>.mul
      ((hD.continuous_iteratedFDeriv (show (j:WithTop ℕ∞) ≤ (↑(⊤:ℕ∞)) from by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).norm)
    obtain ⟨C,hC⟩ := hCS.isCompact.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨max C 0,?_⟩
    intro x
    change F x ≤ max C 0
    by_cases hx : x∈tsupport (iteratedFDeriv ℝ j h)
    · have H := hC x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [F]; positivity)] at H
      exact H.trans (le_max_left _ _)
    · have h0 : iteratedFDeriv ℝ j h x = 0 := by
        exact not_not.mp (fun hc=>hx (subset_closure (show x∈Function.support (iteratedFDeriv ℝ j h) from hc)))
      simp [F,h0]

lemma honzikInverse_continuous {n : ℕ} {w : DInput n} (hw : Integrable w) :
    Continuous (𝓕⁻ w) := by
  have hc : Integrable (fun x=>star (w x)) :=
    hw.norm.mono' (continuous_star.comp_aestronglyMeasurable hw.1) (by filter_upwards; simp)
  have H : Continuous (𝓕 (fun x=>star (w x))) :=
    VectorFourier.fourierIntegral_continuous (L:=innerₗ (DVec n))
     Real.continuous_fourierChar continuous_inner hc
  have hE : (𝓕⁻ w) = fun x=>star (𝓕 (fun y=>star (w y)) x) := by
    funext x
    rw [actual_fourier_conj_inverse,star_star]
  rw [hE]
  exact H.star

/-- Strong compatibility of inverse Fourier pointwise integral with completed
L² for every integrable L² frequency input. No a priori L² bound for the
pointwise inverse is required. This uses distribution test uniqueness. -/
theorem honzikInverse_ae {n : ℕ} {w : DInput n} (hw : Integrable w)
    (hw2 : MemLp w 2 volume) :
    (𝓕⁻ w) =ᵐ[volume] (actualFourierL2 n).symm (hw2.toLp w) := by
  let U := (actualFourierL2 n).symm (hw2.toLp w)
  apply ae_eq_of_integral_contDiff_smul_eq
     (honzikInverse_continuous hw).locallyIntegrable ((Lp.memLp U).locallyIntegrable (by norm_num))
  intro g hg hs
  let gc : DVec n→ℂ := fun x=>(g x:ℂ)
  have hgc : ContDiff ℝ (↑(⊤ : ℕ∞)) gc := Complex.ofRealCLM.contDiff.comp hg
  have hgs : HasCompactSupport gc := HasCompactSupport.of_support_subset_isCompact hs.isCompact
    (fun x hx=>subset_closure (show x∈Function.support g from by
      intro h0; exact hx (by simp [gc,h0])))
  let G := honzikCompactSchwartz gc hgc hgs
  have hGstar (x : DVec n) : star (G x) = (g x:ℂ) := by
    change star ((g x:ℂ)) = _
    simp
  have H := (actualFourierL2 n).inner_map_map (schwartzEmbed n G) U
  rw [LinearIsometryEquiv.apply_symm_apply,actualFourierL2_on_schwartz] at H
  simp only [L2.inner_def,RCLike.inner_apply] at H
  let GF := SchwartzMap.fourierTransformCLM ℂ G
  have hHfreq :
      (∫ ξ, hw2.toLp w ξ * star ((schwartzEmbed n GF) ξ)) =
      ∫ ξ, w ξ * star (𝓕 (⇑G) ξ) := by
    apply integral_congr_ae
    filter_upwards [hw2.coeFn_toLp,GF.coeFn_toLp 2 volume] with ξ h1 h2
    change hw2.toLp w ξ * star (GF.toLp 2 volume ξ)=_
    rw [h1,h2]
    rfl
  have hHphys :
      (∫ x,U x*star ((schwartzEmbed n G) x)) = ∫ x,g x•U x := by
    apply integral_congr_ae
    filter_upwards [G.coeFn_toLp 2 volume] with x hx
    change U x * star (G.toLp 2 volume x)=_
    rw [hx,hGstar,Complex.real_smul,mul_comm]
  change (∫ ξ,hw2.toLp w ξ*star ((schwartzEmbed n GF) ξ)) =
    ∫ x,U x*star ((schwartzEmbed n G) x) at H
  rw [hHfreq,hHphys] at H
  rw [← H]
  have hwc : Integrable (fun x=>star (w x)) :=
    hw.norm.mono' (continuous_star.comp_aestronglyMeasurable hw.1) (by filter_upwards; simp)
  have hb := actual_fourier_bilinear hwc G.integrable
  have hConj := congrArg (starRingEnd ℂ) hb
  rw [← integral_conj, ← integral_conj] at hConj
  simp only [map_mul,star_star] at hConj
  simp only [actual_fourier_conj_inverse,star_star] at hConj
  change (∫ x,star (star (𝓕⁻ w x))*star (G x)) =
    ∫ x,star (star (w x))*star (𝓕 (⇑G) x) at hConj
  simp_rw [star_star,hGstar] at hConj
  simpa only [Complex.real_smul,mul_comm] using hConj

end
end R411
