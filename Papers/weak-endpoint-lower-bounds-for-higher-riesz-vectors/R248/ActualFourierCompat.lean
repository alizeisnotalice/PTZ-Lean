import R248.ActualRieszCore
import R493.FourierInverse

/-! Forward Fourier compatibility for all genuinely integrable L² inputs,
using real smooth compactly supported distribution tests. No prior
assumption that the pointwise Fourier integral lies in L². -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform SchwartzMap RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFourier_forward_ae {d:ℕ} {f:Space d→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume):
    (𝓕 f)=ᵐ[volume] R493.actualFourierL2 d (hf2.toLp f):=by
  let U:=R493.actualFourierL2 d (hf2.toLp f)
  have hF:Continuous (𝓕 f):=VectorFourier.fourierIntegral_continuous (L:=innerₗ (Space d))
    Real.continuous_fourierChar continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq hF.locallyIntegrable ((Lp.memLp U).locallyIntegrable (by norm_num))
  intro g hg hs
  let gc:Space d→ℂ:=fun x=>(g x:ℂ)
  have hgc:ContDiff ℝ (↑(⊤:ℕ∞)) gc:=Complex.ofRealCLM.contDiff.comp hg
  have hgs:HasCompactSupport gc:=HasCompactSupport.of_support_subset_isCompact hs.isCompact
    (fun x hx=>subset_closure (show x∈Function.support g from by intro h0;exact hx (by simp [gc,h0])))
  let G:=R493.fupCompactSchwartz gc hgc hgs
  let W:𝓢(Space d,ℂ):=(SchwartzMap.fourierTransformCLE ℂ).symm G
  have hG:∀ x,star (G x)=(g x:ℂ):=fun x=>by change star ((g x:ℂ))=_;simp
  have hG':(fun x=>star (G x))=(G:Space d→ℂ):=by funext x;exact hG x
  have hW:∀ x,star (W x)=𝓕 (G:Space d→ℂ) x:=by
    intro x
    have H:W=(𝓕⁻ (G:Space d→ℂ)):=SchwartzMap.fourierTransformCLE_symm_apply ℂ G
    change star ((W:Space d→ℂ) x)=_
    rw [H,←R493.actual_fourier_conj_inverse,hG']
  have H:inner ℂ (R493.schwartzEmbed d G) U=inner ℂ (R493.schwartzEmbed d W) (hf2.toLp f):=by
    rw [←(R493.actualFourierL2 d).inner_map_map (R493.schwartzEmbed d W) (hf2.toLp f),
      R493.actualFourierL2_on_schwartz]
    have hw:SchwartzMap.fourierTransformCLM ℂ W=G:=
      (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply G
    rw [hw]
  simp only [L2.inner_def,RCLike.inner_apply] at H
  have Hfrequency:(∫ x,U x*star (R493.schwartzEmbed d G x))=∫ x,g x • U x:=by
    apply integral_congr_ae
    filter_upwards [G.coeFn_toLp 2 volume] with x hx
    change U x*star (G.toLp 2 volume x)=_
    rw [hx,hG,Complex.real_smul,mul_comm]
  have Hphysical:(∫ x,hf2.toLp f x*star (R493.schwartzEmbed d W x))=∫ x,f x*𝓕 (G:Space d→ℂ) x:=by
    apply integral_congr_ae
    filter_upwards [hf2.coeFn_toLp,W.coeFn_toLp 2 volume] with x hx hx'
    change hf2.toLp f x*star (W.toLp 2 volume x)=_
    rw [hx,hx',hW]
  change (∫ x,U x*star (R493.schwartzEmbed d G x))=
    (∫ x,hf2.toLp f x*star (R493.schwartzEmbed d W x)) at H
  rw [Hfrequency,Hphysical] at H
  rw [H,←R493.actual_fourier_bilinear hf G.integrable]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by
    change g x • (𝓕 f) x=(𝓕 f) x*G x
    rw [Complex.real_smul,mul_comm]
    rfl

theorem actualFourier_L1L2_memLp {d:ℕ} {f:Space d→ℂ} (hf:Integrable f) (hf2:MemLp f 2 volume):
    MemLp (𝓕 f) 2 volume:=
  (Lp.memLp (R493.actualFourierL2 d (hf2.toLp f))).ae_eq (actualFourier_forward_ae hf hf2).symm

end
end R248.Actual
