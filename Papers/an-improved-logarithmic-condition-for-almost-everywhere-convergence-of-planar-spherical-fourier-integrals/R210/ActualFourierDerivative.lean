import R210.ActualBand
import Mathlib.Analysis.Fourier.FourierTransformDeriv
namespace R210.Actual
open MeasureTheory Set Filter Complex VectorFourier
open scoped ENNReal Classical FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def spectrumOfSchwartz (s:𝓢(Plane,ℂ)):Spectrum:=⟨s,s.continuous.measurable,s.integrable,⟨_,SchwartzMap.norm_le_seminorm ℝ s⟩⟩

def axis (i:Fin 2):Plane:=EuclideanSpace.single i 1
lemma axis_inner (x:Plane) (i:Fin 2):inner ℝ x (axis i)=x i:=by
  rw [real_inner_comm]
  simp [axis,PiLp.inner_apply]

def specPartial (i:Fin 2) (s:𝓢(Plane,ℂ)):𝓢(Plane,ℂ):=SchwartzMap.pderivCLM ℂ (axis i) s

lemma inverse_fourier_eq_neg (s:Plane→ℂ) (x:Plane):𝓕⁻ s x=𝓕 s (-x):=by
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegral_eq']
  congr 1;funext ξ
  rw [inner_neg_right]
  congr 2;push_cast;ring

/-- A genuine inverse-Fourier differentiation identity for actual smooth
rapidly decaying symbols, derived from Mathlib's derivative theorem. -/
lemma actual_inverse_partial (s:𝓢(Plane,ℂ)) (i:Fin 2) (x:Plane):
    (spectrumOfSchwartz (specPartial i s)).inverse x =
      ((↑(-2*Real.pi*x i):ℂ)*Complex.I)*(spectrumOfSchwartz s).inverse x:=by
  have hF:=Real.fourierIntegral_fderiv s.integrable s.differentiable
    (SchwartzMap.fderivCLM ℂ s).integrable
  have H:=congrFun hF (-x)
  have HH:=congrArg (fun F:Plane→L[ℝ]ℂ=>F (axis i)) H
  unfold Spectrum.inverse
  change 𝓕⁻ (⇑(specPartial i s)) x= _ * 𝓕⁻ (⇑s) x
  rw [inverse_fourier_eq_neg,inverse_fourier_eq_neg]
  rw [Real.fourierIntegral_eq'] at HH ⊢
  have hInt:Integrable (fun v:Plane=>Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • (fderiv ℝ s v)):=by
    apply (SchwartzMap.fderivCLM ℂ s).integrable.norm.mono' (by
      exact ((show Continuous (fun v:Plane=>Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I)) from by fun_prop).measurable.smul (SchwartzMap.fderivCLM ℂ s).continuous.measurable).aestronglyMeasurable)
    filter_upwards with v
    simp [norm_smul,Complex.norm_exp,SchwartzMap.fderivCLM_apply]
  change (∫ v:Plane,Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • fderiv ℝ s v) (axis i)=fourierSMulRight (-innerSL ℝ) (𝓕 (⇑s)) (-x) (axis i) at HH
  rw [ContinuousLinearMap.integral_apply hInt] at HH
  have E:∀ v:Plane,(Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • fderiv ℝ s v) (axis i)=
      Complex.exp (↑(-2*Real.pi*inner ℝ v (-x))*Complex.I) • specPartial i s v:=by
    intro v
    simp [specPartial,SchwartzMap.pderivCLM_apply]
  simp_rw [E] at HH
  rw [fourierSMulRight_apply] at HH
  have hinner:((-innerSL ℝ) (-x)) (axis i)=x i:=by
    change -(inner ℝ (-x) (axis i))=x i
    rw [inner_neg_left,neg_neg,axis_inner]
  rw [hinner] at HH
  rw [HH]
  push_cast
  simp [smul_eq_mul]
  ring

def partialIter (i:Fin 2) : ℕ→𝓢(Plane,ℂ)→𝓢(Plane,ℂ)
  | 0,s=>s
  | k+1,s=>specPartial i (partialIter i k s)

lemma actual_inverse_partial_iter (s:𝓢(Plane,ℂ)) (i:Fin 2) (k:ℕ) (x:Plane):
    (spectrumOfSchwartz (partialIter i k s)).inverse x =
      ((↑(-2*Real.pi*x i):ℂ)*Complex.I)^k*(spectrumOfSchwartz s).inverse x:=by
  induction k with
  | zero=>simp [partialIter]
  | succ k ih=>rw [partialIter,actual_inverse_partial,ih,pow_succ];ring

lemma actual_partial_moment (s:𝓢(Plane,ℂ)) (i:Fin 2) (k:ℕ) (x:Plane):
    (2*Real.pi*|x i|)^k*‖(spectrumOfSchwartz s).inverse x‖≤∫ ξ,‖partialIter i k s ξ‖:=by
  have H:=(spectrumOfSchwartz (partialIter i k s)).inverse_bound x
  rw [actual_inverse_partial_iter,norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity:0≤(2:ℝ)),abs_of_nonneg Real.pi_pos.le] at H
  exact H
end
end R210.Actual
