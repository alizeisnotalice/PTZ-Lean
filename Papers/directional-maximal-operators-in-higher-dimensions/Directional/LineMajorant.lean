import Directional.CompactSchwartz
import Directional.SchwartzAxisConvolution
import R324.ActualFourierParseval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace Directional
open MeasureTheory Set Filter Real Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000

def majorantBump:ContDiffBump (0:ℝ):=⟨1/32,1/16,by norm_num,by norm_num⟩
def majorantBeta:SchwartzMap ℝ ℂ:=smoothCompactSchwartz (fun x=>(majorantBump x:ℂ))
  (Complex.ofRealCLM.contDiff.comp majorantBump.contDiff) (by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1/16:ℝ)) (b:=1/16))
    intro x hx
    by_contra H
    have h:1/16≤|x|:=by exact le_of_lt (lt_of_not_ge (fun h=>H ⟨by linarith [(abs_le.mp h).1],(abs_le.mp h).2⟩))
    exact hx (by simp [majorantBump.zero_of_le_dist (show majorantBump.rOut≤dist x 0 by simpa [majorantBump,Real.dist_eq] using h)]))
def majorantMass:ℝ:=∫x:ℝ,majorantBump x
lemma majorantMass_pos : (0:ℝ) < majorantMass := by
  have hi:Integrable (majorantBump:ℝ→ℝ):=majorantBump.continuous.integrable_of_hasCompactSupport majorantBump.hasCompactSupport
  rw [majorantMass]
  exact integral_pos_of_integrable_nonneg_nonzero (x:=0) majorantBump.continuous hi (fun _=>majorantBump.nonneg) (by rw [majorantBump.one_of_mem_closedBall (by simp [majorantBump])];norm_num)
lemma majorantBeta_even (x:ℝ):majorantBeta (-x)=majorantBeta x:=by
  change (majorantBump (-x):ℂ)=majorantBump x
  congr 1
  exact majorantBump.neg x
def majorantK:SchwartzMap ℝ ℂ:=schwartzInv majorantBeta
lemma majorantK_fourier (x:ℝ):majorantK x=𝓕 (majorantBeta:ℝ→ℂ) x:=by
  rw [majorantK,schwartzInv_apply,Real.fourierIntegralInv_eq_fourierIntegral_comp_neg]
  congr 1
  exact funext majorantBeta_even
lemma majorantK_real (x:ℝ):conj (majorantK x)=majorantK x:=by
  have h:=fourier_conj_inverse (majorantBeta:ℝ→ℂ) x
  have he:(fun y=>conj (majorantBeta y))=(majorantBeta:ℝ→ℂ):=by
    funext y
    change conj (majorantBump y:ℂ)=_
    simp only [Complex.conj_ofReal]
    rfl
  rw [he,←schwartzInv_apply,←majorantK,←majorantK_fourier] at h
  exact h.symm

lemma majorantK_lower {x:ℝ}(hx:|x|≤1):majorantMass/2≤(majorantK x).re:=by
  rw [majorantK_fourier,Real.fourierIntegral_eq']
  have hI:Integrable (fun y:ℝ=>cexp (↑(-2*π*(x*y))*I)*majorantBeta y):=by
    apply majorantBeta.integrable.bdd_mul
    · exact (by fun_prop:Continuous (fun y:ℝ=>cexp (↑(-2*π*(x*y))*I))).aestronglyMeasurable
    · exact ⟨1,fun y=>by rw [Complex.norm_exp];simp⟩
  simp only [RCLike.inner_apply,conj_trivial,smul_eq_mul] at *
  change majorantMass/2 ≤ (∫y:ℝ,cexp (↑(-2*π*(x*y))*I)*majorantBeta y).re
  change majorantMass/2 ≤ RCLike.re (∫y:ℝ,cexp (↑(-2*π*(x*y))*I)*majorantBeta y)
  rw [←integral_re hI]
  have hi:Integrable (fun y:ℝ=>majorantBump y/2):=
    (majorantBump.continuous.integrable_of_hasCompactSupport majorantBump.hasCompactSupport).div_const 2
  rw [majorantMass,←integral_div]
  apply integral_mono hi ((Complex.reCLM.integrable_comp hI))
  intro y
  change majorantBump y/2 ≤ (cexp (↑(-2*π*(x*y))*I)*(majorantBump y:ℂ)).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,sub_zero,add_zero,Real.exp_zero,one_mul]
  by_cases hy:1/16≤|y|
  · have hZ:majorantBump y=0:=majorantBump.zero_of_le_dist (by simpa [majorantBump,Real.dist_eq] using hy)
    simp [hZ]
  have hP:|-2*π*(x*y)|≤1:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg Real.pi_pos.le]
    norm_num
    have hY:|y|≤1/16:=le_of_not_ge hy
    have hYX:|y| * |x|≤1/16:=by
      nlinarith [mul_le_mul hY hx (abs_nonneg _) (by norm_num:0≤(1/16:ℝ))]
    nlinarith [Real.pi_lt_four,Real.pi_pos,mul_le_mul_of_nonneg_left hYX Real.pi_pos.le]
  have hcos:1/2≤Real.cos (-2*π*(x*y)):=by
    have H:=Real.one_sub_sq_div_two_le_cos (x:=-2*π*(x*y))
    have hSq:(-2*π*(x*y))^2≤1:=by nlinarith [(abs_le.mp hP).1,(abs_le.mp hP).2,sq_nonneg ((-2*π*(x*y))+1),sq_nonneg ((-2*π*(x*y))-1)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcos (majorantBump.nonneg (x:=y))]

def schwartzTemperate (f:SchwartzMap ℝ ℂ):Function.HasTemperateGrowth f:=by
  refine ⟨f.smooth',fun m=>?_⟩
  obtain ⟨C,hC,hD⟩:=f.decay 0 m
  refine ⟨0,C,?_⟩
  intro x
  simpa using hD x

def lineMajorant:SchwartzMap ℝ ℂ:=
  ((2/majorantMass:ℝ)^2:ℂ) • (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (schwartzTemperate majorantK) majorantK)
lemma lineMajorant_apply (x:ℝ):lineMajorant x=((2/majorantMass:ℝ)^2:ℂ)*(majorantK x)^2:=by
  change ((2/majorantMass:ℝ)^2:ℂ)*(majorantK x*majorantK x)=_
  ring
lemma lineMajorant_real_nonneg (x:ℝ):lineMajorant x=((lineMajorant x).re:ℂ)∧0≤(lineMajorant x).re:=by
  have h:=congrArg Complex.im (majorantK_real x)
  have hIm:(majorantK x).im=0:=by simp only [Complex.conj_im] at h;linarith
  have he:majorantK x=((majorantK x).re:ℂ):=by apply Complex.ext <;> simp [hIm]
  rw [lineMajorant_apply,he]
  have H:((2/majorantMass:ℝ)^2:ℂ)*(↑(majorantK x).re:ℂ)^2=(((2/majorantMass)^2*((majorantK x).re)^2:ℝ):ℂ):=by push_cast;ring
  rw [H,Complex.ofReal_re]
  exact ⟨rfl,mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩
lemma lineMajorant_ge_one {x:ℝ}(hx:|x|≤1):1≤(lineMajorant x).re:=by
  have h:=majorantK_lower hx
  have hIm:(majorantK x).im=0:=by
    have h:=congrArg Complex.im (majorantK_real x)
    simp only [Complex.conj_im] at h
    linarith
  have he:majorantK x=((majorantK x).re:ℂ):=by apply Complex.ext <;> simp [hIm]
  rw [lineMajorant_apply,he]
  have H0:((2/majorantMass:ℝ)^2:ℂ)*(↑(majorantK x).re:ℂ)^2=(((2/majorantMass)^2*((majorantK x).re)^2:ℝ):ℂ):=by push_cast;ring
  rw [H0,Complex.ofReal_re,←mul_pow]
  have H:1≤(2/majorantMass)*(majorantK x).re:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ majorantMass_pos,one_mul]
    linarith
  exact one_le_pow₀ H
end
end Directional
