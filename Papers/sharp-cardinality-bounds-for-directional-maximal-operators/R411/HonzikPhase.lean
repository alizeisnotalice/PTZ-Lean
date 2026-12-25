import R411.HonzikFourierCore
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikPhase (r : ℝ) : ℂ := Complex.exp ((2*Real.pi*r:ℝ)*Complex.I)

@[simp] lemma honzikPhase_norm (r : ℝ) : ‖honzikPhase r‖=1 := by
  rw [honzikPhase,Complex.norm_exp]
  simp

lemma honzikPhase_continuous : Continuous honzikPhase := by
  unfold honzikPhase
  fun_prop

lemma honzikPhase_add (r t : ℝ) : honzikPhase (r+t)=honzikPhase r*honzikPhase t := by
  unfold honzikPhase
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

def honzikAvgPhase (a t : ℝ) : ℂ := (∫ s in (0:ℝ)..a,honzikPhase (s*t))/(a:ℂ)

def honzikDiffPhase (a t : ℝ) : ℂ := (1-honzikPhase (a*t))*honzikAvgPhase a t/2

lemma honzikAvgPhase_continuous (a : ℝ) : Continuous (honzikAvgPhase a) := by
  unfold honzikAvgPhase
  have hC : Continuous (Function.uncurry (fun t s : ℝ=>honzikPhase (s*t))) :=
    honzikPhase_continuous.comp (continuous_snd.mul continuous_fst)
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hC 0 a).div_const _

lemma honzikDiffPhase_continuous (a : ℝ) : Continuous (honzikDiffPhase a) := by
  unfold honzikDiffPhase
  exact ((continuous_const.sub (honzikPhase_continuous.comp (continuous_const.mul continuous_id))).mul
    (honzikAvgPhase_continuous a)).div_const _

lemma honzikAvgPhase_norm_le {a : ℝ} (ha : 0 < a) (t : ℝ) : ‖honzikAvgPhase a t‖ ≤ 1 := by
  rw [honzikAvgPhase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_one ha]
  have H := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun s=>honzikPhase (s*t)) ha.le
  simpa using H

lemma honzikAvgPhase_exact {a t : ℝ} (ha : 0 < a) (ht : t≠0) :
    honzikAvgPhase a t = (honzikPhase (a*t)-1)/((2*Real.pi*t*a:ℝ)*Complex.I) := by
  let c : ℂ := (2*Real.pi*t:ℝ)*Complex.I
  have hc : c≠0 := by dsimp [c]; exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by positivity : 2*Real.pi≠0) ht) Complex.I_ne_zero
  have hE (s : ℝ) : honzikPhase (s*t)=Complex.exp (c*s) := by unfold honzikPhase c; push_cast; congr 1; ring
  unfold honzikAvgPhase
  simp_rw [hE]
  rw [integral_exp_mul_complex hc,Complex.ofReal_zero,mul_zero,Complex.exp_zero,div_div]
  rw [← hE]
  congr 1
  dsimp [c]
  push_cast
  ring

lemma honzikAvgPhase_decay {a t : ℝ} (ha : 0 < a) (ht : t≠0) :
    ‖honzikAvgPhase a t‖ ≤ (Real.pi*a* |t|)⁻¹ := by
  rw [honzikAvgPhase_exact ha ht,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,abs_of_pos ha]
  have hD : 0 < Real.pi*a* |t| := by positivity
  have H := norm_sub_le (honzikPhase (a*t)) (1:ℂ)
  rw [honzikPhase_norm,norm_one] at H
  apply (div_le_iff₀ (show 0<2*Real.pi* |t| * a by positivity)).2
  calc
    _ ≤ 2 := by linarith [H]
    _ = (Real.pi*a* |t|)⁻¹*(2*Real.pi* |t| * a) := by field_simp; ring

lemma honzikPhase_sub_one_small {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖1-honzikPhase (a*t)‖ ≤ 2*Real.pi*a* |t| := by
  by_cases ht : t=0
  · simp [ht,honzikPhase]
  · have H := honzikAvgPhase_norm_le ha t
    rw [honzikAvgPhase_exact ha ht,norm_div,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs] at H
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,abs_of_pos ha] at H
    rw [norm_sub_rev]
    have h := (div_le_one (show 0<2*Real.pi* |t| * a by positivity)).mp H
    linarith

lemma honzikDiffPhase_norm_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖honzikDiffPhase a t‖ ≤ ‖honzikAvgPhase a t‖ := by
  have H := norm_sub_le (1:ℂ) (honzikPhase (a*t))
  rw [norm_one,honzikPhase_norm] at H
  rw [honzikDiffPhase,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  linarith [mul_le_mul_of_nonneg_right H (norm_nonneg (honzikAvgPhase a t))]

lemma honzikDiffPhase_small {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖honzikDiffPhase a t‖ ≤ Real.pi*a* |t| := by
  rw [honzikDiffPhase,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num]
  have H := mul_le_mul (honzikPhase_sub_one_small ha t) (honzikAvgPhase_norm_le ha t)
      (norm_nonneg _) (by positivity)
  linarith

lemma honzikPhase_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    Integrable (fun ξ=>honzikAvgPhase a (inner ℝ ξ v)*w ξ) :=
  hw.bdd_mul ((honzikAvgPhase_continuous a).comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    ⟨1,fun ξ=>honzikAvgPhase_norm_le ha _⟩

lemma honzikDiff_mul_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    Integrable (fun ξ=>honzikDiffPhase a (inner ℝ ξ v)*w ξ) :=
  hw.bdd_mul ((honzikDiffPhase_continuous a).comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    ⟨1,fun ξ=>(honzikDiffPhase_norm_le ha _).trans (honzikAvgPhase_norm_le ha _)⟩

/-- Exact physical sliding interval average is the indicated Fourier multiplier
on every integrable frequency density. Fubini is justified by a finite interval
times the L¹ frequency density. -/
lemma honzikSlideAvg_inverse {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    honzikSlideAvg (𝓕⁻ w) v a =
      𝓕⁻ (fun ξ=>honzikAvgPhase a (inner ℝ ξ v)*w ξ) := by
  funext x
  let μ : Measure ℝ := volume.restrict (Ioc 0 a)
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F (s : ℝ) (ξ : DVec n) := honzikPhase (inner ℝ ξ v*s)*honzikPhase (inner ℝ ξ x)*w ξ
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply ((integrable_const (1:ℝ) (μ:=μ)).prod_mul hw.norm).mono'
    · have hC : Continuous (fun p : ℝ×DVec n=>
          honzikPhase (inner ℝ p.2 v*p.1)*honzikPhase (inner ℝ p.2 x)) :=
        (honzikPhase_continuous.comp ((continuous_snd.inner continuous_const).mul continuous_fst)).mul
          (honzikPhase_continuous.comp (continuous_snd.inner continuous_const))
      exact hC.aestronglyMeasurable.mul hw.1.comp_snd
    · filter_upwards with p
      change ‖honzikPhase (inner ℝ p.2 v*p.1)*honzikPhase (inner ℝ p.2 x)*w p.2‖ ≤ 1*‖w p.2‖
      rw [norm_mul,norm_mul,honzikPhase_norm,honzikPhase_norm,mul_one,one_mul]
  have hE (s : ℝ) (ξ : DVec n) :
      Complex.exp ((2*Real.pi*inner ℝ ξ (x+s•v):ℝ)*Complex.I)•w ξ = F s ξ := by
    rw [inner_add_right,real_inner_smul_right,smul_eq_mul]
    change honzikPhase (inner ℝ ξ x+s*inner ℝ ξ v)*w ξ=_
    rw [honzikPhase_add,mul_comm s, mul_comm (honzikPhase (inner ℝ ξ x))]
  unfold honzikSlideAvg
  simp_rw [Real.fourierIntegralInv_eq',hE]
  rw [intervalIntegral.integral_of_le ha.le]
  change (∫ s,∫ ξ,F s ξ ∂volume ∂μ)/(a:ℂ)=_
  rw [integral_integral_swap hF,← integral_div]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold F honzikAvgPhase
  rw [intervalIntegral.integral_of_le ha.le]
  simp_rw [mul_assoc,integral_mul_const,mul_comm (inner ℝ ξ v)]
  rw [smul_eq_mul]
  have hP : Complex.exp ((2*(Real.pi*inner ℝ ξ x):ℝ)*Complex.I)=honzikPhase (inner ℝ ξ x) := by
    unfold honzikPhase
    push_cast
    congr 1
    ring
  rw [hP]
  change (∫ s,honzikPhase (s*inner ℝ ξ v) ∂μ)*(honzikPhase (inner ℝ ξ x)*w ξ)/(a:ℂ)=
    honzikPhase (inner ℝ ξ x)*((∫ s,honzikPhase (s*inner ℝ ξ v) ∂μ)/(a:ℂ)*w ξ)
  ring


lemma honzikInverse_translate {n : ℕ} {w : DInput n} (v x : DVec n) :
    𝓕⁻ w (x+v) = 𝓕⁻ (fun ξ=>honzikPhase (inner ℝ ξ v)*w ξ) x := by
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  congr 1
  funext ξ
  simp only [inner_add_right,smul_eq_mul]
  change honzikPhase (_+_)*_=honzikPhase _*(honzikPhase _*_)
  rw [honzikPhase_add,mul_assoc]

lemma honzikInverse_sub {n : ℕ} {w z : DInput n} (hw : Integrable w) (hz : Integrable z)
    (x : DVec n) : 𝓕⁻ w x-𝓕⁻ z x=𝓕⁻ (fun ξ=>w ξ-z ξ) x := by
  simp only [Real.fourierIntegralInv_eq',smul_eq_mul,mul_sub]
  rw [integral_sub]
  · exact hw.bdd_mul ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable) ⟨1,fun ξ=>by change ‖honzikPhase _‖≤1; simp⟩
  · exact hz.bdd_mul ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable) ⟨1,fun ξ=>by change ‖honzikPhase _‖≤1; simp⟩

lemma honzikSlideDiff_inverse {n : ℕ} {w : DInput n} (hw : Integrable w)
    (v : DVec n) (a : ℝ) (ha : 0 < a) :
    honzikSlideDiff (𝓕⁻ w) v a =
      𝓕⁻ (fun ξ=>honzikDiffPhase a (inner ℝ ξ v)*w ξ) := by
  funext x
  unfold honzikSlideDiff
  rw [honzikSlideAvg_inverse hw v a ha,honzikInverse_translate]
  have hW : Integrable (fun ξ=>honzikAvgPhase a (inner ℝ ξ v)*w ξ) :=
    honzikPhase_mul_integrable hw v a ha
  have hZ : Integrable (fun ξ=>honzikPhase (inner ℝ ξ (a•v))*(honzikAvgPhase a (inner ℝ ξ v)*w ξ)) :=
    hW.bdd_mul ((honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
      ⟨1,fun _=>by simp⟩
  rw [honzikInverse_sub hW hZ]
  simp only [Real.fourierIntegralInv_eq',smul_eq_mul]
  rw [← integral_div]
  congr 1
  funext ξ
  rw [real_inner_smul_right]
  unfold honzikDiffPhase
  ring

end
end R411
