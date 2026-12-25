import R366.ThetaNonzero
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Fourier.AddCircleMulti
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology Interval ENNReal
noncomputable section
set_option maxHeartbeats 2200000
attribute [local instance] Real.fact_zero_lt_one

def heat1 (t:ℝ) (x:UnitAddCircle):ℂ :=
  ∑' k:ℤ, (Real.exp (-4*Real.pi^2*t*(k:ℝ)^2):ℂ)*fourier k x

def heatGaussian (t x:ℝ):ℝ:=Real.exp (-x^2/(4*t))/Real.sqrt (4*Real.pi*t)

lemma heatTerm_summable {t:ℝ} (ht:0<t):
    Summable (fun k:ℤ=>Real.exp (-4*Real.pi^2*t*(k:ℝ)^2)) := by
  let τ:ℂ:=Complex.I*(4*Real.pi*t)
  have hτ:0<τ.im:=by dsimp[τ];simp [mul_im];positivity
  have H:Summable (fun k=>‖thetaTerm τ 0 k‖):=(theta_summable τ 0 hτ).norm
  apply H.congr
  intro k
  rw [norm_thetaTerm]
  congr 1
  dsimp[τ]
  simp [mul_im]
  ring_nf <;> simp

theorem heat1_coe_eq_theta {t:ℝ} (ht:0<t) (x:ℝ):
    heat1 t (x:UnitAddCircle)=theta (I*(4*Real.pi*t)) (x:ℂ) := by
  unfold heat1 theta
  apply tsum_congr
  intro k
  rw [fourier_coe_apply, ofReal_exp,←Complex.exp_add]
  unfold thetaTerm
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The actual Fourier multiplier heat kernel has the periodized Gaussian representation. -/
theorem heat1_coe_eq_gaussian {t:ℝ} (ht:0<t) (x:ℝ):
    heat1 t (x:UnitAddCircle)=(∑' k:ℤ,heatGaussian t (x+k):ℝ) := by
  rw [heat1_coe_eq_theta ht x]
  let a:ℝ:=4*Real.pi*t
  have ha:0<a:=by dsimp[a];positivity
  have H:=Complex.tsum_exp_neg_quadratic (a:=(a:ℂ)) (by simpa using ha) (I*x)
  have hL:theta (I*(4*Real.pi*t)) (x:ℂ)=
       ∑' k:ℤ,Complex.exp (-Real.pi*(a:ℂ)*(k:ℂ)^2+2*Real.pi*(I*x)*(k:ℂ)):=by
    unfold theta
    apply tsum_congr
    intro k
    unfold thetaTerm
    congr 1
    dsimp[a]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hL,H]
  have hR:∀ k:ℤ,Complex.exp (-Real.pi/(a:ℂ)*((k:ℂ)+I*(I*x))^2)=
      (Real.exp (-(x+(-k:ℤ))^2/(4*t)):ℂ):=by
    intro k
    rw [ofReal_exp]
    congr 1
    dsimp[a]
    push_cast
    have hi : I*(I*(x:ℂ))= -(x:ℂ) := by rw [←mul_assoc,Complex.I_mul_I,neg_one_mul]
    rw [hi]
    have hπ: (Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht':(t:ℂ)≠0:=ofReal_ne_zero.mpr (ne_of_gt ht)
    field_simp [hπ,ht']
    ring
  have hpow:((a:ℂ)^(1/2:ℂ))=(Real.sqrt a:ℂ):=by
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,←ofReal_cpow ha.le,←Real.sqrt_eq_rpow]
  rw [hpow]
  simp only [one_div]
  rw [tsum_congr hR,←ofReal_tsum,←ofReal_inv,←ofReal_mul]
  apply congrArg Complex.ofReal
  calc
    (Real.sqrt a)⁻¹*(∑' k:ℤ,Real.exp (-(x+(-k:ℤ))^2/(4*t)))=
       (Real.sqrt a)⁻¹*(∑' k:ℤ,Real.exp (-(x+k)^2/(4*t))) := by
         congr 1
         exact (Equiv.neg ℤ).tsum_eq (fun k:ℤ=>Real.exp (-(x+k)^2/(4*t)))
    _=∑' k:ℤ,heatGaussian t (x+k):=by
      rw [←tsum_mul_left]
      apply tsum_congr
      intro k
      unfold heatGaussian a
      ring

end
end R366
