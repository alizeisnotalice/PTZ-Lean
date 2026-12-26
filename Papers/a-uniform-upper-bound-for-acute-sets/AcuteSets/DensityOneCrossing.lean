import AcuteSets.ProjectionLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section
namespace AcuteSets
open MeasureTheory Set Real
open scoped ENNReal

/-- Multiplicative log-concavity for a nonnegative real function. -/
def LogConcaveDensity (g : ℝ→ℝ) : Prop :=
  ∀ s t a b : ℝ, 0<a → 0<b → a+b=1 → g s^a*g t^b≤g (a*s+b*t)

/-- Multiplication by a positive constant and exponential tilt preserve
actual scalar multiplicative log-concavity. -/
theorem logconcave_exp_tilt {g : ℝ→ℝ} (hg : ∀ t, 0≤g t) (hlog : LogConcaveDensity g)
    {c : ℝ} (hc : 0<c) (α : ℝ) : LogConcaveDensity (fun t=>c*g t*Real.exp (α*t)) := by
  intro s t a b ha hb hab
  rw [Real.mul_rpow (mul_nonneg hc.le (hg s)) (Real.exp_nonneg _),
    Real.mul_rpow (mul_nonneg hc.le (hg t)) (Real.exp_nonneg _),
    Real.mul_rpow hc.le (hg s),Real.mul_rpow hc.le (hg t),
    ←Real.exp_mul,←Real.exp_mul]
  have h1 : (c^a*g s^a*Real.exp (α*s*a))*(c^b*g t^b*Real.exp (α*t*b))=
      (c^a*c^b)*(g s^a*g t^b)*(Real.exp (α*s*a)*Real.exp (α*t*b)) := by ring
  rw [h1,←Real.rpow_add hc,hab,Real.rpow_one,←Real.exp_add,
    show α*s*a+α*t*b=α*(a*s+b*t) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog s t a b ha hb hab) hc.le)
    (Real.exp_nonneg _)

/-- A log-concave nonnegative ratio equal to one at 0 and u is at
least one between these points and at most one beyond u. -/
theorem ratio_crossing {R : ℝ→ℝ} (hR : ∀ t, 0≤R t) (hlog : LogConcaveDensity R)
    {u : ℝ} (hu : 0<u) (h0 : R 0=1) (hu1 : R u=1) :
    (∀ x, 0≤x → x≤u → 1≤R x) ∧ (∀ x, u≤x → R x≤1) := by
  constructor
  · intro x hx hxU
    rcases eq_or_lt_of_le hx with h|h
    · rw [←h,h0]
    rcases eq_or_lt_of_le hxU with he|he
    · rw [he,hu1]
    let a := (u-x)/u
    let b := x/u
    have ha : 0<a := div_pos (sub_pos.mpr he) hu
    have hb : 0<b := div_pos h hu
    have hab : a+b=1 := by dsimp [a,b]; field_simp [hu.ne'] <;> ring
    have hh := hlog 0 u a b ha hb hab
    rw [h0,hu1,Real.one_rpow,Real.one_rpow,one_mul,mul_zero,zero_add] at hh
    have hy : b*u=x := by dsimp [b]; field_simp [hu.ne']
    rwa [hy] at hh
  · intro x hx
    rcases eq_or_lt_of_le hx with h|h
    · rw [←h,hu1]
    have hx0 : 0<x := hu.trans h
    let a := (x-u)/x
    let b := u/x
    have ha : 0<a := div_pos (sub_pos.mpr h) hx0
    have hb : 0<b := div_pos hu hx0
    have hab : a+b=1 := by dsimp [a,b]; field_simp [hx0.ne'] <;> ring
    have hh := hlog 0 x a b ha hb hab
    rw [h0,Real.one_rpow,one_mul,mul_zero,zero_add] at hh
    have hux : b*x=u := by dsimp [b]; field_simp [hx0.ne']
    rw [hux,hu1] at hh
    apply (Real.rpow_le_rpow_iff (hR x) zero_le_one hb).mp
    simpa only [Real.one_rpow] using hh

/-- Monotonicity after the crossing, including the zero-density tail. -/
theorem ratio_decreasing_after {R : ℝ→ℝ} (hR : ∀ t, 0≤R t) (hlog : LogConcaveDensity R)
    {u : ℝ} (hu : 0<u) (h0 : R 0=1) (hu1 : R u=1) :
    ∀ x y, u≤x → x≤y → R y≤R x := by
  intro x y hx hxy
  have hle := (ratio_crossing hR hlog hu h0 hu1).2
  rcases eq_or_lt_of_le hxy with he|he
  · rw [he]
  rcases eq_or_lt_of_le hx with hx'|hx'
  · rw [←hx',hu1]
    exact hle y (hx.trans hxy)
  let a := (y-x)/(y-u)
  let b := (x-u)/(y-u)
  have hy : 0<y-u := sub_pos.mpr (hx'.trans he)
  have ha : 0<a := div_pos (sub_pos.mpr he) hy
  have hb : 0<b := div_pos (sub_pos.mpr hx') hy
  have hab : a+b=1 := by dsimp [a,b]; field_simp [hy.ne'] <;> ring
  have hh := hlog u y a b ha hb hab
  rw [hu1,Real.one_rpow,one_mul] at hh
  have heq : a*u+b*y=x := by dsimp [a,b]; field_simp [hy.ne'] <;> ring
  rw [heq] at hh
  exact (Real.self_le_rpow_of_le_one (hR y) (hle y (hx.trans hxy)) (by linarith)).trans hh

/-- The exact exponential weighted second-moment integral used in the
one-crossing argument. -/
theorem exp_weight_total {α : ℝ} (hα : 0<α) :
    ∫ x : ℝ in Ioi 0, (x^2-1)*Real.exp (-(α*x)) = 2/α^3-1/α := by
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3) (by norm_num : (0:ℝ)<3) hα
  have h0 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1) (by norm_num : (0:ℝ)<1) hα
  norm_num [Real.Gamma_add_one,Real.Gamma_one,Real.rpow_natCast] at h2 h0
  have h2' : ∫ x : ℝ in Ioi 0, x^2*Real.exp (-(α*x)) = 2/α^3 := by
    rw [h2]
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    rw [div_eq_mul_inv]
    simp only [inv_pow]
    exact mul_comm _ _
  have h0' : ∫ x : ℝ in Ioi 0, Real.exp (-(α*x)) = 1/α := by simpa using h0
  -- The convergence proofs are actual scalar Gamma-integral convergence under rescaling.
  have hi0 : IntegrableOn (fun x : ℝ=>Real.exp (-(α*x))) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ=>Real.exp (-x)) 0 hα).mpr
      (by simpa using integrableOn_exp_neg_Ioi 0)
    simpa using h
  have hi2 : IntegrableOn (fun x : ℝ=>x^2*Real.exp (-(α*x))) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s:=3) (by norm_num)
    have h' : IntegrableOn (fun x : ℝ=>Real.exp (-x)*x^2) (Ioi 0) := by
      simpa [show (3:ℝ)-1=2 by norm_num,Real.rpow_natCast] using h
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ=>Real.exp (-x)*x^2) 0 hα).mpr
      (by simpa using h')
    have hm := hcomp.const_mul (α^2)⁻¹
    have heq : (fun x : ℝ=>x^2*Real.exp (-(α*x))) =
        (fun x : ℝ=>(α^2)⁻¹*(Real.exp (-(α*x))*(α*x)^2)) := by
      funext x; field_simp [hα.ne'] <;> ring
    rw [heq]
    exact hm
  simp_rw [sub_mul,one_mul]
  rw [integral_sub hi2 hi0,h2',h0']

end AcuteSets
