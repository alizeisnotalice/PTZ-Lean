import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Real Hilbert symmetric two-point cosh inequality, without stochastic
calculus or an assumed norm martingale inequality. The proof uses termwise
convexity of the entire scalar function s ↦ cosh √s on the nonnegative ray. -/
namespace R256.Actual
open Set
noncomputable section
open scoped BigOperators InnerProductSpace

private theorem actual_cosh_sqrt_sum {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun n : ℕ => s^n / ((2*n).factorial : ℝ)) (Real.cosh (Real.sqrt s)) := by
  convert Real.hasSum_cosh (Real.sqrt s) using 1
  ext n
  rw [pow_mul,Real.sq_sqrt hs]

theorem actual_cosh_sqrt_convex :
    ConvexOn ℝ (Ici (0:ℝ)) (fun s=>Real.cosh (Real.sqrt s)) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0≤x at hx
  change 0≤y at hy
  simp only [smul_eq_mul] at *
  have hxy : 0≤a*x+b*y := by positivity
  have Hx := actual_cosh_sqrt_sum hx
  have Hy := actual_cosh_sqrt_sum hy
  have Hxy := actual_cosh_sqrt_sum hxy
  have Hsum := (Hx.mul_left a).add (Hy.mul_left b)
  rw [←Hxy.tsum_eq,←Hsum.tsum_eq]
  refine Hxy.summable.tsum_le_tsum (fun n=>?_) Hsum.summable
  have H := (convexOn_pow n).2 hx hy ha hb hab
  simp only [smul_eq_mul] at H
  calc
    _ ≤ (a*x^n+b*y^n)/((2*n).factorial:ℝ) := div_le_div_of_nonneg_right H (by positivity)
    _ = _ := by ring

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem actual_hilbert_cosh_binary_one (x v : H) :
    (Real.cosh ‖x+v‖+Real.cosh ‖x-v‖)/2≤Real.cosh ‖x‖*Real.cosh ‖v‖ := by
  by_cases hx : x=0
  · simp [hx,norm_neg]
  by_cases hv : v=0
  · simp [hv]
  let a := ‖x‖
  let b := ‖v‖
  let c : ℝ := inner ℝ x v
  have ha : 0<a := norm_pos_iff.mpr hx
  have hb : 0<b := norm_pos_iff.mpr hv
  have hc : |c|≤a*b := abs_real_inner_le_norm x v
  have hcm := (abs_le.mp hc).1
  have hcp := (abs_le.mp hc).2
  let t := (a*b+c)/(2*a*b)
  let u := (a*b-c)/(2*a*b)
  have ht : 0≤t := div_nonneg (by linarith) (by positivity)
  have hu : 0≤u := div_nonneg (by linarith) (by positivity)
  have htu : t+u=1 := by dsimp [t,u]; field_simp [ha.ne',hb.ne']; ring
  have hp : t*(a+b)^2+u*(a-b)^2=‖x+v‖^2 := by
    rw [norm_add_sq_real]
    change t*(a+b)^2+u*(a-b)^2=a^2+2*c+b^2
    dsimp [t,u]
    field_simp [ha.ne',hb.ne'] <;> ring
  have hm : u*(a+b)^2+t*(a-b)^2=‖x-v‖^2 := by
    rw [norm_sub_sq_real]
    change u*(a+b)^2+t*(a-b)^2=a^2-2*c+b^2
    dsimp [t,u]
    field_simp [ha.ne',hb.ne'] <;> ring
  have Hplus := actual_cosh_sqrt_convex.2 (x:=(a+b)^2) (y:=(a-b)^2)
    (show (a+b)^2 ∈ Ici (0:ℝ) from by exact sq_nonneg (a+b)) (show (a-b)^2 ∈ Ici (0:ℝ) from by exact sq_nonneg (a-b)) ht hu htu
  have Hminus := actual_cosh_sqrt_convex.2 (x:=(a+b)^2) (y:=(a-b)^2)
    (show (a+b)^2 ∈ Ici (0:ℝ) from by exact sq_nonneg (a+b)) (show (a-b)^2 ∈ Ici (0:ℝ) from by exact sq_nonneg (a-b)) hu ht (by linarith)
  simp only [smul_eq_mul] at Hplus Hminus
  rw [hp,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (by positivity : 0≤a+b),
    Real.sqrt_sq_eq_abs,Real.cosh_abs] at Hplus
  rw [hm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (by positivity : 0≤a+b),
    Real.sqrt_sq_eq_abs,Real.cosh_abs] at Hminus
  change (Real.cosh ‖x+v‖+Real.cosh ‖x-v‖)/2≤Real.cosh a*Real.cosh b
  have Hj := add_le_add Hplus Hminus
  have Hr : t*Real.cosh (a+b)+u*Real.cosh (a-b)+
    (u*Real.cosh (a+b)+t*Real.cosh (a-b)) = 2*Real.cosh a*Real.cosh b := by
    calc
      _=(t+u)*(Real.cosh (a+b)+Real.cosh (a-b)) := by ring
      _=_ := by rw [htu,Real.cosh_add,Real.cosh_sub]; ring
  rw [Hr] at Hj
  linarith

theorem actual_hilbert_cosh_binary (x v : H) {l:ℝ} (hl:0≤l) :
    (Real.cosh (l*‖x+v‖)+Real.cosh (l*‖x-v‖))/2≤
      Real.cosh (l*‖x‖)*Real.exp (l^2*‖v‖^2/2) := by
  have H := actual_hilbert_cosh_binary_one (l • x) (l • v)
  rw [←smul_add,←smul_sub] at H
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl] at H
  refine H.trans (mul_le_mul_of_nonneg_left ?_ ((Real.cosh_pos _).le))
  have hh := Real.cosh_le_exp_half_sq (l*‖v‖)
  rwa [mul_pow] at hh

end
end R256.Actual
