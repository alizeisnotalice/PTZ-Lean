import AcuteSets.RatCore
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Rat.BigOperators

noncomputable section
namespace AcuteSets.Certificate
open scoped BigOperators

/-- Exact identity of the rational Horner recurrence with the truncated
exponential polynomial (with an arbitrary final coefficient). -/
theorem horner_sum (r : ℚ) (n : ℕ) (s : ℚ) :
    horner r n s = (∑ k∈Finset.range n, r^k/(k.factorial:ℚ)) + s*r^n/(n.factorial:ℚ) := by
  induction n generalizing s with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,Finset.sum_range_succ,Nat.factorial_succ,pow_succ]
    push_cast
    have h1 : (n.factorial:ℚ)≠0 := by positivity
    have h2 : (n:ℚ)+1≠0 := by positivity
    field_simp [h1,h2] <;> ring

theorem P_sum (r : ℚ) (n : ℕ) : P r n = ∑ k∈Finset.range (n+1), r^k/(k.factorial:ℚ) := by
  rw [P,horner_sum,Finset.sum_range_succ,one_mul]

/-- Analytic use of the exact rational polynomial appearing in the paper:
for every nonnegative rational argument, its reciprocal upper-bounds e^-r. -/
theorem exp_negative_le_inv_P {r : ℚ} (hr : 0≤r) (n : ℕ) :
    Real.exp (-(r:ℝ))≤((P r n:ℚ):ℝ)⁻¹ := by
  have hr' : 0≤(r:ℝ) := by exact_mod_cast hr
  have he : ((P r n:ℚ):ℝ) = ∑ k∈Finset.range (n+1), (r:ℝ)^k/(k.factorial:ℝ) := by
    simp [P_sum,Rat.cast_sum]
  have hpos : 0<((P r n:ℚ):ℝ) := by
    rw [he]
    have h1 : 1≤∑ k∈Finset.range (n+1), (r:ℝ)^k/(k.factorial:ℝ) := by
      have hh := Finset.single_le_sum (s:=Finset.range (n+1))
        (f:=fun k=> (r:ℝ)^k/(k.factorial:ℝ)) (fun k _=>by positivity)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      simpa using hh
    linarith
  rw [Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) hpos).mpr
  rw [he]
  exact Real.sum_le_exp_of_nonneg hr' (n+1)

/-- The two precise exponential constant estimates used in Lemma 2.1. -/
theorem exp_one_fifth : Real.exp (1/5:ℝ)<1222/1000 := by
  have h := Real.exp_bound' (x:=1/5) (by norm_num) (by norm_num) (n:=5) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem exp_two_fifths : Real.exp (2/5:ℝ)<1492/1000 := by
  have h := Real.exp_bound' (x:=2/5) (by norm_num) (by norm_num) (n:=5) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

/-- Real counterpart of the exact rational Mills backward recurrence. -/
def backwardReal (v : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => backwardReal v n ((n+1)/(v+x))

theorem backwardReal_nonneg {v : ℝ} (hv : 0<v) (n : ℕ) {x : ℝ} (hx : 0≤x) :
    0≤backwardReal v n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [backwardReal]
    exact ih (div_nonneg (by positivity) (add_nonneg hv.le hx))

/-- Every reciprocal update reverses order. After an even number of
updates the order is preserved, and after an odd number it is reversed. -/
theorem backwardReal_order {v : ℝ} (hv : 0<v) (n : ℕ) {x y : ℝ}
    (hx : 0≤x) (hxy : x≤y) :
    (n%2=0 → backwardReal v n x≤backwardReal v n y) ∧
    (n%2=1 → backwardReal v n y≤backwardReal v n x) := by
  induction n generalizing x y with
  | zero => exact ⟨fun _=>hxy,fun h=>by omega⟩
  | succ n ih =>
    have hy : 0≤y := hx.trans hxy
    have hy' : 0≤((n+1:ℕ):ℝ)/(v+y) := div_nonneg (by positivity) (add_nonneg hv.le hy)
    have hp : ((n+1:ℕ):ℝ)/(v+y) ≤ ((n+1:ℕ):ℝ)/(v+x) :=
      div_le_div_of_nonneg_left (by positivity) (add_pos_of_pos_of_nonneg hv hx)
        (add_le_add_left hxy v)
    obtain ⟨h1,h2⟩ := ih hy' hp
    constructor <;> intro h <;> rw [backwardReal,backwardReal]
    · simpa only [Nat.cast_succ] using h2 (by omega)
    · simpa only [Nat.cast_succ] using h1 (by omega)

theorem backward_cast (v : ℚ) (n : ℕ) (x : ℚ) :
    ((backward v n x:ℚ):ℝ)=backwardReal v n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [backward,backwardReal,ih]; push_cast; rfl

/-- Exact 20-step continued-fraction upper bound for all nonnegative
terminal ratios. The analytic Gaussian integral recurrence can instantiate
this theorem with A21/A20; no sign or monotonicity of a numerical table is
assumed. -/
theorem mills20_upper_terminal {v : ℚ} (hv : 0<v) {x : ℝ} (hx : 0≤x) :
    (1:ℝ)/((v:ℝ)+backwardReal (v:ℝ) 20 x)≤(mills v:ℝ) := by
  have hv' : 0<(v:ℝ) := by exact_mod_cast hv
  have hh := (backwardReal_order hv' 20 (x:=0) (y:=x) (by norm_num) hx).1 (by decide)
  unfold mills
  push_cast
  rw [backward_cast]
  simp only [Rat.cast_zero,Rat.cast_one]
  exact div_le_div_of_nonneg_left (by norm_num) (add_pos_of_pos_of_nonneg hv'
    (backwardReal_nonneg hv' 20 (by norm_num))) (add_le_add_left hh _)

end AcuteSets.Certificate
