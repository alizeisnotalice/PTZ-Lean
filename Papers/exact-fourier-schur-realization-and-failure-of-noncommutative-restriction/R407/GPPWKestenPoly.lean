import R407.GPPWRadialPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace R407
open Polynomial
noncomputable section

def gppwSqrt : ℝ := Real.sqrt 3
lemma gppwSqrt_pos : 0<gppwSqrt := Real.sqrt_pos.2 (by norm_num)
lemma gppwSqrt_sq : gppwSqrt^2=3 := Real.sq_sqrt (by norm_num)
lemma gppwSqrt_le_two : gppwSqrt≤2 := by nlinarith [gppwSqrt_sq,gppwSqrt_pos]

def gppwP (n:ℕ) (x:ℝ) : ℝ :=
  (gppwQ n).eval (2*gppwSqrt*x)/gppwSqrt^n

@[simp] lemma gppwP_zero (x:ℝ) : gppwP 0 x=1 := by simp [gppwP,gppwQ]
@[simp] lemma gppwP_one (x:ℝ) : gppwP 1 x=2*x := by
  simp [gppwP,gppwQ]
  field_simp [gppwSqrt_pos.ne']
  ring
@[simp] lemma gppwP_two (x:ℝ) : gppwP 2 x=4*x^2-4/3 := by
  simp [gppwP,gppwQ,gppwSqrt_sq]
  nlinarith [gppwSqrt_sq, show (2*gppwSqrt*x)^2=12*x^2 by
    rw [mul_pow,mul_pow,gppwSqrt_sq]; ring]
lemma gppwP_rec (n:ℕ) (x:ℝ) :
    gppwP (n+3) x = 2*x*gppwP (n+2) x - gppwP (n+1) x := by
  unfold gppwP
  simp only [gppwQ,eval_sub,eval_mul,eval_X,eval_ofNat]
  rw [show gppwSqrt^(n+3) = gppwSqrt^(n+1)*3 by
    rw [show n+3=(n+1)+2 by omega,pow_add,gppwSqrt_sq],
    show gppwSqrt^(n+2)=gppwSqrt^(n+1)*gppwSqrt by
      rw [show n+2=(n+1)+1 by omega,pow_succ]]
  field_simp [gppwSqrt_pos.ne']
  linear_combination (2*x*(gppwQ (n+2)).eval (2*gppwSqrt*x)*(gppwSqrt^(n+1))^2)*gppwSqrt_sq

lemma gppwP_continuous (n:ℕ) : Continuous (gppwP n) := by
  unfold gppwP
  fun_prop

lemma gppw_sin_rec (k θ:ℝ) :
    Real.sin ((k+1)*θ) = 2*Real.cos θ*Real.sin (k*θ)-Real.sin ((k-1)*θ) := by
  rw [add_mul,sub_mul,one_mul,Real.sin_add,Real.sin_sub]
  ring
lemma gppwP_trig (n:ℕ) (θ:ℝ) :
    gppwP (n+2) (Real.cos θ)*Real.sin θ =
      Real.sin (((n:ℝ)+3)*θ)-1/3*Real.sin (((n:ℝ)+1)*θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      norm_num
      rw [Real.sin_three_mul]
      nlinarith [Real.sin_sq_add_cos_sq θ,show Real.sin θ^2*Real.sin θ+Real.cos θ^2*Real.sin θ=Real.sin θ by
        linear_combination Real.sin θ * (Real.sin_sq_add_cos_sq θ)]
    | succ n =>
      cases n with
      | zero =>
        simp only [Nat.cast_one,show 1+2=3 by norm_num,show (1:ℝ)+3=4 by norm_num,show (1:ℝ)+1=2 by norm_num]
        have h0 := ih 0 (by omega)
        simp only [Nat.cast_zero,zero_add] at h0
        rw [show (3:ℕ)=0+3 by omega,gppwP_rec]
        simp only [Nat.zero_add,gppwP_one]
        rw [sub_mul, mul_assoc,h0]
        have h := gppw_sin_rec 3 θ
        have h2 := gppw_sin_rec 1 θ
        norm_num at h h2 ⊢
        nlinarith [Real.sin_two_mul θ]
      | succ n =>
        simp only [Nat.cast_succ]
        rw [show n+1+1+2=(n+1)+3 by omega,gppwP_rec]
        have h1 := ih (n+1) (by omega)
        have h0 := ih n (by omega)
        rw [sub_mul,mul_assoc,h1]
        rw [show n+1+1=n+2 by omega,h0]
        have hA := gppw_sin_rec ((n:ℝ)+4) θ
        have hB := gppw_sin_rec ((n:ℝ)+2) θ
        push_cast at h1 ⊢
        ring_nf at h1 h0 hA hB ⊢
        nlinarith [h1,h0,hA,hB]

#print axioms gppwP_rec
#print axioms gppwP_trig
end
end R407
