import Caloric.ActualEntropyConvexError
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Literal exponent Taylor remainder used for contraction. The bound
is valid for every real positive u and all 0≤θ≤1/4, and handles u=0
without treating 0 log 0 as a separate assumed convention. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Real Filter MeasureTheory

def entropyTaylorEnvelope (u:ℝ) : ℝ := if u≤1 then 1 else 16*u^(7/4:ℝ)

lemma entropyTaylorEnvelope_nonneg {u:ℝ} (hu:0≤u) : 0≤entropyTaylorEnvelope u := by
  unfold entropyTaylorEnvelope
  split_ifs <;> positivity

lemma exp_half_ge_self {x:ℝ} (hx:0≤x) : x≤exp (x/2) := by
  by_cases h:x=0
  · simp [h]
  · have hx' : 0<x := lt_of_le_of_ne hx (Ne.symm h)
    have hx2 : 0<x/2 := by positivity
    have hL := Real.log_le_sub_one_of_pos hx2
    have he : log x=log 2+log (x/2) := by
      rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) hx2.ne',show 2*(x/2)=x by ring]
    have hl : log x≤x/2 := by
      linarith [Real.log_two_lt_d9]
    calc
      x=exp (log x) := (Real.exp_log hx').symm
      _≤_ := Real.exp_le_exp.mpr hl

lemma exp_neg_sq_le_one {x:ℝ} (hx:0≤x) : x^2*exp (-x)≤1 := by
  have h := pow_le_pow_left₀ hx (exp_half_ge_self hx) 2
  have he : (exp (x/2))^2=exp x := by
    rw [pow_two,←exp_add,show x/2+x/2=x by ring]
  rw [he] at h
  calc
    _≤exp x*exp (-x) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _=1 := by rw [←exp_add,add_neg_cancel,exp_zero]

lemma entropyTaylor_small {u θ:ℝ} (hu:0<u) (hu1:u≤1) (hθ:0≤θ) :
    u^(1+θ)*log u^2≤1 := by
  let x := -log u
  have hx : 0≤x := neg_nonneg.2 (Real.log_nonpos hu.le hu1)
  have hU : u^(1+θ)≤u := by
    calc
      _≤u^(1:ℝ) := rpow_le_rpow_of_exponent_ge hu hu1 (by linarith)
      _=_ := rpow_one u
  have hE := exp_neg_sq_le_one hx
  have he : x^2*exp (-x)=u*log u^2 := by
    unfold x
    rw [neg_neg,exp_log hu,neg_sq]
    ring
  rw [he] at hE
  exact (mul_le_mul_of_nonneg_right hU (sq_nonneg _)).trans hE

lemma entropyTaylor_large {u θ:ℝ} (hu:1≤u) (hθ:θ≤1/4) :
    u^(1+θ)*log u^2≤16*u^(7/4:ℝ) := by
  have hu0 : 0<u := zero_lt_one.trans_le hu
  have hA : u^(1+θ)≤u^(5/4:ℝ) := rpow_le_rpow_of_exponent_le hu (by linarith)
  have hLog := Real.log_le_sub_one_of_pos (rpow_pos_of_pos hu0 (1/4))
  rw [Real.log_rpow hu0] at hLog
  have hL : log u≤4*u^(1/4:ℝ) := by linarith
  have hL0 : 0≤log u := Real.log_nonneg hu
  have hSq := pow_le_pow_left₀ hL0 hL 2
  have hS : (4*u^(1/4:ℝ))^2=16*u^(1/2:ℝ) := by
    rw [mul_pow,←rpow_natCast (u^(1/4:ℝ)) 2,←rpow_mul hu0.le]
    norm_num
  rw [hS] at hSq
  calc
    _≤u^(5/4:ℝ)*(16*u^(1/2:ℝ)) :=
      mul_le_mul hA hSq (sq_nonneg _) (rpow_nonneg hu0.le _)
    _=16*u^(7/4:ℝ) := by
      rw [←mul_assoc,mul_comm (u^(5/4:ℝ)) 16,mul_assoc,←rpow_add hu0]
      norm_num

theorem entropyTaylor_second_bound {u θ:ℝ} (hu:0≤u) (hθ0:0≤θ) (hθ1:θ≤1/4) :
    u^(1+θ)*log u^2≤entropyTaylorEnvelope u := by
  unfold entropyTaylorEnvelope
  by_cases hu1:u≤1
  · rw [if_pos hu1]
    rcases hu.eq_or_lt with h|h
    · rw [←h]
      simp [zero_rpow (by linarith : (1+θ:ℝ)≠0)]
    · exact entropyTaylor_small h hu1 hθ0
  · rw [if_neg hu1]
    exact entropyTaylor_large (le_of_lt (lt_of_not_ge hu1)) hθ1

lemma entropyPower_hasDerivAt {u:ℝ} (hu:0<u) (s:ℝ) :
    HasDerivAt (fun θ:ℝ=>u^(1+θ)) (u^(1+s)*log u) s := by
  have h := ((hasDerivAt_id s).const_add 1 |>.const_mul (log u)).exp
  simp_rw [←rpow_def_of_pos hu] at h
  simpa only [id_eq,mul_one] using h

lemma entropyPower_first_hasDerivAt {u:ℝ} (hu:0<u) (s:ℝ) :
    HasDerivAt (fun θ:ℝ=>u^(1+θ)*log u) (u^(1+s)*log u^2) s := by
  convert (entropyPower_hasDerivAt hu s).mul_const (log u) using 1 <;> ring

theorem actual_entropy_Taylor_of_bound {u θ C:ℝ} (hu:0≤u) (hθ0:0≤θ)
    (hC:0≤C) (hDeriv:∀ s∈Icc (0:ℝ) θ,u^(1+s)*log u^2≤C) :
    u^(1+θ)≤u+θ*(u*log u)+(θ^2/2)*C := by
  rcases hu.eq_or_lt with h0|h0
  · rw [←h0]
    simp [zero_rpow (by linarith : (1+θ:ℝ)≠0)] <;> positivity
  · let F (s:ℝ) := u+s*(u*log u)+(s^2/2)*C-u^(1+s)
    let G (s:ℝ) := u*log u+s*C-u^(1+s)*log u
    have hF (s:ℝ) : HasDerivAt F (G s) s := by
      unfold F G
      have h := (((hasDerivAt_id s).mul_const (u*log u)).const_add u).add
        (((hasDerivAt_pow 2 s).div_const 2).mul_const C)
      convert h.sub (entropyPower_hasDerivAt h0 s) using 1
      · funext x;simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;> ring
      · simp <;> ring
    have hG (s:ℝ) : HasDerivAt G (C-u^(1+s)*log u^2) s := by
      unfold G
      have h := ((hasDerivAt_id s).mul_const C).const_add (u*log u)
      convert h.sub (entropyPower_first_hasDerivAt h0 s) using 1
      · funext x;simp only [Pi.sub_apply,id_eq]
      · simp
    have hGmono : MonotoneOn G (Icc 0 θ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun s hs=>(hG s).continuousAt.continuousWithinAt
      · exact fun s hs=>(hG s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hG s).deriv]
        exact sub_nonneg.2 (hDeriv s (interior_subset hs))
    have hG0 : G 0=0 := by simp [G]
    have hFmono : MonotoneOn F (Icc 0 θ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun s hs=>(hF s).continuousAt.continuousWithinAt
      · exact fun s hs=>(hF s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hF s).deriv,←hG0]
        exact hGmono ⟨le_rfl,hθ0⟩ (interior_subset hs) (interior_subset hs).1
    have hF0 : F 0=0 := by simp [F]
    have hFin := hFmono ⟨le_rfl,hθ0⟩ ⟨hθ0,le_rfl⟩ hθ0
    rw [hF0] at hFin
    exact sub_nonneg.mp hFin

theorem actual_entropy_Taylor {u θ:ℝ} (hu:0≤u) (hθ0:0≤θ) (hθ1:θ≤1/4) :
    u^(1+θ)≤u+θ*(u*log u)+(θ^2/2)*entropyTaylorEnvelope u :=
  actual_entropy_Taylor_of_bound hu hθ0 (entropyTaylorEnvelope_nonneg hu)
    (fun s hs=>entropyTaylor_second_bound hu hs.1 (hs.2.trans hθ1))

lemma entropyTaylor_late {u θ:ℝ} (hu:0≤u) (hu2:u≤2) (hθ0:0≤θ) (hθ1:θ≤1/4) :
    u^(1+θ)*log u^2≤3 := by
  by_cases h:u≤1
  · exact (entropyTaylor_second_bound hu hθ0 hθ1).trans (by simp [entropyTaylorEnvelope,h])
  · have hu1 : 1<u := lt_of_not_ge h
    have hU : u^(1+θ)≤(2:ℝ)^(5/4:ℝ) :=
      (rpow_le_rpow_of_exponent_le hu1.le (by linarith)).trans
        (rpow_le_rpow hu hu2 (by norm_num))
    have hP : (2:ℝ)^(5/4:ℝ)≤3 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (4:ℕ)≠0)).1
      rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num
    have hL0 : 0≤log u := log_nonneg hu1.le
    have hL1 : log u≤1 := (log_le_log (zero_lt_one.trans hu1) hu2).trans (Real.log_two_lt_d9.le.trans (by norm_num))
    have hS := pow_le_pow_left₀ hL0 hL1 2
    exact (mul_le_mul (hU.trans hP) hS (sq_nonneg _) (by norm_num)).trans (by norm_num)

end Caloric.Actual
