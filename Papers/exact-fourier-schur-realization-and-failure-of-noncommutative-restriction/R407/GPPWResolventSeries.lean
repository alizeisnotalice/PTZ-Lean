import R407.GPPWKestenMoments
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
namespace R407
open scoped BigOperators
open Finset Filter Topology
noncomputable section

lemma gppw_sin_nat_bound (n:ℕ) (θ:ℝ) : |Real.sin ((n:ℝ)*θ)| ≤ n*|Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      |Real.sin ((n:ℝ)*θ)*Real.cos θ+Real.cos ((n:ℝ)*θ)*Real.sin θ| ≤
        |Real.sin ((n:ℝ)*θ)*Real.cos θ|+|Real.cos ((n:ℝ)*θ)*Real.sin θ| := abs_add_le _ _
      _ ≤ (n:ℝ)*|Real.sin θ|+|Real.sin θ| := by
        rw [abs_mul,abs_mul]
        exact add_le_add
          ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans (by simpa using ih))
          (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((n:ℝ)*θ)) (abs_nonneg (Real.sin θ)))
      _ = _ := by ring

lemma gppwP_bound (n:ℕ) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    |gppwP n (Real.cos θ)|≤2*((n:ℝ)+1) := by
  have hi (θ:ℝ) (hθ:θ∈Set.Ioo 0 Real.pi) :
    |gppwP n (Real.cos θ)|≤2*((n:ℝ)+1) := by
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero =>
        simp [gppwP_one,abs_mul]
        linarith [Real.abs_cos_le_one θ]
      | succ n =>
        have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have h := congrArg abs (gppwP_trig n θ)
        rw [abs_mul,abs_of_pos hs] at h
        have h1:=gppw_sin_nat_bound (n+3) θ
        have h0:=gppw_sin_nat_bound (n+1) θ
        push_cast at h1 h0
        rw [abs_of_pos hs] at h1 h0
        have hb := (abs_sub (Real.sin (((n:ℝ)+3)*θ)) (1/3*Real.sin (((n:ℝ)+1)*θ)))
        rw [abs_mul,abs_of_nonneg (by norm_num:0≤(1/3:ℝ))] at hb
        have hle : |gppwP (n+2) (Real.cos θ)| *Real.sin θ ≤
            (2*((↑(n+2):ℝ)+1))*Real.sin θ := by
          rw [h]
          push_cast
          nlinarith only [hb,h1,h0,mul_nonneg (by positivity:0≤(n:ℝ)+1) hs.le]
        exact le_of_mul_le_mul_right hle hs
  have hc : IsClosed {x:ℝ | |gppwP n (Real.cos x)|≤2*((n:ℝ)+1)} :=
    isClosed_le ((gppwP_continuous n).comp Real.continuous_cos).abs continuous_const
  have hsub : Set.Ioo 0 Real.pi ⊆ {x:ℝ | |gppwP n (Real.cos x)|≤2*((n:ℝ)+1)} := hi
  exact (closure_minimal hsub hc) (by rwa [closure_Ioo Real.pi_pos.ne])

def gppwPSum (N:ℕ) (z:ℂ) (θ:ℝ) : ℂ :=
  ∑ n∈Finset.range N,z^n*(gppwP n (Real.cos θ):ℂ)
def gppwDen (z:ℂ) (θ:ℝ) : ℂ := 1-2*z*(Real.cos θ:ℂ)+z^2
def gppwResolvent (z:ℂ) (θ:ℝ) : ℂ := (1-z^2/3)/gppwDen z θ

lemma gppwDen_factor (z:ℂ) (θ:ℝ) :
    gppwDen z θ = (1-z*Complex.exp ((θ:ℂ)*Complex.I))*(1-z*Complex.exp (-(θ:ℂ)*Complex.I)) := by
  have hcos : Complex.exp ((θ:ℂ)*Complex.I)+Complex.exp (-(θ:ℂ)*Complex.I) =
      2*(Real.cos θ:ℂ) := by
    rw [Complex.exp_mul_I,Complex.exp_mul_I]
    simp
    ring
  have hprod : Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp (-(θ:ℂ)*Complex.I)=1 := by
    rw [← Complex.exp_add,show (θ:ℂ)*Complex.I+ -(θ:ℂ)*Complex.I=0 by ring,Complex.exp_zero]
  unfold gppwDen
  calc
    _ = 1-z*(Complex.exp ((θ:ℂ)*Complex.I)+Complex.exp (-(θ:ℂ)*Complex.I))+
        z^2*(Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp (-(θ:ℂ)*Complex.I)) := by rw [hcos,hprod]; ring
    _ = _ := by ring

lemma gppwDen_lower {z:ℂ} (hz:‖z‖<1) (θ:ℝ) :
    (1-‖z‖)^2 ≤ ‖gppwDen z θ‖ := by
  rw [gppwDen_factor,norm_mul,pow_two]
  have h (x:ℝ) : 1-‖z‖≤‖1-z*Complex.exp ((x:ℂ)*Complex.I)‖ := by
    have h:=norm_sub_norm_le (1:ℂ) (z*Complex.exp ((x:ℂ)*Complex.I))
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_one] at h
    exact h
  apply mul_le_mul (h θ) _ (sub_nonneg.mpr hz.le) (norm_nonneg _)
  simpa using h (-θ)
lemma gppwDen_ne {z:ℂ} (hz:‖z‖<1) (θ:ℝ) : gppwDen z θ≠0 := by
  have h:=gppwDen_lower hz θ
  intro he
  rw [he,norm_zero] at h
  nlinarith

lemma gppwPSum_remainder (N:ℕ) (z:ℂ) (θ:ℝ) :
    gppwDen z θ * gppwPSum (N+3) z θ =
      1-z^2/3-z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ)+
        z^(N+4)*(gppwP (N+2) (Real.cos θ):ℂ) := by
  induction N with
  | zero =>
    unfold gppwDen gppwPSum
    rw [show (0:ℕ)+3=3 by omega,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    simp [gppwP_rec 0,gppwP_two,gppwP_one,gppwP_zero]
    push_cast
    ring
  | succ N ih =>
    rw [show N+1+3=(N+3)+1 by omega,show N+1+4=(N+4)+1 by omega,
      show N+1+2=N+3 by omega]
    have hsum : gppwPSum (N+3+1) z θ = gppwPSum (N+3) z θ+
      z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ) := by simp [gppwPSum,Finset.sum_range_succ]
    rw [hsum,mul_add,ih]
    have hrec := congrArg (fun x:ℝ=>(x:ℂ)) (gppwP_rec (N+1) (Real.cos θ))
    push_cast at hrec
    rw [← Complex.ofReal_cos] at hrec
    rw [show N+1+3=(N+3)+1 by omega,show N+1+2=N+3 by omega,
      show N+1+1=N+2 by omega] at hrec
    rw [hrec]
    unfold gppwDen
    rw [pow_succ,pow_succ,show N+4=N+3+1 by omega,pow_succ]
    ring

lemma gppwPSum_error {z:ℂ} (hz:‖z‖<1) (N:ℕ) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    ‖gppwPSum (N+3) z θ-gppwResolvent z θ‖ ≤
      (‖z‖^(N+3)* (2*((↑(N+3):ℝ)+1))+
       ‖z‖^(N+4)*(2*((↑(N+2):ℝ)+1)))/(1-‖z‖)^2 := by
  have hne:=gppwDen_ne hz θ
  have he : gppwPSum (N+3) z θ-gppwResolvent z θ =
      (-(z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ))+
        z^(N+4)*(gppwP (N+2) (Real.cos θ):ℂ))/gppwDen z θ := by
    unfold gppwResolvent
    apply (eq_div_iff hne).mpr
    rw [sub_mul,div_mul_cancel₀ _ hne,mul_comm (gppwPSum _ _ _),gppwPSum_remainder]
    ring
  rw [he,norm_div]
  have hn : ‖-(z^(N+3)*(gppwP (N+3) (Real.cos θ):ℂ))+
        z^(N+4)*(gppwP (N+2) (Real.cos θ):ℂ)‖ ≤
      ‖z‖^(N+3)* (2*((↑(N+3):ℝ)+1))+
       ‖z‖^(N+4)*(2*((↑(N+2):ℝ)+1)) := by
    apply (norm_add_le _ _).trans
    simp only [norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (gppwP_bound (N+3) hθ) (by positivity))
      (mul_le_mul_of_nonneg_left (gppwP_bound (N+2) hθ) (by positivity))
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos (sub_pos.mpr hz)) (gppwDen_lower hz θ) |>.trans
    (div_le_div_of_nonneg_right hn (by positivity))

end
end R407
