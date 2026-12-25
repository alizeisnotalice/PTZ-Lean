import R407.GPPWKestenPoly
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
namespace R407
open scoped BigOperators
open MeasureTheory intervalIntegral
noncomputable section

def gppwD (θ:ℝ) : ℝ := 4-3*Real.cos θ^2
lemma gppwD_ge (θ:ℝ) : 1≤gppwD θ := by
  unfold gppwD
  nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.sin θ)]
lemma gppwD_pos (θ:ℝ) : 0<gppwD θ := lt_of_lt_of_le zero_lt_one (gppwD_ge θ)
lemma gppwD_cont : Continuous gppwD := by unfold gppwD; fun_prop

def gppwWeight (θ:ℝ) : ℝ := Real.sin θ^2/gppwD θ
lemma gppwWeight_cont : Continuous gppwWeight := by
  unfold gppwWeight
  exact (Real.continuous_sin.pow _).div gppwD_cont (fun θ=>(gppwD_pos θ).ne')
lemma gppwWeight_nonneg (θ:ℝ) : 0≤gppwWeight θ :=
  div_nonneg (sq_nonneg _) (gppwD_pos _).le
lemma gppwWeight_le_one (θ:ℝ) : gppwWeight θ≤1 := by
  unfold gppwWeight
  rw [div_le_one (gppwD_pos θ)]
  nlinarith [gppwD_ge θ,Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.cos θ)]

def gppwJ (n:ℕ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, Real.cos ((n:ℝ)*θ)/gppwD θ
lemma gppwJcont (n:ℕ) : Continuous (fun θ:ℝ=>Real.cos ((n:ℝ)*θ)/gppwD θ) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div gppwD_cont
    (fun θ=>(gppwD_pos θ).ne')
lemma gppwJ_integrable (n:ℕ) : IntervalIntegrable (fun θ:ℝ=>Real.cos ((n:ℝ)*θ)/gppwD θ)
    volume 0 Real.pi := (gppwJcont n).intervalIntegrable _ _
lemma gppwJ_bounded (n:ℕ) : |gppwJ n|≤Real.pi := by
  unfold gppwJ
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=Real.pi) (f:=fun θ=>Real.cos ((n:ℝ)*θ)/gppwD θ) (C:=1) (by
    intro θ hθ
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (gppwD_pos θ),div_le_one (gppwD_pos θ)]
    exact (Real.abs_cos_le_one _).trans (gppwD_ge θ))
  simpa [abs_of_pos Real.pi_pos] using h

lemma gppw_cos_integral_zero (n:ℕ) (hn:0<n) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos ((n:ℝ)*θ))=0 := by
  have hne : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have h := intervalIntegral.integral_comp_mul_right (f:=Real.cos) (a:=0) (b:=Real.pi) hne
  -- scaled antiderivative
  rw [integral_cos,zero_mul,Real.sin_zero,sub_zero,mul_comm Real.pi,Real.sin_nat_mul_pi,smul_zero] at h
  simpa only [mul_comm] using h

lemma gppwD_double (θ:ℝ) : gppwD θ = 5/2 - 3/2*Real.cos (2*θ) := by
  unfold gppwD
  rw [Real.cos_two_mul]
  ring
lemma gppw_cos_prod (a b:ℝ) :
    2*Real.cos a*Real.cos b=Real.cos (a+b)+Real.cos (a-b) := by
  rw [Real.cos_add,Real.cos_sub]
  ring

lemma gppwJ_rec (n:ℕ) :
    10*gppwJ (n+2)=3*(gppwJ n+gppwJ (n+4)) := by
  have h (θ:ℝ) :
      10*(Real.cos ((↑(n+2):ℝ)*θ)/gppwD θ) =
        4*Real.cos ((↑(n+2):ℝ)*θ)+
        3*(Real.cos ((n:ℝ)*θ)/gppwD θ+Real.cos ((↑(n+4):ℝ)*θ)/gppwD θ) := by
    have hc := gppw_cos_prod ((↑(n+2):ℝ)*θ) (2*θ)
    push_cast at hc ⊢
    rw [show ((n:ℝ)+2)*θ+2*θ=((n:ℝ)+4)*θ by ring,
      show ((n:ℝ)+2)*θ-2*θ=(n:ℝ)*θ by ring] at hc
    field_simp [(gppwD_pos θ).ne']
    rw [gppwD_double]
    nlinarith [hc]
  have hi := congrArg (fun f:ℝ→ℝ => ∫ x in (0:ℝ)..Real.pi,f x) (funext h)
  dsimp only at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hc : IntervalIntegrable (fun θ:ℝ=>Real.cos ((↑(n+2):ℝ)*θ)) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add (hc.const_mul 4)
    (((gppwJ_integrable n).add (gppwJ_integrable (n+4))).const_mul 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    gppw_cos_integral_zero _ (by omega),
    intervalIntegral.integral_add (gppwJ_integrable n) (gppwJ_integrable (n+4))] at hi
  simpa [gppwJ] using hi

lemma gppwJ_boundary :
    7*gppwJ 1=3*gppwJ 3 := by
  have h (θ:ℝ) :
      7*(Real.cos θ/gppwD θ) =
      4*Real.cos θ+3*(Real.cos (3*θ)/gppwD θ) := by
    have hc:=gppw_cos_prod θ (2*θ)
    rw [show θ+2*θ=3*θ by ring,show θ-2*θ= -θ by ring,Real.cos_neg] at hc
    field_simp [(gppwD_pos θ).ne']
    rw [gppwD_double]
    nlinarith
  have hi:=congrArg (fun f:ℝ→ℝ=>∫ θ in (0:ℝ)..Real.pi,f θ) (funext h)
  dsimp only at hi
  have hi3 : IntervalIntegrable (fun θ:ℝ=>Real.cos (3*θ)/gppwD θ) volume 0 Real.pi := by
    simpa using gppwJ_integrable 3
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((Real.continuous_cos.intervalIntegrable 0 Real.pi).const_mul 4)
    (hi3.const_mul 3),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos,Real.sin_pi,Real.sin_zero] at hi
  simpa [gppwJ] using hi

lemma gppwJ_geometric (n:ℕ) : gppwJ (n+2) = gppwJ n/3 := by
  let D (k:ℕ) := gppwJ (n+2*k+2)-gppwJ (n+2*k)/3
  have hrec (k:ℕ) : D (k+1)=3*D k := by
    unfold D
    rw [show n+2*(k+1)+2=n+2*k+4 by omega,show n+2*(k+1)=n+2*k+2 by omega]
    linarith [gppwJ_rec (n+2*k)]
  have hp (k:ℕ): D k=(3:ℝ)^k*D 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [hrec,ih,pow_succ]; ring
  have hb (k:ℕ): |D k|≤ Real.pi+Real.pi/3 := by
    unfold D
    calc |gppwJ (n+2*k+2)-gppwJ (n+2*k)/3| ≤ |gppwJ (n+2*k+2)|+|gppwJ (n+2*k)/3| := abs_sub _ _
      _ ≤ _ := by rw [abs_div,abs_of_pos (by norm_num:0<(3:ℝ))]; linarith [gppwJ_bounded (n+2*k+2),gppwJ_bounded (n+2*k)]
  have hz : D 0=0 := by
    by_contra hne
    have hpos : 0 < |D 0| := abs_pos.mpr hne
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((Real.pi+Real.pi/3) / |D 0|) (by norm_num:1<(3:ℝ))
    have hbound := hb k
    rw [hp,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤3^k)] at hbound
    have hbig := (div_lt_iff₀ hpos).mp hk
    linarith
  simpa [D] using sub_eq_zero.mp hz
lemma gppwJ_one_zero : gppwJ 1=0 := by
  linarith [gppwJ_boundary,gppwJ_geometric 1]

def gppwWeightMass : ℝ := ∫ θ in (0:ℝ)..Real.pi,gppwWeight θ

lemma gppwWeightMass_pos : 0<gppwWeightMass := by
  unfold gppwWeightMass
  apply intervalIntegral.integral_pos Real.pi_pos gppwWeight_cont.continuousOn
  · intro x hx
    exact gppwWeight_nonneg x
  · refine ⟨Real.pi/2,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,?_⟩
    unfold gppwWeight
    rw [Real.sin_pi_div_two]
    exact div_pos (by norm_num) (gppwD_pos _)

lemma gppw_sinprod (a b:ℝ) :
    Real.sin a*Real.sin b=(Real.cos (a-b)-Real.cos (a+b))/2 := by
  rw [Real.cos_sub,Real.cos_add]
  ring

lemma gppwP_weight_moment (n:ℕ):
    (∫ θ in (0:ℝ)..Real.pi,gppwP n (Real.cos θ)*gppwWeight θ) =
      if n=0 then gppwWeightMass else 0 := by
  cases n with
  | zero => simp [gppwWeightMass]
  | succ n =>
    cases n with
    | zero =>
      change (∫ θ in (0:ℝ)..Real.pi,gppwP 1 (Real.cos θ)*gppwWeight θ)=0
      simp only [gppwP_one]
      have h (θ:ℝ): 2*Real.cos θ*gppwWeight θ =
        (Real.cos θ/gppwD θ-Real.cos (3*θ)/gppwD θ)/2 := by
        unfold gppwWeight
        rw [show (Real.cos θ/gppwD θ-Real.cos (3*θ)/gppwD θ)/2 =
            ((Real.cos θ-Real.cos (3*θ))/2)/gppwD θ by ring,← mul_div_assoc]
        congr 1
        rw [Real.cos_three_mul]
        nlinarith [show Real.cos θ * (Real.sin θ^2+Real.cos θ^2)=Real.cos θ by
          rw [Real.sin_sq_add_cos_sq]; ring]
      simp_rw [h]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (by simpa using gppwJ_integrable 1)
        (by simpa using gppwJ_integrable 3)]
      have hz1 : (∫ θ in (0:ℝ)..Real.pi, Real.cos θ/gppwD θ)=gppwJ 1 := by simp [gppwJ]
      have hz3 : (∫ θ in (0:ℝ)..Real.pi, Real.cos (3*θ)/gppwD θ)=gppwJ 3 := by simp [gppwJ]
      rw [hz1,hz3]
      linarith [gppwJ_geometric 1,gppwJ_one_zero]
    | succ n =>
      rw [show n+1+1=n+2 by omega,if_neg (by omega)]
      have h (θ:ℝ) :
        gppwP (n+2) (Real.cos θ)*gppwWeight θ =
        ((Real.cos ((↑(n+2):ℝ)*θ)/gppwD θ-Real.cos ((↑(n+4):ℝ)*θ)/gppwD θ)-
        1/3*(Real.cos ((n:ℝ)*θ)/gppwD θ-Real.cos ((↑(n+2):ℝ)*θ)/gppwD θ))/2 := by
        unfold gppwWeight
        rw [show gppwP (n+2) (Real.cos θ)*(Real.sin θ^2/gppwD θ) =
          (gppwP (n+2) (Real.cos θ)*Real.sin θ)*Real.sin θ/gppwD θ by ring]
        rw [gppwP_trig,sub_mul,mul_assoc,gppw_sinprod,gppw_sinprod]
        push_cast
        ring_nf
      simp_rw [h]
      rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
        ((gppwJ_integrable (n+2)).sub (gppwJ_integrable (n+4)))
        (((gppwJ_integrable n).sub (gppwJ_integrable (n+2))).const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
        (gppwJ_integrable (n+2)) (gppwJ_integrable (n+4)),
        intervalIntegral.integral_sub (gppwJ_integrable n) (gppwJ_integrable (n+2))]
      change ((gppwJ (n+2)-gppwJ (n+4))-1/3*(gppwJ n-gppwJ (n+2)))/2=0
      linarith [gppwJ_geometric n,gppwJ_geometric (n+2)]

#print axioms gppwJ_geometric
#print axioms gppwP_weight_moment
end
end R407
