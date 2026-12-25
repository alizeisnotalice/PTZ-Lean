import Gilbert.LevelFrames
noncomputable section
namespace GS.EqualLadder
/-- For t selected sinks out of n of equal mass, exact squared transverse
budget at axial latitude b=n^(p-1).  This bound is stronger on near-full sets. -/
theorem budget_major {t n p:ℝ} (hp:1/2<p) (hp':p<1) (t0:0<t) (tn:t≤n) :
    (2*(1-p))*(t^(2*p))*((n-t)/n) ≤ t^(2*p)-t^2*(n^(p-1))^2 := by
  have n0 := t0.trans_le tn
  let a := 2*(1-p)
  have a0:0≤a := by dsimp only [a]; linarith
  have a1:a≤1 := by dsimp only [a]; linarith
  have freq : -1≤t/n-1 := by linarith [div_nonneg t0.le n0.le]
  have H := rpow_one_add_le_one_add_mul_self freq a0 a1
  rw [show 1+(t/n-1)=t/n by ring] at H
  have pow : t^(2*p)*(t/n)^a=t^2*(n^(p-1))^2 := by
    rw [Real.div_rpow t0.le n0.le,←mul_div_assoc,←Real.rpow_add t0,
      show 2*p+a=2 by dsimp only [a];ring,Real.rpow_two]
    have eq : (n^(p-1))^2 = (n^a)⁻¹ := by
      rw [←Real.rpow_mul_natCast n0.le,show (p-1)*(2:ℕ)= -a by dsimp only [a];push_cast;ring,
       Real.rpow_neg n0.le]
    rw [eq,div_eq_mul_inv]
  rw [←pow]; have Z := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg t0.le (2*p))
  change a*t^(2*p)*((n-t)/n) ≤ _
  rw [sub_div,div_self n0.ne']; linarith only [Z]

theorem budget_min {t n p:ℝ} (hp:1/2<p) (hp':p<1) (t0:0<t) (tn:t≤n) :
    (1-p)*(min t (n-t))^(2*p) ≤ t^(2*p)-t^2*(n^(p-1))^2 := by
  have n0:= t0.trans_le tn
  apply le_trans _ (budget_major hp hp' t0 tn)
  by_cases sm : t≤n-t
  · rw [min_eq_left sm]
    have ratio : (1/2:ℝ)≤(n-t)/n := (le_div_iff₀ n0).mpr (by linarith)
    have m := mul_le_mul_of_nonneg_left ratio (mul_nonneg (by linarith) (Real.rpow_nonneg t0.le (2*p)) : 0≤(2*(1-p))*t^(2*p))
    linarith
  · have rt : n-t≤t := (lt_of_not_ge sm).le
    rw [min_eq_right rt]
    have rat : (1/2:ℝ)≤t/n := (le_div_iff₀ n0).mpr (by linarith)
    have r0 : 0≤n-t := sub_nonneg.mpr tn
    have h := Real.rpow_le_rpow r0 rt (by linarith : 0≤2*p-1)
    have decomp (x:ℝ) (hx:0≤x) : x^(2*p)=x^(2*p-1)*x :=
      (congrArg (fun u:ℝ => x^u) (show 2*p=(2*p-1)+1 by ring)).trans
        (Real.rpow_add_one' hx (by linarith))
    rw [decomp _ r0,decomp _ t0.le]
    have h1:= mul_le_mul_of_nonneg_right h r0
    have h2:= mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp'.le)
    have h3:= mul_le_mul_of_nonneg_left rat (mul_nonneg (mul_nonneg (by linarith : 0≤2*(1-p)) (Real.rpow_nonneg t0.le (2*p-1))) r0)
    apply h2.trans
    convert h3 using 1 <;> ring
end GS.EqualLadder
