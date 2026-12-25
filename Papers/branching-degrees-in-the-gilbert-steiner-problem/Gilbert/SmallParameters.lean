import Gilbert.Coherence
noncomputable section
namespace GS.Levels
/-- Parameter choice in Lemma 3.2. s₀ and b do not depend on the dimension,
number of levels, starting scale, or selected mass. -/
theorem uniform_transverse {p C η : ℝ} (hp:1/2<p) (hp':p<1) (Cp:0<C) (ep:0<η) :
    ∃ s₀ b : ℝ, 0<s₀ ∧ 0<b ∧ ∀ {x Y K q : ℝ}, 0<x → 0<Y → 0<K → 0<q →
    K≤b*q^(1/(2*(1-p))) → ∀ (n:ℕ) (s Z:ℝ→ℝ),
    (∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K) →
    (∀ r∈ladder n x,s r=0 ∨ s₀≤s r) →
    (∀ r∈ladder n x,r*s r≤Y) →
    (∀ r∈ladder n x,Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q)) →
    ((ladder n x).map (fun r => r^p*Z r)).sum ≤ η*Y^p := by
  let a := 1-p
  let t := p-1/2
  let g := (1+p)/2
  have ap:0<a := sub_pos.mpr hp'
  have tp:0<t := sub_pos.mpr hp
  have pg:p<g := by dsimp only [g]; linarith
  have g1:g<1 := by dsimp only [g]; linarith
  have pp:0<p := by linarith
  have denom (z:ℝ) (zp:0<z) : 0<1-(1/2:ℝ)^z :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) zp) -- replaced below
  let A := C/(1-(1/2:ℝ)^t)
  let D := Real.sqrt (1+1/(2*(1-g)))*(1/(1-(1/2:ℝ)^p)+1/(1-(1/2:ℝ)^(g-p)))
  let B := C*D
  have A0:0<A := div_pos Cp (denom t tp)
  have D0:0<D := by
    dsimp only [D]; have h := denom p pp; have h' := denom (g-p) (sub_pos.mpr pg)
    have hg : 0<1-g := sub_pos.mpr g1
    positivity
  have B0:0<B := mul_pos Cp D0
  let S := (2*A/η)^(1/t)
  let b := (η/(2*B))^(1/a)
  have S0:0<S := Real.rpow_pos_of_pos (by positivity) _
  have b0:0<b := Real.rpow_pos_of_pos (by positivity) _
  have i1 : S^(-t)=η/(2*A) := by
    dsimp only [S]; rw [←Real.rpow_mul (by positivity),show 1/t*(-t)= -1 by field_simp,Real.rpow_neg_one,inv_div]
  have i2 : b^a=η/(2*B) := by
    dsimp only [b]; rw [←Real.rpow_mul (by positivity),one_div_mul_cancel ap.ne',Real.rpow_one]
  refine ⟨S,b,S0,b0,?_⟩
  intro x Y K q xp yp kp qp kb n s Z ran big mass signed
  have hr := transverse_receiver hp pg g1 xp yp kp qp S0 Cp.le n s Z ran big mass signed
  have pow := Real.rpow_le_rpow kp.le kb ap.le
  have qa : (q^(1/(2*(1-p))) : ℝ)^a=Real.sqrt q := by
    rw [←Real.rpow_mul qp.le,Real.sqrt_eq_rpow]
    congr 1; change 1/(2*a)*a=1/2; field_simp; ring
  rw [Real.mul_rpow b0.le (Real.rpow_nonneg qp.le _),qa] at pow
  have bound := (div_le_iff₀ (Real.sqrt_pos.mpr qp)).mpr pow
  have H := mul_le_mul_of_nonneg_right bound D0.le
  have Y0 := Real.rpow_nonneg yp.le p
  apply hr.trans
  change C*Y^p*(S^(-t)/(1-(1/2:ℝ)^t)+(K^a/Real.sqrt q)*Real.sqrt _*_) ≤ _
  have Ystep := mul_le_mul_of_nonneg_left H (mul_nonneg Cp.le Y0)
  calc
    _ = Y^p*(A*S^(-t)+C*((K^a/Real.sqrt q)*D)) := by dsimp only [A,D]; ring
    _ ≤ Y^p*(A*S^(-t)+C*(b^a*D)) := by gcongr
    _ = Y^p*(A*S^(-t)+B*b^a) := by dsimp only [B]; ring
    _ = _ := by rw [i1,i2]; field_simp; ring
end GS.Levels
